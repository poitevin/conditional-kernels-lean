import ContinuousLogic.Types.Definable
import NakanoFoundations.BallEmbedding
import Nakano.ContinuousLogic.ComponentTerms
import GurarijBanachLattice.Foundations.LatticeDisjoint

/-! Section 2.4. A single quantified formula of the norm language tests
how large the smaller of two positive summands of x can be. -/
namespace NakanoLattices.NormReduct
open ContinuousLogic GurarijBanachLattice Nakano.ContinuousLogic
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000

local notation "BL" => banachLatticeSignature
local notation "Γ" => (fun _ : Fin 1 => (1 : BallRadius))
local notation "Δ" => Context.cons (L := BL) (1 : BallRadius) Γ

private def splitBody : Formula BL Δ :=
  let x : Term BL Δ (1 : BallRadius) := .variable (.ofIndex 1)
  let y : Term BL Δ (1 : BallRadius) := .variable (.ofIndex 0)
  let z := BanachLatticeTerm.inf x (BanachLatticeTerm.abs y)
  .connective Connective.binaryMin
    ![.distance z (BanachLatticeTerm.zero _),
      .distance (BanachLatticeTerm.inclusion (by decide : (1 : BallRadius) ≤ 1 + 1) x) z]

/-- Both distances are in B₂, hence the factor 1/4 in the semantics. -/
def splitFormula : Formula BL Γ := .iSup (1 : BallRadius) splitBody

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [CompleteSpace E]
  [IsOrderedAddMonoid E] [IsOrderedModule ℝ E] [HasSolidNorm E]
local notation "R[" F "]" => (standardBanachLatticeStructure (E := F)).toPrestructure
local notation "one[" x "]" => fun _ : Fin 1 => x

private def ray (u : E) (hu : 0 ≤ u) (hn : ‖u‖ = 1) : LatticeLinearIsometry ℝ E :=
  ⟨⟨(LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight u, fun c => by
    change ‖c • u‖ = ‖c‖
    rw [norm_smul, hn, mul_one]⟩, fun c => (LatticeDisjoint.abs_smul_of_nonnegative c hu).symm⟩

private theorem ray_formula {r : BallRadius} (x : ClosedBall E r) (hx : 0 ≤ x.1)
    (h : x.1 ≠ 0) (φ : Formula BL (fun _ : Fin 1 => r)) (hφ : φ.IsQuantifierFree) :
    φ.realize R[ℝ] one[(⟨‖x.1‖, by simpa using x.2⟩ : ClosedBall ℝ r)] =
      φ.realize R[E] one[x] := by
  have hn := norm_pos_iff.mpr h
  let J := ray (‖x.1‖⁻¹ • x.1) (smul_nonneg (by positivity) hx) (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_cancel₀ hn.ne'])
  refine (Formula.realize_embedding_of_quantifierFree (banachLatticeBallEmbedding J) hφ _).trans ?_
  congr 1
  funext i
  apply Subtype.ext
  change ‖x.1‖ • ‖x.1‖⁻¹ • x.1 = x.1
  rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]

/-- The empty-set quantifier-free type of any nonnegative vector in
any ball depends only on its norm. -/
theorem positive_qf {r : BallRadius} (x y : ClosedBall E r) (hx : 0 ≤ x.1)
    (hy : 0 ≤ y.1) (hn : ‖x.1‖ = ‖y.1‖)
    (φ : Formula BL (fun _ : Fin 1 => r)) (hφ : φ.IsQuantifierFree) :
    φ.realize R[E] one[x] = φ.realize R[E] one[y] := by
  by_cases h : x.1 = 0
  · have he : x = y := Subtype.ext (h.trans (norm_eq_zero.mp (hn.symm.trans (by rw [h, norm_zero]))).symm)
    rw [he]
  have hy' : y.1 ≠ 0 := norm_ne_zero_iff.mp (hn ▸ norm_ne_zero_iff.mpr h)
  rw [← ray_formula x hx h φ hφ, ← ray_formula y hy hy' φ hφ]
  congr 1
  funext i
  exact Subtype.ext hn

private theorem splitBody_value (x y : ClosedBall E 1) :
    (splitBody.realize R[E] (Fin.cons y one[x]) : ℝ) =
      min ‖x.1 ⊓ |y.1|‖ ‖x.1 - (x.1 ⊓ |y.1|)‖ / 4 := by
  change min (dist (x.1 ⊓ |y.1|) 0 / (2 * (↑(↑((1 : BallRadius) + 1) : ℕ) : ℝ)))
    (dist x.1 (x.1 ⊓ |y.1|) / (2 * (↑(↑((1 : BallRadius) + 1) : ℕ) : ℝ))) = _
  rw [dist_zero_right, dist_eq_norm, min_div_div_right (by positivity)]
  norm_num

/-- An upper bound for every split, attained by one part, computes the formula. -/
theorem split_value (x : ClosedBall E 1) (hx : 0 ≤ x.1) (b : ℝ)
    (upper : ∀ z : E, 0 ≤ z → z ≤ x.1 → min ‖z‖ ‖x.1 - z‖ ≤ b)
    (hit : ∃ z : E, 0 ≤ z ∧ z ≤ x.1 ∧ ‖z‖ = b ∧ ‖x.1 - z‖ = b) :
    (splitFormula.realize R[E] one[x] : ℝ) = b / 4 := by
  obtain ⟨z,hz,hzx,hz₁,hz₂⟩ := hit
  have hzn : ‖z‖ ≤ ‖x.1‖ := norm_le_norm_of_abs_le_abs (by rwa [abs_of_nonneg hz, abs_of_nonneg hx])
  let y : ClosedBall E 1 := ⟨z,hzn.trans x.2⟩
  have hv : (splitBody.realize R[E] (Fin.cons y one[x]) : ℝ) = b / 4 := by
    rw [splitBody_value x y, show y.1 = z from rfl, abs_of_nonneg hz, inf_eq_right.mpr hzx, hz₁, hz₂, min_self]
  rw [← hv]
  apply le_antisymm
  · change (⨆ w : ClosedBall E 1, splitBody.realize R[E] (Fin.cons w one[x])) ≤ _
    apply iSup_le
    intro w
    change (splitBody.realize R[E] (Fin.cons w one[x]) : ℝ) ≤
      (splitBody.realize R[E] (Fin.cons y one[x]) : ℝ)
    rw [hv, splitBody_value x w]
    exact div_le_div_of_nonneg_right (upper _ (le_inf hx (abs_nonneg _)) inf_le_left) (by norm_num)
  · exact show splitBody.realize R[E] (Fin.cons y one[x]) ≤
      ⨆ w : ClosedBall E 1, splitBody.realize R[E] (Fin.cons w one[x]) from
      le_iSup (fun w : ClosedBall E 1 => splitBody.realize R[E] (Fin.cons w one[x])) y

end
end NakanoLattices.NormReduct
