import NakanoLattices.Reconstruction.OrderBandAlgebra
import NakanoLattices.MeasureAlgebras.BooleanScalarSignCuts

/-! Scalar operations for the cut coordinates on the original principal bands. -/

namespace NakanoLattices.BandEvents

open Axioms2 ConditionalKernelsNondividing GurarijBanachLattice Set

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ConditionallyCompleteLattice E] [RealBanachLattice E]

attribute [local instance] orderCompleteBooleanAlgebra

/-- At a fixed threshold the cut of a binary supremum is the join of the cuts. -/
theorem upperCut_sup (u x y : E) (q : ℚ) :
    upperCut u (x ⊔ y) q = upperCut u x q ⊔ upperCut u y q := by
  let f : Bool → E := fun i => if i then y else x
  have h : IsLUB (range f) (x ⊔ y) := by
    simpa only [Bool.range_eq, f, Bool.false_eq_true, if_false, if_true] using
      (isLUB_pair : IsLUB {x, y} (x ⊔ y))
  have hc := upperCut_isLUB u f h q
  apply hc.unique
  simpa only [Bool.range_eq, f, Bool.false_eq_true, if_false, if_true] using
    (isLUB_pair : IsLUB {upperCut u x q, upperCut u y q} (upperCut u x q ⊔ upperCut u y q))

private theorem oppositeCut_le_compl (u x : E) (r : ℚ) :
    upperCut u (-x) (-r) ≤ (upperCut u x r)ᶜ := by
  let z := x - (r : ℝ) • u
  have he : -x - ((-r : ℚ) : ℝ) • u = -z := by
    dsimp only [z]
    rw [Rat.cast_neg, neg_smul]
    abel
  change generated (-x - ((-r : ℚ) : ℝ) • u)⁺ ≤ _
  rw [he, posPart_neg]
  apply (generated_le_iff _ _).mpr
  intro y hy
  exact ((mem_principalBand_iff.mp hy) z⁻ (LatticeDisjoint.posPart_negPart z).symm).symm

private theorem upperCut_sup_oppositeCut (u : E) (hu : 0 ≤ u)
    (hweak : ∀ y : E, LatticeDisjoint y u → y = 0) (x : E) {r s : ℚ} (hrs : r < s) :
    upperCut u x r ⊔ upperCut u (-x) (-s) = ⊤ := by
  let A := upperCut u x r ⊔ upperCut u (-x) (-s)
  let v := x - (r : ℝ) • u
  let w := -x - ((-s : ℚ) : ℝ) • u
  let t := (s : ℝ) - (r : ℝ)
  have ht : 0 < t := sub_pos.mpr (by exact_mod_cast hrs)
  have hv : v⁺ ∈ A.1 := (show generated v⁺ ≤ A from le_sup_left) (generator_mem_principalBand _)
  have hw : w⁺ ∈ A.1 := (show generated w⁺ ≤ A from le_sup_right) (generator_mem_principalBand _)
  have he : t • u = v + w := by
    dsimp only [t, v, w]
    rw [Rat.cast_neg, neg_smul, sub_smul]
    abel
  have hle : t • u ≤ v⁺ + w⁺ := by rw [he]; exact add_le_add (le_posPart _) (le_posPart _)
  have htu : t • u ∈ A.1 := A.2.solid (A.2.add_mem hv hw) (by
    rw [abs_of_nonneg (smul_nonneg ht.le hu), abs_of_nonneg (add_nonneg (posPart_nonneg _) (posPart_nonneg _))]
    exact hle)
  have humem := A.2.smul_mem t⁻¹ htu
  rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at humem
  apply top_unique
  rw [show (⊤ : BandEvents E) = generated u from (generated_weakUnit u hweak).symm, generated_le_iff]
  exact humem

/-- Negation reflects the threshold and interchanges strict upper and lower cuts.
The lower cut is obtained by joining weak lower cuts strictly below the threshold. -/
theorem upperCut_neg_isLUB (u : E) (hu : 0 ≤ u)
    (hweak : ∀ y : E, LatticeDisjoint y u → y = 0) (x : E) (q : ℚ) :
    IsLUB (range (fun r : {r : ℚ // r < -q} => (upperCut u x r.1)ᶜ))
      (upperCut u (-x) q) := by
  constructor
  · rintro _ ⟨r, rfl⟩
    have h := upperCut_sup_oppositeCut u hu hweak x r.2
    rw [neg_neg] at h
    exact codisjoint_iff_compl_le_right.mp (codisjoint_iff.mpr h)
  · intro A hA
    apply (upperCut_rounded u hu (-x) q).2
    rintro _ ⟨r, rfl⟩
    let s : {s : ℚ // s < -q} := ⟨-r.1, neg_lt_neg r.2⟩
    have hs := oppositeCut_le_compl u x s.1
    change upperCut u (-x) (-(-r.1)) ≤ (upperCut u x s.1)ᶜ at hs
    rw [neg_neg] at hs
    exact hs.trans (hA (mem_range_self s))

local notation "joins" => fun a : ℕ → BandEvents E => ⨆ n, a n
local notation "joinsLUB" => fun _ => isLUB_iSup

/-- The original cut coordinates, with endpoints supplied by the Boolean band algebra. -/
def cutScalar (u : E) (hu : 0 ≤ u) (hweak : ∀ y : E, LatticeDisjoint y u → y = 0)
    (x : E) : IntrinsicRationalScalar (BandEvents E) ⊥ ⊤ := orderCoordinates u hu hweak x

/-- The real cut obtained by Borel evaluation is the band of the positive part
above the given level, including at irrational levels. -/
theorem cutScalar_real_cut (u : E) (hu : 0 ≤ u) (hweak : ∀ y : E, LatticeDisjoint y u → y = 0)
    (x : E) (r : ℝ) :
    (booleanScalarReal joins joinsLUB (cutScalar u hu hweak x)).cut r = generated (x - r • u)⁺ := by
  let f := cutScalar u hu hweak x
  have h (s : {s : ℚ // r < (s : ℝ)}) :
      (booleanScalarReal joins joinsLUB f).cut (s.1 : ℝ) = upperCut u x s.1 :=
    booleanScalarReal_rat joins joinsLUB f s.1
  have hc := (booleanScalarReal joins joinsLUB f).rounded r
  rw [funext h] at hc
  exact hc.unique (upperCut_rounded_real u hu x r)

/-- Scaling a vector by a positive real divides the threshold in the order cut. -/
theorem upperCut_smul_of_pos (u x : E) {t : ℝ} (ht : 0 < t) (q : ℚ) :
    upperCut u (t • x) q = generated (x - ((q : ℝ) / t) • u)⁺ := by
  let z := x - ((q : ℝ) / t) • u
  have he : t • x - (q : ℝ) • u = t • z := by
    dsimp only [z]
    rw [smul_sub, smul_smul, mul_div_cancel₀ _ ht.ne']
  have hp : (t • z)⁺ = t • z⁺ := by
    change (t • z) ⊔ 0 = t • (z ⊔ 0)
    rw [smul_latticeSup_of_nonneg t ht.le, smul_zero]
  rw [upperCut, he, hp]
  apply le_antisymm <;> apply (generated_le_iff _ _).mpr
  · exact (generated z⁺).2.smul_mem _ (generator_mem_principalBand z⁺)
  · have h := (generated (t • z⁺)).2.smul_mem t⁻¹ (generator_mem_principalBand (t • z⁺))
    rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at h

theorem cutScalar_smul_of_pos (u : E) (hu : 0 ≤ u) (hweak : ∀ y : E, LatticeDisjoint y u → y = 0)
    (x : E) {t : ℝ} (ht : 0 < t) :
    cutScalar u hu hweak (t • x) = booleanScalarSmul joins joinsLUB t (cutScalar u hu hweak x) := by
  apply IntrinsicRationalScalar.ext
  intro q
  rw [booleanScalarSmul_cut_of_pos joins joinsLUB _ ht, cutScalar_real_cut]
  exact upperCut_smul_of_pos u x ht q

theorem cutScalar_neg (u : E) (hu : 0 ≤ u) (hweak : ∀ y : E, LatticeDisjoint y u → y = 0)
    (x : E) : cutScalar u hu hweak (-x) = booleanScalarNeg joins joinsLUB (cutScalar u hu hweak x) := by
  apply IntrinsicRationalScalar.ext
  intro q
  exact (upperCut_neg_isLUB u hu hweak x q).unique
    (booleanScalarNeg_cut_isLUB joins joinsLUB (cutScalar u hu hweak x) q)

/-- The original rational-cut coordinates preserve lattice absolute value. -/
theorem cutScalar_abs (u : E) (hu : 0 ≤ u) (hweak : ∀ y : E, LatticeDisjoint y u → y = 0)
    (x : E) : cutScalar u hu hweak |x| = booleanScalarAbs joins joinsLUB (cutScalar u hu hweak x) := by
  apply IntrinsicRationalScalar.ext
  intro q
  rw [booleanScalarAbs_cut_eq_sup, ← cutScalar_neg u hu hweak x]
  exact upperCut_sup u x (-x) q

end
end NakanoLattices.BandEvents
