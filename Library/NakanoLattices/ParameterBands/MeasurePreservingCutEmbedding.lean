import NakanoLattices.Signatures.BooleanNakanoBalls
import NakanoLattices.MeasureAlgebras.BooleanScalarTransport

/-! A mass-preserving Boolean map induces a modular lattice embedding on cuts. -/

namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing GurarijBanachLattice Set

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

variable {C D : Type*} [BooleanAlgebra C] [BooleanAlgebra D]
  {c : (ℕ → C) → C} {hc : ∀ f, IsLUB (range f) (c f)}
  {d : (ℕ → D) → D} {hd : ∀ f, IsLUB (range f) (d f)}
  {μ : BooleanSigmaMeasureData C c} {ν : BooleanSigmaMeasureData D d}
  {p : BooleanNakanoExponent c hc} {q : BooleanNakanoExponent d hd}
  (j : BoundedLatticeHom C D) (hj : LeftOrdContinuous j)
  (hμ : ∀ e, ν.mass (j e) = μ.mass e)
  (hq : intrinsicScalarMap j hj p.scalar = q.scalar)

local notation "X" => BooleanNakanoSpace μ p
local notation "Y" => BooleanNakanoSpace ν q
local notation "F" => intrinsicScalarMap j hj

include hμ hq in
private theorem transportedModular (f : IntrinsicRationalScalar C ⊥ ⊤) :
    booleanNakanoModular d hd ν (F f) q.scalar = booleanNakanoModular c hc μ f p.scalar := by
  rw [← hq]
  exact intrinsicScalarMap_booleanNakanoModular c d hc hd j hj μ ν hμ f p.scalar

set_option maxHeartbeats 1100000 in
/-- Lift the original event map to a lattice-linear isometry by transporting
rational cuts. The exponent is transported by the same event map. -/
def latticeIsometryOfMeasurePreserving : LatticeLinearIsometry X Y := by
  let lift (x : X) : Y := ⟨F x.scalar,
    (transportedModular j hj hμ hq x.scalar).trans_lt x.finite_modular⟩
  let lin : X →ₗ[ℝ] Y :=
    { toFun := lift
      map_add' := fun x y => BooleanNakanoSpace.ext (by
        change F (x + y).scalar = (lift x + lift y).scalar
        rw [scalar_add, scalar_add]
        exact intrinsicScalarMap_jointBorelApply_pair c d hc hd j hj x.scalar y.scalar _ _)
      map_smul' := fun t x => BooleanNakanoSpace.ext (by
        change F (t • x).scalar = (t • lift x).scalar
        rw [scalar_smul, scalar_smul]
        exact intrinsicScalarMap_jointBorelApply c d hc hd j hj (fun _ : Fin 1 => x.scalar) _ _) }
  refine ⟨⟨lin, fun x => ?_⟩, fun x => ?_⟩
  · apply le_antisymm
    · by_cases h : ‖x‖ = 0
      · simp [norm_eq_zero.mp h]
      · have ht : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg _) (fun he => h he.symm)
        apply (norm_le_iff_modular_inv_smul_le_one (lin x) ht).mpr
        rw [← lin.map_smul]
        change booleanNakanoModular d hd ν (F (‖x‖⁻¹ • x).scalar) q.scalar ≤ 1
        rw [transportedModular j hj hμ hq]
        exact (norm_le_iff_modular_inv_smul_le_one x ht).mp le_rfl
    · by_contra! h
      have ht : 0 < ‖x‖ := (norm_nonneg (lin x)).trans_lt h
      have hu : 0 < (‖x‖ + ‖lin x‖) / 2 := by positivity
      have hle : ‖lin x‖ ≤ (‖x‖ + ‖lin x‖) / 2 := by linarith
      have hmod := (norm_le_iff_modular_inv_smul_le_one (lin x) hu).mp hle
      rw [← lin.map_smul] at hmod
      change booleanNakanoModular d hd ν
        (F (((‖x‖ + ‖lin x‖) / 2)⁻¹ • x).scalar) q.scalar ≤ 1 at hmod
      rw [transportedModular j hj hμ hq] at hmod
      have := (norm_le_iff_modular_inv_smul_le_one x hu).mpr hmod
      linarith
  · apply BooleanNakanoSpace.ext
    change F |x|.scalar = |lift x|.scalar
    rw [scalar_abs, scalar_abs]
    exact intrinsicScalarMap_jointBorelApply c d hc hd j hj (fun _ : Fin 1 => x.scalar) _ _

@[simp] theorem latticeIsometryOfMeasurePreserving_scalar (x : X) :
    (latticeIsometryOfMeasurePreserving j hj hμ hq x).scalar = F x.scalar := rfl

theorem latticeIsometryOfMeasurePreserving_modular (x : X) :
    cutModular (latticeIsometryOfMeasurePreserving j hj hμ hq x) = cutModular x :=
  transportedModular j hj hμ hq x.scalar

end
end NakanoLattices.BooleanNakanoSpace
