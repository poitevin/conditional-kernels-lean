import ConditionalKernelsNondividing.IntrinsicScalarOperations
import Mathlib.Algebra.Algebra.TransferInstance
import Mathlib.Algebra.Order.Ring.InjSurj

/-! Real measurable scalar classes form an actual unital real algebra,
with the EXISTING pointwise AEEqFun operations. -/

namespace ConditionalKernelsNondividing

open MeasureTheory

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

instance scalarAEEqFunCommRing : CommRing (Ω →ₘ[μ] ℝ) := by
  letI : NatCast (Ω →ₘ[μ] ℝ) := ⟨fun n => AEEqFun.const Ω (n : ℝ)⟩
  letI : IntCast (Ω →ₘ[μ] ℝ) := ⟨fun n => AEEqFun.const Ω (n : ℝ)⟩
  exact AEEqFun.toGerm_injective.commRing AEEqFun.toGerm
    AEEqFun.zero_toGerm AEEqFun.one_toGerm AEEqFun.add_toGerm AEEqFun.mul_toGerm
    AEEqFun.neg_toGerm AEEqFun.sub_toGerm
    (fun n x => AEEqFun.smul_toGerm n x) (fun n x => AEEqFun.smul_toGerm n x)
    AEEqFun.pow_toGerm (fun _ => rfl) (fun _ => rfl)

instance scalarAEEqFunRealAlgebra : Algebra ℝ (Ω →ₘ[μ] ℝ) where
  algebraMap :=
    { toFun := AEEqFun.const Ω
      map_zero' := rfl
      map_one' := rfl
      map_add' := by
        intro a b
        apply AEEqFun.toGerm_injective
        rw [AEEqFun.add_toGerm]
        rfl
      map_mul' := by
        intro a b
        apply AEEqFun.toGerm_injective
        rw [AEEqFun.mul_toGerm]
        rfl }
  commutes' c f := mul_comm _ _
  smul_def' c f := by
    apply AEEqFun.ext
    filter_upwards [AEEqFun.coeFn_smul c f,
      AEEqFun.coeFn_mul (AEEqFun.const Ω c) f, AEEqFun.coeFn_const Ω c] with ω hs hm hc
    change (c • f) ω = (AEEqFun.const Ω c * f : Ω →ₘ[μ] ℝ) ω
    rw [hs, hm]
    change c * f ω = (AEEqFun.const Ω c : Ω →ₘ[μ] ℝ) ω * f ω
    rw [hc]
    rfl

instance scalarAEEqFunIsOrderedRing : IsOrderedRing (Ω →ₘ[μ] ℝ) where
  add_le_add_right := by
    intro f g hfg k
    apply AEEqFun.coeFn_le.mp
    filter_upwards [AEEqFun.coeFn_add k f, AEEqFun.coeFn_add k g,
      AEEqFun.coeFn_le.mpr hfg] with ω hf hg hfg
    rw [hf, hg]
    exact add_le_add le_rfl hfg
  add_le_add_left := by
    intro f g hfg k
    apply AEEqFun.coeFn_le.mp
    filter_upwards [AEEqFun.coeFn_add f k, AEEqFun.coeFn_add g k,
      AEEqFun.coeFn_le.mpr hfg] with ω hf hg hfg
    rw [hf, hg]
    exact add_le_add hfg le_rfl
  zero_le_one := by
    apply AEEqFun.coeFn_le.mp
    filter_upwards [AEEqFun.coeFn_zero (α := Ω) (β := ℝ) (μ := μ),
      AEEqFun.coeFn_one (α := Ω) (β := ℝ) (μ := μ)] with ω hz ho
    rw [hz, ho]
    exact zero_le_one
  mul_le_mul_of_nonneg_left := by
    intro a ha b c hbc
    apply AEEqFun.coeFn_le.mp
    filter_upwards [AEEqFun.coeFn_mul a b, AEEqFun.coeFn_mul a c,
      AEEqFun.coeFn_le.mpr ha, AEEqFun.coeFn_le.mpr hbc,
      AEEqFun.coeFn_zero (α := Ω) (β := ℝ) (μ := μ)] with ω hab hac ha hbc hz
    rw [hab, hac]
    rw [hz] at ha
    exact mul_le_mul_of_nonneg_left hbc ha
  mul_le_mul_of_nonneg_right := by
    intro a ha b c hbc
    apply AEEqFun.coeFn_le.mp
    filter_upwards [AEEqFun.coeFn_mul b a, AEEqFun.coeFn_mul c a,
      AEEqFun.coeFn_le.mpr ha, AEEqFun.coeFn_le.mpr hbc,
      AEEqFun.coeFn_zero (α := Ω) (β := ℝ) (μ := μ)] with ω hba hca ha hbc hz
    rw [hba, hca]
    rw [hz] at ha
    exact mul_le_mul_of_nonneg_right hbc ha

end
end ConditionalKernelsNondividing
