import NakanoLattices.MeasureAlgebras.IntrinsicJointBorel
import NakanoLattices.MeasureAlgebras.IntrinsicCoordinates

/-! Borel operations and changes of coordinates on the original Boolean algebra. -/

namespace NakanoLattices

open MeasureTheory Set

noncomputable section

variable {C : Type*} [BooleanAlgebra C]
  (cSup : (ℕ → C) → C) (hcSup : ∀ a, IsLUB (range a) (cSup a))

local notation "S" => IntrinsicRationalScalar C ⊥ ⊤

theorem SigmaBooleanEvaluation.eq_of_values {X : Type*} [MeasurableSpace X]
    {β γ : SigmaBooleanEvaluation X C cSup} (h : β.value = γ.value) :
    β = γ := by
  cases β
  cases γ
  cases h
  rfl

/-- Apply a measurable real function using the direct countable joint evaluation. -/
def intrinsicJointBorelApply {ι : Type*} [Countable ι] (f : ι → S)
    (H : (ι → ℝ) → ℝ) (hH : Measurable H) : S :=
  (coordinateScalar (intrinsicJointBorel cSup hcSup f) hcSup H hH).toRational

@[simp] theorem intrinsicJointBorelApply_cut {ι : Type*} [Countable ι] (f : ι → S)
    (H : (ι → ℝ) → ℝ) (hH : Measurable H) (q : ℚ) :
    (intrinsicJointBorelApply cSup hcSup f H hH).cut q =
      (intrinsicJointBorel cSup hcSup f).value (H ⁻¹' Ioi (q : ℝ)) (hH measurableSet_Ioi) :=
  rfl

/-- Borel functions that agree on a Boolean-full set have identical evaluated cuts. -/
theorem intrinsicJointBorelApply_eq_of_eqOn {ι : Type*} [Countable ι] (f : ι → S)
    {D : Set (ι → ℝ)} (hD : MeasurableSet D) (hfull : (intrinsicJointBorel cSup hcSup f).value D hD = ⊤)
    {H G : (ι → ℝ) → ℝ} (hH : Measurable H) (hG : Measurable G) (heq : EqOn H G D) :
    intrinsicJointBorelApply cSup hcSup f H hH = intrinsicJointBorelApply cSup hcSup f G hG := by
  apply IntrinsicRationalScalar.ext
  intro q
  rw [intrinsicJointBorelApply_cut, intrinsicJointBorelApply_cut]
  let β := intrinsicJointBorel cSup hcSup f
  have hcut (F : (ι → ℝ) → ℝ) (hF : Measurable F) :
      β.value (F ⁻¹' Ioi (q : ℝ) ∩ D) ((hF measurableSet_Ioi).inter hD) =
        β.value (F ⁻¹' Ioi (q : ℝ)) (hF measurableSet_Ioi) := by
    rw [β.map_inter hcSup _ _ (hF measurableSet_Ioi) hD, hfull, inf_top_eq]
  rw [← hcut H hH, ← hcut G hG]
  congr 1
  ext z
  by_cases hz : z ∈ D
  · simp [hz, heq hz]
  · simp [hz]

/-- Evaluating a countable family of Borel functions pushes the joint evaluation forward. -/
theorem intrinsicJointBorel_map {ι κ : Type*} [Countable ι] [Countable κ] (f : ι → S)
    (H : κ → (ι → ℝ) → ℝ) (hH : ∀ i, Measurable (H i)) :
    intrinsicJointBorel cSup hcSup (fun i => intrinsicJointBorelApply cSup hcSup f (H i) (hH i)) =
      (intrinsicJointBorel cSup hcSup f).comap (fun x i => H i x) (measurable_pi_iff.mpr hH) := by
  symm
  apply SigmaBooleanEvaluation.eq_of_values cSup
  let β := (intrinsicJointBorel cSup hcSup f).comap (fun x i => H i x) (measurable_pi_iff.mpr hH)
  let g i := intrinsicJointBorelApply cSup hcSup f (H i) (hH i)
  exact funext fun _ => funext fun hA =>
    intrinsicJointBorel_unique cSup hcSup g β (fun i q => rfl) hA

theorem intrinsicJointBorelApply_comp {ι κ : Type*} [Countable ι] [Countable κ] (f : ι → S)
    (H : κ → (ι → ℝ) → ℝ) (hH : ∀ i, Measurable (H i))
    (G : (κ → ℝ) → ℝ) (hG : Measurable G) :
    intrinsicJointBorelApply cSup hcSup
      (fun i => intrinsicJointBorelApply cSup hcSup f (H i) (hH i)) G hG =
    intrinsicJointBorelApply cSup hcSup f (fun x => G (fun i => H i x))
      (hG.comp (measurable_pi_iff.mpr hH)) := by
  apply IntrinsicRationalScalar.ext
  intro q
  rw [intrinsicJointBorelApply_cut, intrinsicJointBorel_map]
  rfl

/-- Recover a countable real coordinate from the scalars of its coordinate projections. -/
theorem intrinsicJointBorel_reconstruct {ι : Type*} [Countable ι]
    (β : SigmaBooleanEvaluation (ι → ℝ) C cSup) :
    intrinsicJointBorel cSup hcSup
      (fun i => (coordinateScalar β hcSup (Function.eval i) (measurable_pi_apply i)).toRational) =
      β := by
  symm
  apply SigmaBooleanEvaluation.eq_of_values cSup
  exact funext fun _ => funext fun hA =>
    intrinsicJointBorel_unique cSup hcSup _ β (fun i q => rfl) hA

end
end NakanoLattices
