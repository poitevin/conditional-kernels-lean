import NakanoFoundations.CutOperations
import NakanoLattices.MeasureAlgebras.BooleanNakanoModular

/-! Borel evaluation and integration commute with transport of the original cuts. -/

namespace NakanoLattices

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {C D : Type*} [BooleanAlgebra C] [BooleanAlgebra D]
  (cSup : (ℕ → C) → C) (dSup : (ℕ → D) → D)
  (hcSup : ∀ u, IsLUB (range u) (cSup u)) (hdSup : ∀ u, IsLUB (range u) (dSup u))
  (j : BoundedLatticeHom C D) (hj : LeftOrdContinuous j)

local notation "S" => IntrinsicRationalScalar C ⊥ ⊤
local notation "J" => intrinsicScalarMap j hj

/-- Postcomposing the joint evaluation with the Boolean homomorphism computes
the rational coordinate cuts of the transported tuple. Uniqueness gives every Borel value. -/
theorem intrinsicScalarMap_jointBorelValue {ι : Type*} [Countable ι] (f : ι → S)
    {A : Set (ι → ℝ)} (hA : MeasurableSet A) :
    (intrinsicJointBorel dSup hdSup (fun i => J (f i))).value A hA =
      j ((intrinsicJointBorel cSup hcSup f).value A hA) := by
  symm
  refine intrinsicJointBorel_unique dSup hdSup (fun i => J (f i))
    ((intrinsicJointBorel cSup hcSup f).map dSup hcSup hdSup j hj) ?_ hA
  intro i q
  change j ((intrinsicJointBorel cSup hcSup f).value _ _) = j ((f i).cut q)
  rw [intrinsicJointBorel_coordinateCut]

/-- Transport commutes with Borel operations on any countable tuple. -/
theorem intrinsicScalarMap_jointBorelApply {ι : Type*} [Countable ι] (f : ι → S)
    (H : (ι → ℝ) → ℝ) (hH : Measurable H) :
    J (intrinsicJointBorelApply cSup hcSup f H hH) =
      intrinsicJointBorelApply dSup hdSup (fun i => J (f i)) H hH := by
  apply IntrinsicRationalScalar.ext
  intro q
  rw [intrinsicScalarMap_cut, intrinsicJointBorelApply_cut, intrinsicJointBorelApply_cut,
    intrinsicScalarMap_jointBorelValue cSup dSup hcSup hdSup j hj]

theorem intrinsicScalarMap_jointBorelApply_pair (f g : S)
    (H : (Fin 2 → ℝ) → ℝ) (hH : Measurable H) :
    J (intrinsicJointBorelApply cSup hcSup ![f, g] H hH) =
      intrinsicJointBorelApply dSup hdSup ![J f, J g] H hH := by
  rw [intrinsicScalarMap_jointBorelApply cSup dSup hcSup hdSup j hj]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem intrinsicScalarMap_booleanValue (f : S) {A : Set ℝ} (hA : MeasurableSet A) :
    (booleanScalarEvaluation dSup hdSup (J f)).value A hA =
      j ((booleanScalarEvaluation cSup hcSup f).value A hA) :=
  intrinsicScalarMap_jointBorelValue cSup dSup hcSup hdSup j hj (fun _ : Fin 1 => f)
    (measurable_pi_apply (0 : Fin 1) hA)

theorem intrinsicScalarMap_booleanRealCut (f : S) (t : ℝ) :
    (booleanScalarReal dSup hdSup (J f)).cut t =
      j ((booleanScalarReal cSup hcSup f).cut t) :=
  intrinsicScalarMap_booleanValue cSup dSup hcSup hdSup j hj f measurableSet_Ioi

variable (m : BooleanSigmaMeasureData C cSup) (n : BooleanSigmaMeasureData D dSup)
  (hmass : ∀ b, n.mass (j b) = m.mass b)

include hmass in
/-- The original cut formula for the integral also transports infinite integrals. -/
theorem intrinsicScalarMap_booleanPositiveIntegral (f : S) :
    booleanPositiveIntegral dSup hdSup n (J f) = booleanPositiveIntegral cSup hcSup m f := by
  unfold booleanPositiveIntegral intrinsicPositiveIntegral
  apply lintegral_congr
  intro t
  rw [intrinsicScalarMap_booleanRealCut cSup dSup hcSup hdSup j hj, hmass]

include hmass in
/-- Power evaluation and the positive integral transport the cut modular. -/
theorem intrinsicScalarMap_booleanNakanoModular (f p : S) :
    booleanNakanoModular dSup hdSup n (J f) (J p) =
      booleanNakanoModular cSup hcSup m f p := by
  unfold booleanNakanoModular
  rw [← intrinsicScalarMap_jointBorelApply_pair cSup dSup hcSup hdSup j hj]
  exact intrinsicScalarMap_booleanPositiveIntegral cSup dSup hcSup hdSup j hj m n hmass _

end
end NakanoLattices
