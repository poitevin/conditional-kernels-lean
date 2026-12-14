import NakanoFoundations.CutOperations
import ConditionalKernelsNondividing.IntrinsicBooleanScalarMap
import ConditionalKernelsNondividing.IntrinsicBorelIndependence

/-! Borel event and scalar calculus commute with the CONSTRUCTED map
of an arbitrary order-continuous Boolean homomorphism. A generic intrinsic
sigma-Boolean comparison is followed by its given-event representations. -/

namespace ConditionalKernelsNondividing

open MeasureTheory Set

noncomputable section

namespace SigmaBooleanEvaluation

export NakanoLattices.SigmaBooleanEvaluation (map map_value_eq_of_coordinateRatUpperCuts)

end SigmaBooleanEvaluation

variable {Ω Y C D : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  [BooleanAlgebra C] [BooleanAlgebra D]
  (μ : Measure Ω) (ν : Measure Y)
  (e : C ≃o MeasureAlgebra μ) (d : D ≃o MeasureAlgebra ν)
  (he0 : e ⊥ = MeasureAlgebra.ofSet μ ∅ MeasurableSet.empty)
  (he1 : e ⊤ = MeasureAlgebra.ofSet μ univ MeasurableSet.univ)
  (hd0 : d ⊥ = MeasureAlgebra.ofSet ν ∅ MeasurableSet.empty)
  (hd1 : d ⊤ = MeasureAlgebra.ofSet ν univ MeasurableSet.univ)
  (cSup : (ℕ → C) → C) (dSup : (ℕ → D) → D)
  (hcSup : ∀ c, IsLUB (range c) (cSup c)) (hdSup : ∀ z, IsLUB (range z) (dSup z))
  (j : BoundedLatticeHom C D) (hj : LeftOrdContinuous j)

/-- The constructed scalar map transports ALL finite joint intrinsic
Borel events. Both scalar representations are derived from EVENT data;
the Boolean homomorphism may be noninjective and need not preserve mass. -/
theorem intrinsicScalarMap_borelValue {n : ℕ}
    (f : Fin n → IntrinsicRationalScalar C ⊥ ⊤)
    {s : Set (Fin n → ℝ)} (hs : MeasurableSet s) :
    j ((intrinsicBorelEvaluation μ e he0 he1 cSup hcSup f).value s hs) =
      (intrinsicBorelEvaluation ν d hd0 hd1 dSup hdSup (fun i => intrinsicScalarMap j hj (f i))).value s hs := by
  apply SigmaBooleanEvaluation.map_value_eq_of_coordinateRatUpperCuts hcSup hdSup j hj _ _ _ hs
  intro i r
  rw [intrinsicBorelEvaluation_coordinateCut, intrinsicBorelEvaluation_coordinateCut]
  rfl

include cSup dSup hcSup hdSup in
/-- Every finite-valued Borel scalar operation commutes with the
CONSTRUCTED intrinsic map. No scalar lift or f-algebra map is supplied. -/
theorem intrinsicScalarMap_borel {n : ℕ}
    (f : Fin n → IntrinsicRationalScalar C ⊥ ⊤)
    (H : (Fin n → ℝ) → ℝ) (hH : Measurable H) :
    intrinsicScalarMap j hj (intrinsicBorelApply μ e he0 he1 f H hH) =
      intrinsicBorelApply ν d hd0 hd1 (fun i => intrinsicScalarMap j hj (f i)) H hH := by
  apply IntrinsicRationalScalar.ext
  intro r
  change j ((intrinsicBorelApply μ e he0 he1 f H hH).cut r) =
    (intrinsicBorelApply ν d hd0 hd1 (fun i => intrinsicScalarMap j hj (f i)) H hH).cut r
  rw [intrinsicBorelApply_cut μ e he0 he1 cSup hcSup,
    intrinsicBorelApply_cut ν d hd0 hd1 dSup hdSup]
  exact intrinsicScalarMap_borelValue μ ν e d he0 he1 hd0 hd1 cSup dSup hcSup hdSup j hj f
    (hH measurableSet_Ioi)

end
end ConditionalKernelsNondividing
