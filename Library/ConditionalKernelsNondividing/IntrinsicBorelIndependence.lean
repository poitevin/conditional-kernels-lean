import NakanoFoundations.CutData
import ConditionalKernelsNondividing.IntrinsicBorelRepresentation

/-! Finite joint Borel evaluation and scalar calculus depend ONLY on
the intrinsic coordinate rational cuts, independently of the measure
space and event representation used to construct them. -/

namespace ConditionalKernelsNondividing

open MeasureTheory Set

noncomputable section

namespace SigmaBooleanEvaluation

export NakanoLattices.SigmaBooleanEvaluation
  (comap value_eq_of_ratUpperCuts value_eq_of_coordinateRatUpperCuts)

end SigmaBooleanEvaluation

variable {Ω Y C : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [BooleanAlgebra C]
  (μ : Measure Ω) (ν : Measure Y)
  (e : C ≃o MeasureAlgebra μ) (d : C ≃o MeasureAlgebra ν)
  (he0 : e ⊥ = MeasureAlgebra.ofSet μ ∅ MeasurableSet.empty)
  (he1 : e ⊤ = MeasureAlgebra.ofSet μ univ MeasurableSet.univ)
  (hd0 : d ⊥ = MeasureAlgebra.ofSet ν ∅ MeasurableSet.empty)
  (hd1 : d ⊤ = MeasureAlgebra.ofSet ν univ MeasurableSet.univ)
  (omegaSup : (ℕ → C) → C) (hSup : ∀ c, IsLUB (range c) (omegaSup c))

/-- Two DIFFERENT event representations yield exactly the SAME joint
intrinsic Borel events. No scalar correspondence between the two spaces
is supplied; both scalar representations are constructed internally. -/
theorem intrinsicBorelEvaluation_independent {n : ℕ}
    (f : Fin n → IntrinsicRationalScalar C ⊥ ⊤)
    {s : Set (Fin n → ℝ)} (hs : MeasurableSet s) :
    (intrinsicBorelEvaluation μ e he0 he1 omegaSup hSup f).value s hs =
      (intrinsicBorelEvaluation ν d hd0 hd1 omegaSup hSup f).value s hs := by
  apply SigmaBooleanEvaluation.value_eq_of_coordinateRatUpperCuts _ _ _ hs
  intro i r
  exact (intrinsicBorelEvaluation_coordinateCut μ e he0 he1 omegaSup hSup f i r).trans
    (intrinsicBorelEvaluation_coordinateCut ν d hd0 hd1 omegaSup hSup f i r).symm

include omegaSup hSup in
/-- Every intrinsic finite Borel operation is independent of the given
event representation, including unbounded/nonintegrable operations. -/
theorem intrinsicBorelApply_independent {n : ℕ}
    (f : Fin n → IntrinsicRationalScalar C ⊥ ⊤)
    (H : (Fin n → ℝ) → ℝ) (hH : Measurable H) :
    intrinsicBorelApply μ e he0 he1 f H hH = intrinsicBorelApply ν d hd0 hd1 f H hH := by
  apply IntrinsicRationalScalar.ext
  intro r
  exact (intrinsicBorelApply_cut μ e he0 he1 omegaSup hSup f H hH r).trans
    ((intrinsicBorelEvaluation_independent μ ν e d he0 he1 hd0 hd1 omegaSup hSup f
      (hH measurableSet_Ioi)).trans
      (intrinsicBorelApply_cut ν d hd0 hd1 omegaSup hSup f H hH r).symm)

end
end ConditionalKernelsNondividing
