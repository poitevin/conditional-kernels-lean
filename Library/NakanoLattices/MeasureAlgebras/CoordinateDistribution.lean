import ConditionalKernelsNondividing.BooleanStoneBorelDescent
import NakanoLattices.MeasureAlgebras.IntrinsicCoordinates

/-! Comparison of the direct coordinate calculus with the Stone-based API. -/

namespace NakanoLattices

open ConditionalKernelsNondividing MeasureTheory Set

noncomputable section

variable {Z C : Type*} [MeasurableSpace Z] [BooleanAlgebra C] {cSup : (ℕ → C) → C}
  (β : SigmaBooleanEvaluation Z C cSup) (hcSup : ∀ f, IsLUB (range f) (cSup f))

/-- The Borel values of the resulting scalar are the inverse-image values of the coordinate. -/
theorem coordinateScalar_borelValue (m : BooleanSigmaMeasureData C cSup)
    (h : Z → ℝ) (hh : Measurable h) {s : Set ℝ} (hs : MeasurableSet s) :
    (booleanStoneUnaryBorelEvaluation cSup hcSup m (coordinateScalar β hcSup h hh).toRational).value s hs =
      β.value (h ⁻¹' s) (hh hs) := by
  let f := (coordinateScalar β hcSup h hh).toRational
  apply (booleanStoneUnaryBorelEvaluation cSup hcSup m f).value_eq_of_ratUpperCuts (β.comap h hh) _ hs
  intro q
  exact intrinsicBorelEvaluation_coordinateCut (booleanStoneMeasure cSup hcSup m)
    (booleanStoneEventOrderIso cSup hcSup m) (booleanStoneEventOrderIso_bot cSup hcSup m)
    (booleanStoneEventOrderIso_top cSup hcSup m) cSup hcSup (fun _ : Fin 1 => f) 0 q

end
end NakanoLattices
