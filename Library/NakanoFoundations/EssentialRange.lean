import NakanoFoundations.CutData
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-! Essential range of a real Boolean evaluation within a set of allowed values. -/

namespace NakanoLattices

open MeasureTheory Set

variable {C : Type*} [BooleanAlgebra C] {cSup : (ℕ → C) → C}

/-- A value in `K` is essential if every open ball about it has nonzero Boolean value. -/
def sigmaBooleanEssentialRange (beta : SigmaBooleanEvaluation ℝ C cSup) (K : Set ℝ) : Set ℝ :=
  {t | t ∈ K ∧ ∀ ε : ℝ, 0 < ε → beta.value (Metric.ball t ε) measurableSet_ball ≠ ⊥}

end NakanoLattices
