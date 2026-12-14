import ConditionalKernelsNondividing.BooleanSigmaMeasureData
import ConditionalKernelsNondividing.BooleanStoneSigmaValue
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

/-! Transport an intrinsic strictly positive countably additive Boolean
mass to an ACTUAL Measure on the constructed Stone measurable space.
Its null ideal is precisely the meagre generated measurable sets. -/

namespace ConditionalKernelsNondividing

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {C : Type*} [BooleanAlgebra C]
  (cSup : (ℕ → C) → C) (hcSup : ∀ c, IsLUB (range c) (cSup c))
  (m : BooleanSigmaMeasureData C cSup)

/-- An actual native Measure, constructed by countable additivity
of the derived sigma quotient values. Infinite masses are allowed. -/
def booleanStoneMeasure : Measure (BooleanStonePoint C) :=
  Measure.ofMeasurable (fun S hS => m.mass (booleanStoneSigmaValue cSup hcSup S hS))
    (by
      dsimp only
      rw [booleanStoneSigmaValue_empty]
      exact (m.mass_eq_zero_iff ⊥).mpr rfl)
    (by
      intro S hS hdis
      dsimp only
      rw [booleanStoneSigmaValue_iUnion cSup hcSup S hS]
      apply m.mass_disjointSup
      intro i j hij
      apply disjoint_iff.mpr
      rw [← booleanStoneSigmaValue_inter cSup hcSup (S i) (S j) (hS i) (hS j)]
      have he : S i ∩ S j = ∅ := disjoint_iff.mp (hdis hij)
      simpa only [he] using booleanStoneSigmaValue_empty cSup hcSup)

/-- Exact value on EVERY generated measurable set, not just clopens. -/
theorem booleanStoneMeasure_apply (S : Set (BooleanStonePoint C)) (hS : MeasurableSet S) :
    booleanStoneMeasure cSup hcSup m S = m.mass (booleanStoneSigmaValue cSup hcSup S hS) :=
  Measure.ofMeasurable_apply S hS

theorem booleanStoneMeasure_event (a : C) :
    booleanStoneMeasure cSup hcSup m (booleanStoneEvent a) = m.mass a := by
  rw [booleanStoneMeasure_apply cSup hcSup m _ (measurableSet_booleanStoneEvent a),
    booleanStoneSigmaValue_event]

/-- Strict positivity identifies the ACTUAL null ideal with the meagre
ideal on sigma(original clopens), without finite/localizable assumptions. -/
theorem booleanStoneMeasure_eq_zero_iff (S : Set (BooleanStonePoint C)) (hS : MeasurableSet S) :
    booleanStoneMeasure cSup hcSup m S = 0 ↔ IsMeagre S := by
  rw [booleanStoneMeasure_apply cSup hcSup m S hS, m.mass_eq_zero_iff,
    booleanStoneSigmaValue_eq_bot_iff]

end
end ConditionalKernelsNondividing
