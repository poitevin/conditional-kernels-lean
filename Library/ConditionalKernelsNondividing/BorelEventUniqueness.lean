import NakanoFoundations.CutData
import ConditionalKernelsNondividing.BooleanScalarIntegrals
import Mathlib.MeasureTheory.MeasurableSpace.Pi

/-! Intrinsic UNIQUENESS of finite Borel event evaluation from rational
open boxes. The target Boolean algebra is arbitrary and is not represented
by a measure space. Only its specified countable-join operation is used. -/

namespace ConditionalKernelsNondividing

open MeasureTheory Set

noncomputable section

export NakanoLattices (SigmaBooleanEvaluation)

namespace SigmaBooleanEvaluation
export NakanoLattices.SigmaBooleanEvaluation (mk value map_empty map_compl map_iUnion
  value_eq_of_generators)
end SigmaBooleanEvaluation

/-- Rational open intervals, allowing empty intervals as harmless generators. -/
def rationalOpenIntervals : Set (Set ℝ) :=
  {s | ∃ a b : ℚ, s = Ioo (a : ℝ) (b : ℝ)}

theorem generateFrom_rationalOpenIntervals :
    MeasurableSpace.generateFrom rationalOpenIntervals = borel ℝ := by
  apply le_antisymm
  · apply MeasurableSpace.generateFrom_le
    rintro t ⟨a, b, rfl⟩
    exact measurableSet_Ioo
  · rw [Real.borel_eq_generateFrom_Ioo_rat]
    apply MeasurableSpace.generateFrom_mono
    intro t ht
    obtain ⟨a, ht⟩ := mem_iUnion.mp ht
    obtain ⟨b, ht⟩ := mem_iUnion.mp ht
    obtain ⟨hab, ht⟩ := mem_iUnion.mp ht
    exact ⟨a, b, mem_singleton_iff.mp ht⟩

theorem rationalOpenIntervals_isCountablySpanning :
    IsCountablySpanning rationalOpenIntervals := by
  refine ⟨fun n => Ioo ((-(n : ℚ) : ℚ) : ℝ) ((n : ℚ) : ℝ),
    fun n => ⟨-(n : ℚ), n, rfl⟩, ?_⟩
  ext x
  simp only [mem_iUnion, mem_Ioo, mem_univ, iff_true]
  obtain ⟨n, hn⟩ := exists_nat_gt |x|
  refine ⟨n, ?_⟩
  simpa only [Rat.cast_neg, Rat.cast_natCast] using abs_lt.mp hn

/-- The Borel sigma-algebra of EVERY finite real power is generated
by genuine finite rational open boxes, including the empty power. -/
theorem finiteReal_generateFrom_rationalBoxes (n : ℕ) :
    MeasurableSpace.generateFrom
      (Set.pi univ '' Set.pi univ (fun _ : Fin n => rationalOpenIntervals)) =
      (inferInstance : MeasurableSpace (Fin n → ℝ)) :=
  generateFrom_eq_pi (fun _ => generateFrom_rationalOpenIntervals)
    (fun _ => rationalOpenIntervals_isCountablySpanning)

/-- Intrinsic rational-box UNIQUENESS. The target is ANY Boolean algebra
with a specified countable-join operation. No measure-space representation,
countability of the target, finite measure or arbitrary joins are assumed. -/
theorem _root_.NakanoLattices.SigmaBooleanEvaluation.value_eq_of_rationalBoxes
    {C : Type*} [BooleanAlgebra C] {omegaSup : (ℕ → C) → C} {n : ℕ}
    (first second : SigmaBooleanEvaluation (Fin n → ℝ) C omegaSup)
    (hboxes : ∀ (a b : Fin n → ℚ)
      (hs : MeasurableSet (Set.pi univ (fun i => Ioo (a i : ℝ) (b i : ℝ)))),
      first.value _ hs = second.value _ hs)
    {s : Set (Fin n → ℝ)} (hs : MeasurableSet s) :
    first.value s hs = second.value s hs := by
  apply first.value_eq_of_generators second _
    (finiteReal_generateFrom_rationalBoxes n).symm _ hs
  rintro t ⟨u, hu, rfl⟩ hmeas
  have hinterval : ∀ i : Fin n, ∃ a b : ℚ, u i = Ioo (a : ℝ) (b : ℝ) :=
    fun i => hu i (mem_univ i)
  choose a b hab using hinterval
  have huEq : u = fun i => Ioo (a i : ℝ) (b i : ℝ) := funext hab
  subst u
  exact hboxes a b hmeas

namespace SigmaBooleanEvaluation
export NakanoLattices.SigmaBooleanEvaluation (value_eq_of_rationalBoxes)
end SigmaBooleanEvaluation

end
end ConditionalKernelsNondividing
