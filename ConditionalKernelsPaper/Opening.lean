import Mathlib.Analysis.Normed.Module.FiniteDimension
import NakanoLattices.ParameterBands.DefinableMeasurableRatios
import NakanoLattices.ParameterBands.PositiveGeneratorExponent
import NakanoLattices.ParameterBands.RelativeProductComponents
import NakanoLattices.Conditioning.ConditionalIndicatorLaw
import NakanoLattices.ParameterBands.RatioTrace
namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing ContinuousLogic ContinuousLogic.CompleteTypeSpace
  GurarijBanachLattice MeasureTheory Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

/-- A single nonnegative generator spans a closed real sublattice. -/
theorem generated_nonnegative_singleton_eq_span {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [RealBanachLattice E]
    (a : E) (ha : 0 ≤ a) :
    (ClosedBanachSublattice.generated {a} : Set E) = (Submodule.span ℝ {a} : Set E) := by
  let V := Submodule.span ℝ ({a} : Set E)
  letI : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (finite_singleton _)
  let S : ClosedBanachSublattice E :=
    ⟨⟨V, V.closed_of_finiteDimensional⟩, by
      intro x hx
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp (show x ∈ V from hx)
      rw [latticeAbs_smul_real, abs_of_nonneg ha]
      exact Submodule.mem_span_singleton.mpr ⟨|t|, rfl⟩⟩
  apply Set.Subset.antisymm
  · exact ClosedBanachSublattice.generated_minimal S (Submodule.subset_span)
  · exact Submodule.span_le.mpr (ClosedBanachSublattice.subset_generated _)

universe u

variable {C : Type u} [CompleteBooleanAlgebra C]
  {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}
  {L : LanguageParameters} (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)

local notation "X" => BooleanNakanoSpace μ p
local notation "M" => originalBallStructure (m := μ) L hp
local notation "P" => (M).toPrestructure
local notation "Family" => (∀ r, Set (ClosedBall X r))
local notation "Names[" A "]" => LiftedSubsetNames M A
local notation "param[" A "]" => liftedSubsetParameter M A
local notation "s[" A "]" => parameterSupport (realBallParameters A)
local notation "proj[" A "](" v ")" => fun i => projectBall (s[A]) (v i)
local notation "σ" => booleanScalarSupport (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)
local notation "Θ" => cutModular (m := μ) (p := p)
local notation "bound" => cutModular_toReal_le_modularBound (m := μ) L hp
local notation "diffBound" => abs_cutModular_toReal_sub_le_on_ball (m := μ) L hp
local notation "eval" => booleanScalarEvaluation (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)
local notation "dcl[" A "]" => realDefinableClosure («Θ» := Θ) (hbound := bound) (hdiff := diffBound) A
local notation "closed[" A "]" => ContinuousLogic.definableClosure M A

variable {K : CompactNakanoRange} (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
  (hM : (atomlessCompactRangeTheory L K).Models (originalBallStructure (m := μ) L hp).toPrestructure)
  (hfull : (booleanScalarEvaluation (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup) p.scalar).value
    K.values K.compact.measurableSet = ⊤)
  {κ : Cardinal.{u}} (hsat : IsSaturated (originalBallStructure (m := μ) L hp).toPrestructure κ)
  (hκ : Cardinal.aleph0 < κ) (hhom : IsStronglyHomogeneous (originalBallStructure (m := μ) L hp) κ)
  {A B : ∀ r, Set (ClosedBall (BooleanNakanoSpace μ p) r)} (hAB : ∀ r, A r ⊆ B r)
  (hA : Cardinal.mk (Σ r, LiftedSubsetNames (originalBallStructure (m := μ) L hp) A r) < κ)
  (hB : Cardinal.mk (Σ r, LiftedSubsetNames (originalBallStructure (m := μ) L hp) B r) < κ)


local instance paperOpeningIdeal (c : C) : CompleteBooleanAlgebra (Iic c) := principalIdealCompleteBooleanAlgebra c

include hfull hsat hκ hhom hA in
/-- Examples 1.1 and 4.10. This works for every nontrivial event
in the exponent algebra, in particular for a proper exponent cut. -/
theorem paper_exponent_component (a : X) (ha : 0 ≤ a) (hS : realBallParameters A = {a})
    (b : Iic (σ a.scalar)) (hb : b ∈ supportRatioAlgebra {a} a)
    (hb₀ : b ≠ ⊥) (hb₁ : b ≠ ⊤) :
    eventProjection b.1 a ∈ dcl[A] ∧
      eventProjection b.1 a ∉ ClosedBanachSublattice.generated (realBallParameters A) := by
  have hgen : a ∈ ClosedBanachSublattice.generated (realBallParameters A) :=
    ClosedBanachSublattice.subset_generated _ (hS.symm ▸ mem_singleton a)
  have hs : σ (eventProjection b.1 a).scalar = b.1 :=
    (support_eventProjection b.1 a).trans (inf_eq_left.mpr b.2)
  constructor
  · apply realDefinableClosure_of_measurable_supportRatio hp hsat hhom hκ.le A hA
      K.compact.measurableSet hfull a _ ha hgen ((mem_principalBand_iff_support_le _ _).mpr (hs.le.trans b.2))
    intro r
    rw [(parameterRatioAlgebra_restrictions _ K.compact.measurableSet hfull a hgen ha).1,
      hS, supportRatio_anchorComponent, booleanScalarIndicator_cut]
    split_ifs
    · exact BooleanSubalgebra.top_mem
    · exact hb
    · exact BooleanSubalgebra.bot_mem
  · intro h
    rw [hS] at h
    change eventProjection b.1 a ∈ (ClosedBanachSublattice.generated {a} : Set X) at h
    rw [generated_nonnegative_singleton_eq_span a ha] at h
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
      (show eventProjection b.1 a ∈ Submodule.span ℝ ({a} : Set X) from h)
    have hne : eventProjection b.1 a ≠ 0 := fun hz =>
      hb₀ (Subtype.ext ((inf_eq_left.mpr b.2).symm.trans (eventProjection_eq_zero_iff.mp hz)))
    have ht' : t • eventProjection b.1 a = eventProjection b.1 a := by
      rw [← eventProjection_smul, ht, eventProjection_idempotent]
    have ht₁ : t = 1 := (smul_left_injective ℝ hne) (ht'.trans (one_smul ℝ _).symm)
    rw [ht₁, one_smul] at ht
    apply hb₁
    apply Subtype.ext
    exact hs.symm.trans (congrArg (fun f : X => σ f.scalar) ht.symm)

/-- Example 1.2. Restricting to each conditioning event computes the
two masses for all bounded Borel tests, with the original weight. -/
theorem paper_bernoulli (a : X) (b c : Iic (σ a.scalar)) :
    let ν := conditionalScaleSupportMeasure a
    coordinateEventDistribution (booleanScalarEvaluation (fun f => ⨆ n : ℕ, f n)
        (fun _ => isLUB_iSup) (supportRatio a (eventProjection b.1 a))) ν c =
      ν.mass (c ⊓ bᶜ) • Measure.dirac (0 : ℝ) + ν.mass (c ⊓ b) • Measure.dirac (1 : ℝ) := by
  intro ν
  rw [supportRatio_anchorComponent]
  exact booleanIndicatorEventDistribution ν (conditionalScaleSupportMeasure_finite a) b c

end
end NakanoLattices.BooleanNakanoSpace
