import ConditionalKernelsNondividing.ModularExponentLaw
import Axioms2.LocalizedModular
import Mathlib.MeasureTheory.Measure.Dirac

/-!
Exact matching of component masses on finite or countable exponent cells.
This is an analytic input for the component extension argument in
Poitevin's thesis, Lemma 3.9.3; no QE or stability is assumed.
-/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Nakano.Analysis Set
open scoped ENNReal

/-- An atomless finite target with the same countable observable law can
realize the observable law of any restriction of the source.
Each target fiber is split at the prescribed source mass, and the chosen
subsets are united. -/
theorem exists_measurable_restrict_map_eq_of_countable
    {Ω Y ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]
    {ρ : Measure Ω} {σ : Measure Y} [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
    (hσ : IsAtomlessMeasure σ) {X : Ω → ι} {Z : Y → ι}
    (hX : Measurable X) (hZ : Measurable Z) (hlaw : ρ.map X = σ.map Z)
    (s : Set Ω) :
    ∃ t : Set Y, MeasurableSet t ∧ (ρ.restrict s).map X = (σ.restrict t).map Z := by
  have hcell (i : ι) : ρ (X ⁻¹' {i}) = σ (Z ⁻¹' {i}) := by
    have h := congrArg (fun η : Measure ι => η {i}) hlaw
    simpa only [Measure.map_apply hX (measurableSet_singleton i),
      Measure.map_apply hZ (measurableSet_singleton i)] using h
  have hchoose : ∀ i : ι, ∃ u : Set Y, MeasurableSet u ∧ u ⊆ Z ⁻¹' {i} ∧
      σ.real u = ρ.real ((X ⁻¹' {i}) ∩ s) := by
    intro i
    apply hσ.exists_subset_measureReal_eq (hZ (measurableSet_singleton i))
      (measure_ne_top σ _) measureReal_nonneg
    change (ρ ((X ⁻¹' {i}) ∩ s)).toReal ≤ (σ (Z ⁻¹' {i})).toReal
    rw [← hcell i]
    exact measureReal_mono inter_subset_left
  choose u hu hsubset hmass using hchoose
  refine ⟨⋃ i, u i, MeasurableSet.iUnion hu, ?_⟩
  apply Measure.ext_of_singleton
  intro i
  rw [Measure.map_apply hX (measurableSet_singleton i),
    Measure.map_apply hZ (measurableSet_singleton i),
    Measure.restrict_apply (hX (measurableSet_singleton i)),
    Measure.restrict_apply (hZ (measurableSet_singleton i))]
  have hinter : (Z ⁻¹' {i}) ∩ (⋃ j, u j) = u i := by
    ext y
    constructor
    · rintro ⟨hyi, hy⟩
      obtain ⟨j, hyj⟩ := mem_iUnion.mp hy
      have hji : j = i := (hsubset j hyj).symm.trans hyi
      simpa only [hji] using hyj
    · intro hy
      exact ⟨hsubset i hy, mem_iUnion_of_mem i hy⟩
  rw [hinter]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top ρ _) (measure_ne_top σ _)).mp
    (hmass i).symm

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}

/-- Restricting a vector to a measurable event restricts its modular
measure to that event. -/
theorem modularMeasure_indicatorPart (a : p.Space μ) {s : Set Ω} (hs : MeasurableSet s) :
    (p.modularMeasure μ (Exponent.Space.indicatorPart p a s hs) : Measure Ω) =
      (p.modularMeasure μ a : Measure Ω).restrict s := by
  rw [p.modularMeasure_toMeasure, p.modularMeasure_toMeasure, restrict_withDensity hs]
  have heq : variablePower p (aeIndicator s hs a.1) =ᵐ[μ]
      s.indicator (variablePower p a.1) := by
    filter_upwards [aeIndicator_coeFn s hs a.1] with ω hω
    have hpositive (ω : Ω) : 0 < p ω := zero_lt_one.trans_le (p.one_le ω)
    calc
      variablePower p (aeIndicator s hs a.1) ω = variablePower p (s.indicator (a.1 : Ω → ℝ)) ω := by
        change ENNReal.ofReal |aeIndicator s hs a.1 ω| ^ p ω = _
        rw [hω]
        rfl
      _ = _ := variablePower_indicator p a.1 hpositive ω
  change μ.withDensity (variablePower p (aeIndicator s hs a.1)) = (μ.restrict s).withDensity _
  rw [withDensity_congr_ae heq, withDensity_indicator hs]

/-- Every source component can be matched exactly on a prescribed finite
or countable measurable exponent partition inside an equal-law target
vector. Only the target base is required to be atomless; neither base
measure needs to be finite or strictly localizable. -/
theorem exists_indicatorPart_matching_exponentCells
    {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]
    (hν : IsAtomlessMeasure ν) (a : p.Space μ) (b : q.Space ν)
    (hlaw : (p.modularMeasure μ a : Measure Ω).map p =
      (q.modularMeasure ν b : Measure Y).map q)
    (cell : ℝ → ι) (hcell : Measurable cell) {s : Set Ω} (hs : MeasurableSet s) :
    ∃ t : Set Y, ∃ ht : MeasurableSet t,
      (p.modularMeasure μ (Exponent.Space.indicatorPart p a s hs) : Measure Ω).map (cell ∘ p) =
        (q.modularMeasure ν (Exponent.Space.indicatorPart q b t ht) : Measure Y).map
          (cell ∘ q) := by
  have htarget : IsAtomlessMeasure (q.modularMeasure ν b : Measure Y) :=
    Axioms2.withDensity_atomless_of_lintegral_ne_top hν
      (variablePower_measurable q.measurable_toFun b.1.measurable q.one_le) b.property.ne
  have hcoarse : (p.modularMeasure μ a : Measure Ω).map (cell ∘ p) =
      (q.modularMeasure ν b : Measure Y).map (cell ∘ q) := by
    rw [← Measure.map_map hcell p.measurable_toFun,
      ← Measure.map_map hcell q.measurable_toFun, hlaw]
  obtain ⟨t, ht, hmatch⟩ := exists_measurable_restrict_map_eq_of_countable htarget
    (hcell.comp p.measurable_toFun) (hcell.comp q.measurable_toFun) hcoarse s
  refine ⟨t, ht, ?_⟩
  rw [modularMeasure_indicatorPart, modularMeasure_indicatorPart]
  exact hmatch

end ConditionalKernelsNondividing
