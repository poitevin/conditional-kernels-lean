import NakanoLattices.MetricImaginaries.BinaryProductClosure
import NakanoLattices.MetricImaginaries.BinaryProductDistance

/-! The obstruction to a real code in Proposition 11.9, also with
the sum in the base. Real families have no cardinality restriction. -/

namespace NakanoLattices.MetricImaginaries.BinaryProduct

open ConditionalKernelsNondividing MeasureTheory Set
open scoped ENNReal

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

open BooleanNakanoSpace GurarijBanachLattice

variable (K : CompactNakanoRange)

attribute [local instance] productComplete productBoolean productLattice

attribute [local instance] relative productCompleteLattice productInf productMin productSup productMax

open ContinuousLogic Nakano.ContinuousLogic

variable {D : Type} [CompleteBooleanAlgebra D]
    {ν : BooleanSigmaMeasureData D (fun f : ℕ → D => ⨆ n, f n)}
    {d : BooleanNakanoExponent (fun f : ℕ → D => ⨆ n, f n) (fun _ => isLUB_iSup)}
    {L : LanguageParameters} (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    (hp : (2 : ℝ≥0∞) ^ d.upper ≤ L.k₀)
    (e : ElementaryEmbedding (originalBallStructure (m := coordinateModelMeasureData (μ K))
      (p := exponent K) L hK).toPrestructure (originalBallStructure (m := ν) (p := d) L hp).toPrestructure)

local notation "N" => originalBallStructure (m := ν) (p := d) L hp
open ContinuousLogic.UnorderedPairImaginary MetricImaginaries.Unordered

local notation "r₁" => (1 : BallRadius)

local notation "ord" => ordered K hK hp e
local notation "anchor" => e r₁ (unitBall K)
local notation "named" => pointParameterFamily N («s» := r₁) anchor
local notation "V" => expanded N
local notation "P" => parameter N r₁ ord
local notation "AutEq" => Isomorphism (V).toPrestructure (V).toPrestructure

open ContinuousLogic.CountableDefinableMetricQuotientFamily
open ContinuousLogic.CountableImaginaryFamily (family distances approximates)

local notation "F" => family (N).toPrestructure
local notation "δ" => distances (N).toPrestructure
local notation "ha" => approximates (N).toPrestructure
local notation "qsort" => Sum.inr (index N r₁)
local notation "code₀" => Unordered.image N r₁ ord
local notation "base" => realBase F δ ha named
local notation "fixedBase" => realBase F δ ha (realPartOfDcl F δ ha (U := N) (s := qsort) code₀)
local notation "bound" => ((2 : ℝ) ^ (-1 / K.lower))

variable (hfull : (booleanScalarEvaluation (fun f : ℕ → D => ⨆ n, f n) (fun _ => isLUB_iSup)
    d.scalar).value K.values K.compact.measurableSet = ⊤)
variable {κ : Cardinal.{0}}
    (hsat : IsSaturated (originalBallStructure (m := ν) (p := d) L hp).toPrestructure κ)
    (hhom : IsStronglyHomogeneous (originalBallStructure (m := ν) (p := d) L hp) κ)
    (hκ : Cardinal.aleph0 < κ)
    (hN : (atomlessCompactRangeTheory L K).Models
      (originalBallStructure (m := ν) (p := d) L hp).toPrestructure)

include hhom hκ in
theorem transposition :
    ∃ g : AutEq, g.Fixes base ∧ 0 < 1 / 2 * bound ∧ 1 / 2 * bound ≤ dist code₀ (g qsort code₀) := by
  obtain ⟨g, hg⟩ := extend K hK true hhom hκ e
  refine ⟨lift N g, ?_, separation K hK hp e g hg⟩
  rintro (t | z) x hx
  · change (⟨t, x⟩ : Σ z, (N).Carrier z) = ⟨r₁, anchor⟩ at hx
    cases hx
    rw [lift_real, hg]
    exact congrArg (e r₁) (Subtype.ext (fixes_unit K true))
  · exact False.elim hx

include hhom hκ in
theorem not_definable_over_sum : code₀ ∉ definableClosure V base qsort := by
  obtain ⟨g, hg, hpos, hd⟩ := transposition K hK hp e hhom hκ
  intro h
  rw [g.fixed_of_mem_definableClosure hg h, dist_self] at hd
  exact hpos.not_ge hd

include hhom hκ in
theorem conjugates (i : Fin 2) :
    (automorphismOrbit V P (.inl r₁) (ord i)).ncard = 2 := by
  obtain ⟨g, hg, _⟩ := exchange K hK hp e hhom hκ
  exact two_conjugates N r₁ ord (ordered_distinct K hK hp e) g hg i

include hsat hhom hκ hN

/-- Naming the sum does not change the stabilizer of the unordered pair. -/
theorem stabilizer (g : AutEq) :
    g.Fixes (fun t => base t ∪ P t) ↔ g.Fixes P := by
  refine ⟨fun hf t x hx => hf t x (Or.inr hx), fun hf t x hx => ?_⟩
  rcases hx with ha' | he
  · cases t with
    | inl r => exact fixes_sum K hK hp e hsat hhom hκ hN g hf r x ha'
    | inr _ => exact False.elim ha'
  · exact hf t x he

theorem closure_with_sum (t : (ContinuousLogic.CountableDefinableMetricQuotientFamily.signature F).SortType) :
    definableClosure V (fun z => base z ∪ P z) t = definableClosure V P t := by
  apply Set.Subset.antisymm _ (definableClosure_mono V (fun _ => subset_union_right) t)
  intro x hx
  rw [definableClosure_eq_automorphismFixedPoints (saturated N hsat hκ)
    (homogeneous N hsat hhom hκ) hκ.le _ _ ((parameter_small N r₁ ord).trans hκ)]
  intro g hg
  exact g.fixed_of_mem_definableClosure ((stabilizer K hK hp e hsat hhom hκ hN g).mpr hg) hx

include hfull

theorem fixes_real_part (g : AutEq) (hg : g.Fixes base) : g.Fixes fixedBase := by
  rintro (t | z) x hx
  · change x ∈ definableClosure V P (.inl t) at hx
    rw [unordered_closure K hK hp e hfull hsat hhom hκ hN] at hx
    exact (Unordered.restrict N g).fixed_of_mem_definableClosure
      (restrictAutomorphism_fixes F δ ha g hg) hx
  · exact False.elim hx

theorem no_real_code :
    ¬ ∃ C, IsRealCode F δ ha (U := N) (s := qsort) code₀ C := by
  obtain ⟨g, hg, hpos, hd⟩ := transposition K hK hp e hhom hκ
  refine no_realCode_of_moved F δ ha (U := N) (s := qsort) code₀ g
    (fixes_real_part K hK hp e hfull hsat hhom hκ hN g hg) ?_
  intro he
  rw [he, dist_self] at hd
  exact hpos.not_ge hd

/-- Both directions of a proposed code are now taken over the extra
name. The first inclusion still forces the transpose to fix the code. -/
theorem no_real_code_over_sum :
    ¬ ∃ C : ∀ t, Set ((N).Carrier t),
      code₀ ∈ definableClosure V (fun t => base t ∪ realBase F δ ha C t) qsort ∧
      ∀ t, realBase F δ ha C t ⊆ definableClosure V (fun z => base z ∪ P z) t := by
  rintro ⟨C, he, hc⟩
  obtain ⟨g, hg, hpos, hd⟩ := transposition K hK hp e hhom hκ
  have hfix := fixes_real_part K hK hp e hfull hsat hhom hκ hN g hg
  have hf : g.Fixes (fun t => base t ∪ realBase F δ ha C t) := by
    rintro t x (hx | hx)
    · exact hg t x hx
    · have hy := hc t hx
      rw [closure_with_sum K hK hp e hsat hhom hκ hN] at hy
      cases t with
      | inl r => exact hfix (.inl r) x hy
      | inr _ => exact False.elim hx
  rw [g.fixed_of_mem_definableClosure hf he, dist_self] at hd
  exact hpos.not_ge hd

end
end NakanoLattices.MetricImaginaries.BinaryProduct
