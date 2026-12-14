import NakanoLattices.CanonicalBases.SmallestRealBase
import NakanoLattices.ConditionalLaws.DefinableLawValues
import NakanoLattices.ParameterBands.PositiveGeneratorExponent

/-! Definably closed parts of a positive singleton base, on the original exponent algebra. -/

namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing ContinuousLogic GurarijBanachLattice MeasureTheory
  Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

universe u

variable {C : Type u} [CompleteBooleanAlgebra C]
  {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}
  {L : LanguageParameters} (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)

local notation "joins" => fun f : ℕ → _ => ⨆ n, f n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "X" => BooleanNakanoSpace μ p
local notation "σ" => fun x : X => booleanScalarSupport joins joinLUB x.scalar
local notation "M" => originalBallStructure (m := μ) L hp
local notation "Θ" => cutModular (m := μ) (p := p)
local notation "bound" => cutModular_toReal_le_modularBound (m := μ) L hp
local notation "diffBound" => abs_cutModular_toReal_sub_le_on_ball (m := μ) L hp
local notation "namesOf[" V "]" => ballParametersOfVectors V
local notation "D[" V "]" =>
  realDefinableClosure («Θ» := Θ) (hbound := bound) (hdiff := diffBound) namesOf[V]
local notation "H[" a "]" => supportRatioAlgebra ({a} : Set X) a

local instance exponentRegionIdeal (e : C) : CompleteBooleanAlgebra (Iic e) :=
  principalIdealCompleteBooleanAlgebra e

variable {K : CompactNakanoRange} (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
  (hM : (atomlessCompactRangeTheory L K).Models (originalBallStructure (m := μ) L hp).toPrestructure)
  (hfull : (booleanScalarEvaluation (fun f : ℕ → C => ⨆ j, f j) (fun _ => isLUB_iSup)
    p.scalar).value K.values K.compact.measurableSet = ⊤)
  {κ : Cardinal.{u}} (hsat : IsSaturated (originalBallStructure (m := μ) L hp).toPrestructure κ)
  (hκ : Cardinal.aleph0 < κ) (hhom : IsStronglyHomogeneous (originalBallStructure (m := μ) L hp) κ)

local notation "β[" a "]" => positiveGeneratorExponentCoordinate a K.compact.measurableSet hfull

include hκ in
theorem singletonBallParameters_small (a : X) :
    Cardinal.mk (Σ r, LiftedSubsetNames M namesOf[({a} : Set X)] r) < κ :=
  (Cardinal.mk_le_aleph0_iff.mpr (countable_liftedNames_ballParametersOfVectors hp {a}
    (Set.countable_singleton a))).trans_lt hκ

theorem parameterSupport_singletonBallParameters (a : X) :
    parameterSupport (realBallParameters namesOf[({a} : Set X)]) = σ a := by
  rw [realBallParameters_ballParametersOfVectors]
  apply le_antisymm (iSup_le ?_) (support_le_parameterSupport (mem_singleton a))
  intro b
  rw [mem_singleton_iff.mp b.2]

private theorem closureOfVectors_mono {V W : Set X} (hVW : V ⊆ W) : D[V] ⊆ D[W] := by
  rintro _ ⟨⟨r, x⟩, rfl⟩
  exact ⟨⟨r, ⟨x.1, definableClosure_mono_of_subset_definableClosure M
    (fun s y hy => subset_definableClosure M namesOf[W] s (hVW hy)) r x.2⟩⟩, rfl⟩

private theorem subset_closureOfVectors (V : Set X) : V ⊆ D[V] := by
  calc
    V = realBallParameters namesOf[V] := (realBallParameters_ballParametersOfVectors V).symm
    _ ⊆ D[V] := realBallParameters_mono (subset_definableClosure M namesOf[V])

include hsat hκ hhom in
theorem mem_realDefinableClosure_singleton (a : X) : a ∈ D[({a} : Set X)] :=
  generated_realBallParameters_subset_realDefinableClosure hsat hhom hκ.le
    namesOf[({a} : Set X)] (singletonBallParameters_small hp hκ a)
    (ClosedBanachSublattice.subset_generated _
      ((realBallParameters_ballParametersOfVectors ({a} : Set X)).symm ▸ mem_singleton a))

include hsat hκ hhom in
private theorem singleton_closure_subset_of_mem {b : X} {W : Set X}
    (hW : Cardinal.mk (Σ r, LiftedSubsetNames M namesOf[W] r) < κ) (hb : b ∈ D[W]) :
    D[({b} : Set X)] ⊆ D[W] := by
  have hsub : ∀ r, namesOf[({b} : Set X)] r ⊆ definableClosure M namesOf[W] r := by
    intro r x hx
    have hx' : x.1 = b := mem_singleton_iff.mp hx
    exact mem_ball_definableClosure_of_mem_realDefinableClosure hp hsat hκ hhom hW x (hx'.symm ▸ hb)
  rintro _ ⟨⟨r, x⟩, rfl⟩
  exact ⟨⟨r, ⟨x.1, definableClosure_mono_of_subset_definableClosure M hsub r x.2⟩⟩, rfl⟩

include hfull in
/-- The occurrence of a Borel exponent event on a smaller support is the
restriction of its occurrence on the larger support. -/
theorem positiveGeneratorExponentCoordinate_restrict (a b : X) (hba : σ b ≤ σ a)
    (E : Set K.values) (hE : MeasurableSet E) :
    relativeEventRestriction hba ((β[a]).value E hE) = (β[b]).value E hE := by
  apply Subtype.ext
  have hE' : MeasurableSet (Subtype.val '' E) :=
    (MeasurableEmbedding.subtype_coe K.compact.measurableSet).measurableSet_image' hE
  change σ b ⊓ (((booleanScalarEvaluation joins joinLUB (conditionalScaleSupportExponent a)).value
    (Subtype.val '' E) hE') : C) = (((booleanScalarEvaluation joins joinLUB
    (conditionalScaleSupportExponent b)).value (Subtype.val '' E) hE') : C)
  unfold conditionalScaleSupportExponent
  rw [booleanScalarEvaluation_restrict_value joins joinLUB (σ a) p.scalar joins joinLUB hE',
    booleanScalarEvaluation_restrict_value joins joinLUB (σ b) p.scalar joins joinLUB hE',
    ← inf_assoc, inf_eq_left.mpr hba]

include hK hM hfull hsat hκ hhom

omit hfull in
private theorem singleton_support_of_definable {a f : X} (hf : f ∈ D[({a} : Set X)]) :
    σ f ≤ σ a := by
  rw [← parameterSupport_singletonBallParameters a]
  exact mem_eventBand_iff.mp (realDefinableClosure_subset_parameterBand hp hK hM hsat hκ
    namesOf[({a} : Set X)] hhom (singletonBallParameters_small hp hκ a) hf)

omit hK hM in
private theorem mem_singleton_closure_of_cuts {a f : X} (ha : 0 ≤ a) (hf : σ f ≤ σ a)
    (hcuts : ∀ r, (supportRatio a f).cut r ∈ H[a]) : f ∈ D[({a} : Set X)] := by
  let A := namesOf[({a} : Set X)]
  have hsingle : realBallParameters A = {a} := realBallParameters_ballParametersOfVectors {a}
  have hgen : a ∈ ClosedBanachSublattice.generated (realBallParameters A) :=
    ClosedBanachSublattice.subset_generated _ (hsingle.symm ▸ mem_singleton a)
  have htrace := (parameterRatioAlgebra_restrictions (realBallParameters A)
    K.compact.measurableSet hfull a hgen ha).1
  apply realDefinableClosure_of_measurable_supportRatio hp hsat hhom hκ.le A
    (singletonBallParameters_small hp hκ a) K.compact.measurableSet hfull
    a f ha hgen ((mem_principalBand_iff_support_le a f).mpr hf)
  intro r
  rw [htrace, hsingle]
  exact hcuts r

private theorem singleton_definable_ratio_cuts {a b f : X} (ha : 0 ≤ a)
    (hb : b ∈ D[({a} : Set X)]) (hf : f ∈ D[({a} : Set X)]) (r : ℚ) :
    (supportRatio b f).cut r ∈ H[b] := by
  let A := namesOf[({a} : Set X)]
  have hba := singleton_support_of_definable hp hK hM hsat hκ hhom hb
  have has := mem_realDefinableClosure_singleton hp hsat hκ hhom a
  obtain ⟨he, htrace⟩ := supportRatioAlgebra_eq_trace_of_definableAnchor hp A
    hK hM hfull hsat hhom hκ (singletonBallParameters_small hp hκ a) a ha has
  obtain ⟨d, hd, hdcut⟩ := supportRatio_cut_mem_of_definableDenominator hp A hK hM
    hfull hsat hhom hκ (singletonBallParameters_small hp hκ a) b f hb hf r
  have hda : relativeEventRestriction he d ∈ H[a] := by
    rw [← realBallParameters_ballParametersOfVectors ({a} : Set X), htrace]
    exact ⟨d, hd, rfl⟩
  obtain ⟨E, hE, hEeq⟩ := (mem_supportRatioAlgebra_singleton_iff_exponentEvent a
    K.compact.measurableSet hfull _).mp hda
  apply (mem_supportRatioAlgebra_singleton_iff_exponentEvent b K.compact.measurableSet hfull _).mpr
  refine ⟨E, hE, ?_⟩
  rw [← positiveGeneratorExponentCoordinate_restrict hfull a b hba E hE, hEeq, ← hdcut]
  apply Subtype.ext
  change σ b ⊓ (σ a ⊓ d.1) = σ b ⊓ d.1
  rw [← inf_assoc, inf_eq_left.mpr hba]

set_option maxHeartbeats 1000000 in
/-- A nonnegative vector definable over a positive singleton generates
exactly the part of that singleton base on its own support. -/
theorem singleton_realDefinableClosure_eq_support_restriction {a b : X}
    (ha : 0 ≤ a) (hb₀ : 0 ≤ b) (hb : b ∈ D[({a} : Set X)]) :
    D[({b} : Set X)] = {f ∈ D[({a} : Set X)] | σ f ≤ σ b} := by
  ext f
  constructor
  · intro hf
    exact ⟨singleton_closure_subset_of_mem hp hsat hκ hhom (singletonBallParameters_small hp hκ a) hb hf,
      singleton_support_of_definable hp hK hM hsat hκ hhom hf⟩
  · rintro ⟨hf, hfb⟩
    exact mem_singleton_closure_of_cuts hp hfull hsat hκ hhom hb₀ hfb
      (singleton_definable_ratio_cuts hp hK hM hfull hsat hκ hhom ha hb hf)

private theorem singleton_definable_exponent_support {a b : X}
    (ha : 0 ≤ a) (hb₀ : 0 ≤ b) (hb : b ∈ D[({a} : Set X)]) :
    (⟨σ b, singleton_support_of_definable hp hK hM hsat hκ hhom hb⟩ : Iic (σ a)) ∈ H[a] := by
  let A := namesOf[({a} : Set X)]
  have hba := singleton_support_of_definable hp hK hM hsat hκ hhom hb
  obtain ⟨he, hd⟩ := support_mem_parameterRatioAlgebra_of_realDefinableClosure
    hp A hK hM hfull hsat hhom hκ (singletonBallParameters_small hp hκ a) b hb₀ hb
  obtain ⟨he', htrace⟩ := supportRatioAlgebra_eq_trace_of_definableAnchor hp A
    hK hM hfull hsat hhom hκ (singletonBallParameters_small hp hκ a) a ha
    (mem_realDefinableClosure_singleton hp hsat hκ hhom a)
  rw [← realBallParameters_ballParametersOfVectors ({a} : Set X), htrace]
  refine ⟨⟨σ b, he⟩, hd, ?_⟩
  exact Subtype.ext (inf_eq_right.mpr hba)

/-- Restricting the positive anchor to an event of its exponent algebra
generates exactly the definable vectors supported on that event. -/
theorem exponentEvent_realDefinableClosure_eq (a : X) (ha : 0 ≤ a) (e : H[a]) :
    D[({eventProjection e.1.1 a} : Set X)] = {f ∈ D[({a} : Set X)] | σ f ≤ e.1.1} := by
  have hb := supportConditionalLaw_component_mem_realDefinableClosure hp
    namesOf[({a} : Set X)] hK hM hfull hsat hhom hκ (singletonBallParameters_small hp hκ a)
    a ha (mem_realDefinableClosure_singleton hp hsat hκ hhom a) e.1
    (by simpa only [realBallParameters_ballParametersOfVectors] using e.2)
  have hb₀ : 0 ≤ eventProjection e.1.1 a := (supportComponent a ha e.1).2.1
  have hsupport : σ (eventProjection e.1.1 a) = e.1.1 :=
    (support_eventProjection e.1.1 a).trans (inf_eq_left.mpr e.1.2)
  rw [singleton_realDefinableClosure_eq_support_restriction hp hK hM hfull hsat hκ hhom
    ha hb₀ hb, hsupport]

omit hK hM hfull in
private theorem countable_support_generator (a : X) (V : Set X)
    (hV : ∀ x ∈ V, σ x ≤ σ a) :
    ∃ W ⊆ V, W.Countable ∧ ∃ b ∈ D[W], 0 ≤ b ∧ (∀ x ∈ V, σ x ≤ σ b) := by
  let piece (x : V) : Iic (σ a) := ⟨σ x.1, hV x.1 x.2⟩
  obtain ⟨J, hJ, d, hd, hdJ⟩ := exists_countable_isLUB _ (fun _ => isLUB_iSup)
    (conditionalScaleSupportMeasure a)
    (lt_top_iff_ne_top.mpr (conditionalScaleSupportMeasure_finite a)) piece
  let W : Set X := Subtype.val '' J
  have hWV : W ⊆ V := by
    rintro _ ⟨x, _, rfl⟩
    exact x.2
  have hW : W.Countable := hJ.image Subtype.val
  have hsmall : Cardinal.mk (Σ r, LiftedSubsetNames M namesOf[W] r) < κ :=
    (Cardinal.mk_le_aleph0_iff.mpr (countable_liftedNames_ballParametersOfVectors hp W hW)).trans_lt hκ
  have hgen : ∀ x ∈ ClosedBanachSublattice.generated W, x ∈ D[W] := by
    intro x hx
    apply generated_realBallParameters_subset_realDefinableClosure hsat hhom hκ.le namesOf[W] hsmall
    simpa only [realBallParameters_ballParametersOfVectors] using hx
  refine ⟨W, hWV, hW, ?_⟩
  rcases J.eq_empty_or_nonempty with hEmpty | hNonempty
  · rw [hEmpty, image_empty] at hdJ
    have hd₀ : d = ⊥ := hdJ.unique isLUB_empty
    have hz : σ (0 : X) = ⊥ := by
      change booleanScalarSupport joins joinLUB (0 : X).scalar = ⊥
      rw [booleanScalarSupport_eq_abs_cut_zero, ← scalar_abs, abs_zero, scalar_zero,
        booleanScalarConst_cut]
      simp
    refine ⟨0, hgen 0 (ClosedBanachSublattice.generated W).toClosedSubmodule.zero_mem, le_rfl, ?_⟩
    intro x hx
    have hx' : σ x ≤ d.1 := hd.1 (mem_range_self (⟨x, hx⟩ : V))
    exact hx'.trans_eq ((congrArg Subtype.val hd₀).trans hz.symm)
  · obtain ⟨g, hg⟩ := hJ.exists_eq_range hNonempty
    let v (j : ℕ) : X := (g j).1
    let b := positiveSupportSum v
    have hv (j : ℕ) : v j ∈ ClosedBanachSublattice.generated W :=
      ClosedBanachSublattice.subset_generated W ⟨g j, hg ▸ mem_range_self j, rfl⟩
    have hb : σ b = ⨆ j, σ (v j) :=
      booleanScalarSupport_positiveSupportSum joins joinLUB (fun x : X => x.scalar)
        (fun _ _ h => scalar_le_iff.mpr h) scalar_abs eventProjectionMap
        (fun e x => eventProjection_eq_self_iff e x) v
    refine ⟨b, hgen b (positiveSupportSum_mem _ v hv), positiveSupportSum_nonneg v, ?_⟩
    rw [hg, ← range_comp] at hdJ
    have hdv := congrArg Subtype.val (hdJ.unique isLUB_iSup)
    rw [Set.Iic.coe_iSup] at hdv
    intro x hx
    have hx' : σ x ≤ d.1 := hd.1 (mem_range_self (⟨x, hx⟩ : V))
    exact hx'.trans_eq (hdv.trans hb.symm)

omit hK hM hfull in
private theorem singletonClosure_idempotent (b : X) :
    D[D[({b} : Set X)]] = D[({b} : Set X)] := by
  rw [ballParametersOfVectors_realDefinableClosure_eq hp hsat hκ hhom
    (singletonBallParameters_small hp hκ b)]
  exact congrArg realBallParameters (funext (definableClosure_idempotent M namesOf[({b} : Set X)]))

-- Only the countable support selection needs the smallness bound.
private theorem exponentEventClosure_exists (a : X) (ha : 0 ≤ a) (V : Set X)
    (hV : V ⊆ D[({a} : Set X)]) :
    ∃ e : H[a], D[({eventProjection e.1.1 a} : Set X)] = D[V] := by
  obtain ⟨W, hWV, hW, b, hbW, hb₀, hcover⟩ := countable_support_generator hp hsat hκ hhom a V
    (fun _ hx => singleton_support_of_definable hp hK hM hsat hκ hhom (hV hx))
  have hWsmall : Cardinal.mk (Σ r, LiftedSubsetNames M namesOf[W] r) < κ :=
    (Cardinal.mk_le_aleph0_iff.mpr (countable_liftedNames_ballParametersOfVectors hp W hW)).trans_lt hκ
  have hbA : b ∈ D[({a} : Set X)] :=
    singletonClosure_idempotent hp hsat hκ hhom a ▸ closureOfVectors_mono hp (hWV.trans hV) hbW
  have hba := singleton_support_of_definable hp hK hM hsat hκ hhom hbA
  let e : H[a] := ⟨⟨σ b, hba⟩,
    singleton_definable_exponent_support hp hK hM hfull hsat hκ hhom ha hb₀ hbA⟩
  have hrestrict := singleton_realDefinableClosure_eq_support_restriction
    hp hK hM hfull hsat hκ hhom ha hb₀ hbA
  have hVb : V ⊆ D[({b} : Set X)] := by
    rw [hrestrict]
    exact fun x hx => ⟨hV hx, hcover x hx⟩
  refine ⟨e, ?_⟩
  rw [exponentEvent_realDefinableClosure_eq hp hK hM hfull hsat hκ hhom a ha e]
  change {f ∈ D[({a} : Set X)] | σ f ≤ σ b} = D[V]
  rw [← hrestrict]
  exact le_antisymm
    ((singleton_closure_subset_of_mem hp hsat hκ hhom hWsmall hbW).trans
      (closureOfVectors_mono hp hWV))
    (singletonClosure_idempotent hp hsat hκ hhom b ▸ closureOfVectors_mono hp hVb)

/-- The real definably closed subsets of the singleton's real definable closure. -/
abbrev singletonDefinablyClosedSubsets (a : X) :=
  {V : Set X // V ⊆ D[({a} : Set X)] ∧ D[V] = V}

local notation "ClosedParts[" a "]" => singletonDefinablyClosedSubsets hp a

set_option maxHeartbeats 1100000 in
/-- The exponent events on the original relative algebra classify the
definably closed real subsets of a positive singleton base. -/
def singletonExponentEventBasesOrderIso (a : X) (ha : 0 ≤ a) : H[a] ≃o ClosedParts[a] := by
  let f (e : H[a]) : ClosedParts[a] := by
    let b := eventProjection e.1.1 a
    refine ⟨D[({b} : Set X)], ?_, singletonClosure_idempotent hp hsat hκ hhom b⟩
    rw [exponentEvent_realDefinableClosure_eq hp hK hM hfull hsat hκ hhom a ha e]
    exact fun _ hx => hx.1
  let j := OrderEmbedding.ofMapLEIff f (by
    intro e e'
    change D[({eventProjection e.1.1 a} : Set X)] ⊆
      D[({eventProjection e'.1.1 a} : Set X)] ↔ e ≤ e'
    have hE := exponentEvent_realDefinableClosure_eq hp hK hM hfull hsat hκ hhom a ha e
    have hE' := exponentEvent_realDefinableClosure_eq hp hK hM hfull hsat hκ hhom a ha e'
    constructor
    · intro h
      have he := h (mem_realDefinableClosure_singleton hp hsat hκ hhom (eventProjection e.1.1 a))
      rw [hE'] at he
      have hle := he.2
      change booleanScalarSupport joins joinLUB (eventProjection e.1.1 a).scalar ≤ e'.1.1 at hle
      rwa [support_eventProjection, inf_eq_left.mpr e.1.2] at hle
    · intro h
      rw [hE, hE']
      exact fun _ hx => ⟨hx.1, hx.2.trans h⟩)
  exact RelIso.ofSurjective j (by
    intro V
    obtain ⟨e, he⟩ := exponentEventClosure_exists hp hK hM hfull hsat hκ hhom
      a ha V.1 V.2.1
    exact ⟨e, Subtype.ext (he.trans V.2.2)⟩)

local notation "Law[" a "]" => booleanExponentDistribution joins joinLUB μ (BooleanNakanoSpace.scalar a) p.scalar K.values

omit hK hM hsat hκ hhom in
/-- The weighted exponent law of a component cut by an exponent event is
the restriction of the anchor's exponent law to that Borel set. -/
theorem positiveGeneratorExponentLaw_component (a : X) (E : Set K.values) (hE : MeasurableSet E) :
    Law[(eventProjection ((β[a]).value E hE).1 a)] = (Law[a]).restrict E := by
  let β := positiveGeneratorExponentCoordinate a K.compact.measurableSet hfull
  let ν := conditionalScaleSupportMeasure a
  have hβ : coordinateEventDistribution β ν ⊤ = Law[a] :=
    (sigmaCoordinateEventDistribution_top joinLUB β ν).trans
      (positiveGeneratorExponentCoordinate_distribution a K.compact.measurableSet hfull)
  rw [← hβ, coordinateEventDistribution_restrict ν β ⊤ hE, top_inf_eq]
  exact (compactExponentEventDistribution_support_event a K.compact.measurableSet
    (conditionalScaleSupportExponent_full_of_full a K.compact.measurableSet hfull)
    (β.value E hE)).symm

/-- Proposition 10.11's classification by the measure algebra of the
weighted exponent law. The order in the codomain is inclusion. -/
def positiveSingletonExponentBasesOrderIso (a : X) (ha : 0 ≤ a) :
    MeasureAlgebra Law[a] ≃o ClosedParts[a] :=
  (positiveGeneratorExponentOrderIso a K.compact.measurableSet hfull).trans
    (singletonExponentEventBasesOrderIso hp hK hM hfull hsat hκ hhom a ha)

/-- The map in the classification sends a Borel class to the definable
closure of the corresponding component of the anchor. -/
theorem positiveSingletonExponentBasesOrderIso_ofSet (a : X) (ha : 0 ≤ a)
    (E : Set K.values) (hE : MeasurableSet E) :
    (positiveSingletonExponentBasesOrderIso hp hK hM hfull hsat hκ hhom a ha
      (MeasureAlgebra.ofSet Law[a] E hE)).1 =
      D[({eventProjection ((β[a]).value E hE).1 a} : Set X)] := by
  change D[({eventProjection
    (positiveGeneratorExponentOrderIso a K.compact.measurableSet hfull
      (MeasureAlgebra.ofSet Law[a] E hE)).1.1 a} : Set X)] = _
  rw [positiveGeneratorExponentOrderIso_ofSet]

/-- A null exponent region generates the zero real subspace. -/
theorem positiveSingletonExponentBasesOrderIso_ofSet_null (a : X) (ha : 0 ≤ a)
    (E : Set K.values) (hE : MeasurableSet E) (hnull : Law[a] E = 0) :
    (positiveSingletonExponentBasesOrderIso hp hK hM hfull hsat hκ hhom a ha
      (MeasureAlgebra.ofSet Law[a] E hE)).1 = {(0 : X)} := by
  let β := positiveGeneratorExponentCoordinate a K.compact.measurableSet hfull
  let ν := conditionalScaleSupportMeasure a
  have hmass : ν.mass (β.value E hE) = Law[a] E :=
    (coordinateDistribution_apply β joinLUB ν hE).symm.trans
      (congrArg (fun m : Measure K.values => m E)
        (positiveGeneratorExponentCoordinate_distribution a K.compact.measurableSet hfull))
  have hbot : β.value E hE = ⊥ := (ν.mass_eq_zero_iff _).mp (hmass.trans hnull)
  let e : H[a] := ⟨β.value E hE, (mem_supportRatioAlgebra_singleton_iff_exponentEvent a
    K.compact.measurableSet hfull _).mpr ⟨E, hE, rfl⟩⟩
  rw [positiveSingletonExponentBasesOrderIso_ofSet hp hK hM hfull hsat hκ hhom a ha E hE]
  change D[({eventProjection e.1.1 a} : Set X)] = _
  rw [exponentEvent_realDefinableClosure_eq hp hK hM hfull hsat hκ hhom a ha e]
  have he : e.1.1 = ⊥ := congrArg Subtype.val hbot
  rw [he]
  apply le_antisymm
  · rintro f ⟨_, hf⟩
    exact ((eventProjection_eq_self_iff (⊥ : C) f).mpr hf).symm.trans
      (eventProjection_eq_zero_iff.mpr (bot_inf_eq _))
  · rintro _ (rfl : _ = 0)
    have hz : (0 : X) ∈ D[(∅ : Set X)] := by
      rw [realDefinableClosure_empty_eq_zero hp hK hM hsat hκ hhom]
      exact mem_singleton 0
    refine ⟨closureOfVectors_mono hp (empty_subset _) hz, ?_⟩
    exact (eventProjection_eq_self_iff (⊥ : C) 0).mp (eventProjection_zero ⊥)

omit hK hM hsat hκ hhom in
private theorem singletonExponentLaw_finite (a : X) : IsFiniteMeasure Law[a] := by
  refine ⟨?_⟩
  rw [← positiveGeneratorExponentCoordinate_distribution a K.compact.measurableSet hfull,
    coordinateDistribution_univ]
  exact lt_top_iff_ne_top.mpr (conditionalScaleSupportMeasure_finite a)

variable (a : BooleanNakanoSpace μ p) (ha : 0 ≤ a)
include a ha

local notation "Parts" => singletonDefinablyClosedSubsets (μ := μ) (p := p) (L := L) hp a
local notation "I" =>
  positiveSingletonExponentBasesOrderIso (μ := μ) (p := p) (L := L) hp hK hM hfull hsat hκ hhom a ha

set_option maxHeartbeats 700000 in
/-- Transport the Boolean operations of the exponent law along Proposition
10.11's order isomorphism, retaining inclusion of the actual real subsets. -/
@[implicit_reducible]
def singletonClosedSubsetsBooleanAlgebra : CompleteBooleanAlgebra Parts := by
  letI : IsFiniteMeasure Law[a] := singletonExponentLaw_finite hfull a
  let e := (I).symm
  letI : Max Parts := ⟨fun U V => e.symm (e U ⊔ e V)⟩
  letI : Min Parts := ⟨fun U V => e.symm (e U ⊓ e V)⟩
  letI : SupSet Parts := ⟨fun S => e.symm (⨆ U ∈ S, e U)⟩
  letI : InfSet Parts := ⟨fun S => e.symm (⨅ U ∈ S, e U)⟩
  letI : Top Parts := ⟨e.symm ⊤⟩
  letI : Bot Parts := ⟨e.symm ⊥⟩
  letI : Compl Parts := ⟨fun U => e.symm (e U)ᶜ⟩
  letI : HImp Parts := ⟨fun U V => e.symm (e U ⇨ e V)⟩
  letI : SDiff Parts := ⟨fun U V => e.symm (e U \ e V)⟩
  exact Function.Injective.completeBooleanAlgebra e e.injective
    (fun {_ _} => e.le_iff_le) (fun {_ _} => e.lt_iff_lt)
    (fun _ _ => e.apply_symm_apply _) (fun _ _ => e.apply_symm_apply _)
    (fun _ => e.apply_symm_apply _) (fun _ => e.apply_symm_apply _)
    (e.apply_symm_apply _) (e.apply_symm_apply _)
    (fun _ => e.apply_symm_apply _) (fun _ _ => e.apply_symm_apply _)
    (fun _ _ => e.apply_symm_apply _)

local notation "B" => singletonClosedSubsetsBooleanAlgebra hp hK hM hfull hsat hκ hhom a ha

set_option maxHeartbeats 800000 in
/-- An arbitrary join is the real definable closure of the union. -/
theorem singletonClosedSubsets_sSup_val (S : Set Parts) :
    letI := B
    (sSup S).1 = D[⋃ U ∈ S, U.1] := by
  letI := B
  let V : Set X := ⋃ U ∈ S, U.1
  have hV : V ⊆ D[({a} : Set X)] := by
    intro x hx
    obtain ⟨U, _, hxU⟩ := mem_iUnion₂.mp hx
    exact U.2.1 hxU
  obtain ⟨e, he⟩ := exponentEventClosure_exists hp hK hM hfull hsat hκ hhom a ha V hV
  let T := singletonExponentEventBasesOrderIso hp hK hM hfull hsat hκ hhom a ha e
  have hT : T.1 = D[V] := he
  change (sSup S).1 = D[V]
  rw [← hT]
  apply congrArg Subtype.val
  apply le_antisymm
  · apply sSup_le
    intro U hU x hx
    change x ∈ T.1
    rw [hT]
    exact subset_closureOfVectors hp V (mem_iUnion₂.mpr ⟨U, hU, hx⟩)
  · have hVs : V ⊆ (sSup S).1 := by
      intro x hx
      obtain ⟨U, hU, hxU⟩ := mem_iUnion₂.mp hx
      exact (le_sSup hU : U ≤ sSup S) hxU
    have hDs := closureOfVectors_mono hp hVs
    rw [(sSup S).2.2] at hDs
    intro x hx
    exact hDs (hT ▸ hx)

set_option maxHeartbeats 650000 in
/-- An arbitrary meet is intersection inside the singleton closure.
The ambient factor gives the correct empty meet. -/
theorem singletonClosedSubsets_sInf_val (S : Set Parts) :
    letI := B
    (sInf S).1 = D[({a} : Set X)] ∩ ⋂ U ∈ S, U.1 := by
  letI := B
  let V := D[({a} : Set X)] ∩ ⋂ U ∈ S, U.1
  have hVa : V ⊆ D[({a} : Set X)] := fun _ hx => hx.1
  have hVU {U : Parts} (hU : U ∈ S) : V ⊆ U.1 :=
    fun _ hx => mem_iInter₂.mp hx.2 U hU
  have hV : D[V] = V := by
    apply le_antisymm _ (subset_closureOfVectors hp V)
    intro x hx
    refine ⟨singletonClosure_idempotent hp hsat hκ hhom a ▸ closureOfVectors_mono hp hVa hx, ?_⟩
    exact mem_iInter₂.mpr fun U hU => U.2.2 ▸ closureOfVectors_mono hp (hVU hU) hx
  let T : Parts := ⟨V, hVa, hV⟩
  have hT : T ≤ sInf S := le_sInf fun _ hU => hVU hU
  exact le_antisymm
    (fun _ hx => ⟨(sInf S).2.1 hx, mem_iInter₂.mpr fun U hU =>
      (sInf_le hU : sInf S ≤ U) hx⟩)
    hT

theorem singletonClosedSubsets_sup_val (U V : Parts) :
    letI := B
    (U ⊔ V).1 = D[U.1 ∪ V.1] := by
  letI := B
  simpa only [sSup_pair, biUnion_pair] using
    singletonClosedSubsets_sSup_val hp hK hM hfull hsat hκ hhom a ha ({U, V} : Set Parts)

theorem singletonClosedSubsets_inf_val (U V : Parts) :
    letI := B
    (U ⊓ V).1 = U.1 ∩ V.1 := by
  letI := B
  have h := singletonClosedSubsets_sInf_val hp hK hM hfull hsat hκ hhom a ha
    ({U, V} : Set Parts)
  rw [sInf_pair, biInter_pair] at h
  exact h.trans (inter_eq_right.mpr (inter_subset_left.trans U.2.1))

theorem singletonClosedSubsets_top_val :
    letI := B
    (⊤ : Parts).1 = D[({a} : Set X)] := by
  letI := B
  simpa only [sInf_empty, biInter_empty, inter_univ] using
    singletonClosedSubsets_sInf_val hp hK hM hfull hsat hκ hhom a ha (∅ : Set Parts)

theorem singletonClosedSubsets_bot_val :
    letI := B
    (⊥ : Parts).1 = {(0 : X)} := by
  letI := B
  have h := singletonClosedSubsets_sSup_val hp hK hM hfull hsat hκ hhom a ha (∅ : Set Parts)
  rw [sSup_empty, biUnion_empty, realDefinableClosure_empty_eq_zero hp hK hM hsat hκ hhom] at h
  exact h

/-- The complement of a region base is the closure of the anchor on
the complementary exponent event. -/
theorem singletonClosedSubsets_compl_ofSet (E : Set K.values) (hE : MeasurableSet E) :
    letI := B
    ((I (MeasureAlgebra.ofSet Law[a] E hE))ᶜ).1 =
      D[({eventProjection ((β[a]).value Eᶜ hE.compl).1 a} : Set X)] := by
  letI : IsFiniteMeasure Law[a] := singletonExponentLaw_finite hfull a
  letI := B
  change (I (((I).symm (I (MeasureAlgebra.ofSet Law[a] E hE)))ᶜ)).1 = _
  rw [(I).symm_apply_apply, ← MeasureAlgebra.ofSet_compl]
  exact positiveSingletonExponentBasesOrderIso_ofSet hp hK hM hfull hsat hκ hhom a ha Eᶜ hE.compl

end
end NakanoLattices.BooleanNakanoSpace
