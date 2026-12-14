import NakanoLattices.CanonicalBases.ExponentRegionBases
import NakanoLattices.CanonicalBases.ImaginarySliceBases

/-! The active exponent region of a tuple over a positive singleton. -/

namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing ContinuousLogic ContinuousLogic.CompleteTypeSpace
  ContinuousLogic.CountableDefinableMetricQuotientFamily
  GurarijBanachLattice MeasureTheory Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

universe u

variable {C : Type u} [CompleteBooleanAlgebra C]
  {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}

local notation "joins" => fun f : ℕ → _ => ⨆ n, f n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "X" => BooleanNakanoSpace μ p
local notation "σ" => fun x : X => booleanScalarSupport joins joinLUB x.scalar
local notation "namesOf[" V "]" => ballParametersOfVectors V
local notation "A[" a "]" => namesOf[({a} : Set X)]
local notation "H[" a "]" => supportRatioAlgebra ({a} : Set X) a
local notation "ν[" a "]" => conditionalScaleSupportMeasure a

local instance activeExponentIdeal (e : C) : CompleteBooleanAlgebra (Iic e) :=
  principalIdealCompleteBooleanAlgebra e

private theorem jointBorel_nonzero {ι : Type*} [Countable ι]
    (Z : ι → IntrinsicRationalScalar C ⊥ ⊤) :
    (intrinsicJointBorel joins joinLUB Z).value ({0} : Set (ι → ℝ))ᶜ
      (measurableSet_singleton _).compl = ⨆ i, booleanScalarSupport joins joinLUB (Z i) := by
  let β := intrinsicJointBorel joins joinLUB Z
  let E (i : ι) := {x : ι → ℝ | x i ≠ 0}
  have hE (i : ι) : MeasurableSet (E i) := by
    change MeasurableSet ((fun x : ι → ℝ => x i) ⁻¹' ({0} : Set ℝ)ᶜ)
    exact measurable_pi_apply i (measurableSet_singleton (0 : ℝ)).compl
  have hcover : ({0} : Set (ι → ℝ))ᶜ = ⋃ i, E i := by
    ext x
    simp only [mem_compl_iff, mem_singleton_iff, mem_iUnion, E, mem_setOf_eq]
    exact ⟨fun h => not_forall.mp (fun hx => h (funext hx)),
      fun ⟨i, hi⟩ h => hi (congrFun h i)⟩
  rw [show β.value ({0} : Set (ι → ℝ))ᶜ (measurableSet_singleton _).compl =
    β.value (⋃ i, E i) (MeasurableSet.iUnion hE) from by congr 1]
  have he (i : ι) : β.value (E i) (hE i) = booleanScalarSupport joins joinLUB (Z i) :=
    (booleanScalarSupport_coordinate joins joinLUB β (Function.eval i) (measurable_pi_apply i)).symm.trans
      (congrArg (booleanScalarSupport joins joinLUB) (jointCoordinate_eq Z i))
  cases isEmpty_or_nonempty ι with
  | inl hempty =>
    have hEmpty : (⋃ i, E i) = ∅ := by ext x; simp
    simpa only [hEmpty, iSup_of_empty] using β.map_empty
  | inr hnonempty =>
    obtain ⟨e, hs⟩ := exists_surjective_nat ι
    have h : β.value (⋃ j, E (e j)) (MeasurableSet.iUnion fun j => hE (e j)) =
        ⨆ j, booleanScalarSupport joins joinLUB (Z (e j)) :=
      (β.map_iUnion (E ∘ e) (fun j => hE (e j))).trans (congrArg iSup (funext fun j => he (e j)))
    have hUnion : (⋃ j, E (e j)) = ⋃ i, E i := hs.iUnion_comp E
    have hSup : (⨆ j, booleanScalarSupport joins joinLUB (Z (e j))) =
        ⨆ i, booleanScalarSupport joins joinLUB (Z i) :=
      hs.iSup_comp (fun i => booleanScalarSupport joins joinLUB (Z i))
    exact (show β.value (⋃ i, E i) (MeasurableSet.iUnion hE) =
      β.value (⋃ j, E (e j)) (MeasurableSet.iUnion fun j => hE (e j)) from by
        congr 1
        exact hUnion.symm).trans (h.trans hSup)

/-- Equation (10.10). The Boolean value that the conditional law of the
supported ratio tuple assigns positive mass away from the zero tuple. -/
def singletonActiveExponentEvent {ι : Type*} [Countable ι] (a : X) (v : ι → X) : Iic (σ a) :=
  (supportConditionalLawIndicator ({a} : Set X) a (fun i => eventProjection (σ a) (v i))
    ({0} : Set (ι → ℝ))ᶜ (measurableSet_singleton _).compl).cut 0

private theorem singletonActiveExponentEvent_eq_probability {ι : Type*} [Countable ι]
    (a : X) (v : ι → X) :
    let Z := fun i => supportRatio a (eventProjection (σ a) (v i))
    singletonActiveExponentEvent a v =
      (booleanEventProbability ν[a] (conditionalScaleSupportMeasure_finite a) H[a]
        (supportRatioAlgebra_countablyClosed {a} a) (⨆ i, booleanScalarSupport joins joinLUB (Z i))).cut 0 := by
  intro Z
  unfold singletonActiveExponentEvent supportConditionalLawIndicator
  have hinput := jointBorel_nonzero Z
  change (booleanConditionalLawIndicator Z ν[a] (conditionalScaleSupportMeasure_finite a) H[a]
    (supportRatioAlgebra_countablyClosed {a} a) ({0} : Set (ι → ℝ))ᶜ
    (measurableSet_singleton _).compl).cut 0 = _
  congr 1
  unfold booleanConditionalLawIndicator booleanConditionalLaw booleanEventProbability
  apply conditionalExpectation_eq_of_input_eq
  exact (booleanScalarIndicator_coordinate (intrinsicJointBorel joins joinLUB Z) _ _).symm.trans
    (congrArg (booleanScalarIndicator joins joinLUB) hinput)

/-- The active event is the least event of the original exponent algebra
containing the supports of all the projected coordinates. -/
theorem singletonActiveExponentEvent_isLeast {ι : Type*} [Countable ι] (a : X) (v : ι → X) :
    IsLeast {c : Iic (σ a) | c ∈ H[a] ∧ ∀ i, σ (eventProjection (σ a) (v i)) ≤ c.1}
      (singletonActiveExponentEvent a v) := by
  let Z := fun i => supportRatio a (eventProjection (σ a) (v i))
  have hZ (i : ι) : (booleanScalarSupport joins joinLUB (Z i)).1 =
      σ (eventProjection (σ a) (v i)) :=
    (supportRatio_spec a _ ((support_eventProjection _ _).trans_le inf_le_left)).1
  have hsets : {c : Iic (σ a) | c ∈ H[a] ∧ ∀ i, σ (eventProjection (σ a) (v i)) ≤ c.1} =
      {c : Iic (σ a) | c ∈ H[a] ∧ (⨆ i, booleanScalarSupport joins joinLUB (Z i)) ≤ c} := by
    ext c
    simp only [mem_setOf_eq, iSup_le_iff, ← hZ]
    rfl
  rw [singletonActiveExponentEvent_eq_probability, hsets]
  exact booleanEventProbability_support_isLeast ν[a] (conditionalScaleSupportMeasure_finite a)
    H[a] (supportRatioAlgebra_countablyClosed {a} a) _

variable {L : LanguageParameters} (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)
  {n : ℕ} {Γ : Context (nakanoSignature L) n}

local notation "M" => originalBallStructure (m := μ) L hp
local notation "P" => (M).toPrestructure
local notation "Names[" A "]" => LiftedSubsetNames M A
local notation "param[" A "]" => liftedSubsetParameter M A
local notation "tp[" A "](" v ")" => CompleteTypeSpace.realizedType P (param[A]) v
local notation "Global" => OverModel P Γ
local notation "restrict[" A "]" => parameterRestriction (domain := Γ) (param[A]) P (fun _ x => x)
local notation "Θ" => cutModular (m := μ) (p := p)
local notation "bound" => cutModular_toReal_le_modularBound (m := μ) L hp
local notation "diffBound" => abs_cutModular_toReal_sub_le_on_ball (m := μ) L hp
local notation "dcl[" A "]" => realDefinableClosure («Θ» := Θ) (hbound := bound) (hdiff := diffBound) A
local notation "F[" a "," v "]" => fullTermSliceParameters hp A[a] v
local notation "active[" a "," v "]" => singletonActiveExponentEvent a (fun i => (v i).1)
local notation "Levels" => {t : ℚ // 0 < (t : ℝ) ∧ (t : ℝ) < 1}
local notation "TermIndex" => (Σ r : BallRadius, Term (nakanoSignature L) Γ r) × Levels

variable {K : CompactNakanoRange} (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
  (hM : (atomlessCompactRangeTheory L K).Models (originalBallStructure (m := μ) L hp).toPrestructure)
  (hfull : (booleanScalarEvaluation (fun f : ℕ → C => ⨆ j, f j) (fun _ => isLUB_iSup)
    p.scalar).value K.values K.compact.measurableSet = ⊤)
  {κ : Cardinal.{u}} (hsat : IsSaturated (originalBallStructure (m := μ) L hp).toPrestructure κ)
  (hκ : Cardinal.aleph0 < κ) (hhom : IsStronglyHomogeneous (originalBallStructure (m := μ) L hp) κ)

local notation "β[" a "]" => positiveGeneratorExponentCoordinate a K.compact.measurableSet hfull
local notation "Law[" a "]" =>
  booleanExponentDistribution joins joinLUB μ (BooleanNakanoSpace.scalar a) p.scalar K.values

include hfull in
/-- A Borel representative of the active event exists on the exponent value space. -/
theorem exists_singletonActiveExponentRegion {ι : Type*} [Countable ι] (a : X) (v : ι → X) :
    ∃ E : Set K.values, ∃ hE : MeasurableSet E, (β[a]).value E hE = singletonActiveExponentEvent a v :=
  (mem_supportRatioAlgebra_singleton_iff_exponentEvent a K.compact.measurableSet hfull _).mp
    (singletonActiveExponentEvent_isLeast a v).1.1

include hfull in
/-- Borel representatives of the active event agree almost everywhere for
the weighted exponent law. -/
theorem singletonActiveExponentRegion_ae_unique {ι : Type*} [Countable ι] (a : X) (v : ι → X)
    {E U : Set K.values} (hE : MeasurableSet E) (hU : MeasurableSet U)
    (he : (β[a]).value E hE = singletonActiveExponentEvent a v)
    (hu : (β[a]).value U hU = singletonActiveExponentEvent a v) :
    E =ᵐ[Law[a]] U := by
  apply (MeasureAlgebra.ofSet_eq_iff Law[a] hE hU).mp
  apply (positiveGeneratorExponentOrderIso a K.compact.measurableSet hfull).injective
  apply Subtype.ext
  rw [positiveGeneratorExponentOrderIso_ofSet, positiveGeneratorExponentOrderIso_ofSet, he, hu]

include hK hM hfull hsat hκ hhom

/-- The active event is the join of the supports of the coordinate slices. -/
theorem singletonActiveExponentEvent_eq_coordinateSliceSupport {ι : Type*} [Countable ι]
    (a : X) (ha : 0 ≤ a) (v : ι → X) :
    (singletonActiveExponentEvent a v).1 = coordinateSliceSupport ({a} : Set X) v := by
  have hsmall := singletonBallParameters_small hp hκ a
  have hamem := mem_realDefinableClosure_singleton hp hsat hκ hhom a
  have hcover (i : ι) : σ (eventProjection (parameterSupport (realBallParameters A[a])) (v i)) ≤ σ a := by
    rw [parameterSupport_singletonBallParameters]
    exact (support_eventProjection (σ a) (v i)).trans_le inf_le_left
  obtain ⟨d, hd, hleast⟩ := coordinateSliceSupport_isLeast hp hK hM hfull hsat hhom hκ
    (B := A[a]) hsmall v a ha hamem hcover
  have hsingle : parameterSupport ({a} : Set X) = σ a := by
    simpa only [realBallParameters_ballParametersOfVectors]
      using parameterSupport_singletonBallParameters a
  have he := (singletonActiveExponentEvent_isLeast a v).unique (by
    simpa only [realBallParameters_ballParametersOfVectors, hsingle] using hleast)
  exact (congrArg Subtype.val he).trans (by
    simpa only [realBallParameters_ballParametersOfVectors] using hd)

set_option maxHeartbeats 1100000 in
/-- The full term slices have the same joined support as the coordinate
slices, because every projected term stays on the active event. -/
theorem singletonActiveExponentEvent_eq_fullTermSliceSupport (a : X) (ha : 0 ≤ a)
    (v : (P).Assignment Γ) :
    (active[a,v]).1 = parameterSupport (realBallParameters F[a,v]) := by
  let d := active[a,v]
  have hleast := (singletonActiveExponentEvent_isLeast a (fun i => (v i).1)).1
  rw [fullTermSliceParameters, realBallParameters_ballParametersOfVectors]
  apply le_antisymm
  · rw [singletonActiveExponentEvent_eq_coordinateSliceSupport hp hK hM hfull hsat hκ hhom a ha]
    apply iSup_le
    intro i
    apply iSup_le
    intro t
    let j : TermIndex := (⟨Γ i, .variable (.ofIndex i)⟩, t)
    have hmem : fullTermSlice hp A[a] v j ∈ range (fullTermSlice hp A[a] v) := mem_range_self j
    have hs := support_le_parameterSupport hmem
    simpa only [fullTermSlice, realBallParameters_ballParametersOfVectors,
      j, Term.realize] using hs
  · apply iSup_le
    rintro ⟨_, j, rfl⟩
    obtain ⟨⟨r, τ⟩, t⟩ := j
    let f := (τ.realize P v).1
    let u (i : Fin n) := projectBall (σ a) (v i)
    have hfix : (fun i => projectBall d.1 (u i)) = u := by
      funext i
      exact Subtype.ext ((eventProjection_eq_self_iff _ _).mpr (hleast.2 i))
    have hproj : eventProjection (σ a) f = (τ.realize P u).1 :=
      eventProjection_realize hp τ (σ a) v
    have hsupp : σ (eventProjection (σ a) f) ≤ d.1 := by
      rw [hproj, ← eventProjection_eq_self_iff, eventProjection_realize hp τ, hfix]
    have ha' : σ (eventProjection (parameterSupport (realBallParameters A[a])) f) ≤ σ a := by
      rw [parameterSupport_singletonBallParameters]
      exact hsupp.trans d.2
    have hcut : (⟨d.1, d.2⟩ : Iic (σ a)) ∈ supportRatioAlgebra (realBallParameters A[a]) a := by
      simpa only [realBallParameters_ballParametersOfVectors] using hleast.1
    change σ (conditionalSlice (realBallParameters A[a]) f (t.1 : ℝ) t.2.1 t.2.2) ≤ d.1
    rw [conditionalSlice_eq_at_definableAnchor hp A[a] hK hM hfull hsat hhom hκ
      (singletonBallParameters_small hp hκ a) a f ha
      (mem_realDefinableClosure_singleton hp hsat hκ hhom a) ha']
    apply conditionalSliceAtAnchor_support_le_conditioningEvent _ _ _ ha' d.2 hcut
    rwa [parameterSupport_singletonBallParameters]

set_option maxHeartbeats 1200000 in
/-- The full real slice base over a positive singleton is generated by
its component on the active exponent event. -/
theorem realDefinableClosure_fullTermSlices_eq_activeComponent (a : X) (ha : 0 ≤ a)
    (v : (P).Assignment Γ) :
    dcl[F[a,v]] = dcl[A[eventProjection (active[a,v]).1 a]] := by
  let S := F[a,v]
  have hA := singletonBallParameters_small hp hκ a
  have hS : Cardinal.mk (Σ r, Names[S] r) < κ :=
    (Cardinal.mk_le_aleph0_iff.mpr (countable_fullTermSliceNames hp A[a] v)).trans_lt hκ
  have hSD := fullTermSliceParameters_subset_definableClosure hp hK hM hfull hsat hκ hhom hA v
  have hVD : dcl[S] ⊆ dcl[A[a]] := by
    rintro _ ⟨⟨r, x⟩, rfl⟩
    exact ⟨⟨r, ⟨x.1, definableClosure_mono_of_subset_definableClosure M hSD r x.2⟩⟩, rfl⟩
  have hclosed : dcl[namesOf[dcl[S]]] = dcl[S] := by
    rw [ballParametersOfVectors_realDefinableClosure_eq hp hsat hκ hhom hS]
    exact congrArg realBallParameters (funext (definableClosure_idempotent M S))
  obtain ⟨e, he⟩ := (singletonExponentEventBasesOrderIso hp hK hM hfull hsat hκ hhom a ha).surjective
    ⟨dcl[S], hVD, hclosed⟩
  have heq : dcl[A[eventProjection e.1.1 a]] = dcl[S] := congrArg Subtype.val he
  have hs := (parameterSupport_realDefinableClosure hp S hK hM hsat hhom hκ hS).1
  have hs' := (parameterSupport_realDefinableClosure hp A[eventProjection e.1.1 a]
    hK hM hsat hhom hκ (singletonBallParameters_small hp hκ _)).1
  rw [heq, parameterSupport_singletonBallParameters] at hs'
  have hevent : e.1.1 = (active[a,v]).1 := calc
    e.1.1 = σ (eventProjection e.1.1 a) :=
      ((support_eventProjection e.1.1 a).trans (inf_eq_left.mpr e.1.2)).symm
    _ = parameterSupport (realBallParameters S) := hs'.symm.trans hs
    _ = _ := (singletonActiveExponentEvent_eq_fullTermSliceSupport hp hK hM hfull hsat hκ hhom a ha v).symm
  change dcl[S] = dcl[A[eventProjection (active[a,v]).1 a]]
  rw [← hevent, heq]

/-- The equality of real bases in Proposition 10.11, for any Borel
representative of the active region. -/
theorem realDefinableClosure_fullTermSlices_eq_activeRegion (a : X) (ha : 0 ≤ a)
    (v : (P).Assignment Γ) (E : Set K.values) (hE : MeasurableSet E)
    (hactive : (β[a]).value E hE = active[a,v]) :
    dcl[F[a,v]] = dcl[A[eventProjection ((β[a]).value E hE).1 a]] := by
  rw [hactive]
  exact realDefinableClosure_fullTermSlices_eq_activeComponent hp hK hM hfull hsat hκ hhom a ha v

set_option maxHeartbeats 1000000 in
/-- The type over the singleton's definable closure is nondividing over
an exponent component exactly when that region contains the active region
modulo the weighted exponent law. -/
theorem realizedType_doesNotDivide_over_exponentRegion_iff (a : X) (ha : 0 ≤ a)
    (hD : Cardinal.mk (Σ r, Names[definableClosure M A[a]] r) < κ)
    (v : (P).Assignment Γ) (E U : Set K.values) (hE : MeasurableSet E) (hU : MeasurableSet U)
    (hactive : (β[a]).value E hE = active[a,v]) :
    DoesNotDivideOverInExtensions
      (param[namesOf[dcl[A[eventProjection ((β[a]).value U hU).1 a]]]])
      (tp[definableClosure M A[a]](v)) ↔ Law[a] (E \ U) = 0 := by
  let b := eventProjection ((β[a]).value U hU).1 a
  let T := positiveSingletonExponentBasesOrderIso hp hK hM hfull hsat hκ hhom a ha
  have hTU : (T (MeasureAlgebra.ofSet Law[a] U hU)).1 = dcl[A[b]] :=
    positiveSingletonExponentBasesOrderIso_ofSet hp hK hM hfull hsat hκ hhom a ha U hU
  have hTE : (T (MeasureAlgebra.ofSet Law[a] E hE)).1 = dcl[F[a,v]] :=
    (positiveSingletonExponentBasesOrderIso_ofSet hp hK hM hfull hsat hκ hhom a ha E hE).trans
      (realDefinableClosure_fullTermSlices_eq_activeRegion hp hK hM hfull hsat hκ hhom a ha v E hE hactive).symm
  have hb : dcl[A[b]] ⊆ dcl[A[a]] := hTU ▸ (T (MeasureAlgebra.ofSet Law[a] U hU)).2.1
  rw [realizedType_doesNotDivide_over_realSet_iff_sliceClosure_subset hp hK hM hfull hsat hκ hhom
    (singletonBallParameters_small hp hκ a) hD _ hb v,
    ballParametersOfVectors_realDefinableClosure_eq hp hsat hκ hhom (singletonBallParameters_small hp hκ b)]
  have hclosed : dcl[definableClosure M A[b]] = dcl[A[b]] :=
    congrArg realBallParameters (funext (definableClosure_idempotent M A[b]))
  rw [hclosed, ← hTU, ← hTE]
  change T (MeasureAlgebra.ofSet Law[a] E hE) ≤ T (MeasureAlgebra.ofSet Law[a] U hU) ↔ _
  rw [T.le_iff_le, MeasureAlgebra.ofSet_le_iff]
  change (∀ᵐ q ∂Law[a], q ∈ E → q ∈ U) ↔ Law[a] (E \ U) = 0
  rw [ae_iff, show {q | ¬ (q ∈ E → q ∈ U)} = E \ U by ext q; simp]

set_option maxHeartbeats 1000000 in
/-- A real automorphism fixes the global nondividing type precisely when
it fixes the component of its anchor on the active region. -/
theorem isRealCanonicalBase_activeExponentComponent (a : X) (ha : 0 ≤ a)
    (hD : Cardinal.mk (Σ r, Names[definableClosure M A[a]] r) < κ)
    (v : (P).Assignment Γ) (q : Global) (hq : restrict[A[a]] q = tp[A[a]](v))
    (hnq : HasNondividingRestrictions hp A[a] κ q) :
    IsRealCanonicalBase hp q ({eventProjection (active[a,v]).1 a} : Set X) := by
  let b := eventProjection (active[a,v]).1 a
  let S := F[a,v]
  have hS : Cardinal.mk (Σ r, Names[S] r) < κ :=
    (Cardinal.mk_le_aleph0_iff.mpr (countable_fullTermSliceNames hp A[a] v)).trans_lt hκ
  have hA := singletonBallParameters_small hp hκ a
  have hB := singletonBallParameters_small hp hκ b
  have hs := realDefinableClosure_fullTermSlices_eq_activeComponent hp hK hM hfull hsat hκ hhom a ha v
  have hd : definableClosure M S = definableClosure M A[b] :=
    (ballParametersOfVectors_realDefinableClosure_eq hp hsat hκ hhom hS).symm.trans
      ((congrArg ballParametersOfVectors hs).trans
        (ballParametersOfVectors_realDefinableClosure_eq hp hsat hκ hhom hB))
  have hc := (realCanonicalBases_fullTerm_and_rationalLinear hp hK hM hfull hsat hκ hhom
    hA hD v q hq hnq).1
  have hc' : IsRealCanonicalBase hp q (realBallParameters S) := by
    simpa only [S, fullTermSliceParameters, realBallParameters_ballParametersOfVectors] using hc
  have hb : IsRealCanonicalBase hp q (realBallParameters A[b]) := by
    apply (isRealCanonicalBase_realBallParameters_iff hp q _).mpr
    intro g
    refine ((isRealCanonicalBase_realBallParameters_iff hp q S).mp hc' g).trans ⟨?_, ?_⟩
    · intro hg r x hx
      have h := subset_definableClosure M A[b] r hx
      rw [← hd] at h
      exact g.fixed_of_mem_definableClosure hg h
    · intro hg r x hx
      have h := subset_definableClosure M S r hx
      rw [hd] at h
      exact g.fixed_of_mem_definableClosure hg h
  simpa only [realBallParameters_ballParametersOfVectors] using hb

set_option maxHeartbeats 1050000 in
/-- The anchor component on any Borel representative of the active
region is interdefinable with all the imaginary canonical parameters. -/
theorem activeExponentComponent_interdefinable_with_canonicalParameters (a : X) (ha : 0 ≤ a)
    (hD : Cardinal.mk (Σ r, Names[definableClosure M A[a]] r) < κ)
    (v : (P).Assignment Γ) (q : Global) (hq : restrict[A[a]] q = tp[A[a]](v))
    (hnq : HasNondividingRestrictions hp A[a] κ q)
    (hSchemas : Cardinal.lift.{u} (Cardinal.mk (FormulaSchema Γ)) < κ)
    (E : Set K.values) (hE : MeasurableSet E) (hactive : (β[a]).value E hE = active[a,v]) :
    ∃ R : CanonicalBaseRepresentation q,
      let V := expandStructure R.schema M R.distances R.approximates
      definableClosure V (sortedParameterImage («M» := M) (N := V) Sum.inl (fun _ x => x)
        A[eventProjection ((β[a]).value E hE).1 a]) = definableClosure V R.canonicalParameterFamily := by
  rw [hactive]
  let b := eventProjection (active[a,v]).1 a
  letI : Countable (Σ r, Names[A[b]] r) :=
    countable_liftedNames_ballParametersOfVectors hp {b} (Set.countable_singleton b)
  have hc := isRealCanonicalBase_activeExponentComponent hp hK hM hfull hsat hκ hhom a ha hD v q hq hnq
  have hc' : IsRealCanonicalBase hp q (realBallParameters A[b]) := by
    simpa only [realBallParameters_ballParametersOfVectors] using hc
  exact exists_canonicalBaseRepresentation_eq_realStabilizerClosure hp hM hsat hκ hhom q A[b] hSchemas
    ((isRealCanonicalBase_realBallParameters_iff hp q A[b]).mp hc')

end
end NakanoLattices.BooleanNakanoSpace
