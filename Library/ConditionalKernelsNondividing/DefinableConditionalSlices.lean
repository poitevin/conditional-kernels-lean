import ConditionalKernelsNondividing.ConditionalSlices
import ConditionalKernelsNondividing.ConditionalSliceTransport
import ConditionalKernelsNondividing.ProjectiveClosurePreservation
import ConditionalKernelsNondividing.ProjectiveDefinableMultiples

/-! Definability and definable covering anchors for conditional slices. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter GurarijBanachLattice MeasureTheory Nakano.Analysis
  Nakano.ContinuousLogic Set

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}

local instance : RealBanachLattice (p.Space μ) where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

local instance (a : p.Space μ) : IsFiniteMeasure (anchorMeasure μ p a.1) :=
  isFiniteMeasure_anchorMeasure a.property

variable {parameters : LanguageParameters} (hp : parameters.Compatible p)
  (A : ∀ r : BallRadius, Set (ClosedBall (p.Space μ) r))

local notation "Model" => standardNakanoStructure parameters p μ hp
set_option quotPrecheck false in
local notation "vectors(" S ")" => (fun i : Σ r, S r => i.2.1.1)

namespace RealLevel

/-- The anchored slice is definable in each ball containing it. Its ratio
is the quantile, so bounded projective multiples approximate it in norm. -/
theorem anchoredConditionalSlice_mem_definableClosure
    {κ : Cardinal.{v}} (hsat : IsSaturated (Structure.toPrestructure Model) κ)
    (hhom : IsStronglyHomogeneous Model κ) (hinfinite : Cardinal.aleph0 ≤ κ)
    (hsmall : Cardinal.mk (Σ r, LiftedSubsetNames Model A r) < κ)
    (t : QuantileLevel) (a u : p.Space μ) (ha : 0 ≤ a)
    (haS : a ∈ ClosedBanachSublattice.generated (range vectors(A)))
    {s : BallRadius} (hnorm : ‖anchoredConditionalSlice vectors(A) t a u ha‖ ≤ (s : ℕ)) :
    (⟨anchoredConditionalSlice vectors(A) t a u ha, hnorm⟩ : ClosedBall (p.Space μ) s) ∈
      definableClosure Model A s := by
  let f := anchoredConditionalSlice vectors(A) t a u ha
  let g := anchoredQuantile vectors(A) t a u
  have hband : f ∈ principalBand a := anchoredConditionalSlice_mem_principalBand vectors(A) t a u ha
  have hratio : g =ᵐ[anchorMeasure μ p a.1] fun ω => f.1 ω / a.1 ω :=
    (ae_anchoredConditionalSlice_ratio vectors(A) t a u ha).symm
  have hlim := (mem_closure_boundedAnchorMultiples_iff
    (sliceConditioning_le_ambient vectors(A) a) (ae_nonneg_of_nakano_nonneg ha)).mpr
    ⟨hband, g, measurable_anchoredQuantile vectors(A) t a u, hratio⟩
  apply mem_definableClosure_of_mem_closure_projectiveSpan hp hsat hhom hinfinite A hsmall
  refine closure_mono ?_ hlim
  exact fun x hx => Submodule.subset_span (show x ∈ boundedProjectiveMultiples vectors(A) from ⟨a, ha, haS, hx⟩)

/-- The conditional slice belongs to real definable closure over its parameters. -/
theorem conditionalSlice_mem_definableClosure
    {κ : Cardinal.{v}} (hsat : IsSaturated (Structure.toPrestructure Model) κ)
    (hhom : IsStronglyHomogeneous Model κ) (hinfinite : Cardinal.aleph0 ≤ κ)
    (hsmall : Cardinal.mk (Σ r, LiftedSubsetNames Model A r) < κ)
    (t : QuantileLevel) (f : p.Space μ) {s : BallRadius}
    (hnorm : ‖conditionalSlice vectors(A) t f‖ ≤ (s : ℕ)) :
    (⟨conditionalSlice vectors(A) t f, hnorm⟩ : ClosedBall (p.Space μ) s) ∈ definableClosure Model A s := by
  let cover := exists_coveringAnchor_parameterBandPart vectors(A) f
  exact anchoredConditionalSlice_mem_definableClosure hp A hsat hhom hinfinite hsmall t cover.choose _
    cover.choose_spec.2.1 cover.choose_spec.1 hnorm

set_option maxHeartbeats 800000 in
/-- Any nonnegative definable covering anchor computes the same slice
in an atomless strictly localizable model with uniform quantifier elimination. -/
theorem conditionalSlice_eq_of_definableCoveringAnchor
    {interval : WeightedDefect.ExponentInterval} (localization : Axioms2.StrictLocalization μ)
    (hμ : IsAtomlessMeasure μ) (hinterval : interval.Contains p)
    (hessential : p.HasEssentialRange μ (Icc interval.lower interval.upper))
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (t : QuantileLevel) (f : p.Space μ) {r : BallRadius} (a : ClosedBall (p.Space μ) r)
    (ha : 0 ≤ a.1) (haD : a ∈ definableClosure Model A r)
    (hf : parameterBandPart (ClosedBanachSublattice.generated (range vectors(A)) : Set (p.Space μ)) f ∈
      principalBand a.1) :
    conditionalSlice vectors(A) t f = anchoredConditionalSlice vectors(A) t a.1
      (parameterBandPart (ClosedBanachSublattice.generated (range vectors(A)) : Set (p.Space μ)) f) ha := by
  let u := parameterBandPart (ClosedBanachSublattice.generated (range vectors(A)) : Set (p.Space μ)) f
  let D := definableClosure Model A
  have hsub : range vectors(A) ⊆ range vectors(D) := by
    rintro _ ⟨⟨s, x, hx⟩, rfl⟩
    exact ⟨⟨s, x, subset_definableClosure Model A s hx⟩, rfl⟩
  obtain ⟨b, hbS, hb, hbu⟩ := exists_coveringAnchor_parameterBandPart vectors(A) f
  have hbD : b ∈ ClosedBanachSublattice.generated (range vectors(D)) :=
    ClosedBanachSublattice.generated_minimal _ (hsub.trans (ClosedBanachSublattice.subset_generated _)) hbS
  have haS : a.1 ∈ ClosedBanachSublattice.generated (range vectors(D)) :=
    ClosedBanachSublattice.subset_generated _ ⟨⟨r, a, haD⟩, rfl⟩
  have hclosure (x : p.Space μ) (hx : 0 ≤ x) :
      anchoredConditionalSlice vectors(D) t x u hx = anchoredConditionalSlice vectors(A) t x u hx :=
    anchoredConditionalSlice_eq_of_conditioningWithNullSets_eq vectors(D) vectors(A) t x u hx
      (conditioningWithNullSets_parameterConditioning_definableClosure_eq_of_strictLocalization
        hp hμ hinterval hessential hqe A localization x hx)
  calc
    _ = anchoredConditionalSlice vectors(A) t b u hb :=
      conditionalSlice_eq_anchoredConditionalSlice vectors(A) t b f hb hbS hbu
    _ = anchoredConditionalSlice vectors(D) t b u hb := (hclosure b hb).symm
    _ = anchoredConditionalSlice vectors(D) t a.1 u ha :=
      anchoredConditionalSlice_eq_of_coveringAnchors vectors(D) t b a.1 u hb ha hbD haS hbu hf
    _ = _ := hclosure a.1 ha

/-- Adjoining real definable closure preserves the conditional slice. -/
theorem conditionalSlice_definableClosure_eq
    {interval : WeightedDefect.ExponentInterval} (localization : Axioms2.StrictLocalization μ)
    (hμ : IsAtomlessMeasure μ) (hinterval : interval.Contains p)
    (hessential : p.HasEssentialRange μ (Icc interval.lower interval.upper))
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (t : QuantileLevel) (f : p.Space μ) :
    conditionalSlice vectors(definableClosure Model A) t f = conditionalSlice vectors(A) t f := by
  let D := definableClosure Model A
  let S := (ClosedBanachSublattice.generated (range vectors(A)) : Set (p.Space μ))
  let T := (ClosedBanachSublattice.generated (range vectors(D)) : Set (p.Space μ))
  have hband : latticeDisjointComplement (latticeDisjointComplement T) =
      latticeDisjointComplement (latticeDisjointComplement S) :=
    parameterBand_definableClosure_eq_of_strictLocalization hp hμ hinterval hessential hqe A localization
  have hdisjoint : latticeDisjointComplement T = latticeDisjointComplement S := by
    simpa only [latticeDisjointComplement_triple] using congrArg latticeDisjointComplement hband
  have hpart : parameterBandPart T f = parameterBandPart S f := by
    apply parameterBand_part_unique (S := S) (hband ▸ parameterBandPart_mem T f) (parameterBandPart_mem S f)
    · exact hdisjoint ▸ parameterBandResidual_mem T f
    · exact parameterBandResidual_mem S f
  obtain ⟨a, haS, ha, hcover⟩ := exists_coveringAnchor_parameterBandPart vectors(A) f
  have hsub : range vectors(A) ⊆ range vectors(D) := by
    rintro _ ⟨⟨r, x, hx⟩, rfl⟩
    exact ⟨⟨r, x, subset_definableClosure Model A r hx⟩, rfl⟩
  have haT : a ∈ T := ClosedBanachSublattice.generated_minimal _
    (hsub.trans (ClosedBanachSublattice.subset_generated _)) haS
  have hcoverT : parameterBandPart T f ∈ principalBand a := hpart.symm ▸ hcover
  rw [conditionalSlice_eq_anchoredConditionalSlice vectors(D) t a f ha haT hcoverT,
    conditionalSlice_eq_anchoredConditionalSlice vectors(A) t a f ha haS hcover]
  change anchoredConditionalSlice vectors(D) t a (parameterBandPart T f) ha =
    anchoredConditionalSlice vectors(A) t a (parameterBandPart S f) ha
  rw [hpart]
  exact anchoredConditionalSlice_eq_of_conditioningWithNullSets_eq vectors(D) vectors(A) t a
    (parameterBandPart S f) ha
    (conditioningWithNullSets_parameterConditioning_definableClosure_eq_of_strictLocalization
      hp hμ hinterval hessential hqe A localization a ha)

/-- Automorphisms carry conditional slices to the slices over the image parameter set. -/
theorem isomorphism_map_conditionalSlice
    (σ : Isomorphism (Structure.toPrestructure Model) (Structure.toPrestructure Model))
    (t : QuantileLevel) (f : p.Space μ) :
    let J := latticeIsometryOfStandardNakanoEmbedding (p := p) (q := p) (μ := μ) (ν := μ) σ.toEmbedding
    let B := fun r => σ r '' A r
    J (conditionalSlice vectors(A) t f) = conditionalSlice vectors(B) t (J f) := by
  dsimp only
  let J := latticeIsometryOfStandardNakanoEmbedding (p := p) (q := p) (μ := μ) (ν := μ) σ.toEmbedding
  let B := fun r => σ r '' A r
  have hJ (r : BallRadius) (x : ClosedBall (p.Space μ) r) : J x.1 = (σ r x).1 :=
    latticeIsometryOfStandardNakanoEmbedding_apply_ball (q := p) (ν := μ) σ.toEmbedding r x
  have hnames : range (J ∘ vectors(A)) = range vectors(B) := by
    ext w
    constructor
    · rintro ⟨⟨r, x, hx⟩, rfl⟩
      exact ⟨⟨r, σ r x, ⟨x, hx, rfl⟩⟩, (hJ r x).symm⟩
    · rintro ⟨⟨r, y, ⟨x, hx, rfl⟩⟩, rfl⟩
      exact ⟨⟨r, x, hx⟩, hJ r x⟩
  exact (map_conditionalSlice vectors(A) J
    (modular_latticeIsometryOfStandardNakanoEmbedding (q := p) (ν := μ) σ.toEmbedding) t f).trans
    (conditionalSlice_eq_of_range_eq (J ∘ vectors(A)) vectors(B) hnames t (J f))

set_option maxHeartbeats 800000 in
/-- Two realizations of the same scalar type over a small base have equal slices. -/
theorem conditionalSlice_eq_of_singleton_type_eq
    {κ : Cardinal.{v}} (hsat : IsSaturated (Structure.toPrestructure Model) κ)
    (hhom : IsStronglyHomogeneous Model κ) (hinfinite : Cardinal.aleph0 ≤ κ)
    (hsmall : Cardinal.mk (Σ s, LiftedSubsetNames Model A s) < κ)
    (t : QuantileLevel) {r : BallRadius} (f g : ClosedBall (p.Space μ) r)
    (htype : CompleteTypeSpace.realizedType (Structure.toPrestructure Model) (liftedSubsetParameter Model A)
        ((Model).toPrestructure.singletonAssignment r f) =
      CompleteTypeSpace.realizedType (Structure.toPrestructure Model) (liftedSubsetParameter Model A)
        ((Model).toPrestructure.singletonAssignment r g)) :
    conditionalSlice vectors(A) t f.1 = conditionalSlice vectors(A) t g.1 := by
  let Γ : Context (nakanoSignature parameters) 1 := Context.singleton r
  let param := liftedSubsetParameter Model A
  let u := (Model).toPrestructure.singletonAssignment r f
  let v := (Model).toPrestructure.singletonAssignment r g
  have hprofile : realizedCompleteTypeProfile (Model).toPrestructure param u =
      realizedCompleteTypeProfile (Model).toPrestructure param v := congrArg Subtype.val htype
  obtain ⟨σ, hσ⟩ := hhom (ExtendedParameters (LiftedSubsetNames Model A) Γ)
    (extendedParameters_small Γ hinfinite hsmall) (extendParameterInterpretation param u)
    (extendParameterInterpretation param v) (realizedCompleteTypeProfile_eq_iff.mp hprofile).extendParameters
  have hfix : σ.Fixes A := by
    intro s x hx
    exact hσ s (.inl (ULift.up ⟨x, hx⟩))
  have hmove : σ r f = g := hσ r (.inr (Context.Variable.ofIndex (0 : Fin 1)))
  let J := latticeIsometryOfStandardNakanoEmbedding (p := p) (q := p) (μ := μ) (ν := μ) σ.toEmbedding
  have hJ (s : BallRadius) (x : ClosedBall (p.Space μ) s) : J x.1 = (σ s x).1 :=
    latticeIsometryOfStandardNakanoEmbedding_apply_ball (q := p) (ν := μ) σ.toEmbedding s x
  have hparams : J ∘ vectors(A) = vectors(A) := by
    funext i
    exact (hJ i.1 i.2.1).trans (congrArg Subtype.val (hfix i.1 i.2.1 i.2.2))
  have hJf : J f.1 = g.1 := (hJ r f).trans (congrArg Subtype.val hmove)
  let s := conditionalSlice vectors(A) t f.1
  obtain ⟨k, hk⟩ := exists_ballRadius_ge ‖s‖
  have hdef := conditionalSlice_mem_definableClosure hp A hsat hhom hinfinite hsmall t f.1 hk
  have hJs : J s = s := (hJ k ⟨s, hk⟩).trans (congrArg Subtype.val (σ.fixed_of_mem_definableClosure hfix hdef))
  have htransport := map_conditionalSlice vectors(A) J
    (modular_latticeIsometryOfStandardNakanoEmbedding (q := p) (ν := μ) σ.toEmbedding) t f.1
  change J s = conditionalSlice (J ∘ vectors(A)) t (J f.1) at htransport
  rwa [hJs, hparams, hJf] at htransport

end RealLevel

/-- Rational API specializations of the real-level results. -/
theorem anchoredConditionalSlice_mem_definableClosure
    {κ : Cardinal.{v}} (hsat : IsSaturated (Structure.toPrestructure Model) κ)
    (hhom : IsStronglyHomogeneous Model κ) (hinfinite : Cardinal.aleph0 ≤ κ)
    (hsmall : Cardinal.mk (Σ r, LiftedSubsetNames Model A r) < κ)
    (t : QuantileLevel) (a u : p.Space μ) (ha : 0 ≤ a)
    (haS : a ∈ ClosedBanachSublattice.generated (range vectors(A)))
    {s : BallRadius} (hnorm : ‖anchoredConditionalSlice vectors(A) t a u ha‖ ≤ (s : ℕ)) :
    (⟨anchoredConditionalSlice vectors(A) t a u ha, hnorm⟩ : ClosedBall (p.Space μ) s) ∈
      definableClosure Model A s := by
  exact RealLevel.anchoredConditionalSlice_mem_definableClosure (hp := hp) (A := A) (κ := κ) (hsat := hsat) (hhom := hhom) (hinfinite := hinfinite) (hsmall := hsmall) (t := t.toReal) (a := a) (u := u) (ha := ha) (haS := haS) (s := s) (hnorm := hnorm)

theorem conditionalSlice_mem_definableClosure
    {κ : Cardinal.{v}} (hsat : IsSaturated (Structure.toPrestructure Model) κ)
    (hhom : IsStronglyHomogeneous Model κ) (hinfinite : Cardinal.aleph0 ≤ κ)
    (hsmall : Cardinal.mk (Σ r, LiftedSubsetNames Model A r) < κ)
    (t : QuantileLevel) (f : p.Space μ) {s : BallRadius}
    (hnorm : ‖conditionalSlice vectors(A) t f‖ ≤ (s : ℕ)) :
    (⟨conditionalSlice vectors(A) t f, hnorm⟩ : ClosedBall (p.Space μ) s) ∈ definableClosure Model A s := by
  exact RealLevel.conditionalSlice_mem_definableClosure (hp := hp) (A := A) (κ := κ) (hsat := hsat) (hhom := hhom) (hinfinite := hinfinite) (hsmall := hsmall) (t := t.toReal) (f := f) (s := s) (hnorm := hnorm)

theorem conditionalSlice_eq_of_definableCoveringAnchor
    {interval : WeightedDefect.ExponentInterval} (localization : Axioms2.StrictLocalization μ)
    (hμ : IsAtomlessMeasure μ) (hinterval : interval.Contains p)
    (hessential : p.HasEssentialRange μ (Icc interval.lower interval.upper))
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (t : QuantileLevel) (f : p.Space μ) {r : BallRadius} (a : ClosedBall (p.Space μ) r)
    (ha : 0 ≤ a.1) (haD : a ∈ definableClosure Model A r)
    (hf : parameterBandPart (ClosedBanachSublattice.generated (range vectors(A)) : Set (p.Space μ)) f ∈
      principalBand a.1) :
    conditionalSlice vectors(A) t f = anchoredConditionalSlice vectors(A) t a.1
      (parameterBandPart (ClosedBanachSublattice.generated (range vectors(A)) : Set (p.Space μ)) f) ha := by
  exact RealLevel.conditionalSlice_eq_of_definableCoveringAnchor (hp := hp) (A := A) (interval := interval) (localization := localization) (hμ := hμ) (hinterval := hinterval) (hessential := hessential) (hqe := hqe) (t := t.toReal) (f := f) (r := r) (a := a) (ha := ha) (haD := haD) (hf := hf)

theorem conditionalSlice_definableClosure_eq
    {interval : WeightedDefect.ExponentInterval} (localization : Axioms2.StrictLocalization μ)
    (hμ : IsAtomlessMeasure μ) (hinterval : interval.Contains p)
    (hessential : p.HasEssentialRange μ (Icc interval.lower interval.upper))
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (t : QuantileLevel) (f : p.Space μ) :
    conditionalSlice vectors(definableClosure Model A) t f = conditionalSlice vectors(A) t f := by
  exact RealLevel.conditionalSlice_definableClosure_eq (hp := hp) (A := A) (interval := interval) (localization := localization) (hμ := hμ) (hinterval := hinterval) (hessential := hessential) (hqe := hqe) (t := t.toReal) (f := f)

theorem isomorphism_map_conditionalSlice
    (σ : Isomorphism (Structure.toPrestructure Model) (Structure.toPrestructure Model))
    (t : QuantileLevel) (f : p.Space μ) :
    let J := latticeIsometryOfStandardNakanoEmbedding (p := p) (q := p) (μ := μ) (ν := μ) σ.toEmbedding
    let B := fun r => σ r '' A r
    J (conditionalSlice vectors(A) t f) = conditionalSlice vectors(B) t (J f) := by
  exact RealLevel.isomorphism_map_conditionalSlice (hp := hp) (A := A) (σ := σ) (t := t.toReal) (f := f)

theorem conditionalSlice_eq_of_singleton_type_eq
    {κ : Cardinal.{v}} (hsat : IsSaturated (Structure.toPrestructure Model) κ)
    (hhom : IsStronglyHomogeneous Model κ) (hinfinite : Cardinal.aleph0 ≤ κ)
    (hsmall : Cardinal.mk (Σ s, LiftedSubsetNames Model A s) < κ)
    (t : QuantileLevel) {r : BallRadius} (f g : ClosedBall (p.Space μ) r)
    (htype : CompleteTypeSpace.realizedType (Structure.toPrestructure Model) (liftedSubsetParameter Model A)
        ((Model).toPrestructure.singletonAssignment r f) =
      CompleteTypeSpace.realizedType (Structure.toPrestructure Model) (liftedSubsetParameter Model A)
        ((Model).toPrestructure.singletonAssignment r g)) :
    conditionalSlice vectors(A) t f.1 = conditionalSlice vectors(A) t g.1 := by
  exact RealLevel.conditionalSlice_eq_of_singleton_type_eq (hp := hp) (A := A) (κ := κ) (hsat := hsat) (hhom := hhom) (hinfinite := hinfinite) (hsmall := hsmall) (t := t.toReal) (r := r) (f := f) (g := g) (htype := htype)

end ConditionalKernelsNondividing
