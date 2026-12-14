import ConditionalKernelsNondividing.AnchoredRelativeProductModel
import ConditionalKernelsNondividing.ConditioningAE
import ConditionalKernelsNondividing.DefinableSupport
import ConditionalKernelsNondividing.GeneratedKernelTypes
import ConditionalKernelsNondividing.SampledDefinableRatios

/-! Essential supports, bands and anchor conditioning after adjoining definable parameters. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter GurarijBanachLattice MeasureTheory Nakano.Analysis Nakano.ContinuousLogic Set

noncomputable section

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}

local instance : RealBanachLattice (p.Space μ) where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

private def supportedSublattice (s : Set Ω) (hs : MeasurableSet s) :
    ClosedBanachSublattice (p.Space μ) :=
  let J := splitNakanoIsometry (p := p) (μ := μ) univ MeasurableSet.univ
  let K := splitNakanoIsometry (p := p) (μ := μ) s hs
  { toClosedSubmodule :=
      { carrier := {f | J f = K f}
        zero_mem' := J.map_zero.trans K.map_zero.symm
        add_mem' := by
          intro f g hf hg
          change J f = K f at hf
          change J g = K g at hg
          change J (f + g) = K (f + g)
          rw [J.map_add, K.map_add, hf, hg]
        smul_mem' := by
          intro c f hf
          change J f = K f at hf
          change J (c • f) = K (c • f)
          rw [J.map_smul, K.map_smul, hf]
        isClosed' := isClosed_eq J.toLinearIsometry.continuous K.toLinearIsometry.continuous }
    latticeAbs_mem' := by
      intro f hf
      change J f = K f at hf
      change J |f| = K |f|
      rw [J.map_latticeAbs, K.map_latticeAbs, hf] }

/-- Any measurable support common to the generators also supports the
vectors of their closed sublattice. -/
theorem ae_vanishes_off_of_mem_generated (points : Set (p.Space μ)) {s : Set Ω}
    (hs : MeasurableSet s) (hpoints : ∀ g ∈ points, ∀ᵐ ω ∂μ, ω ∉ s → g.1 ω = 0)
    {f : p.Space μ} (hf : f ∈ ClosedBanachSublattice.generated points) :
    ∀ᵐ ω ∂μ, ω ∉ s → f.1 ω = 0 := by
  let S := supportedSublattice (p := p) (μ := μ) s hs
  have hS : points ⊆ (S : Set (p.Space μ)) := by
    intro g hg
    exact (splitNakanoIsometry_eq_iff s hs g).mpr (hpoints g hg)
  exact (splitNakanoIsometry_eq_iff s hs f).mp (ClosedBanachSublattice.generated_minimal S hS hf)

/-- Disjointness from the generators is equivalent to disjointness from
the closed sublattice they generate. -/
theorem latticeDisjointComplement_generated (points : Set (p.Space μ)) :
    latticeDisjointComplement (ClosedBanachSublattice.generated points : Set (p.Space μ)) =
      latticeDisjointComplement points := by
  apply Subset.antisymm
    (latticeDisjointComplement_antitone (ClosedBanachSublattice.subset_generated points))
  intro z hz f hf
  let s : Set Ω := {ω | z.1 ω = 0}
  have hs : MeasurableSet s := measurableSet_eq_fun z.1.measurable measurable_const
  have hv := ae_vanishes_off_of_mem_generated points hs (fun g hg => by
    filter_upwards [latticeDisjoint_iff_ae_eq_zero_or.mp (hz hg)] with ω hω hnot
    exact hω.resolve_left hnot) hf
  apply latticeDisjoint_iff_ae_eq_zero_or.mpr
  filter_upwards [hv] with ω hω
  by_cases hzω : z.1 ω = 0
  · exact Or.inl hzω
  · exact Or.inr (hω hzω)

/-- Members of the closed parameter lattice vanish off the essential
union of the parameter supports. -/
theorem ae_vanishes_off_essentialUnion_of_mem_generated {ι : Type*}
    (b : ι → p.Space μ) {s : Set Ω} (hs : MeasurableSet s)
    (hb : IsEssentialUnion μ (fun i => {ω | (b i).1 ω ≠ 0}) s)
    {f : p.Space μ} (hf : f ∈ ClosedBanachSublattice.generated (range b)) :
    ∀ᵐ ω ∂μ, ω ∉ s → f.1 ω = 0 := by
  apply ae_vanishes_off_of_mem_generated (range b) hs ?_ hf
  rintro g ⟨i, rfl⟩
  filter_upwards [hb.1 i] with ω hω hnot
  by_contra hne
  exact hnot (hω hne)

/-- In finite measure the essential support of any parameter family is
the positive support of some vector in the closed parameter lattice. -/
theorem exists_coveringAnchor_of_isEssentialUnion [IsFiniteMeasure μ] {ι : Type*}
    (b : ι → p.Space μ) {s : Set Ω} (hs : MeasurableSet s)
    (hb : IsEssentialUnion μ (fun i => {ω | (b i).1 ω ≠ 0}) s) :
    ∃ a ∈ ClosedBanachSublattice.generated (range b), 0 ≤ a ∧
      {ω | 0 < a.1 ω} =ᵐ[μ] s := by
  let S := ClosedBanachSublattice.generated (range b)
  obtain ⟨a, ha, ha₀, hu⟩ := exists_coveringAnchor_lattice S
  have hv := ae_vanishes_off_essentialUnion_of_mem_generated b hs hb ha
  refine ⟨a, ha, ha₀, EventuallyLE.antisymm ?_ ?_⟩
  · filter_upwards [hv] with ω hω hpos
    by_contra hnot
    exact hpos.ne' (hω hnot)
  · exact hb.2 _ fun i => hu.1 ⟨b i, ClosedBanachSublattice.subset_generated _ (mem_range_self i)⟩

variable {parameters : LanguageParameters} (hparameters : parameters.Compatible p)

local notation "M" => standardNakanoStructure parameters p μ hparameters

section Supports

variable (A : ∀ n : BallRadius, Set (ClosedBall (p.Space μ) n))

private theorem parameterBand_definableClosure_eq_of_mem_parameterBand
    (hD : ∀ (r : BallRadius) (x : ClosedBall (p.Space μ) r), x ∈ definableClosure M A r →
      let b : (Σ r, A r) → p.Space μ := fun i => i.2.1.1
      x.1 ∈ latticeDisjointComplement (latticeDisjointComplement
        (ClosedBanachSublattice.generated (range b) : Set (p.Space μ)))) :
    let b : (Σ r, A r) → p.Space μ := fun i => i.2.1.1
    let d : (Σ r, definableClosure M A r) → p.Space μ := fun i => i.2.1.1
    latticeDisjointComplement (latticeDisjointComplement
      (ClosedBanachSublattice.generated (range d) : Set (p.Space μ))) =
    latticeDisjointComplement (latticeDisjointComplement
      (ClosedBanachSublattice.generated (range b) : Set (p.Space μ))) := by
  dsimp only
  let b : (Σ r, A r) → p.Space μ := fun i => i.2.1.1
  let d : (Σ r, definableClosure M A r) → p.Space μ := fun i => i.2.1.1
  change latticeDisjointComplement (latticeDisjointComplement
      (ClosedBanachSublattice.generated (range d) : Set (p.Space μ))) =
    latticeDisjointComplement (latticeDisjointComplement
      (ClosedBanachSublattice.generated (range b) : Set (p.Space μ)))
  have hbd : range b ⊆ range d := by
    rintro _ ⟨⟨r, x, hx⟩, rfl⟩
    exact ⟨⟨r, x, subset_definableClosure M A r hx⟩, rfl⟩
  have hd : range d ⊆ latticeDisjointComplement (latticeDisjointComplement (range b)) := by
    rintro _ ⟨⟨r, x, hx⟩, rfl⟩
    rw [← latticeDisjointComplement_generated (range b)]
    exact hD r x hx
  rw [latticeDisjointComplement_generated, latticeDisjointComplement_generated]
  apply congrArg latticeDisjointComplement
  apply Subset.antisymm (latticeDisjointComplement_antitone hbd)
  simpa only [latticeDisjointComplement_triple] using latticeDisjointComplement_antitone hd

private theorem isEssentialUnion_support_definableClosure_of_vanishes_off {s : Set Ω}
    (hA : IsEssentialUnion μ (fun i : Σ r, A r => {ω | i.2.1.1.1 ω ≠ 0}) s)
    (hD : ∀ (r : BallRadius) (x : ClosedBall (p.Space μ) r), x ∈ definableClosure M A r →
      ∀ᵐ ω ∂μ, ω ∉ s → x.1.1 ω = 0) :
    IsEssentialUnion μ (fun i : Σ r, definableClosure M A r => {ω | i.2.1.1.1 ω ≠ 0}) s := by
  refine ⟨?_, fun w hw => hA.2 w fun ⟨r, x, hx⟩ => hw ⟨r, x, subset_definableClosure M A r hx⟩⟩
  rintro ⟨r, x, hx⟩
  filter_upwards [hD r x hx] with ω hω hne
  by_contra hnot
  exact hne (hω hnot)

end Supports

variable {interval : WeightedDefect.ExponentInterval}
  (hμ : IsAtomlessMeasure μ) (hinterval : interval.Contains p)
  (hessential : p.HasEssentialRange μ (Icc interval.lower interval.upper))
  (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
  (A : ∀ n : BallRadius, Set (ClosedBall (p.Space μ) n))

include hμ hinterval hessential hqe

/-- Adjoining definable closure preserves the parameter band on a
strictly localizable canonical presentation. -/
theorem parameterBand_definableClosure_eq_of_strictLocalization (D : Axioms2.StrictLocalization μ) :
    let b : (Σ r, A r) → p.Space μ := fun i => i.2.1.1
    let d : (Σ r, definableClosure M A r) → p.Space μ := fun i => i.2.1.1
    latticeDisjointComplement (latticeDisjointComplement
      (ClosedBanachSublattice.generated (range d) : Set (p.Space μ))) =
    latticeDisjointComplement (latticeDisjointComplement
      (ClosedBanachSublattice.generated (range b) : Set (p.Space μ))) :=
  parameterBand_definableClosure_eq_of_mem_parameterBand hparameters A fun _ _ hx =>
    mem_parameterBand_of_mem_definableClosure_of_strictLocalization
      hparameters D hμ hinterval hessential hqe A hx

/-- Adjoining definable closure preserves the essential support on a
strictly localizable canonical presentation. -/
theorem isEssentialUnion_support_definableClosure_of_strictLocalization
    (D : Axioms2.StrictLocalization μ) {s : Set Ω} (hs : MeasurableSet s)
    (hA : IsEssentialUnion μ (fun i : Σ r, A r => {ω | i.2.1.1.1 ω ≠ 0}) s) :
    IsEssentialUnion μ (fun i : Σ r, definableClosure M A r => {ω | i.2.1.1.1 ω ≠ 0}) s := by
  apply isEssentialUnion_support_definableClosure_of_vanishes_off hparameters A hA
  intro r x hx
  apply ae_vanishes_off_of_mem_definableClosure_of_strictLocalization
    hparameters D hμ hinterval hessential hqe A s hs ?_ hx
  intro k y hy
  filter_upwards [hA.1 ⟨k, y, hy⟩] with ω hω hnot
  by_contra hne
  exact hnot (hω hne)

section FiniteBands

variable [IsFiniteMeasure μ]

/-- Adjoining definable closure preserves the parameter band on a finite canonical presentation. -/
theorem parameterBand_definableClosure_eq :
    let b : (Σ r, A r) → p.Space μ := fun i => i.2.1.1
    let d : (Σ r, definableClosure M A r) → p.Space μ := fun i => i.2.1.1
    latticeDisjointComplement (latticeDisjointComplement
      (ClosedBanachSublattice.generated (range d) : Set (p.Space μ))) =
    latticeDisjointComplement (latticeDisjointComplement
      (ClosedBanachSublattice.generated (range b) : Set (p.Space μ))) :=
  parameterBand_definableClosure_eq_of_mem_parameterBand hparameters A fun _ _ hx =>
    mem_parameterBand_of_mem_definableClosure_of_quantifierElimination
      hparameters hμ hinterval hessential hqe A hx

/-- A measurable essential union of the original parameter supports also
represents the essential support of definable closure. -/
theorem isEssentialUnion_support_definableClosure {s : Set Ω} (hs : MeasurableSet s)
    (hA : IsEssentialUnion μ (fun i : Σ r, A r => {ω | i.2.1.1.1 ω ≠ 0}) s) :
    IsEssentialUnion μ (fun i : Σ r, definableClosure M A r => {ω | i.2.1.1.1 ω ≠ 0}) s := by
  apply isEssentialUnion_support_definableClosure_of_vanishes_off hparameters A hA
  intro r x hx
  apply ae_vanishes_off_of_mem_definableClosure_of_quantifierElimination
    hparameters hμ hinterval hessential hqe A s hs ?_ hx
  intro k y hy
  filter_upwards [hA.1 ⟨k, y, hy⟩] with ω hω hnot
  by_contra hne
  exact hnot (hω hne)

end FiniteBands

omit hμ hinterval hessential hqe in
private theorem parameterConditioning_definableClosure_le_of_measurableRatios
    (a : p.Space μ)
    (hRatios : ∀ (r : BallRadius) (f : ClosedBall (p.Space μ) r), f ∈ definableClosure M A r →
      Measurable[conditioningWithNullSets (parameterConditioning a (fun k (x : A k) => x.1))
        (anchorMeasure μ p a.1)] (fun ω => f.1.1 ω / a.1 ω)) :
    parameterConditioning a (fun r (x : definableClosure M A r) => x.1) ≤
      conditioningWithNullSets (parameterConditioning a (fun r (x : A r) => x.1))
        (anchorMeasure μ p a.1) := by
  apply anchorConditioning_le_iff.mpr
  have hle := le_conditioningWithNullSets
    (parameterConditioning a (fun r (x : A r) => x.1)) (anchorMeasure μ p a.1)
  refine ⟨hle _ (measurableSet_anchorSupport _ _ _),
    (measurable_anchorExponent _ _ _).mono hle le_rfl, ?_⟩
  rintro ⟨r, f, hf⟩
  exact hRatios r f hf

omit hμ hinterval hessential hqe in
private theorem conditioningWithNullSets_parameterConditioning_definableClosure_eq_of_le
    (a : p.Space μ)
    (hle : parameterConditioning a (fun r (x : definableClosure M A r) => x.1) ≤
      conditioningWithNullSets (parameterConditioning a (fun r (x : A r) => x.1))
        (anchorMeasure μ p a.1)) :
    conditioningWithNullSets (parameterConditioning a (fun r (x : definableClosure M A r) => x.1))
        (anchorMeasure μ p a.1) =
      conditioningWithNullSets (parameterConditioning a (fun r (x : A r) => x.1))
        (anchorMeasure μ p a.1) := by
  have hmono := parameterConditioning_le_of_family a (fun r (x : A r) => x.1)
    (fun r (x : definableClosure M A r) => x.1)
    (fun r x => ⟨x.1, subset_definableClosure M A r x.2⟩) (fun _ _ => rfl)
  exact le_antisymm (conditioningWithNullSets_le_of_le hle)
    (conditioningWithNullSets_le_of_le (hmono.trans (le_conditioningWithNullSets _ _)))

/-- Adjoining definable parameters preserves anchor conditioning modulo
null sets on an atomless strictly localizable base. -/
theorem conditioningWithNullSets_parameterConditioning_definableClosure_eq_of_strictLocalization
    (D : Axioms2.StrictLocalization μ) (a : p.Space μ) (ha : 0 ≤ a) :
    conditioningWithNullSets (parameterConditioning a (fun r (x : definableClosure M A r) => x.1))
        (anchorMeasure μ p a.1) =
      conditioningWithNullSets (parameterConditioning a (fun r (x : A r) => x.1))
        (anchorMeasure μ p a.1) :=
  conditioningWithNullSets_parameterConditioning_definableClosure_eq_of_le hparameters A a
    (parameterConditioning_definableClosure_le_of_measurableRatios hparameters A a fun _ _ hx =>
      measurable_ratio_of_mem_definableClosure_conditioningWithNullSets
        hparameters D hμ hinterval hessential hqe A a ha hx)

omit hμ hinterval hessential hqe in
private theorem concreteAnchoredKernel_definableClosure_ae_eq_of_conditioningWithNullSets_eq
    (a : p.Space μ) {n : ℕ} {Γ : Context (nakanoSignature parameters) n}
    (x : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ)
    (heq : conditioningWithNullSets (parameterConditioning a (fun r (y : definableClosure M A r) => y.1))
        (anchorMeasure μ p a.1) =
      conditioningWithNullSets (parameterConditioning a (fun r (y : A r) => y.1))
        (anchorMeasure μ p a.1)) :
    concreteAnchoredKernel (parameterConditioning a (fun r (y : definableClosure M A r) => y.1)) a x
      =ᵐ[anchorMeasure μ p a.1]
        concreteAnchoredKernel (parameterConditioning a (fun r (y : A r) => y.1)) a x := by
  let ν := anchorMeasure μ p a.1
  letI : IsFiniteMeasure ν := isFiniteMeasure_anchorMeasure a.property
  exact conditionalKernel_ae_eq_of_same_aeEvents
    (parameterConditioning_le_ambient a (fun r (y : definableClosure M A r) => y.1))
    (parameterConditioning_le_ambient a (fun r (y : A r) => y.1))
    ((le_conditioningWithNullSets _ ν).trans_eq heq)
    ((le_conditioningWithNullSets _ ν).trans_eq heq.symm)
    (measurable_normalizeTuple a.1.measurable (measurable_assignmentValues x)).aemeasurable

/-- On an atomless strictly localizable base, adjoining definable
parameters preserves the joint conditional kernel on every anchor. -/
theorem concreteAnchoredKernel_definableClosure_ae_eq_of_strictLocalization
    (D : Axioms2.StrictLocalization μ) (a : p.Space μ) (ha : 0 ≤ a)
    {n : ℕ} {Γ : Context (nakanoSignature parameters) n}
    (x : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ) :
    concreteAnchoredKernel (parameterConditioning a (fun r (y : definableClosure M A r) => y.1)) a x
      =ᵐ[anchorMeasure μ p a.1]
        concreteAnchoredKernel (parameterConditioning a (fun r (y : A r) => y.1)) a x :=
  concreteAnchoredKernel_definableClosure_ae_eq_of_conditioningWithNullSets_eq hparameters A a x
    (conditioningWithNullSets_parameterConditioning_definableClosure_eq_of_strictLocalization
      hparameters hμ hinterval hessential hqe A D a ha)

variable [IsFiniteMeasure μ]

/-- On every nonnegative anchor, the conditioning events over definable
closure have representatives over the original parameters. -/
theorem parameterConditioning_definableClosure_le_conditioningWithNullSets
    (a : p.Space μ) (ha : 0 ≤ a) :
    parameterConditioning a (fun r (x : definableClosure M A r) => x.1) ≤
      conditioningWithNullSets (parameterConditioning a (fun r (x : A r) => x.1))
        (anchorMeasure μ p a.1) :=
  parameterConditioning_definableClosure_le_of_measurableRatios hparameters A a fun _ _ hx =>
    measurable_ratio_of_mem_definableClosure_conditioningWithNullSets
      hparameters (strictLocalizationOfFiniteMeasure.{0, v} μ) hμ hinterval hessential hqe A a ha hx

/-- Adjoining definable parameters preserves the anchor conditioning
algebra after completion by anchor-null sets. -/
theorem conditioningWithNullSets_parameterConditioning_definableClosure_eq
    (a : p.Space μ) (ha : 0 ≤ a) :
    conditioningWithNullSets (parameterConditioning a (fun r (x : definableClosure M A r) => x.1))
        (anchorMeasure μ p a.1) =
      conditioningWithNullSets (parameterConditioning a (fun r (x : A r) => x.1))
        (anchorMeasure μ p a.1) :=
  conditioningWithNullSets_parameterConditioning_definableClosure_eq_of_le hparameters A a
    (parameterConditioning_definableClosure_le_conditioningWithNullSets
      hparameters hμ hinterval hessential hqe A a ha)

/-- A concrete conditional kernel of a finite tuple is unchanged almost
everywhere when the conditioning family is enlarged to definable closure. -/
theorem concreteAnchoredKernel_definableClosure_ae_eq
    (a : p.Space μ) (ha : 0 ≤ a) {n : ℕ} {Γ : Context (nakanoSignature parameters) n}
    (x : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ) :
    concreteAnchoredKernel (parameterConditioning a (fun r (y : definableClosure M A r) => y.1)) a x
      =ᵐ[anchorMeasure μ p a.1]
        concreteAnchoredKernel (parameterConditioning a (fun r (y : A r) => y.1)) a x :=
  concreteAnchoredKernel_definableClosure_ae_eq_of_conditioningWithNullSets_eq hparameters A a x
    (conditioningWithNullSets_parameterConditioning_definableClosure_eq
      hparameters hμ hinterval hessential hqe A a ha)

end

end ConditionalKernelsNondividing
