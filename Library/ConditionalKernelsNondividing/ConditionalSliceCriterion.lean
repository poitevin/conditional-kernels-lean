import ConditionalKernelsNondividing.CanonicalBaseCriterion
import ConditionalKernelsNondividing.ConditionalTermSlices
import ConditionalKernelsNondividing.DefinableConditionalSlices

/-! The nondividing criterion using rational linear slices of a finite tuple. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter GurarijBanachLattice MeasureTheory Nakano.Analysis
  Nakano.ContinuousLogic ProbabilityTheory Set
open scoped ENNReal

noncomputable section

universe v

variable {Ω : Type v} [mΩ : MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}
  {parameters : LanguageParameters} {interval : WeightedDefect.ExponentInterval}
  {n : ℕ} {Γ : Context (nakanoSignature parameters) n}

local instance sliceCriterionBanachLattice : RealBanachLattice (p.Space μ) where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

local instance sliceCriterionFiniteAnchorMeasure (a : p.Space μ) :
    IsFiniteMeasure (anchorMeasure μ p a.1) :=
  isFiniteMeasure_anchorMeasure a.property

variable (hp : parameters.Compatible p)

local notation "Model" => standardNakanoStructure parameters p μ hp
local notation "M₀" => Structure.toPrestructure Model
local notation "Assignments" => Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ
local notation "named(" A ")" => liftedSubsetParameter Model A
local notation "latticeOf(" A ")" => parameterLatticeCarrier (namedVectors named(A))
local notation "restrictTo(" A ")" =>
  CompleteTypeSpace.parameterRestriction named(A) M₀ (fun _ x => x)

set_option quotPrecheck false in
local notation "vectors(" A ")" => (fun i : Σ r, A r => i.2.1.1)

private theorem range_namedVectors (A : ∀ r : BallRadius, Set (ClosedBall (p.Space μ) r)) :
    range (namedVectors named(A)) = range vectors(A) := by
  ext x
  constructor
  · rintro ⟨⟨r, y⟩, rfl⟩
    exact ⟨⟨r, y.down⟩, rfl⟩
  · rintro ⟨⟨r, y⟩, rfl⟩
    exact ⟨⟨r, ULift.up y⟩, rfl⟩

private theorem conditionalSlice_namedVectors_eq
    (A : ∀ r : BallRadius, Set (ClosedBall (p.Space μ) r)) (t : QuantileLevel) (f : p.Space μ) :
    conditionalSlice (namedVectors named(A)) t f = conditionalSlice vectors(A) t f :=
  conditionalSlice_eq_of_range_eq _ _ (range_namedVectors hp A) t f

set_option maxHeartbeats 1500000 in
/-- Coordinate tests recover the supported components, and measure-determining tests recover
their joint law. -/
private theorem realizedType_doesNotDivideOverInExtensions_iff_slicesOfProjections
    {C B D : ∀ r : BallRadius, Set (ClosedBall (p.Space μ) r)}
    (hCB : ∀ r, C r ⊆ B r) (hCD : ∀ r, C r ⊆ D r)
    {κ : Cardinal.{v}} (hsat : IsSaturated M₀ κ) (hhom : IsStronglyHomogeneous Model κ)
    (hcountable : Cardinal.aleph0 < κ)
    (hC : Cardinal.mk (Σ r, LiftedSubsetNames Model C r) < κ)
    (hB : Cardinal.mk (Σ r, LiftedSubsetNames Model B r) < κ)
    (hD : Cardinal.mk (Σ r, LiftedSubsetNames Model D r) < κ)
    (hpreserved : ∀ σ : Isomorphism M₀ M₀, σ.Fixes C → ∀ r x, x ∈ D r → σ r x ∈ D r)
    (criterion : CompleteTypeSpace.ExactValueInvariantExtensionCriterion (U := Model) named(C) named(D) Γ)
    (hstationarity : ∀ {r s : CompleteTypeSpace M₀ (fun _ x => x) Γ},
      CompleteTypeSpace.IsInvariantOver named(D) r → CompleteTypeSpace.IsInvariantOver named(D) s →
      restrictTo(D) r = restrictTo(D) s → r = s)
    (localization : Axioms2.StrictLocalization μ)
    (hμ : IsAtomlessMeasure μ) (hinterval : interval.Contains p)
    (hessential : p.HasEssentialRange μ (Icc interval.lower interval.upper))
    (hbound : (2 : ℝ≥0∞) ^ interval.upper ≤ (parameters.k₀ : ℝ≥0∞))
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (directions : Set (Fin n → ℚ))
    (hcoordinates : ∀ i : Fin n, Pi.single i 1 ∈ directions)
    (hseparates : ∀ (η ξ : Measure (Fin n → ℝ)) [IsFiniteMeasure η] [IsFiniteMeasure ξ],
      (∀ q ∈ directions, η.map (rationalLinearForm q) = ξ.map (rationalLinearForm q)) → η = ξ)
    (w : Assignments) :
    let f := fun q : Fin n → ℚ => rationalLinearCombination q (fun i => (w i).1)
    let slicesEqual := ∀ (q : directions) t,
      conditionalSlice vectors(B) t (f q) = conditionalSlice vectors(C) t (f q)
    let slicesDefinable := ∀ (q : directions) t, ∃ r : BallRadius,
      ∃ h : ‖conditionalSlice vectors(B) t (f q)‖ ≤ (r : ℕ),
        (⟨conditionalSlice vectors(B) t (f q), h⟩ : ClosedBall (p.Space μ) r) ∈
          definableClosure Model C r
    (CompleteTypeSpace.DoesNotDivideOverInExtensions (U := Model) named(C)
      (CompleteTypeSpace.realizedType M₀ named(B) w) ↔ slicesEqual) ∧
      (slicesEqual ↔ slicesDefinable) := by
  intro f slicesEqual slicesDefinable
  let inc := CompleteTypeSpace.subsetNameInclusion (U := Model) hCB
  let uC := assignmentParameterBandPart latticeOf(C) w
  let uB := assignmentParameterBandPart latticeOf(B) w
  have hparts := assignmentParameterBandPart_eq_iff_residual_disjoint named(C) named(B) inc (fun _ _ => rfl) w
  have hsubset : latticeOf(C) ⊆ latticeOf(B) := by
    apply ClosedBanachSublattice.generated_minimal
    rintro _ ⟨⟨r, x⟩, rfl⟩
    exact ClosedBanachSublattice.subset_generated _ ⟨⟨r, inc r x⟩, rfl⟩
  obtain ⟨a, haC, ha, hcoverC, _⟩ := exists_coveringAnchor_tuple
    (ClosedBanachSublattice.generated (range (namedVectors named(C)))) (fun i => (uC i).1)
    (fun i => parameterBandPart_mem latticeOf(C) (w i).1)
  have haB : a ∈ latticeOf(B) := hsubset haC
  let ν := anchorMeasure μ p a.1
  let HC := parameterConditioning a named(C)
  letI : MeasurableSpace Ω := mΩ
  let HB := parameterConditioning a named(B)
  letI : MeasurableSpace Ω := mΩ
  let KC := concreteAnchoredKernel HC a uC
  let KB := concreteAnchoredKernel HB a uB
  have onAnchor := realizedType_doesNotDivideOverInExtensions_iff_kernel_and_residual_of_strictLocalization hp
    hCB hCD hsat hhom hcountable hC hB hD hpreserved criterion hstationarity
    localization hμ hinterval hessential hbound hqe a ha haC w hcoverC
  have forward (hnt : CompleteTypeSpace.DoesNotDivideOverInExtensions (U := Model) named(C)
      (CompleteTypeSpace.realizedType M₀ named(B) w)) : slicesEqual := by
    obtain ⟨hres, hK⟩ := onAnchor.mp hnt
    have he : uB = uC := hparts.mpr hres
    have hcoverB : ∀ i, (uB i).1 ∈ principalBand a := he.symm ▸ hcoverC
    have hKB : KB =ᵐ[ν] KC := by simpa only [KB, he] using hK
    intro q t
    change conditionalSlice vectors(B) t (f q) = conditionalSlice vectors(C) t (f q)
    rw [← conditionalSlice_namedVectors_eq hp B, ← conditionalSlice_namedVectors_eq hp C]
    apply Subtype.ext
    apply AEEqFun.ext
    refine (ae_conditionalSlice_eq_anchor_mul_lowerQuantile_map _ a ha haB (fun i => (w i).1) hcoverB q t).trans
      (?_ : _ =ᵐ[μ] _)
    refine EventuallyEq.trans ?_
      (ae_conditionalSlice_eq_anchor_mul_lowerQuantile_map _ a ha haC (fun i => (w i).1) hcoverC q t).symm
    change ∀ᵐ ω ∂ν, KB ω = KC ω at hKB
    have hweight := (ae_withDensity_iff
      (variablePower_measurable p.measurable_toFun a.1.measurable p.one_le)).mp hKB
    filter_upwards [hweight] with ω hω
    change a.1 ω * lowerQuantile t ((KB ω).map (rationalLinearForm q)) =
      a.1 ω * lowerQuantile t ((KC ω).map (rationalLinearForm q))
    by_cases hz : a.1 ω = 0
    · simp [hz]
    · have hpos := ENNReal.rpow_pos_of_nonneg (ENNReal.ofReal_pos.mpr (abs_pos.mpr hz)) (p.nonneg ω)
      rw [show KB ω = KC ω from hω hpos.ne']
  have toDefinable (heq : slicesEqual) : slicesDefinable := by
    intro q t
    have he : conditionalSlice vectors(B) t (f q) = conditionalSlice vectors(C) t (f q) := heq q t
    obtain ⟨r, hr⟩ := exists_ballRadius_ge ‖conditionalSlice vectors(B) t (f q)‖
    refine ⟨r, hr, ?_⟩
    have hc : ‖conditionalSlice vectors(C) t (f q)‖ ≤ (r : ℕ) := he ▸ hr
    have hball : (⟨conditionalSlice vectors(B) t (f q), hr⟩ : ClosedBall (p.Space μ) r) =
        ⟨conditionalSlice vectors(C) t (f q), hc⟩ := Subtype.ext he
    rw [hball]
    exact conditionalSlice_mem_definableClosure hp C hsat hhom hcountable.le hC t (f q) hc
  have backward (hdef : slicesDefinable) : CompleteTypeSpace.DoesNotDivideOverInExtensions (U := Model)
      named(C) (CompleteTypeSpace.realizedType M₀ named(B) w) := by
    have hsupp (i : Fin n) : (uB i).1 ∈ latticeDisjointComplement (latticeDisjointComplement latticeOf(C)) := by
      intro z hz
      apply latticeDisjoint_iff_ae_eq_zero_or.mpr
      have hall : ∀ᵐ ω ∂μ, ∀ t : QuantileLevel,
          (conditionalSlice (namedVectors named(B)) t (w i).1).1 ω = 0 ∨ z.1 ω = 0 := by
        apply ae_all_iff.mpr
        intro t
        obtain ⟨r, hr, hmem⟩ := hdef ⟨Pi.single i 1, hcoordinates i⟩ t
        have hg := mem_parameterBand_of_mem_definableClosure_of_strictLocalization
          hp localization hμ hinterval hessential hqe C hmem
        change conditionalSlice vectors(B) t (f (Pi.single i 1)) ∈
          latticeDisjointComplement (latticeDisjointComplement
            (ClosedBanachSublattice.generated (range vectors(C)) : Set (p.Space μ))) at hg
        rw [← range_namedVectors hp C] at hg
        change conditionalSlice vectors(B) t (f (Pi.single i 1)) ∈
          latticeDisjointComplement (latticeDisjointComplement latticeOf(C)) at hg
        rw [show f (Pi.single i 1) = (w i).1 from rationalLinearCombination_single _ i,
          ← conditionalSlice_namedVectors_eq hp B] at hg
        exact latticeDisjoint_iff_ae_eq_zero_or.mp (hg hz)
      filter_upwards [hall, ae_parameterBandPart_eq_zero_of_forall_conditionalSlice_eq_zero
        (namedVectors named(B)) (w i).1] with ω hω hzero
      by_cases hzω : z.1 ω = 0
      · exact Or.inr hzω
      · exact Or.inl (hzero fun t => (hω t).resolve_right hzω)
    have he : uB = uC := by
      funext i
      apply Subtype.ext
      exact parameterBand_part_unique (hsupp i) (parameterBandPart_mem latticeOf(C) (w i).1)
        (latticeDisjointComplement_antitone hsubset (parameterBandResidual_mem latticeOf(B) (w i).1))
        (parameterBandResidual_mem latticeOf(C) (w i).1)
    have hcoverB : ∀ i, (uB i).1 ∈ principalBand a := he.symm ▸ hcoverC
    have hprojected (q : directions) :
        (fun ω => (KB ω).map (rationalLinearForm q)) =ᵐ[ν]
          fun ω => (KC ω).map (rationalLinearForm q) := by
      let g := (rationalLinearForm q) ∘ normalizeTuple a.1 (assignmentValues uB)
      have hg : AEMeasurable g ν := ((measurable_rationalLinearForm q.1).comp
        (measurable_normalizeTuple a.1.measurable (measurable_assignmentValues uB))).aemeasurable
      have hmapB : conditionalKernel HB ν g =ᵐ[ν] fun ω => (KB ω).map (rationalLinearForm q) :=
        conditionalKernel_comp_measurable_ae (parameterConditioning_le_ambient a named(B))
          (measurable_normalizeTuple a.1.measurable (measurable_assignmentValues uB)).aemeasurable
          (measurable_rationalLinearForm q.1)
      have hmapC : conditionalKernel HC ν g =ᵐ[ν] fun ω => (KC ω).map (rationalLinearForm q) := by
        rw [show g = (rationalLinearForm q) ∘ normalizeTuple a.1 (assignmentValues uC) by simp only [g, he]]
        exact conditionalKernel_comp_measurable_ae (parameterConditioning_le_ambient a named(C))
          (measurable_normalizeTuple a.1.measurable (measurable_assignmentValues uC)).aemeasurable
          (measurable_rationalLinearForm q.1)
      have hdesc : Measurable[conditioningWithNullSets HC ν] (conditionalKernel HB ν g) := by
        refine @measurable_measure_of_forall_lowerQuantile Ω (conditioningWithNullSets HC ν)
          (conditionalKernel HB ν g)
          (fun ω => inferInstanceAs (IsProbabilityMeasure (conditionalKernel HB ν g ω))) ?_
        intro t
        obtain ⟨r, hr, hmem⟩ := hdef q t
        have hratio := measurable_ratio_of_mem_definableClosure_conditioningWithNullSets
          hp localization hμ hinterval hessential hqe C a ha hmem
        have hquant := ae_conditionalSlice_ratio_eq_lowerQuantile_map
          (namedVectors named(B)) a ha haB (fun i => (w i).1) hcoverB q t
        rw [conditionalSlice_namedVectors_eq hp B] at hquant
        have hqMap : (fun ω => lowerQuantile t (conditionalKernel HB ν g ω)) =ᵐ[ν]
            fun ω => lowerQuantile t ((KB ω).map (rationalLinearForm q)) :=
          hmapB.mono fun ω hω => congrArg (lowerQuantile t) hω
        have hq := hqMap.trans hquant.symm
        have hlift : parameterConditioning a (fun r (x : C r) => x.1) ≤ HC :=
          parameterConditioning_le_of_family a _ named(C) (fun _ x => ULift.up x) (fun _ _ => rfl)
        have hcompleted := conditioningWithNullSets_le_of_le
          (hlift.trans (le_conditioningWithNullSets HC ν))
        exact (measurable_conditioningWithNullSets_of_ae_eq hratio hq).mono
          (conditioningWithNullSets_le_of_le hcompleted) le_rfl
      exact hmapB.symm.trans
        (((conditionalKernel_ae_eq_iff_measurable_conditioningWithNullSets
          (parameterConditioning_le_of_family a named(C) named(B) inc (fun _ _ => rfl))
          (parameterConditioning_le_ambient a named(B)) hg).2 hdesc).trans hmapC)
    have hK : KB =ᵐ[ν] KC := by
      filter_upwards [ae_all_iff.mpr hprojected] with ω hω
      letI : IsFiniteMeasure (KB ω) := by
        change IsFiniteMeasure (conditionalKernel HB ν
          (normalizeTuple a.1 (assignmentValues uB)) ω)
        infer_instance
      letI : IsFiniteMeasure (KC ω) := by
        change IsFiniteMeasure (conditionalKernel HC ν
          (normalizeTuple a.1 (assignmentValues uC)) ω)
        infer_instance
      exact hseparates (KB ω) (KC ω) fun q hq => hω ⟨q, hq⟩
    apply onAnchor.mpr
    exact ⟨hparts.mp he, by simpa only [KB, he] using hK⟩
  exact ⟨⟨forward, fun h => backward (toDefinable h)⟩, ⟨toDefinable, fun h => forward (backward h)⟩⟩

/-- For a finite tuple, nondividing is equivalent to equality of all rational
linear slices over the two bases and to definability of the larger-base slices
over the smaller base. -/
theorem realizedType_doesNotDivideOverInExtensions_iff_rationalLinearSlices
    {C B D : ∀ r : BallRadius, Set (ClosedBall (p.Space μ) r)}
    (hCB : ∀ r, C r ⊆ B r) (hCD : ∀ r, C r ⊆ D r)
    {κ : Cardinal.{v}} (hsat : IsSaturated M₀ κ) (hhom : IsStronglyHomogeneous Model κ)
    (hcountable : Cardinal.aleph0 < κ)
    (hC : Cardinal.mk (Σ r, LiftedSubsetNames Model C r) < κ)
    (hB : Cardinal.mk (Σ r, LiftedSubsetNames Model B r) < κ)
    (hD : Cardinal.mk (Σ r, LiftedSubsetNames Model D r) < κ)
    (hpreserved : ∀ σ : Isomorphism M₀ M₀, σ.Fixes C → ∀ r x, x ∈ D r → σ r x ∈ D r)
    (criterion : CompleteTypeSpace.ExactValueInvariantExtensionCriterion (U := Model) named(C) named(D) Γ)
    (hstationarity : ∀ {r s : CompleteTypeSpace M₀ (fun _ x => x) Γ},
      CompleteTypeSpace.IsInvariantOver named(D) r → CompleteTypeSpace.IsInvariantOver named(D) s →
      restrictTo(D) r = restrictTo(D) s → r = s)
    (localization : Axioms2.StrictLocalization μ)
    (hμ : IsAtomlessMeasure μ) (hinterval : interval.Contains p)
    (hessential : p.HasEssentialRange μ (Icc interval.lower interval.upper))
    (hbound : (2 : ℝ≥0∞) ^ interval.upper ≤ (parameters.k₀ : ℝ≥0∞))
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (w : Assignments) :
    let f := fun q : Fin n → ℚ => rationalLinearCombination q (fun i => (w i).1)
    let slicesEqual := ∀ q t, conditionalSlice vectors(B) t (f q) = conditionalSlice vectors(C) t (f q)
    let slicesDefinable := ∀ q t, ∃ r : BallRadius,
      ∃ h : ‖conditionalSlice vectors(B) t (f q)‖ ≤ (r : ℕ),
        (⟨conditionalSlice vectors(B) t (f q), h⟩ : ClosedBall (p.Space μ) r) ∈
          definableClosure Model C r
    (CompleteTypeSpace.DoesNotDivideOverInExtensions (U := Model) named(C)
      (CompleteTypeSpace.realizedType M₀ named(B) w) ↔ slicesEqual) ∧
      (slicesEqual ↔ slicesDefinable) := by
  have hsep (η ξ : Measure (Fin n → ℝ)) [IsFiniteMeasure η] [IsFiniteMeasure ξ]
      (h : ∀ q ∈ (univ : Set (Fin n → ℚ)), η.map (rationalLinearForm q) = ξ.map (rationalLinearForm q)) :
      η = ξ :=
    measure_eq_of_forall_rationalLinearForm_map_eq fun q => h q (mem_univ q)
  simpa only [SetCoe.forall, mem_univ, forall_true_left] using
    realizedType_doesNotDivideOverInExtensions_iff_slicesOfProjections hp
      hCB hCD hsat hhom hcountable hC hB hD hpreserved criterion hstationarity
      localization hμ hinterval hessential hbound hqe univ (fun _ => mem_univ _) hsep w

/-- For a one-variable type, the slices of the original vector alone test
nondividing, both by equality and by definability over the smaller base. -/
theorem realizedType_doesNotDivideOverInExtensions_iff_identitySlices
    {r : BallRadius} {C B D : ∀ s : BallRadius, Set (ClosedBall (p.Space μ) s)}
    (hCB : ∀ s, C s ⊆ B s) (hCD : ∀ s, C s ⊆ D s)
    {κ : Cardinal.{v}} (hsat : IsSaturated M₀ κ) (hhom : IsStronglyHomogeneous Model κ)
    (hcountable : Cardinal.aleph0 < κ)
    (hC : Cardinal.mk (Σ s, LiftedSubsetNames Model C s) < κ)
    (hB : Cardinal.mk (Σ s, LiftedSubsetNames Model B s) < κ)
    (hD : Cardinal.mk (Σ s, LiftedSubsetNames Model D s) < κ)
    (hpreserved : ∀ σ : Isomorphism M₀ M₀, σ.Fixes C → ∀ s x, x ∈ D s → σ s x ∈ D s)
    (criterion : CompleteTypeSpace.ExactValueInvariantExtensionCriterion
      (U := Model) named(C) named(D) (Context.singleton r))
    (hstationarity : ∀ {u v : CompleteTypeSpace M₀ (fun _ x => x) (Context.singleton r)},
      CompleteTypeSpace.IsInvariantOver named(D) u → CompleteTypeSpace.IsInvariantOver named(D) v →
      restrictTo(D) u = restrictTo(D) v → u = v)
    (localization : Axioms2.StrictLocalization μ)
    (hμ : IsAtomlessMeasure μ) (hinterval : interval.Contains p)
    (hessential : p.HasEssentialRange μ (Icc interval.lower interval.upper))
    (hbound : (2 : ℝ≥0∞) ^ interval.upper ≤ (parameters.k₀ : ℝ≥0∞))
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (x : ClosedBall (p.Space μ) r) :
    let slicesEqual := ∀ t, conditionalSlice vectors(B) t x.1 = conditionalSlice vectors(C) t x.1
    let slicesDefinable := ∀ t, ∃ s : BallRadius,
      ∃ h : ‖conditionalSlice vectors(B) t x.1‖ ≤ (s : ℕ),
        (⟨conditionalSlice vectors(B) t x.1, h⟩ : ClosedBall (p.Space μ) s) ∈
          definableClosure Model C s
    (CompleteTypeSpace.DoesNotDivideOverInExtensions (U := Model) named(C)
      (CompleteTypeSpace.realizedType M₀ named(B) ((M₀).singletonAssignment r x)) ↔ slicesEqual) ∧
      (slicesEqual ↔ slicesDefinable) := by
  let q : Fin 1 → ℚ := Pi.single 0 1
  have hcoords (i : Fin 1) : Pi.single i 1 ∈ ({q} : Set (Fin 1 → ℚ)) := by
    rw [Fin.fin_one_eq_zero i]
    exact mem_singleton q
  have heq : rationalLinearForm q = MeasurableEquiv.funUnique (Fin 1) ℝ := by
    funext z
    simp [q, rationalLinearForm]
  have hsep (η ξ : Measure (Fin 1 → ℝ))
      (h : ∀ c ∈ ({q} : Set (Fin 1 → ℚ)), η.map (rationalLinearForm c) = ξ.map (rationalLinearForm c)) :
      η = ξ := by
    apply (MeasurableEquiv.funUnique (Fin 1) ℝ).map_measurableEquiv_injective
    rw [← heq]
    exact h q (mem_singleton q)
  have h := realizedType_doesNotDivideOverInExtensions_iff_slicesOfProjections hp
    hCB hCD hsat hhom hcountable hC hB hD hpreserved criterion hstationarity
    localization hμ hinterval hessential hbound hqe {q} hcoords
    (fun η ξ _ _ => hsep η ξ) ((M₀).singletonAssignment r x)
  let f := fun c : Fin 1 → ℚ => rationalLinearCombination c (fun i => ((M₀).singletonAssignment r x i).1)
  have hf : f q = x.1 := rationalLinearCombination_single _ 0
  have hforall (P : p.Space μ → Prop) :
      (∀ c : ({q} : Set (Fin 1 → ℚ)), P (f c.1)) ↔ P x.1 := by
    constructor
    · intro hP
      rw [← hf]
      exact hP ⟨q, mem_singleton q⟩
    · intro hP c
      have hc : c.1 = q := c.2
      rwa [hc, hf]
  have hEqual := hforall fun y => ∀ t, conditionalSlice vectors(B) t y = conditionalSlice vectors(C) t y
  have hDefinable := hforall fun y => ∀ t, ∃ s : BallRadius,
    ∃ hy : ‖conditionalSlice vectors(B) t y‖ ≤ (s : ℕ),
      (⟨conditionalSlice vectors(B) t y, hy⟩ : ClosedBall (p.Space μ) s) ∈ definableClosure Model C s
  exact ⟨h.1.trans hEqual, hEqual.symm.trans (h.2.trans hDefinable)⟩

set_option maxHeartbeats 1500000 in
/-- Nondividing is equivalent to equality of the conditional slices of
all parameter-free lattice terms, and to definability of those slices over the smaller base. -/
theorem realizedType_doesNotDivideOverInExtensions_iff_latticeTermSlices
    {C B D : ∀ r : BallRadius, Set (ClosedBall (p.Space μ) r)}
    (hCB : ∀ r, C r ⊆ B r) (hCD : ∀ r, C r ⊆ D r)
    {κ : Cardinal.{v}} (hsat : IsSaturated M₀ κ) (hhom : IsStronglyHomogeneous Model κ)
    (hcountable : Cardinal.aleph0 < κ)
    (hC : Cardinal.mk (Σ r, LiftedSubsetNames Model C r) < κ)
    (hB : Cardinal.mk (Σ r, LiftedSubsetNames Model B r) < κ)
    (hD : Cardinal.mk (Σ r, LiftedSubsetNames Model D r) < κ)
    (hpreserved : ∀ σ : Isomorphism M₀ M₀, σ.Fixes C → ∀ r x, x ∈ D r → σ r x ∈ D r)
    (criterion : CompleteTypeSpace.ExactValueInvariantExtensionCriterion (U := Model) named(C) named(D) Γ)
    (hstationarity : ∀ {r s : CompleteTypeSpace M₀ (fun _ x => x) Γ},
      CompleteTypeSpace.IsInvariantOver named(D) r → CompleteTypeSpace.IsInvariantOver named(D) s →
      restrictTo(D) r = restrictTo(D) s → r = s)
    (localization : Axioms2.StrictLocalization μ)
    (hμ : IsAtomlessMeasure μ) (hinterval : interval.Contains p)
    (hessential : p.HasEssentialRange μ (Icc interval.lower interval.upper))
    (hbound : (2 : ℝ≥0∞) ^ interval.upper ≤ (parameters.k₀ : ℝ≥0∞))
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (w : Assignments) :
    let slicesEqual := ∀ {r : BallRadius} (τ : Term (nakanoSignature parameters) Γ r) t,
      conditionalSlice vectors(B) t (τ.realize M₀ w).1 =
        conditionalSlice vectors(C) t (τ.realize M₀ w).1
    let slicesDefinable := ∀ {r : BallRadius} (τ : Term (nakanoSignature parameters) Γ r) t,
      ∃ s : BallRadius, ∃ h : ‖conditionalSlice vectors(B) t (τ.realize M₀ w).1‖ ≤ (s : ℕ),
        (⟨conditionalSlice vectors(B) t (τ.realize M₀ w).1, h⟩ : ClosedBall (p.Space μ) s) ∈
          definableClosure Model C s
    (CompleteTypeSpace.DoesNotDivideOverInExtensions (U := Model) named(C)
      (CompleteTypeSpace.realizedType M₀ named(B) w) ↔ slicesEqual) ∧
      (slicesEqual ↔ slicesDefinable) := by
  intro slicesEqual slicesDefinable
  let inc := CompleteTypeSpace.subsetNameInclusion (U := Model) hCB
  let uC := assignmentParameterBandPart latticeOf(C) w
  let uB := assignmentParameterBandPart latticeOf(B) w
  have forward (hnt : CompleteTypeSpace.DoesNotDivideOverInExtensions (U := Model) named(C)
      (CompleteTypeSpace.realizedType M₀ named(B) w)) : slicesEqual := by
    obtain ⟨a, haC, ha, hcoverC, _⟩ := exists_coveringAnchor_tuple
      (ClosedBanachSublattice.generated (range (namedVectors named(C)))) (fun i => (uC i).1)
      (fun i => parameterBandPart_mem latticeOf(C) (w i).1)
    have hsubset : latticeOf(C) ⊆ latticeOf(B) := by
      apply ClosedBanachSublattice.generated_minimal
      rintro _ ⟨⟨r, x⟩, rfl⟩
      exact ClosedBanachSublattice.subset_generated _ ⟨⟨r, inc r x⟩, rfl⟩
    have haB := hsubset haC
    obtain ⟨hres, hK⟩ :=
      (realizedType_doesNotDivideOverInExtensions_iff_kernel_and_residual_of_strictLocalization hp
        hCB hCD hsat hhom hcountable hC hB hD hpreserved criterion hstationarity
        localization hμ hinterval hessential hbound hqe a ha haC w hcoverC).mp hnt
    have he : uB = uC := (assignmentParameterBandPart_eq_iff_residual_disjoint
      named(C) named(B) inc (fun _ _ => rfl) w).mpr hres
    have hcoverB : ∀ i, (uB i).1 ∈ principalBand a := he.symm ▸ hcoverC
    let ν := anchorMeasure μ p a.1
    let KB := concreteAnchoredKernel (parameterConditioning a named(B)) a uB
    let KC := concreteAnchoredKernel (parameterConditioning a named(C)) a uC
    have hKB : ∀ᵐ ω ∂ν, KB ω = KC ω := by simpa only [KB, he] using hK
    have hweight := (ae_withDensity_iff
      (variablePower_measurable p.measurable_toFun a.1.measurable p.one_le)).mp hKB
    intro r τ t
    change conditionalSlice vectors(B) t (τ.realize M₀ w).1 =
      conditionalSlice vectors(C) t (τ.realize M₀ w).1
    rw [← conditionalSlice_namedVectors_eq hp B, ← conditionalSlice_namedVectors_eq hp C]
    apply Subtype.ext
    apply AEEqFun.ext
    refine (ae_conditionalSlice_realize_term_eq_anchor_mul_lowerQuantile_map hp
      (namedVectors named(B)) a ha haB w hcoverB τ t).trans ?_
    refine EventuallyEq.trans ?_ (ae_conditionalSlice_realize_term_eq_anchor_mul_lowerQuantile_map hp
      (namedVectors named(C)) a ha haC w hcoverC τ t).symm
    filter_upwards [hweight] with ω hω
    change a.1 ω * lowerQuantile t ((KB ω).map (termRealizer τ)) =
      a.1 ω * lowerQuantile t ((KC ω).map (termRealizer τ))
    by_cases hz : a.1 ω = 0
    · simp [hz]
    · have hpos := ENNReal.rpow_pos_of_nonneg (ENNReal.ofReal_pos.mpr (abs_pos.mpr hz)) (p.nonneg ω)
      rw [show KB ω = KC ω from hω hpos.ne']
  have toDefinable (heq : slicesEqual) : slicesDefinable := by
    intro r τ t
    let f := (τ.realize M₀ w).1
    have he : conditionalSlice vectors(B) t f = conditionalSlice vectors(C) t f := heq τ t
    obtain ⟨s, hs⟩ := exists_ballRadius_ge ‖conditionalSlice vectors(B) t f‖
    refine ⟨s, hs, ?_⟩
    have hc : ‖conditionalSlice vectors(C) t f‖ ≤ (s : ℕ) := he ▸ hs
    have hball : (⟨conditionalSlice vectors(B) t f, hs⟩ : ClosedBall (p.Space μ) s) =
        ⟨conditionalSlice vectors(C) t f, hc⟩ := Subtype.ext he
    change (⟨conditionalSlice vectors(B) t f, hs⟩ : ClosedBall (p.Space μ) s) ∈ definableClosure Model C s
    rw [hball]
    exact conditionalSlice_mem_definableClosure hp C hsat hhom hcountable.le hC t f hc
  have backward (hdef : slicesDefinable) : CompleteTypeSpace.DoesNotDivideOverInExtensions (U := Model)
      named(C) (CompleteTypeSpace.realizedType M₀ named(B) w) := by
    have hlinear := realizedType_doesNotDivideOverInExtensions_iff_rationalLinearSlices hp
      hCB hCD hsat hhom hcountable hC hB hD hpreserved criterion hstationarity
      localization hμ hinterval hessential hbound hqe w
    apply hlinear.1.mpr
    apply hlinear.2.mpr
    intro q t
    obtain ⟨r, τ, hτ⟩ := exists_realize_term_eq_rationalLinearCombination hp q w
    simpa only [hτ] using hdef τ t
  exact ⟨⟨forward, fun h => backward (toDefinable h)⟩, ⟨toDefinable, fun h => forward (backward h)⟩⟩

end

end ConditionalKernelsNondividing
