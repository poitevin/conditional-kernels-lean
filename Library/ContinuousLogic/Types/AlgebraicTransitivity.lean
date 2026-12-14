import ContinuousLogic.Types.TypeCardinality
import ContinuousLogic.Types.AlgebraicElementaryExtension
import ContinuousLogic.Elementary.TransfiniteZigzag

/-!
# Algebraic transitivity and the nonalgebraic type-cardinality dichotomy

This module completes the Henson--Téllez route to transitivity of algebraic
closure.  Aleph-one saturation first forces completeness of every separated
sort.  A noncompact complete one-type then has at least the saturation
cardinal many realizations: otherwise its entire small realization set can be
named, and saturation produces a realization uniformly separated from every
one of its own realizations.  Combined with the continuum orbit bound from
`TypeCardinality`, this proves Henson--Téllez Propositions 1.10 and 2.3.

The final theorem embeds an arbitrary complete structure into an explicit
sufficiently large universal domain, applies the saturated result there, and
uses exact BBHU Proposition 10.5 transport to descend algebraic transitivity
and idempotence to the original structure.
-/

namespace ContinuousLogic

noncomputable section

open Set Cardinal

universe u v w x y

/-- Names consisting of a variable of a singleton context and a member of a
set.  The variable makes the member available only at the distinguished
sort. -/
abbrev RepeatedSingletonNames
    {L : Signature.{u, v, w}} (M : Structure.{u, v, w, x} L)
    (sort : L.SortType) (set : Set (M.Carrier sort))
    (parameterSort : L.SortType) :=
  Context.Variable (Context.singleton sort) parameterSort ×
    ULift.{max u v w} set

def repeatedSingletonParameter
    {L : Signature.{u, v, w}} (M : Structure.{u, v, w, x} L)
    (sort : L.SortType) (set : Set (M.Carrier sort)) :
    ∀ parameterSort, RepeatedSingletonNames M sort set parameterSort →
      M.Carrier parameterSort :=
  fun _ name ↦ name.1.lookup
    (M.toPrestructure.singletonAssignment sort name.2.down.1)

theorem repeatedSingletonNames_mk_le
    {L : Signature.{u, v, w}} (M : Structure.{u, v, w, x} L)
    (sort : L.SortType) (set : Set (M.Carrier sort)) :
    #(Σ parameterSort, RepeatedSingletonNames M sort set parameterSort) ≤
      #(ULift.{max u v w} set) := by
  let code :
      (Σ parameterSort, RepeatedSingletonNames M sort set parameterSort) →
        Fin 1 × ULift.{max u v w} set := fun name ↦
    (Context.sigmaVariableEquiv (Context.singleton sort)
      ⟨name.1, name.2.1⟩, name.2.2)
  have hcode : Function.Injective code := by
    intro first second heq
    have hvariable : (⟨first.1, first.2.1⟩ :
        Σ parameterSort,
          Context.Variable (Context.singleton sort) parameterSort) =
        ⟨second.1, second.2.1⟩ :=
      (Context.sigmaVariableEquiv
        (Context.singleton sort)).injective (congrArg Prod.fst heq)
    have hvalue : first.2.2 = second.2.2 := congrArg Prod.snd heq
    rcases first with ⟨firstSort, firstVariable, firstValue⟩
    rcases second with ⟨secondSort, secondVariable, secondValue⟩
    cases hvariable
    cases hvalue
    rfl
  calc
    #(Σ parameterSort, RepeatedSingletonNames M sort set parameterSort) ≤
        #(Fin 1 × ULift.{max u v w} set) :=
      Cardinal.mk_le_of_injective hcode
    _ = #(ULift.{max u v w} set) := by simp

/-- Passing a many-sorted parameter subset through an elementary embedding
does not increase the cardinality of its universe-lifted name family. -/
theorem cardinalMk_liftedParameterImage_le
    {L : Signature.{u, v, w}}
    {M : Structure.{u, v, w, x} L} {N : Structure.{u, v, w, y} L}
    (embedding : ElementaryEmbedding M.toPrestructure N.toPrestructure)
    (A : ∀ sort, Set (M.Carrier sort)) :
    Cardinal.lift.{max u v w x}
        #(Σ sort, LiftedSubsetNames N (embedding.parameterImage A) sort) ≤
      Cardinal.lift.{max u v w y}
        #(Σ sort, LiftedSubsetNames M A sort) := by
  let preimage :
      (Σ sort, LiftedSubsetNames N (embedding.parameterImage A) sort) →
        (Σ sort, LiftedSubsetNames M A sort) := fun name ↦
    ⟨name.1, ULift.up
      (embedding.parameterImagePreimage A name.1 name.2.down)⟩
  have hpreimage : Function.Injective preimage := by
    rintro ⟨firstSort, firstName⟩ ⟨secondSort, secondName⟩ heq
    have hsort : firstSort = secondSort := by
      have := congrArg Sigma.fst heq
      exact this
    cases hsort
    congr 1
    apply ULift.ext
    apply Subtype.ext
    rw [← embedding.map_parameterImagePreimage A firstSort firstName.down,
      ← embedding.map_parameterImagePreimage A firstSort secondName.down]
    have hsource :
        (embedding.parameterImagePreimage A firstSort firstName.down).1 =
          (embedding.parameterImagePreimage A firstSort secondName.down).1 := by
      have hsourceLifted :
          (preimage ⟨firstSort, firstName⟩).2 =
            (preimage ⟨firstSort, secondName⟩).2 :=
        eq_of_heq (Sigma.mk.inj_iff.mp heq).2
      exact congrArg (fun name ↦ name.down.1) hsourceLifted
    rw [hsource]
  exact Cardinal.lift_mk_le_lift_mk_of_injective hpreimage

/-- Aleph-one saturation forces every separated sort carrier to be complete.
The proof realizes in the structure the completion type of a Cauchy
sequence over its countable range. -/
theorem IsSaturated.completeSpace_carrier
    {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
    {kappa : Cardinal.{max u v w x}}
    (hsaturated : IsSaturated M.toPrestructure kappa)
    (halephOne : ℵ₁ ≤ kappa) (sort : L.SortType) :
    CompleteSpace (M.Carrier sort) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro sequence hsequence
  let completionEmbedding :=
    M.toPrestructure.completionElementaryEmbedding
  have hcompletionCauchy : CauchySeq
      (fun n ↦ completionEmbedding sort (sequence n)) := by
    rw [Metric.cauchySeq_iff] at hsequence ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hsequence ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    simpa only [(completionEmbedding.toEmbedding.isometry sort).dist_eq] using
      hN m hm n hn
  letI : CompleteSpace (M.toPrestructure.completion.Carrier sort) :=
    show CompleteSpace (M.toPrestructure.CompletedCarrier sort) from inferInstance
  obtain ⟨completionLimit, hcompletionLimit⟩ :=
    cauchySeq_tendsto_of_complete hcompletionCauchy
  let rangeSet : Set (M.Carrier sort) := Set.range sequence
  let Parameters := RepeatedSingletonNames M sort rangeSet
  let targetParameter : ∀ parameterSort, Parameters parameterSort →
      M.Carrier parameterSort :=
    repeatedSingletonParameter M sort rangeSet
  let sourceParameter : ∀ parameterSort, Parameters parameterSort →
      M.toPrestructure.completion.Carrier parameterSort :=
    fun parameterSort name ↦
      completionEmbedding parameterSort (targetParameter parameterSort name)
  have hparametersSmall : #(Σ parameterSort,
      Parameters parameterSort) < kappa := by
    haveI : Countable rangeSet := (Set.countable_range sequence).to_subtype
    exact (repeatedSingletonNames_mk_le M sort rangeSet).trans_lt
      ((Cardinal.mk_le_aleph0_iff.mpr inferInstance).trans_lt
        (Cardinal.aleph0_lt_aleph_one.trans_le halephOne))
  have hparametersSame : ParameterInterpretationsHaveSameType
      M.toPrestructure.completion.toPrestructure M.toPrestructure
      sourceParameter targetParameter := by
    intro arity domain formula names
    exact (completionEmbedding.map_formula formula
      (fun i ↦ targetParameter (domain i) (names i))).symm
  obtain ⟨targetTuple, htargetType⟩ :=
    hsaturated.exists_parameterizedTuple_sameType_of_parameterSameType
      sourceParameter targetParameter hparametersSmall hparametersSame
      (M.toPrestructure.completion.singletonAssignment sort completionLimit)
  refine ⟨targetTuple 0, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.tendsto_atTop] at hcompletionLimit
  obtain ⟨N, hN⟩ := hcompletionLimit ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  let rangeName : rangeSet := ⟨sequence n, ⟨n, rfl⟩⟩
  let name : Parameters sort :=
    ⟨Context.Variable.ofIndex 0, ULift.up rangeName⟩
  have hformula := htargetType.formulaValue_eq
    (ParameterizedFormula.pointDistanceParameter name)
  have hnormalized : normalizedDistance M.toPrestructure.completion.toPrestructure
        sort completionLimit (completionEmbedding sort (sequence n)) =
      normalizedDistance M.toPrestructure sort (targetTuple 0) (sequence n) := by
    simpa only [ParameterizedFormula.pointDistanceParameter,
      ParameterizedFormula.assignment, TupleVariableSource.value,
      Context.Variable.lookup, Prestructure.singletonAssignment,
      sourceParameter, targetParameter, repeatedSingletonParameter,
      name, rangeName, Parameters] using hformula
  have hnndist :=
    (normalizedDistance_eq_iff_nndist_eq
      M.toPrestructure.completion.toPrestructure M.toPrestructure sort
      completionLimit (completionEmbedding sort (sequence n))
      (targetTuple 0) (sequence n)).mp hnormalized
  have hdist : dist completionLimit (completionEmbedding sort (sequence n)) =
      dist (targetTuple 0) (sequence n) := by
    simpa only [coe_nndist] using
      congrArg Subtype.val hnndist
  calc
    dist (sequence n) (targetTuple 0) =
        dist (targetTuple 0) (sequence n) := dist_comm _ _
    _ = dist completionLimit (completionEmbedding sort (sequence n)) :=
      hdist.symm
    _ = dist (completionEmbedding sort (sequence n)) completionLimit :=
      dist_comm _ _
    _ < ε := hN n hn

/-- The realization set of a noncompact complete one-type in a saturated
structure has at least the saturation cardinal many points. -/
theorem cardinal_le_pointTypeRealizations_of_not_isCompact
    {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
    {kappa : Cardinal.{max u v w x}}
    (hsaturated : IsSaturated M.toPrestructure kappa)
    (hinfinite : Cardinal.aleph0 ≤ kappa)
    (A : ∀ sort, Set (M.Carrier sort)) (sort : L.SortType)
    (point : M.Carrier sort)
    (hsmall : #(Σ parameterSort,
      LiftedSubsetNames M A parameterSort) < kappa)
    [CompleteSpace (M.Carrier sort)]
    (hnotCompact : ¬ IsCompact (pointTypeRealizations M A sort point)) :
    kappa ≤ Cardinal.lift.{max u v w} #(pointTypeRealizations M A sort point) := by
  classical
  let realizationSet := pointTypeRealizations M A sort point
  by_contra hcard
  have hrealizationsSmall : Cardinal.lift.{max u v w}
      #realizationSet < kappa := lt_of_not_ge hcard
  have hclosed : IsClosed realizationSet :=
    isClosed_pointTypeRealizations M A sort point
  have hnotTotallyBounded : ¬ TotallyBounded realizationSet := by
    intro htotallyBounded
    exact hnotCompact (htotallyBounded.isCompact_of_isClosed hclosed)
  have hseparation : ∃ ε : ℝ, 0 < ε ∧
      ∀ centers : Set (M.Carrier sort), centers.Finite →
        ∃ value ∈ realizationSet, ∀ center ∈ centers,
          ε ≤ dist value center := by
    rw [Metric.totallyBounded_iff] at hnotTotallyBounded
    push Not at hnotTotallyBounded
    obtain ⟨ε, hε, hnoCover⟩ := hnotTotallyBounded
    refine ⟨ε, hε, fun centers hcenters ↦ ?_⟩
    obtain ⟨value, hvalue, hvalueNotCovered⟩ :=
      Set.not_subset.mp (hnoCover centers hcenters)
    refine ⟨value, hvalue, ?_⟩
    intro center hcenter
    have hnotBall : value ∉ Metric.ball center ε := by
      intro hball
      exact hvalueNotCovered
        (Set.mem_iUnion_of_mem center
          (Set.mem_iUnion_of_mem hcenter hball))
    simpa [Metric.mem_ball, dist_comm] using hnotBall
  obtain ⟨ε, hε, hseparated⟩ := hseparation
  let η : ℝ := min (ε / (L.metricBound sort : ℝ)) 1
  have hη : 0 < η := lt_min
    (div_pos hε (by exact_mod_cast L.metricBound_pos sort)) zero_lt_one
  obtain ⟨q, hqpos, hqη⟩ := exists_rat_btwn hη
  have hqone : (q : ℝ) ≤ 1 :=
    (hqη.trans_le (min_le_right _ _)).le
  let threshold : RationalTruthValue := ⟨q, by
    constructor
    · exact_mod_cast hqpos.le
    · exact_mod_cast hqone⟩
  have hqε : (q : ℝ) * (L.metricBound sort : ℝ) < ε :=
    (lt_div_iff₀ (by exact_mod_cast L.metricBound_pos sort)).mp
      (hqη.trans_le (min_le_left _ _))
  let RepeatedNames := RepeatedSingletonNames M sort realizationSet
  let Parameters := fun parameterSort ↦
    LiftedSubsetNames M A parameterSort ⊕ RepeatedNames parameterSort
  let parameter : ∀ parameterSort, Parameters parameterSort →
      M.Carrier parameterSort := fun parameterSort name ↦
    Sum.elim (liftedSubsetParameter M A parameterSort)
      (repeatedSingletonParameter M sort realizationSet parameterSort) name
  let inclusion : ∀ parameterSort, LiftedSubsetNames M A parameterSort →
      Parameters parameterSort := fun _ name ↦ Sum.inl name
  have hrepeatedSmall : #(Σ parameterSort,
      RepeatedNames parameterSort) < kappa := by
    exact (repeatedSingletonNames_mk_le M sort realizationSet).trans_lt
      (by simpa only [Cardinal.mk_uLift] using hrealizationsSmall)
  have hparametersSmall : #(Σ parameterSort,
      Parameters parameterSort) < kappa := by
    unfold Parameters
    rw [← hasCardinalLT_iff_cardinal_mk_lt]
    rw [hasCardinalLT_iff_of_equiv
        (Equiv.sigmaSumDistrib (LiftedSubsetNames M A) RepeatedNames) kappa,
      hasCardinalLT_sum_iff _ _ kappa hinfinite]
    exact ⟨(hasCardinalLT_iff_cardinal_mk_lt _ kappa).2 hsmall,
      (hasCardinalLT_iff_cardinal_mk_lt _ kappa).2 hrepeatedSmall⟩
  let sourceTuple := M.toPrestructure.singletonAssignment sort point
  let sourceType : TuplePartialType L (LiftedSubsetNames M A)
      (Context.singleton sort) :=
    TuplePartialType.completeType M.toPrestructure
      (liftedSubsetParameter M A) sourceTuple
  let repeatedName (name : realizationSet) : RepeatedNames sort :=
    ⟨Context.Variable.ofIndex 0, ULift.up name⟩
  let distanceCondition (name : realizationSet) :
      ParameterizedFormulaCondition L Parameters (Context.singleton sort) :=
    ParameterizedFormula.pointDistanceLowerCondition
      (Sum.inr (repeatedName name)) threshold
  let extendedType : TuplePartialType L Parameters
      (Context.singleton sort) :=
    { condition |
      (∃ original ∈ sourceType,
        condition = original.reindexParameters inclusion) ∨
      ∃ name, condition = distanceCondition name }
  have hextendedFinite : extendedType.FinitelySatisfiableIn
      M.toPrestructure parameter := by
    intro fragment hfragment
    let DistanceMember := { condition // condition ∈ fragment ∧
      ∃ name, condition = distanceCondition name }
    let selectedName (condition : DistanceMember) : realizationSet :=
      Classical.choose condition.2.2
    have hselectedName (condition : DistanceMember) :
        condition.1 = distanceCondition (selectedName condition) :=
      Classical.choose_spec condition.2.2
    let centers : Set (M.Carrier sort) :=
      Set.range (fun condition : DistanceMember ↦
        (selectedName condition).1)
    letI : Finite DistanceMember := Finite.of_injective
      (fun condition : DistanceMember ↦
        (⟨condition.1, condition.2.1⟩ : { condition // condition ∈ fragment })) (by
        intro first second heq
        apply Subtype.ext
        exact congrArg (fun condition : { condition // condition ∈ fragment } ↦
          condition.1) heq)
    have hcentersFinite : centers.Finite := Set.finite_range _
    obtain ⟨value, hvalue, hfar⟩ :=
      hseparated centers hcentersFinite
    refine ⟨M.toPrestructure.singletonAssignment sort value, ?_⟩
    intro condition hcondition
    rcases hfragment condition hcondition with hsource | hdistance
    · obtain ⟨original, horiginal, rfl⟩ := hsource
      rw [ParameterizedFormulaCondition.satisfiedBy_reindexParameters]
      have hsame := tuplesHaveSameTypeOver_iff.mp hvalue
      exact (hsame original).mp horiginal
    · let member : DistanceMember :=
        ⟨condition, hcondition, hdistance⟩
      have hconditionEq : condition =
          distanceCondition (selectedName member) := hselectedName member
      rw [hconditionEq]
      rw [ParameterizedFormula.pointDistanceLowerCondition_satisfiedBy_iff]
      change (q : ℝ) ≤ normalizedDistance M.toPrestructure sort value
        (selectedName member).1
      rw [normalizedDistance_coe, NNReal.coe_div]
      apply (le_div_iff₀ (by exact_mod_cast L.metricBound_pos sort)).2
      exact hqε.le.trans (hfar (selectedName member).1
        ⟨member, rfl⟩)
  obtain ⟨tuple, htuple⟩ := hsaturated Parameters parameter
    hparametersSmall 1 (Context.singleton sort) extendedType hextendedFinite
  have hsourceRealized : sourceType.RealizedBy M.toPrestructure
      (liftedSubsetParameter M A) tuple := by
    intro condition hcondition
    have hsatisfied := htuple
      (condition.reindexParameters inclusion)
      (Or.inl ⟨condition, hcondition, rfl⟩)
    exact (ParameterizedFormulaCondition.satisfiedBy_reindexParameters
      condition inclusion M.toPrestructure parameter tuple).mp hsatisfied
  have hsame : ParameterizedTuplesHaveSameType
      M.toPrestructure M.toPrestructure
      (liftedSubsetParameter M A) (liftedSubsetParameter M A)
      sourceTuple tuple :=
    ParameterizedTuplesHaveSameType.of_satisfiedBy_imp
      (fun condition hcondition ↦ hsourceRealized condition hcondition)
  have htupleEq : tuple =
      M.toPrestructure.singletonAssignment sort (tuple 0) := by
    funext i
    fin_cases i
    rfl
  have htupleMem : tuple 0 ∈ realizationSet := by
    change TuplesHaveSameTypeOver M A (Context.singleton sort)
      sourceTuple (M.toPrestructure.singletonAssignment sort (tuple 0))
    rw [tuplesHaveSameTypeOver_iff, ← htupleEq]
    exact hsame
  let selfName : realizationSet := ⟨tuple 0, htupleMem⟩
  have hself := htuple (distanceCondition selfName)
    (Or.inr ⟨selfName, rfl⟩)
  rw [ParameterizedFormula.pointDistanceLowerCondition_satisfiedBy_iff]
    at hself
  change (q : ℝ) ≤ normalizedDistance M.toPrestructure sort
    (tuple 0) (tuple 0) at hself
  simp only [normalizedDistance_coe, nndist_self, zero_div,
    NNReal.coe_zero] at hself
  exact (not_le_of_gt hqpos) hself

/-- Henson--Téllez Proposition 1.10 for realized one-types: a
nonalgebraic point over a small base in a saturated, strongly homogeneous
structure has at least the saturation cardinal many realizations of its
complete type. -/
theorem cardinal_le_pointTypeRealizations_of_not_mem_algebraicClosure
    {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
    {kappa : Cardinal.{max u v w x}}
    (hsaturated : IsSaturated M.toPrestructure kappa)
    (hhomogeneous : IsStronglyHomogeneous M kappa)
    (halephOne : ℵ₁ ≤ kappa)
    (A : ∀ sort, Set (M.Carrier sort)) (sort : L.SortType)
    (point : M.Carrier sort)
    (hsmall : #(Σ parameterSort,
      LiftedSubsetNames M A parameterSort) < kappa)
    (hpoint : point ∉ algebraicClosure M A sort) :
    kappa ≤ Cardinal.lift.{max u v w}
      #(pointTypeRealizations M A sort point) := by
  letI : CompleteSpace (M.Carrier sort) :=
    hsaturated.completeSpace_carrier halephOne sort
  apply cardinal_le_pointTypeRealizations_of_not_isCompact
    hsaturated (Cardinal.aleph0_lt_aleph_one.le.trans halephOne)
      A sort point hsmall
  intro hcompact
  exact hpoint ((mem_algebraicClosure_iff_isCompact_pointTypeRealizations
    hsaturated hhomogeneous halephOne A hsmall).2 hcompact)

/-- The automorphism-orbit form of the nonalgebraic lower bound. -/
theorem cardinal_le_automorphismOrbit_of_not_mem_algebraicClosure
    {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
    {kappa : Cardinal.{max u v w x}}
    (hsaturated : IsSaturated M.toPrestructure kappa)
    (hhomogeneous : IsStronglyHomogeneous M kappa)
    (halephOne : ℵ₁ ≤ kappa)
    (A : ∀ sort, Set (M.Carrier sort)) (sort : L.SortType)
    (point : M.Carrier sort)
    (hsmall : #(Σ parameterSort,
      LiftedSubsetNames M A parameterSort) < kappa)
    (hpoint : point ∉ algebraicClosure M A sort) :
    kappa ≤ Cardinal.lift.{max u v w}
      #(automorphismOrbit M A sort point) := by
  rw [automorphismOrbit_eq_pointTypeRealizations hhomogeneous
    (Cardinal.aleph0_lt_aleph_one.le.trans halephOne)
      A sort point hsmall]
  exact cardinal_le_pointTypeRealizations_of_not_mem_algebraicClosure
    hsaturated hhomogeneous halephOne A sort point hsmall hpoint

/-- Henson--Téllez Proposition 2.3 in an explicit saturated strongly
homogeneous structure.  Algebraicity over algebraic parameters descends to
the smaller base once the saturation cardinal is above the continuum. -/
theorem mem_algebraicClosure_of_mem_algebraicClosure_of_subset_of_saturated
    {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
    {kappa : Cardinal.{max u v w x}}
    (hsaturated : IsSaturated M.toPrestructure kappa)
    (hhomogeneous : IsStronglyHomogeneous M kappa)
    (halephOne : ℵ₁ ≤ kappa) (hcontinuum : 𝔠 < kappa)
    (base parameters : ∀ sort, Set (M.Carrier sort))
    (hbaseSmall : #(Σ parameterSort,
      LiftedSubsetNames M base parameterSort) < kappa)
    (halgebraic : ∀ sort, parameters sort ⊆
      algebraicClosure M base sort)
    (sort : L.SortType) (point : M.Carrier sort)
    (hpoint : point ∈ algebraicClosure M parameters sort) :
    point ∈ algebraicClosure M base sort := by
  by_contra hnotAlgebraic
  have hlower := cardinal_le_automorphismOrbit_of_not_mem_algebraicClosure
    hsaturated hhomogeneous halephOne base sort point hbaseSmall
      hnotAlgebraic
  have hupper :=
    cardinalMk_automorphismOrbit_le_continuum_of_algebraic_parameters
      hhomogeneous
      (Cardinal.aleph0_lt_aleph_one.trans_le halephOne)
      base parameters hbaseSmall halgebraic sort point hpoint
  exact (not_le_of_gt hcontinuum)
    (hlower.trans (Cardinal.lift_le_continuum.mpr hupper))

/-- Algebraic closure is transitive over a small base in the explicit
Henson--Téllez universal-domain setting. -/
theorem algebraicClosure_mono_of_subset_algebraicClosure_of_saturated
    {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
    {kappa : Cardinal.{max u v w x}}
    (hsaturated : IsSaturated M.toPrestructure kappa)
    (hhomogeneous : IsStronglyHomogeneous M kappa)
    (halephOne : ℵ₁ ≤ kappa) (hcontinuum : 𝔠 < kappa)
    (base parameters : ∀ sort, Set (M.Carrier sort))
    (hbaseSmall : #(Σ parameterSort,
      LiftedSubsetNames M base parameterSort) < kappa)
    (halgebraic : ∀ sort, parameters sort ⊆
      algebraicClosure M base sort) :
    ∀ sort, algebraicClosure M parameters sort ⊆
      algebraicClosure M base sort := by
  intro sort point hpoint
  exact mem_algebraicClosure_of_mem_algebraicClosure_of_subset_of_saturated
    hsaturated hhomogeneous halephOne hcontinuum base parameters hbaseSmall
      halgebraic sort point hpoint

/-- Algebraic closure is idempotent over every small base in a sufficiently
saturated, strongly homogeneous structure. -/
theorem algebraicClosure_idempotent_of_saturated
    {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
    {kappa : Cardinal.{max u v w x}}
    (hsaturated : IsSaturated M.toPrestructure kappa)
    (hhomogeneous : IsStronglyHomogeneous M kappa)
    (halephOne : ℵ₁ ≤ kappa) (hcontinuum : 𝔠 < kappa)
    (A : ∀ sort, Set (M.Carrier sort))
    (hsmall : #(Σ parameterSort,
      LiftedSubsetNames M A parameterSort) < kappa) :
    ∀ sort, algebraicClosure M (algebraicClosure M A) sort =
      algebraicClosure M A sort := by
  intro sort
  apply Set.Subset.antisymm
  · exact algebraicClosure_mono_of_subset_algebraicClosure_of_saturated
      hsaturated hhomogeneous halephOne hcontinuum A
        (algebraicClosure M A) hsmall (fun _ _ h ↦ h) sort
  · exact algebraicClosure_mono M (subset_algebraicClosure M A) sort

/-- Algebraicity over algebraic parameters descends in every complete
structure.  The proof embeds the structure into a sufficiently large
explicit universal domain, applies the saturated Henson--Téllez theorem
there, and reflects algebraicity through exact BBHU Proposition 10.5. -/
theorem algebraicClosure_mono_of_subset_algebraicClosure
    {L : Signature.{u, v, w}} (M : Structure.{u, v, w, x} L)
    [∀ sort, CompleteSpace (M.Carrier sort)]
    (base parameters : ∀ sort, Set (M.Carrier sort))
    (halgebraic : ∀ sort, parameters sort ⊆
      algebraicClosure M base sort) :
    ∀ sort, algebraicClosure M parameters sort ⊆
      algebraicClosure M base sort := by
  let baseCardinality : Cardinal.{max u v w x} :=
    #(Σ parameterSort, LiftedSubsetNames M base parameterSort)
  let bound : Cardinal.{max u v w x} :=
    max ℵ₁ (max 𝔠 baseCardinality)
  let kappa : Cardinal.{max u v w x} := Order.succ bound
  have halephOne : ℵ₁ ≤ kappa :=
    (le_max_left ℵ₁ (max 𝔠 baseCardinality)).trans (Order.le_succ bound)
  have hinfinite : ℵ₀ ≤ kappa :=
    Cardinal.aleph0_lt_aleph_one.le.trans halephOne
  have hcontinuum : 𝔠 < kappa :=
    ((le_max_left 𝔠 baseCardinality).trans
      (le_max_right ℵ₁ (max 𝔠 baseCardinality))).trans_lt
        (Order.lt_succ bound)
  let theory := Theory.completeTheory M.toPrestructure
  let U := HomogeneousChainConstruction.universalDomain M theory
    (Theory.models_completeTheory M.toPrestructure) kappa hinfinite
  let embedding := HomogeneousChainConstruction.universalDomainEmbedding M
    theory (Theory.models_completeTheory M.toPrestructure) kappa hinfinite
  have himageSmall : #(Σ parameterSort,
      LiftedSubsetNames U.model (embedding.parameterImage base)
        parameterSort) < kappa := by
    have himageCard := cardinalMk_liftedParameterImage_le embedding base
    have hbaseBound : baseCardinality ≤ bound :=
      (le_max_right 𝔠 baseCardinality).trans
        (le_max_right ℵ₁ (max 𝔠 baseCardinality))
    have himageBase : #(Σ parameterSort,
        LiftedSubsetNames U.model (embedding.parameterImage base)
          parameterSort) ≤ baseCardinality := by
      simpa only [Cardinal.lift_id, baseCardinality] using himageCard
    exact himageBase.trans_lt
      (hbaseBound.trans_lt (Order.lt_succ bound))
  letI : ∀ sort, CompleteSpace (U.model.Carrier sort) :=
    fun sort ↦ U.saturated.completeSpace_carrier halephOne sort
  intro sort point hpoint
  have hmapPoint : embedding sort point ∈
      algebraicClosure U.model
        (embedding.parameterImage parameters) sort :=
    embedding.map_mem_algebraicClosure parameters sort point hpoint
  have hmapParameters : ∀ parameterSort,
      embedding.parameterImage parameters parameterSort ⊆
        algebraicClosure U.model (embedding.parameterImage base)
          parameterSort := by
    intro parameterSort image himage
    obtain ⟨source, hsource, rfl⟩ := himage
    exact embedding.map_mem_algebraicClosure base parameterSort source
      (halgebraic parameterSort hsource)
  have hmapBase : embedding sort point ∈
      algebraicClosure U.model (embedding.parameterImage base) sort :=
    mem_algebraicClosure_of_mem_algebraicClosure_of_subset_of_saturated
      U.saturated U.stronglyHomogeneous halephOne hcontinuum
      (embedding.parameterImage base) (embedding.parameterImage parameters)
      himageSmall hmapParameters sort (embedding sort point) hmapPoint
  exact embedding.mem_algebraicClosure_of_map_mem base sort point hmapBase

/-- Algebraic closure is idempotent in every complete continuous
structure. -/
theorem algebraicClosure_idempotent
    {L : Signature.{u, v, w}} (M : Structure.{u, v, w, x} L)
    [∀ sort, CompleteSpace (M.Carrier sort)]
    (A : ∀ sort, Set (M.Carrier sort)) :
    ∀ sort, algebraicClosure M (algebraicClosure M A) sort =
      algebraicClosure M A sort := by
  intro sort
  apply Set.Subset.antisymm
  · exact algebraicClosure_mono_of_subset_algebraicClosure M A
      (algebraicClosure M A) (fun _ _ h ↦ h) sort
  · exact algebraicClosure_mono M (subset_algebraicClosure M A) sort

end

end ContinuousLogic
