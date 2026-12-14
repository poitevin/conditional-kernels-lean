import ConditionalKernelsNondividing.AlgebraicTypeRealization
import ConditionalKernelsNondividing.StableStationaryExtensions

/-! Invariant extensions force algebraic points to be definable over their real base. -/

namespace ContinuousLogic.CompleteTypeSpace

noncomputable section

universe u v w x

variable {L : Signature.{u, v, w}} {U : Structure.{u, v, w, x} L}
    {A : ∀ s, Set (U.Carrier s)} {s : L.SortType}

private theorem fixed_of_invariant_realizedType
    {q : OverModel U.toPrestructure (Context.singleton s)}
    (hq : IsInvariantOver (liftedSubsetParameter U A) q)
    {point : U.Carrier s}
    (hreal : q = realizedType U.toPrestructure (fun _ a => a)
      (U.toPrestructure.singletonAssignment s point))
    (σ : Isomorphism U.toPrestructure U.toPrestructure) (hσ : σ.Fixes A) :
    σ s point = point := by
  have hv := hq σ (fun r a => hσ r a.down.1 a.down.2)
    (ParameterizedFormula.pointDistanceParameter (Parameters := U.Carrier) point)
  rw [hreal] at hv
  simp only [realizedType_apply, ParameterizedFormula.value_reindexParameters,
    ParameterizedFormula.value_pointDistanceParameter, Prestructure.singletonAssignment_zero] at hv
  apply Eq.symm
  apply U.eq_of_nndist_eq_zero
  apply (normalizedDistance_eq_trueValue_iff U.toPrestructure s point (σ s point)).mp
  exact hv.trans ((normalizedDistance_eq_trueValue_iff U.toPrestructure s point point).mpr (nndist_self point))

/-- An invariant extension of an algebraic point type is the realized global type of
that same point. Completeness returns its ultrapower realization to the source;
homogeneity and invariance then identify it. No smallness of acl(A) is required. -/
theorem eq_realizedType_of_invariant_of_algebraicRestriction
    [∀ r, CompleteSpace (U.Carrier r)]
    {κ : Cardinal.{max u v w x}} (hhom : IsStronglyHomogeneous U κ)
    (hκ : Cardinal.aleph0 ≤ κ)
    (hA : Cardinal.mk (Σ r, LiftedSubsetNames U A r) < κ)
    {point : U.Carrier s} (halgebraic : point ∈ algebraicClosure U A s)
    {q : OverModel U.toPrestructure (Context.singleton s)}
    (hq : IsInvariantOver (liftedSubsetParameter U A) q)
    (hbase : parameterRestriction (liftedSubsetParameter U A) U.toPrestructure (fun _ a => a) q =
      realizedType U.toPrestructure (liftedSubsetParameter U A)
        (U.toPrestructure.singletonAssignment s point)) :
    q = realizedType U.toPrestructure (fun _ a => a) (U.toPrestructure.singletonAssignment s point) := by
  let V := ReducedProduct.completedReducedProduct (realizingUltrafilter q) (fun _ => U.toPrestructure)
  let e : ElementaryEmbedding U.toPrestructure V.toPrestructure := ultrapowerElementaryEmbedding q
  let tuple : V.toPrestructure.Assignment (Context.singleton s) := ultrapowerTuple q
  have hreal : typeOfElementaryExtension (parameter := fun _ a => a) e tuple = q :=
    Subtype.ext (realizedCompleteTypeProfile_ultrapowerTuple q)
  have hlift : typeOfElementaryExtension (parameter := liftedSubsetParameter U A) e tuple =
      realizedType U.toPrestructure (liftedSubsetParameter U A)
        (U.toPrestructure.singletonAssignment s point) := by
    exact (parameterRestriction_typeOfElementaryExtension (parameter := fun _ a => a)
      (liftedSubsetParameter U A) e tuple).symm.trans
        ((congrArg (parameterRestriction (liftedSubsetParameter U A) U.toPrestructure (fun _ a => a))
          hreal).trans hbase)
  have hsubtype : typeOfElementaryExtension (parameter := fun _ (a : A _) => a.1) e tuple =
      realizedType U.toPrestructure (fun _ (a : A _) => a.1)
        (U.toPrestructure.singletonAssignment s point) := by
    apply CompleteTypeSpace.ext
    intro φ
    have hv := congrFun (congrArg Subtype.val hlift) (φ.reindexParameters (fun _ a => ULift.up a))
    simpa only [typeOfElementaryExtension_apply, realizedType_apply,
      ParameterizedFormula.value_reindexParameters, liftedSubsetParameter] using hv
  obtain ⟨source, hsource⟩ := e.mem_range_of_algebraicType A halgebraic tuple hsubtype
  have htuple : tuple = e.toEmbedding.mapAssignment (U.toPrestructure.singletonAssignment s source) := by
    funext i
    rw [Fin.fin_one_eq_zero i]
    exact hsource.symm
  have hqsource : q = realizedType U.toPrestructure (fun _ a => a)
      (U.toPrestructure.singletonAssignment s source) := by
    rw [htuple, typeOfElementaryExtension_mapAssignment] at hreal
    exact hreal.symm
  have hsame : TuplesHaveSameTypeOver U A (Context.singleton s)
      (U.toPrestructure.singletonAssignment s source) (U.toPrestructure.singletonAssignment s point) := by
    rw [hqsource, parameterRestriction_realizedType] at hbase
    exact hbase
  obtain ⟨σ, hσ, hmove⟩ := (tuplesHaveSameTypeOver_iff_exists_automorphism hhom hκ A
    (Context.singleton s) (U.toPrestructure.singletonAssignment s source)
    (U.toPrestructure.singletonAssignment s point) hA).mp hsame
  have hpoint := congrFun hmove 0
  change σ s source = point at hpoint
  have heq : source = point := (fixed_of_invariant_realizedType hq hqsource σ hσ).symm.trans hpoint
  simpa only [heq] using hqsource

/-- If all finite real tuple types have invariant extensions over a small base,
its algebraic and definable closures coincide. This needs no stability assumption
and no independent bound on the algebraic closure. -/
theorem HasInvariantExtensions.algebraicClosure_eq_definableClosure
    [∀ r, CompleteSpace (U.Carrier r)]
    {κ : Cardinal.{max u v w x}} (hexists : HasInvariantExtensions U A)
    (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
    (hκ : Cardinal.aleph0 ≤ κ)
    (hA : Cardinal.mk (Σ r, LiftedSubsetNames U A r) < κ) :
    algebraicClosure U A = definableClosure U A := by
  funext s
  apply Set.Subset.antisymm
  · intro point hpoint
    obtain ⟨q, hq, hbase⟩ := hexists 1 (Context.singleton s) (U.toPrestructure.singletonAssignment s point)
    have hreal := eq_realizedType_of_invariant_of_algebraicRestriction hhom hκ hA hpoint hq hbase
    apply automorphismFixedPoints_subset_definableClosure hsat hhom hκ A s hA
    exact fixed_of_invariant_realizedType hq hreal
  · exact definableClosure_subset_algebraicClosure U A s

end

end ContinuousLogic.CompleteTypeSpace
