import ConditionalKernelsNondividing.InvariantAlgebraicClosure

/-! A named realized point determines its global type, and invariance makes it definable. -/

namespace ContinuousLogic.CompleteTypeSpace

noncomputable section

universe u v w x z

variable {L : Signature.{u, v, w}} {U : Structure.{u, v, w, x} L} {s : L.SortType}

/-- A singleton global type agreeing with a point's type over parameters that
name that very point is already its realized global type. No stability,
saturation, homogeneity, or smallness hypothesis is needed. -/
theorem eq_realizedType_of_restriction_namedPoint
    {Names : L.SortType → Type z} {parameter : ∀ r, Names r → U.Carrier r}
    (point : U.Carrier s) (name : Names s) (hname : parameter s name = point)
    {q : OverModel U.toPrestructure (Context.singleton s)}
    (hbase : parameterRestriction parameter U.toPrestructure (fun _ a => a) q =
      realizedType U.toPrestructure parameter (U.toPrestructure.singletonAssignment s point)) :
    q = realizedType U.toPrestructure (fun _ a => a) (U.toPrestructure.singletonAssignment s point) := by
  let W := ReducedProduct.completedReducedProduct (realizingUltrafilter q) (fun _ => U.toPrestructure)
  let e : ElementaryEmbedding U.toPrestructure W.toPrestructure := ultrapowerElementaryEmbedding q
  let tuple : W.toPrestructure.Assignment (Context.singleton s) := ultrapowerTuple q
  have hreal : typeOfElementaryExtension (parameter := fun _ a => a) e tuple = q :=
    Subtype.ext (realizedCompleteTypeProfile_ultrapowerTuple q)
  have hrestriction : typeOfElementaryExtension (parameter := parameter) e tuple =
      realizedType U.toPrestructure parameter (U.toPrestructure.singletonAssignment s point) :=
    (parameterRestriction_typeOfElementaryExtension (parameter := fun _ a => a) parameter e tuple).symm.trans
      ((congrArg (parameterRestriction parameter U.toPrestructure (fun _ a => a)) hreal).trans hbase)
  have hv := congrArg (fun p => p.1 (ParameterizedFormula.pointDistanceParameter name)) hrestriction
  simp only [typeOfElementaryExtension_apply, realizedType_apply,
    ParameterizedFormula.value_pointDistanceParameter, Prestructure.singletonAssignment_zero, hname] at hv
  have hzero : normalizedDistance W.toPrestructure s (tuple 0) (e s point) = trueValue :=
    hv.trans ((normalizedDistance_eq_trueValue_iff U.toPrestructure s point point).mpr (nndist_self point))
  have heq : tuple 0 = e s point :=
    W.eq_of_nndist_eq_zero ((normalizedDistance_eq_trueValue_iff W.toPrestructure s (tuple 0) (e s point)).mp hzero)
  have htuple : tuple = e.toEmbedding.mapAssignment (U.toPrestructure.singletonAssignment s point) := by
    funext i
    rw [Fin.fin_one_eq_zero i]
    exact heq
  rw [htuple, typeOfElementaryExtension_mapAssignment] at hreal
  exact hreal.symm

/-- If a global invariant singleton type is the realized type of a point,
that point belongs to the definable closure of the small invariance base. -/
theorem mem_definableClosure_of_invariant_realizedType
    {A : ∀ r, Set (U.Carrier r)}
    {κ : Cardinal.{max u v w x}} (hsat : IsSaturated U.toPrestructure κ)
    (hhom : IsStronglyHomogeneous U κ) (hκ : Cardinal.aleph0 ≤ κ)
    (hA : Cardinal.mk (Σ r, LiftedSubsetNames U A r) < κ)
    {point : U.Carrier s} {q : OverModel U.toPrestructure (Context.singleton s)}
    (hq : IsInvariantOver (liftedSubsetParameter U A) q)
    (hreal : q = realizedType U.toPrestructure (fun _ a => a)
      (U.toPrestructure.singletonAssignment s point)) :
    point ∈ definableClosure U A s := by
  apply automorphismFixedPoints_subset_definableClosure hsat hhom hκ A s hA
  intro σ hσ
  have hv := hq σ (fun r a => hσ r a.down.1 a.down.2)
    (ParameterizedFormula.pointDistanceParameter (Parameters := U.Carrier) point)
  rw [hreal] at hv
  simp only [realizedType_apply, ParameterizedFormula.value_reindexParameters,
    ParameterizedFormula.value_pointDistanceParameter, Prestructure.singletonAssignment_zero] at hv
  apply Eq.symm
  apply U.eq_of_nndist_eq_zero
  apply (normalizedDistance_eq_trueValue_iff U.toPrestructure s point (σ s point)).mp
  exact hv.trans ((normalizedDistance_eq_trueValue_iff U.toPrestructure s point point).mpr (nndist_self point))

end

end ContinuousLogic.CompleteTypeSpace
