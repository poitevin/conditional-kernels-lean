import ContinuousLogic.Types.AlgebraicElementaryExtension
import ContinuousLogic.Types.Metric

/-! Algebraic point types cannot acquire new realizations in a complete elementary extension. -/

namespace ContinuousLogic

noncomputable section

open Set

universe u v w x y

/-- Every realization in an elementary extension of the base type of an algebraic
source point already lies in the source image. There are no saturation, homogeneity,
stability, or cardinal assumptions. -/
theorem ElementaryEmbedding.mem_range_of_algebraicType
    {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
    {N : Structure.{u, v, w, y} L}
    (e : ElementaryEmbedding M.toPrestructure N.toPrestructure)
    (A : ∀ s, Set (M.Carrier s)) {s : L.SortType}
    [CompleteSpace (M.Carrier s)] [CompleteSpace (N.Carrier s)]
    {point : M.Carrier s} (hpoint : point ∈ algebraicClosure M A s)
    (tuple : N.toPrestructure.Assignment (Context.singleton s))
    (htype : CompleteTypeSpace.typeOfElementaryExtension
      (parameter := fun _ (a : A _) => a.1) e tuple =
      CompleteTypeSpace.realizedType M.toPrestructure (fun _ (a : A _) => a.1)
        (M.toPrestructure.singletonAssignment s point)) :
    tuple 0 ∈ range (e s) := by
  letI : T0Space (M.Carrier s) :=
    ⟨fun {_ _} h => M.eq_of_nndist_eq_zero <| NNReal.coe_eq_zero.mp <| by
      rw [← dist_nndist]
      exact Metric.inseparable_iff.mp h⟩
  letI : T0Space (N.Carrier s) :=
    ⟨fun {_ _} h => N.eq_of_nndist_eq_zero <| NNReal.coe_eq_zero.mp <| by
      rw [← dist_nndist]
      exact Metric.inseparable_iff.mp h⟩
  letI : MetricSpace (M.Carrier s) := MetricSpace.ofT0PseudoMetricSpace (M.Carrier s)
  letI : MetricSpace (N.Carrier s) := MetricSpace.ofT0PseudoMetricSpace (N.Carrier s)
  obtain ⟨K, hK, hpointK, hdef⟩ := hpoint
  have hnonempty : K.Nonempty := ⟨point, hpointK⟩
  obtain ⟨predicate, hpredicate⟩ := hdef
  let extension := predicate.extendToParameterImage e
  let ambient : Set (N.Carrier s) := extension.sortZeroSet
  have hdistance : extension.toFun = fun t =>
      normalizedSetDistance N.toPrestructure s ambient (t 0) := by
    funext t
    exact predicate.extend_eq_normalizedSetDistance_sortZeroSet K hnonempty hpredicate e t
  have hdefAmbient : IsDefinableSetOver N (e.parameterImage A) ambient := ⟨extension, hdistance⟩
  have hcontinuous : Continuous (fun a : N.Carrier s =>
      extension (N.toPrestructure.singletonAssignment s a)) := by
    apply extension.uniformContinuous.continuous.comp
    apply continuous_pi
    intro i
    fin_cases i
    exact continuous_id
  have hclosed : IsClosed ambient := isClosed_singleton.preimage hcontinuous
  have hpreimage : e s ⁻¹' ambient = K := by
    ext a
    change predicate.extend e (N.toPrestructure.singletonAssignment s (e s a)) = trueValue ↔ a ∈ K
    have hsingleton : N.toPrestructure.singletonAssignment s (e s a) =
        e.toEmbedding.mapAssignment (M.toPrestructure.singletonAssignment s a) := by
      funext i
      fin_cases i
      rfl
    rw [hsingleton, StructureDefinablePredicate.extend_mapAssignment,
      congrFun hpredicate (M.toPrestructure.singletonAssignment s a)]
    exact normalizedSetDistance_eq_trueValue_iff_mem M.toPrestructure s hnonempty hK.isClosed a
  have hcompact : IsCompact (e s ⁻¹' ambient) := hpreimage.symm ▸ hK
  apply hdefAmbient.subset_range_of_isCompact_preimage e A s hclosed hcompact
  have hsingleton : N.toPrestructure.singletonAssignment s (tuple 0) = tuple := by
    funext i
    rw [Fin.fin_one_eq_zero i]
    rfl
  change predicate.extend e (N.toPrestructure.singletonAssignment s (tuple 0)) = trueValue
  rw [hsingleton, StructureDefinablePredicate.extend_apply, htype,
    StructureDefinablePredicate.toContinuousMap_realizedType,
    congrFun hpredicate (M.toPrestructure.singletonAssignment s point)]
  exact (normalizedSetDistance_eq_trueValue_iff_mem M.toPrestructure s hnonempty hK.isClosed point).mpr hpointK

end

end ContinuousLogic
