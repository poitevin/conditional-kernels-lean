import ConditionalKernelsNondividing.DecodedCodedBaseRestriction
import ConditionalKernelsNondividing.RealizedInvariantPoints
import ConditionalKernelsNondividing.QuotientRealClosures

/-! Recovering a named imaginary point from a real invariance base of its code type. -/

namespace ContinuousLogic.CountableDefinableMetricQuotientFamily

open CompleteTypeSpace

noncomputable section

universe u v w a x

variable {L : Signature.{u, v, w}} {ι : Type a} {U : Structure.{u, v, w, x} L}
    (F : Schema L ι) (δ : Distances F U.toPrestructure) (h : Approximates F δ)
    (hδ : IsPseudometric F δ)

local notation "V" => expandStructure F U δ h

include hδ in
/-- Suppose a real indexed code type extends the original diagram over A,
which supports a parameter code naming the decoded point. Any small real
invariance base S of that indexed type defines the original imaginary point.
No stability, algebraic-closure bound, or smallness of A is assumed. -/
theorem point_mem_definableClosure_of_invariant_codeExtension
    {κ : Cardinal.{max u v w x}} (hsat : IsSaturated U.toPrestructure κ)
    (hhom : IsStronglyHomogeneous U κ) (hκ : Cardinal.aleph0 < κ)
    {s : (signature F).SortType} (enumeration : ℕ ≃ Fin 1 × ℕ)
    (original : ∀ j, ValueCode F U.toPrestructure ((Context.singleton s) j))
    (q : IndexedGlobalType U.toPrestructure
      (countableCodeArrayContext F (Context.singleton s) enumeration))
    {A : ∀ r, Set (U.Carrier r)}
    (hbase : ∀ n indices,
      parameterRestriction (liftedSubsetParameter U A) U.toPrestructure (fun _ a => a)
        (q.finiteType n indices) =
      realizedType U.toPrestructure (liftedSubsetParameter U A)
        (fun j => countableCodeArrayTuple F (Context.singleton s) enumeration original (indices j)))
    {Names : (signature F).SortType → Type (max u v w a x)}
    (parameter : ∀ r, Names r → (V).Carrier r)
    (code : ∀ r, Names r → ValueCode F U.toPrestructure r)
    (hcodes : ∀ r name, realizeValueCode F δ h (code r name) = parameter r name)
    (hcodeIn : ∀ r name, CodeIn F A (code r name))
    (name : Names s) (hname : parameter s name = (realizeCodes F δ h original) 0)
    {S : ∀ r, Set (U.Carrier r)}
    (hsmall : Cardinal.mk (Σ r, LiftedSubsetNames U S r) < κ)
    (hinv : ∀ n indices, IsInvariantOver (liftedSubsetParameter U S) (q.finiteType n indices)) :
    (realizeCodes F δ h original) 0 ∈ definableClosure V (realBase F δ h S) s := by
  obtain ⟨N, e, tuple, hreal⟩ := q.exists_elementaryRealization
  have hrestriction := typeOfDecodedCodeArray_restrict_codedParameters F δ h hδ
    (Context.singleton s) enumeration original q e tuple hreal hbase parameter code hcodes hcodeIn
  have horiginal : realizeCodes F δ h original = (V).toPrestructure.singletonAssignment s
      ((realizeCodes F δ h original) 0) := by
    funext j
    rw [Fin.fin_one_eq_zero j]
    rfl
  rw [horiginal] at hrestriction
  have hpointType := eq_realizedType_of_restriction_namedPoint (U := V) (parameter := parameter)
    ((realizeCodes F δ h original) 0) name hname hrestriction
  choose allCodes hAllCodes using fun r (point : (V).Carrier r) =>
    realizeValueCode_surjective_of_isSaturated F hsat hκ δ h hδ r point
  have hdecodedInv := typeOfDecodedCodeArray_isInvariantOver_realBase F δ h hδ
    (Context.singleton s) enumeration q e tuple hreal allCodes hAllCodes hinv
  have hκI : Cardinal.aleph0 < Cardinal.lift.{a} κ := by
    simpa only [Cardinal.lift_aleph0] using
      (Cardinal.lift_lt.2 hκ : Cardinal.lift.{a} (Cardinal.aleph0 : Cardinal.{max u v w x}) <
        Cardinal.lift.{a} κ)
  have hsmallV : Cardinal.mk (Σ r, LiftedSubsetNames V (realBase F δ h S) r) < Cardinal.lift.{a} κ := by
    rw [mk_realBaseNames]
    exact Cardinal.lift_lt.2 hsmall
  exact mem_definableClosure_of_invariant_realizedType
    (isSaturated_expand F hsat hκ δ h hδ)
    (isStronglyHomogeneous_expand F hsat hhom hκ δ h hδ) hκI.le hsmallV hdecodedInv hpointType

end

end ContinuousLogic.CountableDefinableMetricQuotientFamily
