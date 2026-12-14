import NakanoLattices.MetricImaginaries.BooleanRepresentatives
import NakanoLattices.MetricImaginaries.AlgebraicSlices
import NakanoLattices.MetricImaginaries.BooleanLimit
import NakanoLattices.MetricImaginaries.SmallRestrictionRealization
import NakanoLattices.MetricImaginaries.RealCodes

/-! Theorem 11.14 in the monster. The code consists of the actual term
slices over the given elementary image, on the original Boolean algebra. -/

namespace NakanoLattices.MetricImaginaries

open BooleanNakanoSpace ConditionalKernelsNondividing ContinuousLogic ContinuousLogic.CompleteTypeSpace
  ContinuousLogic.CountableDefinableMetricQuotientFamily GurarijBanachLattice MeasureTheory
  Nakano.ContinuousLogic Set
open ContinuousLogic.CountableImaginaryFamily (QuotientData family distances approximates isPseudometric)
open scoped ENNReal

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
universe v

variable {D : Type v} [CompleteBooleanAlgebra D]
  {μ : BooleanSigmaMeasureData D (fun f : ℕ → D => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → D => ⨆ n, f n) (fun _ => isLUB_iSup)}
  {L : LanguageParameters} (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)

local notation "U" => originalBallStructure (m := μ) (p := p) L hp
local notation "P" => (U).toPrestructure
local notation "F" => family P
local notation "δ" => distances P
local notation "ha" => approximates P
local notation "hd" => isPseudometric P
local notation "V" => expandStructure F U δ ha
local notation "names(" A ")" => LiftedSubsetNames U A
variable {K : CompactNakanoRange}
    (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    (hU : (atomlessCompactRangeTheory L K).Models
      (originalBallStructure (m := μ) (p := p) L hp).toPrestructure)
    (hfull : (booleanScalarEvaluation (fun f : ℕ → D => ⨆ j, f j) (fun _ => isLUB_iSup)
      p.scalar).value K.values K.compact.measurableSet = ⊤)
    {κ : Cardinal.{v}}
    (hsat : IsSaturated (originalBallStructure (m := μ) (p := p) L hp).toPrestructure κ)
    (hhom : IsStronglyHomogeneous (originalBallStructure (m := μ) (p := p) L hp) κ)
    (hκ : Cardinal.aleph0 < κ)
    {M : Structure.{0,0,0,v} (nakanoSignature L)} [∀ r, CompleteSpace (M.Carrier r)]
    (j : ElementaryEmbedding M.toPrestructure
      (originalBallStructure (m := μ) (p := p) L hp).toPrestructure)

local notation "B" => elementaryModelBase j
local notation "param" => liftedSubsetParameter U B
local notation "Q(" R ")" => restrictRealIndexedType F δ ha hd R

include hK hU hfull hsat hhom hκ

/-- Choose the global type from Lemma 11.11 and realize its real restriction
over M. By Lemma 11.12 the slices lie in M and are algebraic over the point.
Their stabilizer fixes the real type and thus the point by Lemma 11.13. -/
theorem slice_weak_code
    (hB : Cardinal.mk (Σ r, names(B) r) < κ)
    (hsize : Approximate.languageBound.{v} (nakanoSignature L) ^ Cardinal.aleph0 < κ)
    (i : QuotientData M.toPrestructure)
    (e : CountableDefinableMetricQuotient.ProfileSpace M.toPrestructure i.distance) :
    let k := Approximate.liftIndex j i
    let a := Approximate.liftPoint j i e
    ∃ C : ∀ r, Set ((U).Carrier r), Countable (Σ r, names(C) r) ∧
      (∀ r, C r ⊆ B r) ∧ IsWeakRealCode F δ ha («U» := U) (s := .inr k) a C := by
  intro k a
  obtain ⟨R, hinv, hw, _⟩ :=
    Approximate.original_approximate_representatives hp hU hsat hhom hκ hsize j i e
  obtain ⟨v, hv⟩ := realize_small_restriction (Q(R)) hsat hκ param hB
  let C := indexedFullTermSliceParameters hp (Approximate.sorts k) B v
  have hA := Approximate.acl_small j i e hsat hκ ((Approximate.point_bound k a).trans_lt hsize)
  obtain ⟨hc, _, hsub, hfix⟩ :=
    algebraic_slices hp (Approximate.sorts k) hK hU hfull hsat hhom hκ j hB
      (s := .inr k) a (Submodel.liftPoint_mem j i e) hA R hinv v hv
  refine ⟨C, hc, fun r x hx => (hsub r hx).1, ?_, ?_⟩
  · have hsmall : Cardinal.mk (Σ t, LiftedSubsetNames V (realBase F δ ha C) t) < κ := by
      rw [mk_realBaseNames, Cardinal.lift_id]
      exact (Cardinal.mk_le_aleph0_iff.mpr hc).trans_lt hκ
    rw [definableClosure_eq_automorphismFixedPoints
      (CountableImaginaryFamily.isSaturated_expansion hsat hκ)
      (CountableImaginaryFamily.isStronglyHomogeneous_expansion hsat hhom hκ)
      hκ.le _ _ hsmall]
    intro τ hτ
    exact Approximate.original_recover_limit hp k R a hw τ
      ((hfix _).mpr ((fixes_realBase_iff F δ ha C τ).mp hτ))
  · rintro (r | t)
    · exact fun x hx => (hsub r hx).2
    · exact empty_subset _

end
end NakanoLattices.MetricImaginaries
