import NakanoLattices.MetricImaginaries.CompletedQuotients
import NakanoLattices.MetricImaginaries.RepresentativeDistances
import ConditionalKernelsNondividing.ElementaryModelClosures

/-! Lemma 11.12. Put the elementary submodel in the very same
imaginary language as the monster, including every completed sort. -/

namespace NakanoLattices.MetricImaginaries.Submodel

open ContinuousLogic ContinuousLogic.CompleteTypeSpace Set
open ContinuousLogic.CountableDefinableMetricQuotientFamily
open ContinuousLogic.CountableDefinableMetricQuotient (Tuple mapTuple profileCode ProfileSpace)
open ContinuousLogic.CountableImaginaryFamily (QuotientData family distances approximates isPseudometric expansion)

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
universe v w z

variable {L : Signature.{0,0,0}} {U : Structure.{0,0,0,v} L}
  {M : Structure.{0,0,0,w} L} (j : ElementaryEmbedding M.toPrestructure U.toPrestructure)
local notation "P" => U.toPrestructure
local notation "F" => family P
local notation "δ" => distances P
local notation "ha" => approximates P
local notation "hd" => isPseudometric P
local notation "V" => expandStructure F U δ ha
local notation "W" => expansion P
local notation "B" => elementaryModelBase j

/-- Restrict the monster's parameter-free distances to the small model. -/
def restricted : Distances F M.toPrestructure :=
  fun i a b => i.distance (mapTuple j.toEmbedding a) (mapTuple j.toEmbedding b)

theorem approximates_restricted : Approximates F (restricted j) := by
  intro i k a b
  have h := i.approximates k (mapTuple j.toEmbedding a) (mapTuple j.toEmbedding b)
  have he : CountableDefinableMetricQuotient.stageValue i.schema P k
      (mapTuple j.toEmbedding a) (mapTuple j.toEmbedding b) =
      CountableDefinableMetricQuotient.stageValue i.schema M.toPrestructure k a b := by
    unfold CountableDefinableMetricQuotient.stageValue Context.doubleAssignment
    let head := CountableDefinableMetricQuotient.prefixContext i.context (i.schema.arity k)
    change (i.schema.formulas k).realize P (Context.prependSortsAssignment P head
      (j.toEmbedding.mapAssignment (CountableDefinableMetricQuotient.truncate (i.schema.arity k) a)) head
      (j.toEmbedding.mapAssignment (CountableDefinableMetricQuotient.truncate (i.schema.arity k) b))) = _
    rw [← DefinableMetricQuotient.mapAssignment_prependSortsAssignment j]
    exact (j.map_formula _ _).symm
  rw [he] at h
  exact h

theorem pseudometric_restricted : IsPseudometric F (restricted j) :=
  fun i => ⟨fun _ => i.isPseudometric.zero _, fun _ _ => i.isPseudometric.symm _ _,
    fun _ _ _ => i.isPseudometric.triangle _ _ _⟩

theorem extend_restricted : extendDistances F (restricted j) (approximates_restricted j) j = δ := by
  funext i a b
  exact tendsto_nhds_unique
    (CountableDefinableMetricQuotient.tendsto_stageValue ((F).distances i)
      (((approximates_restricted j).extend j) i) a b)
    (CountableDefinableMetricQuotient.tendsto_stageValue ((F).distances i) (ha i) a b)

def smallExpansion := expandStructure F M (restricted j) (approximates_restricted j)

private theorem lift_to (d : Distances F P) (h : Approximates F d) (hp : IsPseudometric F d)
    (he : extendDistances F (restricted j) (approximates_restricted j) j = d) :
    ∃ J : ElementaryEmbedding (smallExpansion j).toPrestructure (expand F d h),
      IsCodeLift (h := approximates_restricted j) (hN := h) j J.toEmbedding ∧
      ∀ g : Isomorphism P P, g.Fixes B →
        ∀ s x, mapAutomorphism F d h hp g s (J s x) = J s x := by
  subst d
  refine ⟨elementaryEmbed F (restricted j) (approximates_restricted j) j (pseudometric_restricted j),
    embed_isCodeLift (pseudometric_restricted j) j, fun g hg =>
      fixes_completed_submodel F (restricted j) (approximates_restricted j)
        (pseudometric_restricted j) j g (fun r x => hg r (j r x) ⟨x, rfl⟩)⟩

def inclusion : ElementaryEmbedding (smallExpansion j).toPrestructure (V).toPrestructure :=
  (lift_to j δ ha hd (extend_restricted j)).choose

theorem isCodeLift : IsCodeLift (h := approximates_restricted j) (hN := ha) j (inclusion j).toEmbedding :=
  (lift_to j δ ha hd (extend_restricted j)).choose_spec.1

/-- The sorted image of the entire completion of the small model. -/
def image : ∀ s, Set ((V).Carrier s) := elementaryModelBase (inclusion j)

theorem fixes_image (g : Isomorphism P P) (hg : g.Fixes B) :
    (mapAutomorphism F δ ha hd g).Fixes (image j) := by
  rintro s _ ⟨x, rfl⟩
  exact (lift_to j δ ha hd (extend_restricted j)).choose_spec.2 g hg s x

theorem real_image (r : L.SortType) : image j (.inl r) = B r := by
  change range (inclusion j (.inl r)) = range (j r)
  exact congrArg (fun f : M.Carrier r → U.Carrier r => range f) (funext ((isCodeLift j).1 r))

variable [∀ r, CompleteSpace (M.Carrier r)]

theorem complete (s : (signature F).SortType) : CompleteSpace ((smallExpansion j).Carrier s) := by
  cases s with
  | inl r => exact (inferInstance : CompleteSpace (M.Carrier r))
  | inr i =>
    change CompleteSpace (ProfileSpace M.toPrestructure (restricted j i))
    infer_instance

/-- In particular this contains the point of Lemma 11.11, with no
assumption that the point has a tuple representative in M. -/
theorem liftPoint_mem (i : QuotientData M.toPrestructure) (e : ProfileSpace M.toPrestructure i.distance) :
    Approximate.liftPoint j i e ∈ image j (.inr (Approximate.liftIndex j i)) := by
  let k := Approximate.liftIndex j i
  letI : ∀ s, CompleteSpace ((smallExpansion j).Carrier s) := complete j
  have hclosed : IsClosed (image j (.inr k)) := (inclusion j).isClosed_range_of_complete _
  have hc : Continuous (Approximate.liftPoint j i) :=
    (i.isPseudometric.isometry_mapProfile i.schema i.approximates j).continuous
  refine (CountableDefinableMetricQuotient.denseRange_profileCode M.toPrestructure i.distance).induction_on
    e (hclosed.preimage hc) ?_
  intro c
  refine ⟨profileCode M.toPrestructure (restricted j k) c, ?_⟩
  exact ((isCodeLift j).2 k c).trans
    (i.isPseudometric.mapProfile_profileCode i.schema i.approximates j c).symm

/-- Algebraic closure in the expansion stays inside the elementary image. -/
theorem acl_subset [∀ r, CompleteSpace ((V).Carrier r)] {s : (signature F).SortType}
    {e : (V).Carrier s} (he : e ∈ image j s) :
    ∀ t, algebraicClosure V (pointParameterFamily V e) t ⊆ image j t := by
  letI : ∀ r, CompleteSpace ((smallExpansion j).Carrier r) := complete j
  have hi : ∀ r, pointParameterFamily V e r ⊆ image j r := by
    rintro r x h
    change (⟨r,x⟩ : Σ t, (V).Carrier t) = ⟨s,e⟩ at h
    cases h
    exact he
  have hclosed : algebraicClosure V (image j) = image j :=
    algebraicClosure_elementaryModelBase (inclusion j)
  exact fun t => (algebraicClosure_mono V hi t).trans (congrFun hclosed t).subset

end
end NakanoLattices.MetricImaginaries.Submodel
