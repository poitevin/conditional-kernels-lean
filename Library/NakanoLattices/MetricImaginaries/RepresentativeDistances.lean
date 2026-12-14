import ConditionalKernelsNondividing.MixedCodeDiagramRecovery
import ConditionalKernelsNondividing.CountableImaginaryFamily
import ConditionalKernelsNondividing.CodedPointWeakCode

/-! Lemma 11.11. Approximate a completion point in the small model.
An indexed type specifies the entire distance by its finite prefix values. -/

namespace NakanoLattices.MetricImaginaries.Approximate

open ContinuousLogic ContinuousLogic.CompleteTypeSpace Filter Set
open ContinuousLogic.CountableImaginaryFamily (QuotientData family distances approximates isPseudometric expansion)
open ContinuousLogic.CountableDefinableMetricQuotient
  (Tuple ProfileSpace profileCode truncate mapTuple prefixEvaluation)
open ContinuousLogic.CountableDefinableMetricQuotientFamily
open scoped Topology

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
universe v w

variable {L : Signature.{0,0,0}} {U : Structure.{0,0,0,v} L}
local notation "P" => U.toPrestructure
local notation "F" => family P
local notation "V" => expandStructure F U (distances P) (approximates P)
local notation "W" => expansion P

def tolerance (j : ℕ+) : ℝ := (2 : ℝ)⁻¹ ^ (j : ℕ)

section Transfer

variable {M : Prestructure.{0,0,0,w} L} (f : ElementaryEmbedding M U.toPrestructure)
  (i : QuotientData M)

/-- The original schema in the full family of the monster. -/
def liftIndex : QuotientData P where
  context := i.context
  schema := i.schema
  distance := CountableDefinableMetricQuotient.extendDistance i.schema i.approximates f
  approximates := i.approximates.extend i.schema f
  isPseudometric := i.isPseudometric.extend i.schema i.approximates f

def liftPoint (e : ProfileSpace M i.distance) : ProfileSpace P (liftIndex f i).distance :=
  i.isPseudometric.mapProfile i.schema i.approximates f e

theorem lift_distance (e : ProfileSpace M i.distance) (c : Tuple i.context M) :
    dist (profileCode P (liftIndex f i).distance (mapTuple f.toEmbedding c)) (liftPoint f i e) =
      dist (profileCode M i.distance c) e := by
  have he := (i.isPseudometric.isometry_mapProfile i.schema i.approximates f).dist_eq
    (profileCode M i.distance c) e
  rw [i.isPseudometric.mapProfile_profileCode i.schema i.approximates f c] at he
  exact he

/-- Only density is needed. The point need not have any representative in M. -/
theorem choose_rows (e : ProfileSpace M i.distance) :
    ∃ b : ℕ+ → Tuple i.context M, ∀ j, dist (profileCode M i.distance (b j)) e ≤ tolerance j := by
  refine Classical.axiomOfChoice (r := fun j c => dist (profileCode M i.distance c) e ≤ tolerance j) ?_
  intro j
  have ht : 0 < tolerance j := by unfold tolerance; positivity
  obtain ⟨_, ⟨c, rfl⟩, hc⟩ := Metric.mem_closure_iff.mp
    (CountableDefinableMetricQuotient.denseRange_profileCode M i.distance e) (tolerance j) ht
  exact ⟨c, (dist_comm _ _).le.trans hc.le⟩

end Transfer

variable (i : QuotientData U.toPrestructure)

def sorts : ℕ+ × ℕ → L.SortType := fun a => i.context a.2

abbrev Global := IndexedGlobalType W (Sum.inl ∘ sorts i)

def acl (e : ProfileSpace P i.distance) : ∀ s, Set ((V).Carrier s) :=
  algebraicClosure V (pointParameterFamily V (s := .inr i) e)

def rows (b : ℕ+ → Tuple i.context P) : ∀ a, (V).Carrier (.inl (sorts i a)) :=
  fun a => b a.1 a.2

/-- The j-th distance condition in a type, expressed by the limit of
the actual finite predicates in the language of the expansion. -/
def stage (R : Global i) (j : ℕ+) (e : ProfileSpace P i.distance) (k : ℕ) : ℝ :=
  let n := i.schema.arity k
  ((R.finiteType n (fun a => (j, a.val))).1
    (prefixEvaluationFormula F i (Names := (W).Carrier) e n) : ℝ)

def Within (R : Global i) (e : ProfileSpace P i.distance) (j : ℕ+) : Prop :=
  ∃ d : ℝ, Tendsto (stage i R j e) atTop (𝓝 d) ∧ d ≤ tolerance j

local notation "names(" e ")" => liftedSubsetParameter V (acl i e)

def Extends (R : Global i) (e : ProfileSpace P i.distance) (b : ℕ+ → Tuple i.context P) : Prop :=
  ∀ n indices, parameterRestriction (names(e)) W (fun _ a => a) (R.finiteType n indices) =
    realizedType W (names(e)) (fun a => rows i b (indices a))

theorem stage_eq {R : Global i} {e : ProfileSpace P i.distance} {b : ℕ+ → Tuple i.context P}
    (hr : Extends i R e b) (j : ℕ+) (k : ℕ) :
    stage i R j e k = (prefixEvaluation e (truncate (i.schema.arity k) (b j)) : ℝ) := by
  let n := i.schema.arity k
  have he : e ∈ acl i e (.inr i) := subset_algebraicClosure V _ (.inr i) rfl
  let name : LiftedSubsetNames V (acl i e) (.inr i) := ULift.up ⟨e, he⟩
  let φ := prefixEvaluationFormula F i (Names := LiftedSubsetNames V (acl i e)) name n
  have hv := congrArg (fun p => p.1 φ) (hr n (fun a => (j, a.val)))
  change (R.finiteType n (fun a => (j, a.val))).1
    (φ.reindexParameters (names(e))) = φ.value W (names(e)) (truncate n (b j)) at hv
  unfold φ at hv
  rw [prefixEvaluationFormula_reindexParameters] at hv
  exact congrArg (fun v : TruthValue => (v : ℝ)) hv

theorem distance_determined {R : Global i} {e : ProfileSpace P i.distance}
    {b : ℕ+ → Tuple i.context P} (hr : Extends i R e b) (j : ℕ+) :
    Tendsto (stage i R j e) atTop (𝓝 (dist (profileCode P i.distance (b j)) e)) := by
  rw [dist_comm, ← i.isPseudometric.evaluate_eq_dist_profileCode]
  have ht := CountableDefinableMetricQuotient.tendsto_prefixEvaluation_truncate
    i.approximates i.isPseudometric e (b j)
  exact (continuous_subtype_val.continuousAt.tendsto.comp ht).congr
    (fun k => (stage_eq i hr j k).symm)

theorem within_iff {R : Global i} {e : ProfileSpace P i.distance}
    {b : ℕ+ → Tuple i.context P} (hr : Extends i R e b) (j : ℕ+) :
    Within i R e j ↔ dist (profileCode P i.distance (b j)) e ≤ tolerance j := by
  have ht := distance_determined i hr j
  exact ⟨fun ⟨_, hd, hle⟩ => tendsto_nhds_unique hd ht ▸ hle, fun h => ⟨_, ht, h⟩⟩

end
end NakanoLattices.MetricImaginaries.Approximate
