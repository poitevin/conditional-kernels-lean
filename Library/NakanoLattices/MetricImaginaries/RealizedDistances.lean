import NakanoLattices.MetricImaginaries.RepresentativeDistances
import ConditionalKernelsNondividing.IndexedRealRestriction

/-! Meaning of the inequalities of Lemma 11.11 in a realization.
The whole array is realized at once in the expansion of one real extension. -/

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

variable (i : QuotientData U.toPrestructure) (R : Global i)

local notation "δ" => distances P
local notation "ha" => approximates P
local notation "hd" => isPseudometric P

def Realizes {N : Structure.{0,0,0,w} L} (g : ElementaryEmbedding P N.toPrestructure)
    (x : ℕ+ → Tuple i.context N.toPrestructure) : Prop :=
  ∀ n (indices : Fin n → ℕ+ × ℕ),
    typeOverExpansionInExtension F δ ha hd g
      (Ω := sorts i ∘ indices) (fun a => x (indices a).1 (indices a).2) = R.finiteType n indices

theorem exists_realization :
    ∃ N : Structure.{0,0,0,v} L, ∃ g : ElementaryEmbedding P N.toPrestructure,
      ∃ x : ℕ+ → Tuple i.context N.toPrestructure, Realizes i R g x := by
  let Q := restrictRealIndexedType F δ ha hd R
  refine ⟨Q.realizationModel, Q.realizationEmbedding, fun j n => Q.realizationTuple (j, n), ?_⟩
  intro n indices
  rw [← interpretType_typeOfElementaryExtension]
  exact (congrArg (interpretType F δ ha hd) (Q.realization_type n indices)).trans
    (interpretType_restrictRealType F δ ha hd (R.finiteType n indices))

variable {N : Structure.{0,0,0,w} L} {g : ElementaryEmbedding U.toPrestructure N.toPrestructure}
  {x : ℕ+ → Tuple i.context N.toPrestructure}

/-- A stage reads just the indicated prefix of the appropriate row. -/
theorem stage_realized (hx : Realizes i R g x) (e : ProfileSpace P i.distance) (j : ℕ+) (k : ℕ) :
    stage i R j e k = (prefixEvaluation (liftPoint g i e)
      (truncate (i.schema.arity k) (x j)) : ℝ) := by
  unfold stage
  dsimp only
  rw [← hx]
  rfl

theorem within_realized_iff (hx : Realizes i R g x) (e : ProfileSpace P i.distance) (j : ℕ+) :
    Within i R e j ↔
      dist (profileCode N.toPrestructure (liftIndex g i).distance (x j)) (liftPoint g i e) ≤
        tolerance j := by
  have ht := CountableDefinableMetricQuotient.tendsto_prefixEvaluation_truncate
    (liftIndex g i).approximates (liftIndex g i).isPseudometric (liftPoint g i e) (x j)
  have hdistance : Tendsto (stage i R j e) atTop
      (𝓝 (dist (profileCode N.toPrestructure (liftIndex g i).distance (x j)) (liftPoint g i e))) := by
    rw [dist_comm, ← (liftIndex g i).isPseudometric.evaluate_eq_dist_profileCode]
    exact (continuous_subtype_val.continuousAt.tendsto.comp ht).congr
      (fun k => (stage_realized i R hx e j k).symm)
  exact ⟨fun ⟨_, h, hle⟩ => tendsto_nhds_unique h hdistance ▸ hle, fun h => ⟨_, hdistance, h⟩⟩

end
end NakanoLattices.MetricImaginaries.Approximate
