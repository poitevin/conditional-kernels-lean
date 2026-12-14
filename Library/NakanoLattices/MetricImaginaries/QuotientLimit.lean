import NakanoLattices.MetricImaginaries.RealizedDistances
import ConditionalKernelsNondividing.RealFormulaSections

/-! Lemma 11.13. Fixing the real restriction fixes the whole type.
The two distance conditions refer to the very same row in a single
realization of the array, even for a point with no representative. -/

namespace NakanoLattices.MetricImaginaries.Approximate

open ContinuousLogic ContinuousLogic.CompleteTypeSpace Filter Set
open ContinuousLogic.CountableImaginaryFamily (QuotientData family distances approximates isPseudometric expansion)
open ContinuousLogic.CountableDefinableMetricQuotient
  (Tuple ProfileSpace profileCode)
open ContinuousLogic.CountableDefinableMetricQuotientFamily
open scoped Topology

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
universe v

variable {L : Signature.{0,0,0}} {U : Structure.{0,0,0,v} L}
local notation "P" => U.toPrestructure
local notation "F" => family P
local notation "W" => expansion P

variable (i : QuotientData U.toPrestructure) (R : Global i)

local notation "δ" => distances P
local notation "ha" => approximates P
local notation "hd" => isPseudometric P

local notation "Q" => restrictRealIndexedType F δ ha hd R
local notation "res(" τ ")" => restrictAutomorphism F δ ha τ

variable (e : ProfileSpace U.toPrestructure i.distance)
    (τ : Isomorphism (expansion U.toPrestructure) (expansion U.toPrestructure))

/-- In the j-th row the automorphism changes only the named parameter.
In particular the finite prefix of variables stays in its original order. -/
theorem stage_map_of_fixed
    (hR : ∀ n indices, pullbackAlong (ElementaryEmbedding.ofIsomorphism τ) (R.finiteType n indices) =
      R.finiteType n indices) (j : ℕ+) (k : ℕ) :
    stage i R j (τ (.inr i) e) k = stage i R j e k := by
  let n := i.schema.arity k
  have h := (R.pullback_eq_iff_formulas τ).mp hR n (fun a => (j, a.val))
    (prefixEvaluationFormula F i (Names := (W).Carrier) e n)
  have he := prefixEvaluationFormula_reindexParameters F (Names := (W).Carrier)
    (Other := (W).Carrier) (fun s p => τ s p) i e n
  exact congrArg (fun u : TruthValue => (u : ℝ))
    ((congrArg (R.finiteType n (fun a => (j, a.val))).1 he.symm).trans h)

/-- Uniqueness of the extension to imaginary parameters gives fixation of R.
Consequently R contains both conditions on each row. -/
theorem two_conditions (hw : ∀ j, Within i R e j)
    (hQ : ∀ n indices, pullbackAlong (ElementaryEmbedding.ofIsomorphism res(τ))
      ((Q).finiteType n indices) = (Q).finiteType n indices) :
    ∀ j, Within i R e j ∧ Within i R (τ (.inr i) e) j := by
  have hR := (restrictRealIndexedType_fixed_iff F δ ha hd R τ).mpr hQ
  intro j
  refine ⟨hw j, ?_⟩
  unfold Within
  rw [funext (stage_map_of_fixed i R e τ hR j)]
  exact hw j

/-- Realize the entire type once. The same quotient image z works for
both parameters for each j. -/
theorem common_images
    (h : ∀ j, Within i R e j ∧ Within i R (τ (.inr i) e) j) :
    ∃ N : Structure.{0,0,0,v} L, ∃ g : ElementaryEmbedding P N.toPrestructure,
      ∃ x : ℕ+ → Tuple i.context N.toPrestructure, Realizes i R g x ∧
        ∀ j, let z := profileCode N.toPrestructure (liftIndex g i).distance (x j)
             dist z (liftPoint g i e) ≤ tolerance j ∧
               dist z (liftPoint g i (τ (.inr i) e)) ≤ tolerance j := by
  obtain ⟨N, g, x, hx⟩ := exists_realization i R
  exact ⟨N, g, x, hx, fun j =>
    ⟨(within_realized_iff i R hx e j).mp (h j).1,
     (within_realized_iff i R hx (τ (.inr i) e) j).mp (h j).2⟩⟩

theorem twice_tolerance (j : ℕ+) :
    tolerance j + tolerance j = (2 : ℝ) ^ (1 - (j : ℤ)) := by
  rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_natCast, div_eq_mul_inv,
    ← inv_pow, two_mul]
  rfl

/-- Pull the triangle inequality back along the isometry of completions. -/
theorem quotient_distance_bound
    (h : ∀ j, Within i R e j ∧ Within i R (τ (.inr i) e) j) (j : ℕ+) :
    dist e (τ (.inr i) e) ≤ (2 : ℝ) ^ (1 - (j : ℤ)) := by
  obtain ⟨N, g, x, _, hz⟩ := common_images i R e τ h
  let z := profileCode N.toPrestructure (liftIndex g i).distance (x j)
  have he := (i.isPseudometric.isometry_mapProfile i.schema i.approximates g).dist_eq
    e (τ (.inr i) e)
  calc
    dist e (τ (.inr i) e) = dist (liftPoint g i e) (liftPoint g i (τ (.inr i) e)) := he.symm
    _ ≤ dist (liftPoint g i e) z + dist z (liftPoint g i (τ (.inr i) e)) := dist_triangle _ z _
    _ ≤ tolerance j + tolerance j := add_le_add ((dist_comm _ z).le.trans (hz j).1) (hz j).2
    _ = _ := twice_tolerance j

/-- Lemma 11.13. The real type alone determines the limit. -/
theorem recover_limit (hw : ∀ j, Within i R e j)
    (hQ : ∀ n indices, pullbackAlong (ElementaryEmbedding.ofIsomorphism res(τ))
      ((Q).finiteType n indices) = (Q).finiteType n indices) :
    τ (.inr i) e = e := by
  have h := quotient_distance_bound i R e τ (two_conditions i R e τ hw hQ)
  have ht : Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  suffices he : dist e (τ (.inr i) e) = 0 from (dist_eq_zero.mp he).symm
  refine le_antisymm (ge_of_tendsto' ht fun n => ?_) dist_nonneg
  have h' := h ⟨n + 1, Nat.succ_pos n⟩
  change dist e (τ (.inr i) e) ≤ (2 : ℝ) ^ (1 - ((↑(n + 1 : ℕ)) : ℤ)) at h'
  have hn : 1 - ((↑(n + 1 : ℕ)) : ℤ) = -(n : ℤ) := by omega
  rw [hn, zpow_neg, zpow_natCast, ← inv_pow] at h'
  exact h'

end
end NakanoLattices.MetricImaginaries.Approximate
