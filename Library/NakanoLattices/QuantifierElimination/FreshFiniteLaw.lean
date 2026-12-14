import ConditionalKernelsNondividing.AtomicExponentApproximation
import NakanoLattices.QuantifierElimination.FreshAtomicLaw

/-! Realizing arbitrary finite exponent laws disjointly in the original model. -/

namespace NakanoLattices

open Axioms2 ConditionalKernelsNondividing ContinuousLogic Filter GurarijBanachLattice MeasureTheory
  Nakano.ContinuousLogic Nakano.ContinuousLogic.NakanoTheory BanachLatticeTheory Set
open scoped ENNReal NNReal Topology

noncomputable section

universe v

variable {K : CompactNakanoRange}

/-- Approximate a law on the compact exponent range by finite lists of
points of the range, retaining its exact total mass. -/
theorem exists_compactExponent_atomic_approximation (ρ : Measure K.values) [IsFiniteMeasure ρ] :
    ∃ (m : ℕ → ℕ) (q : ∀ k, Fin (m k) → K.values) (a : ∀ k, Fin (m k) → ℝ≥0),
      (∀ k, ∑ i, (a k i : ℝ) = ρ.real univ) ∧
      ∀ t : ℝ, 0 < t → Tendsto (fun k => ∑ i, (a k i : ℝ) * t ^ (q k i : ℝ))
        atTop (𝓝 (∫ q : K.values, t ^ (q : ℝ) ∂ρ)) := by
  obtain ⟨m, q, a, hq, ha, hmass, hlim⟩ :=
    exists_finite_atomic_exponential_test_sequence ρ (Subtype.val : K.values → ℝ)
      measurable_subtype_coe K.nonempty K.subset_enclosingInterval
      (Eventually.of_forall (fun q : K.values => subset_closure q.2))
  refine ⟨m, fun k i => ⟨q k i, hq k i⟩, fun k i => ⟨a k i, ha k i⟩, hmass, ?_⟩
  intro t ht
  simpa only [Real.rpow_def_of_pos ht] using hlim (Real.log t)

variable {L : LanguageParameters} {M : Structure.{0, 0, 0, v} (nakanoSignature L)}
  [∀ n, CompleteSpace (M.Carrier n)]
  (hT : Theory.Models (atomlessCompactRangeTheory L K) M.toPrestructure)

set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 900000

local notation "hR" => atomlessCompactModel_reconstruction hT
local notation "X" => ClosedBallModel.CompletedSeparatedDirectedPoint (modelReduct hR)

private theorem integral_finite_weighted_diracs {m : ℕ} (q : Fin m → K.values) (a : Fin m → ℝ≥0)
    (f : K.values → ℝ) :
    (∫ z, f z ∂(∑ i, (a i : ℝ≥0∞) • Measure.dirac (q i))) = ∑ i, (a i : ℝ) * f (q i) := by
  have hint (i : Fin m) : Integrable f ((a i : ℝ≥0∞) • Measure.dirac (q i)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
  rw [integral_finset_sum_measure (fun i _ => hint i)]
  simp only [integral_smul_measure, integral_dirac, ENNReal.coe_toReal, smul_eq_mul]

/-- Every finite law on the compact exponent range is realized by a nonnegative
vector disjoint from the named vector, in any one ball with the required mass bound. -/
theorem exists_atomlessCompactModel_fresh_finite_law_in_ball
    (C : PrincipalBandCover X) {κ : Cardinal.{v}}
    (hsat : IsSaturated M.toPrestructure κ) (hκ : 1 < κ)
    (h : X) (hh : 0 ≤ h) (ρ : Measure K.values) [IsFiniteMeasure ρ]
    (r : BallRadius) (hr : ρ.real univ ≤ (((r : ℕ) : ℝ) ^ K.enclosingInterval.lower)) :
    ∃ w : ClosedBall X r, 0 ≤ w.1 ∧ w.1 ⊓ h = 0 ∧ modelOrderProductCompactLaw hR C w.1 = ρ := by
  by_cases hzero : ρ = 0
  · exact ⟨ballZero r, le_rfl, inf_eq_left.mpr hh, (modelOrderProductCompactLaw_zero hR C).trans hzero.symm⟩
  have hc : Theory.Models (compactContainmentTheory L (CompactContainmentPolynomials.choose K))
      M.toPrestructure := fun condition hc => hT condition (Or.inl (Or.inl (Or.inr hc)))
  obtain ⟨m, q, a, hmass, hlim⟩ := exists_compactExponent_atomic_approximation ρ
  have hfinite (k : ℕ) := exists_atomlessCompactModel_fresh_finite_atomic_law_in_ball
    hT C hsat hκ h hh (q k) (a k) r ((hmass k).trans_le hr)
  choose w hw hd hmod hlaw using hfinite
  have htest (j k : ℕ) :
      modelModular hR (((2 : ℝ) ^ j) • (w k).1) =
        ∑ i, (a k i : ℝ) * ((2 : ℝ) ^ j) ^ (q k i : ℝ) := by
    rw [modelOrderProductCompactLaw_scaling hR C hc _ (t := (2 : ℝ) ^ j) (by positivity), hlaw k]
    exact integral_finite_weighted_diracs (q k) (a k) (fun z => ((2 : ℝ) ^ j) ^ (z : ℝ))
  let target (j : ℕ) := ∫ q : K.values, ((2 : ℝ) ^ j) ^ (q : ℝ) ∂ρ
  have hmom (j : ℕ) :
      Tendsto (fun k => (ENNReal.ofReal (modelModular hR (((2 : ℝ) ^ j) • (w k).1))).toReal)
        atTop (𝓝 (target j)) := by
    simp only [ENNReal.toReal_ofReal (modelModular_nonneg hR _)]
    simpa only [target, htest] using hlim ((2 : ℝ) ^ j) (by positivity)
  have hdis : Tendsto (fun k => ‖(w k).1 ⊓ h‖) atTop (𝓝 0) := by
    simpa only [hd, norm_zero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  obtain ⟨b, hb⟩ := exists_nat_gt (max ‖h‖ ((r : ℕ) : ℝ))
  have hrb : (r : ℕ) < b := by exact_mod_cast (le_max_right _ _).trans_lt hb
  let coverRadius : BallRadius := ⟨b, r.pos.trans hrb⟩
  let cover : ClosedBall X coverRadius := ⟨h, ((le_max_left _ _).trans_lt hb).le⟩
  letI : RealBanachLattice X :=
    { toCompleteSpace := inferInstance
      toIsOrderedAddMonoid := inferInstance
      toIsOrderedModule := inferInstance
      toHasSolidNorm := inferInstance }
  have hsat' := hsat.of_isomorphism (modelReconstructedModularIsomorphism hR)
  obtain ⟨x, hx, hxh, hxm⟩ := exists_disjoint_ball_dyadic_profile_of_isSaturated (E := X)
    (fun z => ENNReal.ofReal (modelModular hR z)) (modelModular_reconstructedBall_bound hR)
    (modelModular_reconstructedBall_diff hR) (show r ≤ coverRadius from hrb.le)
    hsat' hκ cover hh w hw hdis target hmom
  refine ⟨x, hx, hxh, ?_⟩
  letI : CompactSpace K.values := isCompact_iff_compactSpace.mp K.compact
  apply measure_eq_of_dyadicMoments_eq
  intro j
  simp_rw [Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← modelOrderProductCompactLaw_scaling hR C hc x.1 (t := (2 : ℝ) ^ j) (by positivity)]
  simpa only [target, ENNReal.toReal_ofReal (modelModular_nonneg hR _)] using hxm j

/-- The disjoint realization lemma for every finite law on the prescribed compact range. -/
theorem exists_atomlessCompactModel_fresh_finite_law
    (C : PrincipalBandCover X) {κ : Cardinal.{v}} (hsat : IsSaturated M.toPrestructure κ) (hκ : 1 < κ)
    (h : X) (hh : 0 ≤ h) (ρ : Measure K.values) [IsFiniteMeasure ρ] :
    ∃ w : X, 0 ≤ w ∧ w ⊓ h = 0 ∧ modelOrderProductCompactLaw hR C w = ρ := by
  let p := K.enclosingInterval.lower
  have hp : 0 < p := zero_lt_one.trans_le K.enclosingInterval.one_le_lower
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 ((ρ.real univ) ^ p⁻¹))
  have hn₁ : (1 : ℝ) < (n : ℕ) := (le_max_left _ _).trans_lt hn
  let r : BallRadius := ⟨n, by exact_mod_cast zero_lt_one.trans hn₁⟩
  have hr : ρ.real univ ≤ (((r : ℕ) : ℝ) ^ p) := by
    calc
      _ = ((ρ.real univ) ^ p⁻¹) ^ p := (Real.rpow_inv_rpow measureReal_nonneg hp.ne').symm
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg measureReal_nonneg _)
        ((le_max_right _ _).trans_lt hn).le hp.le
  obtain ⟨x, hx, hxh, hxl⟩ :=
    exists_atomlessCompactModel_fresh_finite_law_in_ball hT C hsat hκ h hh ρ r hr
  exact ⟨x.1, hx, hxh, hxl⟩

end

end NakanoLattices
