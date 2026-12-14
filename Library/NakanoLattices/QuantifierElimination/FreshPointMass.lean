import NakanoLattices.QuantifierElimination.ModelDecomposition
import NakanoLattices.QuantifierElimination.SaturatedUnitProfile
import Mathlib.MeasureTheory.Measure.Dirac

/-! Finite-window approximations to a disjoint point mass on original bands. -/

namespace NakanoLattices

open Axioms2 ContinuousLogic ConditionalKernelsNondividing Filter GurarijBanachLattice
  MeasureTheory Nakano.ContinuousLogic Nakano.ContinuousLogic.NakanoTheory BanachLatticeTheory Set
open scoped ENNReal Topology

noncomputable section

section BandCuts

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ConditionallyCompleteLattice F] [RealBanachLattice F]

attribute [local instance] BandEvents.orderCompleteBooleanAlgebra

/-- A nonzero event meets a lower level set of the ratio to a weak unit. -/
private theorem exists_nonzero_inter_cut_compl {u : F} (hu : 0 ≤ u)
    (hweak : ∀ y : F, LatticeDisjoint y u → y = 0) (x : F) {a : BandEvents F} (ha : a ≠ ⊥) :
    ∃ q : ℚ, a ⊓ (BandEvents.upperCut u x q)ᶜ ≠ ⊥ := by
  by_contra! h
  apply ha
  apply le_bot_iff.mp
  apply (BandEvents.upperCut_finite u hu hweak x).2
  rintro _ ⟨q, rfl⟩
  have hd : Disjoint a (BandEvents.upperCut u x q)ᶜ := disjoint_iff.mpr (h q)
  simpa only [compl_compl] using le_compl_iff_disjoint_right.mpr hd

/-- Below a lower ratio cut, the projection of a vector is bounded by the
cut threshold times the projection of the unit. -/
private theorem projection_le_smul_of_le_cut_compl {u x : F} (hu : 0 ≤ u) (hx : 0 ≤ x)
    (q : ℚ) {b : BandEvents F} (hb : b ≤ (BandEvents.upperCut u x q)ᶜ) :
    b.positiveProjection x ≤ (q : ℝ) • b.positiveProjection u := by
  have hm : (x - (q : ℝ) • u)⁺ ∈ (BandEvents.upperCut u x q).1 :=
    generator_mem_principalBand _
  have hd : (x - (q : ℝ) • u)⁺ ∈ latticeDisjointComplement b.1 := by
    intro y hy
    exact (hb hy hm).symm
  have hp := (b.isProjectionBand.projection_eq_zero_iff _).mpr hd
  change b.isProjectionBand.projection ((x - (q : ℝ) • u) ⊔ 0) = 0 at hp
  rw [b.isProjectionBand.projection_map_sup, map_zero] at hp
  have hle : b.isProjectionBand.projection (x - (q : ℝ) • u) ≤ 0 := sup_eq_right.mp hp
  rw [map_sub, map_smul, BandEvents.projection_apply_of_nonneg _ hx,
    BandEvents.projection_apply_of_nonneg _ hu] at hle
  exact sub_nonpos.mp hle

end BandCuts

universe v

variable {L : LanguageParameters} {I : WeightedDefect.ExponentInterval}
  {M : Structure.{0, 0, 0, v} (nakanoSignature L)}
  (hM : Theory.Models (reconstructionTheory L I) M.toPrestructure)
  [∀ n, CompleteSpace (M.Carrier n)]

set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 900000

local notation "E" => ClosedBallModel.CompletedSeparatedDirectedPoint (modelReduct hM)
local notation "J" => Icc I.lower I.upper

local instance : RealBanachLattice E where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

local instance : ConditionallyCompleteLattice E := modelConditionallyCompleteLattice hM

attribute [local instance] modelOrderProductBandAlgebra

/-- Inside any nonzero exponent event, a unit vector can have arbitrarily
small meet with a given positive vector. Its entire exponent law is carried
by that event. The subevent is chosen on an original principal band. -/
theorem exists_model_orderBand_normOne_small_inf_of_event
    (C : PrincipalBandCover E)
    (hfrag : Theory.Models (fragmentationTheory L standardFragmentationGuardSchedule) M.toPrestructure)
    {s : Set ℝ} (hs : MeasurableSet s) (hwindow : modelOrderProductExponentValue hM C s hs ≠ ⊥)
    (h : E) (hh : 0 ≤ h) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : E, 0 ≤ w ∧ ‖w‖ = 1 ∧ ‖w ⊓ h‖ < ε ∧
      modelOrderProductExponentLaw hM C w (Subtype.val ⁻¹' sᶜ) = 0 := by
  let event := modelOrderProductExponentValue hM C s hs
  obtain ⟨i, hi⟩ : ∃ i, event i ≠ ⊥ := by
    by_contra! hn
    exact hwindow (funext hn)
  let u := C.generator i
  have hu := C.nonneg i
  let U : Type v := (principalBandSublattice u hu).Space
  letI : RealBanachLattice U := (principalBandSublattice u hu).spaceRealBanachLattice
  letI : ConditionallyCompleteLattice U := conditionallyCompleteLatticeOfDisjointSequences
    (principalBand_disjointSequences_normNull (model_disjointSequences_normNull hM) hu)
  letI : CompleteBooleanAlgebra (BandEvents U) := modelOrderBandAlgebra hM u hu
  let unit : U := principalBandUnit u hu
  have hu₀ : 0 ≤ unit := hu
  let x : U := modelOrderProductBandProjection hM C i h
  have hx : 0 ≤ x := principalBandProjection_nonneg hu hh
  obtain ⟨q, hnonzero⟩ := exists_nonzero_inter_cut_compl hu₀
    (modelBandUnit_weak hM u hu) x hi
  let a : BandEvents U := event i ⊓ (BandEvents.upperCut unit x q)ᶜ
  let μ := modelOrderBandMeasureData hM u hu
  let t : ℝ := max (q : ℝ) 1
  let factor := max (t ^ I.lower) (t ^ I.upper)
  let budget := min (ε ^ I.lower) (ε ^ I.upper)
  have ht : 0 < t := zero_lt_one.trans_le (le_max_right _ _)
  have hfactor : 0 < factor := (Real.rpow_pos_of_pos ht _).trans_le (le_max_left _ _)
  have hbudget : 0 < budget := lt_min (Real.rpow_pos_of_pos hε _) (Real.rpow_pos_of_pos hε _)
  have hfinite : μ.mass a < ∞ := by
    dsimp only [μ]
    rw [modelOrderBandMeasureData_mass]
    exact ENNReal.ofReal_lt_top
  obtain ⟨b, hba, hb, hsmall⟩ := exists_nonzero_subevent_mass_lt
    (fun f : ℕ → BandEvents U => ⨆ n, f n) (fun _ => isLUB_iSup) μ
    (fun a ha => modelOrderBand_exists_nonzero_proper_of_fragmentation hM hfrag u hu a ha)
    hnonzero hfinite (ENNReal.ofReal_pos.mpr (div_pos hbudget hfactor))
  let y : U := modelOrderBandIndicator hM u hu b
  have hy := b.positiveProjection_spec hu₀
  have hy0 : 0 ≤ y := hy.2.1
  have hne : y ≠ 0 := fun hz => hb
    ((BandEvents.positiveProjection_eq_zero_iff hu₀ (modelBandUnit_weak hM u hu) b).mp hz)
  have hnorm : 0 < ‖y‖ := norm_pos_iff.mpr hne
  let z : U := ‖y‖⁻¹ • y
  let w : E := z.1
  have hz : 0 ≤ z := smul_nonneg (inv_nonneg.mpr hnorm.le) hy0
  have hzm : z ∈ b.1 := b.2.smul_mem _ hy.1
  have hw : 0 ≤ w := hz
  have hwnorm : ‖w‖ = 1 := by
    change ‖‖y‖⁻¹ • y‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le), inv_mul_cancel₀ hnorm.ne']
  have hbound : b.positiveProjection x ≤ t • y :=
    (projection_le_smul_of_le_cut_compl hu₀ hx q (hba.trans inf_le_right)).trans
      (smul_le_smul_of_nonneg_right (le_max_left _ _) hy0)
  let hxPart : E := (b.positiveProjection x).1
  have hxPart₀ : 0 ≤ hxPart := (b.positiveProjection_spec hx).2.1
  have hbMod : modelModular hM y.1 < budget / factor := by
    rw [show μ.mass b = ENNReal.ofReal (modelModular hM y.1) from
      modelOrderBandMeasureData_mass hM u hu b] at hsmall
    exact (ENNReal.ofReal_lt_ofReal_iff (div_pos hbudget hfactor)).mp hsmall
  have hxPartMod : modelModular hM hxPart < budget := by
    have hmono : modelModular hM hxPart ≤ modelModular hM (t • y.1) := by
      apply modelModular_mono_abs hM
      rw [abs_of_nonneg hxPart₀, abs_of_nonneg (smul_nonneg ht.le (show 0 ≤ y.1 from hy0))]
      exact hbound
    calc
      _ ≤ _ := hmono
      _ ≤ factor * modelModular hM y.1 := (modelModular_scale hM t ht y.1).2
      _ < factor * (budget / factor) := mul_lt_mul_of_pos_left hbMod hfactor
      _ = _ := by rw [mul_div_cancel₀ _ hfactor.ne']
  have hxPartNorm : ‖hxPart‖ < ε := by
    by_contra! hle
    exact hxPartMod.not_ge (modelModular_threshold hM ε hε hxPart hle)
  have hmeet₀ : 0 ≤ w ⊓ h := le_inf hw hh
  have hmeet_mem : w ⊓ h ∈ principalBand u := by
    have hw_mem : w ∈ principalBand u := by
      have hw_mem : w ∈ (principalBandSublattice u hu : Set E) := z.2
      rwa [principalBandSublattice_coe] at hw_mem
    apply principalBand_solid _ hw_mem
    rw [abs_of_nonneg hmeet₀, abs_of_nonneg hw]
    exact inf_le_left
  have hmeet_le_x : w ⊓ h ≤ x.1 := by
    let P := carrierCandidateLatticeLinearMap u hu
    have hm : Monotone P := fun _ _ hle => sup_eq_right.mp (by rw [← P.map_sup, sup_eq_right.mpr hle])
    have hp := hm (inf_le_right : w ⊓ h ≤ h)
    change principalBandProjection u hu (w ⊓ h) ≤ x.1 at hp
    rwa [principalBandProjection_eq_self hu hmeet_mem] at hp
  have hmeet_band : z ⊓ x ≤ b.positiveProjection x := by
    have hmem : z ⊓ x ∈ b.1 := by
      apply b.2.solid hzm
      rw [abs_of_nonneg (le_inf hz hx), abs_of_nonneg hz]
      exact inf_le_left
    have hp := b.projection_monotone (inf_le_right : z ⊓ x ≤ x)
    rwa [b.isProjectionBand.projection_eq_self hmem, b.projection_apply_of_nonneg hx] at hp
  have hmeet : ‖w ⊓ h‖ < ε := by
    apply lt_of_le_of_lt _ hxPartNorm
    apply norm_le_norm_of_abs_le_abs
    rw [abs_of_nonneg hmeet₀, abs_of_nonneg hxPart₀]
    exact (le_inf (inf_le_left : w ⊓ h ≤ w) hmeet_le_x).trans hmeet_band
  have hbwindow : b ≤ event i := hba.trans inf_le_left
  rw [show event i = _ from modelOrderProductExponentValue_coordinate hM C i hs] at hbwindow
  refine ⟨w, hw, hwnorm, hmeet, ?_⟩
  exact modelOrderProductExponentLaw_scaledIndicator_compl_zero hM u hu C b hs hbwindow (inv_pos.mpr hnorm)

section CompactWindow

variable {K : CompactNakanoRange}
  (hMK : Theory.Models (reconstructionTheory L K.enclosingInterval) M.toPrestructure)

local notation "X" => ClosedBallModel.CompletedSeparatedDirectedPoint (modelReduct hMK)
local notation "Jₖ" => Icc K.enclosingInterval.lower K.enclosingInterval.upper

/-- Approximate the point mass at an essential exponent by positive unit
vectors. Every dyadic modular tends to its point-mass value, and the
overlap with the one named vector tends to zero. -/
theorem exists_model_fresh_pointMass_sequence
    (C : PrincipalBandCover X)
    (hwin : Theory.Models (compactWindowTheory L K) M.toPrestructure)
    (hfrag : Theory.Models (fragmentationTheory L standardFragmentationGuardSchedule) M.toPrestructure)
    (q : K.values) (h : X) (hh : 0 ≤ h) :
    ∃ w : ℕ → X, (∀ n, 0 ≤ w n) ∧ (∀ n, ‖w n‖ = 1) ∧
      Tendsto (fun n => ‖w n ⊓ h‖) atTop (𝓝 0) ∧
      ∀ j : ℕ, Tendsto (fun n => modelModular hMK (((2 : ℝ) ^ j) • w n))
        atTop (𝓝 (((2 : ℝ) ^ j) ^ (q : ℝ))) := by
  let radius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < radius n := by dsimp [radius]; positivity
  have hrad : Tendsto radius atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hseq (n : ℕ) :=
    exists_model_orderBand_normOne_small_inf_of_event hMK C hfrag measurableSet_ball
      (modelOrderProductExponent_ne_bot_of_compactWindow hMK C hwin q.2 (hr n)) h hh (hr n)
  choose w hw hnorm hmeet hwindow using hseq
  refine ⟨w, hw, hnorm, squeeze_zero (fun _ => norm_nonneg _) (fun n => (hmeet n).le) hrad, ?_⟩
  let law (n : ℕ) : Measure Jₖ := modelOrderProductExponentLaw hMK C (w n)
  letI (n : ℕ) : IsFiniteMeasure (law n) := modelOrderProductExponentLaw_finite hMK C (w n)
  have hmass (n : ℕ) : (law n).real univ = 1 := by
    change (modelOrderProductExponentLaw hMK C (w n) univ).toReal = 1
    rw [modelOrderProductExponentLaw_mass, ENNReal.toReal_ofReal (modelModular_nonneg hMK _)]
    apply le_antisymm
    · exact (model_norm_le_one_iff_modular_le_one hMK _).mp (hnorm n).le
    · simpa only [Real.one_rpow, min_self] using modelModular_threshold hMK 1 one_pos (w n) (hnorm n).ge
  have hnear (n : ℕ) : ∀ᵐ r : ↥Jₖ ∂law n, (r : ℝ) ∈ Metric.ball (q : ℝ) (radius n) :=
    ae_iff.mpr (hwindow n)
  letI : CompactSpace Jₖ := isCompact_iff_compactSpace.mp isCompact_Icc
  intro j
  let g (r : ℝ) : ℝ := ((2 : ℝ) ^ j) ^ r
  have hcont : Continuous g := Real.continuous_const_rpow (by positivity)
  have hint (n : ℕ) : Integrable (fun r : Jₖ => g r.1) (law n) :=
    integrableOn_univ.mp ((hcont.comp continuous_subtype_val).continuousOn.integrableOn_compact isCompact_univ)
  apply Metric.tendsto_nhds.mpr
  intro η hη
  obtain ⟨δ, hδ, hlocal⟩ := Metric.continuousAt_iff.mp hcont.continuousAt (η / 2) (half_pos hη)
  filter_upwards [hrad.eventually_lt_const hδ] with n hn
  rw [modelOrderProduct_scaling hMK C _ (by positivity), Real.dist_eq]
  change |(∫ r : Jₖ, g r.1 ∂law n) - g q.1| < η
  have herror : (∫ r : Jₖ, (g r.1 - g q.1) ∂law n) = (∫ r : Jₖ, g r.1 ∂law n) - g q.1 := by
    rw [integral_sub (hint n) (integrable_const _), integral_const, hmass n, one_smul]
  rw [← herror, ← Real.norm_eq_abs]
  have hbound : ∀ᵐ r ∂law n, ‖g r.1 - g q.1‖ ≤ η / 2 := by
    filter_upwards [hnear n] with r hr
    rw [Real.norm_eq_abs, ← Real.dist_eq]
    exact (hlocal ((Metric.mem_ball.mp hr).trans hn)).le
  exact (norm_integral_le_of_norm_le_const hbound).trans_lt (by rw [hmass n, mul_one]; linarith)

/-- The disjoint point-mass step on the original model and its original
product exponent law. The witness lies in the unit ball. -/
theorem exists_model_fresh_pointMass_of_isSaturated
    (C : PrincipalBandCover X)
    (hwin : Theory.Models (compactWindowTheory L K) M.toPrestructure)
    (hfrag : Theory.Models (fragmentationTheory L standardFragmentationGuardSchedule) M.toPrestructure)
    {κ : Cardinal.{v}} (hsat : IsSaturated M.toPrestructure κ) (hκ : 1 < κ)
    (q : K.values) {r : BallRadius} (h : ClosedBall X r) (hh : 0 ≤ h.1) :
    ∃ w : ClosedBall X 1, 0 ≤ w.1 ∧ ‖w.1‖ = 1 ∧ w.1 ⊓ h.1 = 0 ∧
      modelOrderProductExponentLaw hMK C w.1 =
        Measure.dirac (⟨(q : ℝ), K.subset_enclosingInterval q.2⟩ : ↥Jₖ) := by
  obtain ⟨w, hw, hnorm, hoverlap, hmom⟩ :=
    exists_model_fresh_pointMass_sequence hMK C hwin hfrag q h.1 hh
  let wBall (n : ℕ) : ClosedBall X 1 := ⟨w n, by rw [hnorm n]; norm_num⟩
  have hsat' := hsat.of_isomorphism (modelReconstructedModularIsomorphism hMK)
  have hlim (j : ℕ) : Tendsto (fun n =>
      (ENNReal.ofReal (modelModular hMK (((2 : ℝ) ^ j) • (wBall n).1))).toReal)
      atTop (𝓝 (((2 : ℝ) ^ j) ^ (q : ℝ))) := by
    simpa only [wBall, ENNReal.toReal_ofReal (modelModular_nonneg hMK _)] using hmom j
  obtain ⟨x, hx, hxnorm, hxdis, hxmom⟩ := exists_disjoint_unit_dyadic_profile_of_isSaturated
    (fun z => ENNReal.ofReal (modelModular hMK z)) (modelModular_reconstructedBall_bound hMK)
    (modelModular_reconstructedBall_diff hMK) hsat' hκ h hh wBall hw hnorm hoverlap
    (fun j => ((2 : ℝ) ^ j) ^ (q : ℝ)) hlim
  refine ⟨x, hx, hxnorm, hxdis, ?_⟩
  letI : CompactSpace Jₖ := isCompact_iff_compactSpace.mp isCompact_Icc
  let a : Jₖ := ⟨q.1, K.subset_enclosingInterval q.2⟩
  change modelOrderProductExponentLaw hMK C x.1 = Measure.dirac a
  refine @measure_eq_of_dyadicMoments_eq Jₖ _ _ _ (modelOrderProductExponentLaw_finite hMK C x.1)
    Measure.dirac.instIsFiniteMeasure ?_
  intro j
  simp_rw [Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [integral_dirac, ← modelOrderProduct_scaling hMK C x.1 (t := (2 : ℝ) ^ j) (by positivity)]
  simpa only [ENNReal.toReal_ofReal (modelModular_nonneg hMK _)] using hxmom j

/-- The point-mass case of the chapter's disjoint realization lemma for a
saturated model of the compact atomless theory, stated on the compact range. -/
theorem exists_atomlessCompactModel_fresh_pointMass
    (hT : Theory.Models (atomlessCompactRangeTheory L K) M.toPrestructure)
    (C : PrincipalBandCover (modelReduct (atomlessCompactModel_reconstruction hT)).CompletedSeparatedDirectedPoint)
    {κ : Cardinal.{v}} (hsat : IsSaturated M.toPrestructure κ) (hκ : 1 < κ)
    (q : K.values)
    (h : (modelReduct (atomlessCompactModel_reconstruction hT)).CompletedSeparatedDirectedPoint)
    (hh : 0 ≤ h) :
    ∃ w : ClosedBall (modelReduct (atomlessCompactModel_reconstruction hT)).CompletedSeparatedDirectedPoint 1,
      0 ≤ w.1 ∧ ‖w.1‖ = 1 ∧ w.1 ⊓ h = 0 ∧
        modelOrderProductCompactLaw (atomlessCompactModel_reconstruction hT) C w.1 = Measure.dirac q := by
  have hwin : Theory.Models (compactWindowTheory L K) M.toPrestructure :=
    fun condition hc => hT condition (Or.inl (Or.inr hc))
  have hfrag : Theory.Models (fragmentationTheory L standardFragmentationGuardSchedule) M.toPrestructure :=
    fun condition hc => hT condition (Or.inr hc)
  obtain ⟨n, hn⟩ := exists_nat_gt ‖h‖
  let r : BallRadius := ⟨n, by exact_mod_cast (norm_nonneg h).trans_lt hn⟩
  let hBall : ClosedBall (modelReduct (atomlessCompactModel_reconstruction hT)).CompletedSeparatedDirectedPoint r :=
    ⟨h, hn.le⟩
  obtain ⟨x, hx, hxnorm, hxdis, hlaw⟩ :=
    exists_model_fresh_pointMass_of_isSaturated (atomlessCompactModel_reconstruction hT)
      C hwin hfrag hsat hκ q hBall hh
  refine ⟨x, hx, hxnorm, hxdis, ?_⟩
  rw [modelOrderProductCompactLaw, hlaw]
  let a : Jₖ := ⟨q.1, K.subset_enclosingInterval q.2⟩
  let recover := Measure.comap (Subtype.val : K.values → ℝ)
  have hI := Measure.map_dirac' (f := (Subtype.val : ↥Jₖ → ℝ)) measurable_subtype_coe a
  have hK := Measure.map_dirac' (f := (Subtype.val : K.values → ℝ)) measurable_subtype_coe q
  exact (congrArg recover hI).trans ((congrArg recover hK).symm.trans
    ((MeasurableEmbedding.subtype_coe K.compact.isClosed.measurableSet).comap_map (Measure.dirac q)))

end CompactWindow

end

end NakanoLattices
