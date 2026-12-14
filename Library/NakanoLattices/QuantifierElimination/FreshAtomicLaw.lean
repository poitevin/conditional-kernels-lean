import NakanoLattices.QuantifierElimination.FreshPointMass

/-! Finite disjoint sums of weighted point masses in the original model. -/

namespace NakanoLattices

open Axioms2 ContinuousLogic GurarijBanachLattice MeasureTheory
  Nakano.ContinuousLogic Nakano.ContinuousLogic.NakanoTheory BanachLatticeTheory Set
open scoped ENNReal NNReal

noncomputable section

universe v

variable {L : LanguageParameters} {K : CompactNakanoRange}
  {M : Structure.{0, 0, 0, v} (nakanoSignature L)}
  [∀ n, CompleteSpace (M.Carrier n)]
  (hMK : Theory.Models (reconstructionTheory L K.enclosingInterval) M.toPrestructure)

set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 850000

local notation "X" => ClosedBallModel.CompletedSeparatedDirectedPoint (modelReduct hMK)
local notation "J" => Icc K.enclosingInterval.lower K.enclosingInterval.upper

local instance : RealBanachLattice X where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

/-- The lower power bound places a vector in the ball prescribed by its
modular mass. The ball radius is a positive integer. -/
theorem model_norm_le_radius_of_modular_le_rpow (r : BallRadius) (x : X)
    (hmass : modelModular hMK x ≤ (((r : ℕ) : ℝ) ^ K.enclosingInterval.lower)) :
    ‖x‖ ≤ (r : ℕ) := by
  by_contra! hgt
  have hr : (1 : ℝ) ≤ (r : ℕ) := by exact_mod_cast r.pos
  have hn : 0 < ‖x‖ := zero_lt_one.trans (hr.trans_lt hgt)
  have hthreshold := modelModular_threshold hMK ‖x‖ hn x le_rfl
  rw [min_eq_left (Real.rpow_le_rpow_of_exponent_le (hr.trans hgt.le)
    K.enclosingInterval.lower_le_upper)] at hthreshold
  have hlt : (((r : ℕ) : ℝ) ^ K.enclosingInterval.lower) < ‖x‖ ^ K.enclosingInterval.lower :=
    Real.rpow_lt_rpow (zero_le_one.trans hr) hgt (zero_lt_one.trans_le K.enclosingInterval.one_le_lower)
  exact (hlt.trans_le hthreshold).not_ge hmass

/-- Choose the unit vectors successively, naming the original vector plus
the sum of the previously chosen unit vectors at each step. -/
theorem exists_model_fresh_dirac_family
    (C : PrincipalBandCover X)
    (hwin : Theory.Models (compactWindowTheory L K) M.toPrestructure)
    (hfrag : Theory.Models (fragmentationTheory L standardFragmentationGuardSchedule) M.toPrestructure)
    {κ : Cardinal.{v}} (hsat : IsSaturated M.toPrestructure κ) (hκ : 1 < κ)
    (h : X) (hh : 0 ≤ h) {m : ℕ} (q : Fin m → K.values) :
    ∃ w : Fin m → X, (∀ i, 0 ≤ w i) ∧ (∀ i, ‖w i‖ = 1) ∧
      Pairwise (fun i j => LatticeDisjoint (w i) (w j)) ∧
      (∀ i, LatticeDisjoint (w i) h) ∧
      ∀ i, modelOrderProductExponentLaw hMK C (w i) = Measure.dirac (Set.inclusion K.subset_enclosingInterval (q i)) := by
  induction m with
  | zero =>
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0⟩
  | succ m ih =>
    obtain ⟨w, hw, hnorm, hpair, hdis, hlaw⟩ := ih (fun i => q i.succ)
    let cover := h + ∑ i, w i
    have hsum : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => hw i
    have hcover : 0 ≤ cover := add_nonneg hh hsum
    obtain ⟨n, hn⟩ := exists_nat_gt ‖cover‖
    let r : BallRadius := ⟨n, by exact_mod_cast (norm_nonneg cover).trans_lt hn⟩
    let coverBall : ClosedBall X r := ⟨cover, hn.le⟩
    obtain ⟨z, hz, hznorm, hzmeet, hzlaw⟩ :=
      exists_model_fresh_pointMass_of_isSaturated hMK C hwin hfrag hsat hκ (q 0) coverBall hcover
    have hzcover : LatticeDisjoint z.1 cover := by
      rw [LatticeDisjoint, abs_of_nonneg hz, abs_of_nonneg hcover]
      exact hzmeet
    have hzh : LatticeDisjoint z.1 h := by
      apply hzcover.of_abs_le_right
      rw [abs_of_nonneg hh, abs_of_nonneg hcover]
      exact le_add_of_nonneg_right hsum
    have hzw (i : Fin m) : LatticeDisjoint z.1 (w i) := by
      apply hzcover.of_abs_le_right
      rw [abs_of_nonneg (hw i), abs_of_nonneg hcover]
      exact (Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left hh)
    refine ⟨Fin.cons z.1 w, fun i => Fin.cases hz hw i, fun i => Fin.cases hznorm hnorm i,
      ?_, fun i => Fin.cases hzh hdis i, fun i => Fin.cases hzlaw hlaw i⟩
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · intro j
      refine Fin.cases (fun hij => (hij rfl).elim) (fun j _ => hzw j) j
    · intro j
      refine Fin.cases (fun _ => (hzw i).symm)
        (fun j hij => hpair (fun hij' => hij (congrArg Fin.succ hij'))) j

/-- The mass of a Dirac law is multiplied by `t ^ q` upon dilation.
For a nonnegative coefficient `a`, the dilation `a ^ (1 / q)` gives that
coefficient, including the zero coefficient. -/
private theorem modelOrderProductExponentLaw_weight_dirac (C : PrincipalBandCover X)
    (q : K.values) (a : ℝ≥0) (w : X)
    (hlaw : modelOrderProductExponentLaw hMK C w = Measure.dirac (Set.inclusion K.subset_enclosingInterval q)) :
    modelOrderProductExponentLaw hMK C (((a : ℝ) ^ (q : ℝ)⁻¹) • w) =
      (a : ℝ≥0∞) • Measure.dirac (Set.inclusion K.subset_enclosingInterval q) := by
  have hq : 0 < (q : ℝ) := zero_lt_one.trans_le (K.one_le q.2)
  by_cases ha : a = 0
  · simp only [ha, NNReal.coe_zero, Real.zero_rpow (inv_ne_zero hq.ne'), zero_smul ℝ w,
      ENNReal.coe_zero, zero_smul]
    apply Measure.measure_univ_eq_zero.mp
    rw [modelOrderProductExponentLaw_mass, modelModular_zero, ENNReal.ofReal_zero]
  · have ha' : 0 < (a : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha)
    let t := (a : ℝ) ^ (q : ℝ)⁻¹
    have ht : 0 < t := Real.rpow_pos_of_pos ha' _
    have hweight : t ^ (q : ℝ) = (a : ℝ) := by
      calc
        _ = (a : ℝ) ^ ((q : ℝ)⁻¹ * (q : ℝ)) := (Real.rpow_mul a.2 _ _).symm
        _ = _ := by rw [inv_mul_cancel₀ hq.ne', Real.rpow_one]
    change modelOrderProductExponentLaw hMK C (t • w) = _
    rw [modelOrderProductExponentLaw_smul_of_pos hMK C w ht, hlaw]
    let point : J := Set.inclusion K.subset_enclosingInterval q
    let density (z : ↥J) := ENNReal.ofReal (t ^ (z : ℝ))
    calc
      _ = density point • Measure.dirac point := dirac_withDensity density point
      _ = _ := by
        change ENNReal.ofReal (t ^ (q : ℝ)) • Measure.dirac point = _
        rw [hweight, ENNReal.ofReal_coe_nnreal]
        rfl

/-- The original product law realizes a finite list of Dirac masses in one
nonnegative vector disjoint from the named vector. Its modular is the sum
of the masses. -/
theorem exists_model_fresh_finite_atomic_law
    (C : PrincipalBandCover X)
    (hwin : Theory.Models (compactWindowTheory L K) M.toPrestructure)
    (hfrag : Theory.Models (fragmentationTheory L standardFragmentationGuardSchedule) M.toPrestructure)
    {κ : Cardinal.{v}} (hsat : IsSaturated M.toPrestructure κ) (hκ : 1 < κ)
    (h : X) (hh : 0 ≤ h) {m : ℕ} (q : Fin m → K.values) (a : Fin m → ℝ≥0) :
    ∃ w : X, 0 ≤ w ∧ w ⊓ h = 0 ∧ modelModular hMK w = ∑ i, (a i : ℝ) ∧
      modelOrderProductExponentLaw hMK C w =
        ∑ i, (a i : ℝ≥0∞) • Measure.dirac (Set.inclusion K.subset_enclosingInterval (q i)) := by
  obtain ⟨w, hw, _, hpair, hdis, hlaw⟩ :=
    exists_model_fresh_dirac_family hMK C hwin hfrag hsat hκ h hh q
  let t (i : Fin m) : ℝ := (a i : ℝ) ^ (q i : ℝ)⁻¹
  let pieces (i : Fin m) : X := t i • w i
  have hpos (i : Fin m) : 0 ≤ pieces i := smul_nonneg (Real.rpow_nonneg (a i).2 _) (hw i)
  have hp : Pairwise (fun i j => LatticeDisjoint (pieces i) (pieces j)) :=
    fun i j hij => LatticeDisjoint.smul (hw i) (hw j) (hpair hij) (t i) (t j)
  have hd (i : Fin m) : LatticeDisjoint (pieces i) h := by
    simpa only [pieces, one_smul] using LatticeDisjoint.smul (hw i) hh (hdis i) (t i) 1
  have hall : 0 ≤ ∑ i, pieces i := Finset.sum_nonneg fun i _ => hpos i
  have hmeet : (∑ i, pieces i) ⊓ h = 0 := by
    simpa only [LatticeDisjoint, abs_of_nonneg hall, abs_of_nonneg hh] using
      LatticeDisjoint.sum_left_of_pairwise pieces h hp hd Finset.univ
  have hsumLaw : modelOrderProductExponentLaw hMK C (∑ i, pieces i) =
      ∑ i, (a i : ℝ≥0∞) • Measure.dirac (Set.inclusion K.subset_enclosingInterval (q i)) := by
    rw [modelOrderProductExponentLaw_finset_sum hMK C pieces hpos hp Finset.univ]
    exact Finset.sum_congr rfl fun i _ =>
      modelOrderProductExponentLaw_weight_dirac hMK C (q i) (a i) (w i) (hlaw i)
  refine ⟨∑ i, pieces i, hall, hmeet, ?_, hsumLaw⟩
  have hmass := congrArg (fun μ : Measure J => μ univ) hsumLaw
  change modelOrderProductExponentLaw hMK C (∑ i, pieces i) univ =
    (∑ i, (a i : ℝ≥0∞) • Measure.dirac (Set.inclusion K.subset_enclosingInterval (q i))) univ at hmass
  rw [modelOrderProductExponentLaw_mass, Measure.finset_sum_apply _ _ univ] at hmass
  have hreal := congrArg ENNReal.toReal hmass
  simpa only [ENNReal.toReal_ofReal (modelModular_nonneg hMK _),
    Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (mem_univ _), mul_one,
    ← ENNReal.coe_finset_sum, ENNReal.coe_toReal, NNReal.coe_sum] using hreal

private def compactLawTransport (K : CompactNakanoRange) :
    Measure (Icc K.enclosingInterval.lower K.enclosingInterval.upper) →ₗ[ℝ≥0∞] Measure K.values :=
  (Measure.comapₗ (Subtype.val : K.values → ℝ)).comp
    (Measure.mapₗ (Subtype.val : ↥(Icc K.enclosingInterval.lower K.enclosingInterval.upper) → ℝ))

private theorem compactLawTransport_apply (μ : Measure J) :
    compactLawTransport K μ = Measure.comap Subtype.val (Measure.map Subtype.val μ) := by
  change Measure.comapₗ Subtype.val (Measure.mapₗ Subtype.val μ) = _
  rw [Measure.mapₗ_apply_of_measurable measurable_subtype_coe]
  ext s hs
  have e := MeasurableEmbedding.subtype_coe K.compact.isClosed.measurableSet
  exact Measure.comapₗ_eq_comap _ e.injective (fun s hs => e.measurableSet_image' hs) _ hs

private theorem compactLawTransport_dirac (q : K.values) :
    compactLawTransport K (Measure.dirac (Set.inclusion K.subset_enclosingInterval q)) = Measure.dirac q := by
  rw [compactLawTransport_apply]
  let recover := Measure.comap (Subtype.val : K.values → ℝ)
  have hI := Measure.map_dirac' (f := (Subtype.val : ↥J → ℝ)) measurable_subtype_coe
    (Set.inclusion K.subset_enclosingInterval q)
  have hK := Measure.map_dirac' (f := (Subtype.val : K.values → ℝ)) measurable_subtype_coe q
  exact (congrArg recover hI).trans ((congrArg recover hK).symm.trans
    ((MeasurableEmbedding.subtype_coe K.compact.isClosed.measurableSet).comap_map (Measure.dirac q)))

/-- The finite atomic part of Chapter 4's disjoint realization lemma,
with the exact law on the compact exponent range. -/
theorem exists_atomlessCompactModel_fresh_finite_atomic_law
    (hT : Theory.Models (atomlessCompactRangeTheory L K) M.toPrestructure)
    (C : PrincipalBandCover (modelReduct (atomlessCompactModel_reconstruction hT)).CompletedSeparatedDirectedPoint)
    {κ : Cardinal.{v}} (hsat : IsSaturated M.toPrestructure κ) (hκ : 1 < κ)
    (h : (modelReduct (atomlessCompactModel_reconstruction hT)).CompletedSeparatedDirectedPoint)
    (hh : 0 ≤ h) {m : ℕ} (q : Fin m → K.values) (a : Fin m → ℝ≥0) :
    ∃ w : (modelReduct (atomlessCompactModel_reconstruction hT)).CompletedSeparatedDirectedPoint,
      0 ≤ w ∧ w ⊓ h = 0 ∧ modelModular (atomlessCompactModel_reconstruction hT) w = ∑ i, (a i : ℝ) ∧
        modelOrderProductCompactLaw (atomlessCompactModel_reconstruction hT) C w =
          ∑ i, (a i : ℝ≥0∞) • Measure.dirac (q i) := by
  have hwin : Theory.Models (compactWindowTheory L K) M.toPrestructure :=
    fun condition hc => hT condition (Or.inl (Or.inr hc))
  have hfrag : Theory.Models (fragmentationTheory L standardFragmentationGuardSchedule) M.toPrestructure :=
    fun condition hc => hT condition (Or.inr hc)
  obtain ⟨w, hw, hwh, hmass, hlaw⟩ :=
    exists_model_fresh_finite_atomic_law (atomlessCompactModel_reconstruction hT)
      C hwin hfrag hsat hκ h hh q a
  refine ⟨w, hw, hwh, hmass, ?_⟩
  rw [modelOrderProductCompactLaw, ← compactLawTransport_apply, hlaw]
  let atoms (i : Fin m) : Measure J := (a i : ℝ≥0∞) • Measure.dirac (Set.inclusion K.subset_enclosingInterval (q i))
  calc
    _ = ∑ i, compactLawTransport K (atoms i) := map_sum (compactLawTransport K) atoms Finset.univ
    _ = _ := Finset.sum_congr rfl fun i _ => by
      change compactLawTransport K ((a i : ℝ≥0∞) • Measure.dirac (Set.inclusion K.subset_enclosingInterval (q i))) = _
      exact ((compactLawTransport K).map_smul (a i : ℝ≥0∞) _).trans
        (congrArg _ (compactLawTransport_dirac (q i)))

/-- The same realization in any fixed ball chosen from the total mass. -/
theorem exists_atomlessCompactModel_fresh_finite_atomic_law_in_ball
    (hT : Theory.Models (atomlessCompactRangeTheory L K) M.toPrestructure)
    (C : PrincipalBandCover (modelReduct (atomlessCompactModel_reconstruction hT)).CompletedSeparatedDirectedPoint)
    {κ : Cardinal.{v}} (hsat : IsSaturated M.toPrestructure κ) (hκ : 1 < κ)
    (h : (modelReduct (atomlessCompactModel_reconstruction hT)).CompletedSeparatedDirectedPoint)
    (hh : 0 ≤ h) {m : ℕ} (q : Fin m → K.values) (a : Fin m → ℝ≥0) (r : BallRadius)
    (hr : (∑ i, (a i : ℝ)) ≤ (((r : ℕ) : ℝ) ^ K.enclosingInterval.lower)) :
    ∃ w : ClosedBall (modelReduct (atomlessCompactModel_reconstruction hT)).CompletedSeparatedDirectedPoint r,
      0 ≤ w.1 ∧ w.1 ⊓ h = 0 ∧ modelModular (atomlessCompactModel_reconstruction hT) w.1 = ∑ i, (a i : ℝ) ∧
        modelOrderProductCompactLaw (atomlessCompactModel_reconstruction hT) C w.1 =
          ∑ i, (a i : ℝ≥0∞) • Measure.dirac (q i) := by
  obtain ⟨w, hw, hd, hmass, hlaw⟩ :=
    exists_atomlessCompactModel_fresh_finite_atomic_law hT C hsat hκ h hh q a
  exact ⟨⟨w, model_norm_le_radius_of_modular_le_rpow (atomlessCompactModel_reconstruction hT)
    r w (hmass.trans_le hr)⟩, hw, hd, hmass, hlaw⟩

end

end NakanoLattices
