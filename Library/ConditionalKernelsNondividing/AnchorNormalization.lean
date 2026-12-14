import ConditionalKernelsNondividing.AnchoredRatioCuts

/-! Division by an anchor and the complementary restriction preserve the modular in sum. -/

namespace ConditionalKernelsNondividing

open Filter GurarijBanachLattice MeasureTheory Nakano.Analysis Set
open scoped ENNReal

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {p : Exponent Ω} {μ ν : Measure Ω}

/-- The ambient measure restricted to the zero set of the anchor. -/
def anchorComplementMeasure (a : p.Space μ) : Measure Ω := μ.restrict {ω | a.1 ω = 0}

/-- Pointwise variable powers are multiplicative. -/
theorem variablePower_mul (p : Exponent Ω) (u v : Ω → ℝ) (ω : Ω) :
    variablePower p (u * v) ω = variablePower p u ω * variablePower p v ω := by
  simp only [variablePower, Pi.mul_apply, abs_mul, ENNReal.ofReal_mul (abs_nonneg _),
    ENNReal.mul_rpow_of_nonneg _ _ (p.nonneg ω)]

/-- The weighted modular of the quotient is the original modular integral
over the nonzero support of the anchor. -/
theorem modular_anchorMeasure_div (a : p.Space μ) {u : Ω → ℝ} (hu : Measurable u) :
    modular (anchorMeasure μ p a.1) p (fun ω => u ω / a.1 ω) =
      ∫⁻ ω in {ω | a.1 ω ≠ 0}, variablePower p u ω ∂μ := by
  let s : Set Ω := {ω | a.1 ω ≠ 0}
  have hs : MeasurableSet s := (measurableSet_eq_fun a.1.measurable measurable_const).compl
  unfold modular anchorMeasure
  rw [lintegral_withDensity_eq_lintegral_mul μ
    (variablePower_measurable p.measurable_toFun a.1.measurable p.one_le)
    (variablePower_measurable p.measurable_toFun (hu.div a.1.measurable) p.one_le),
    ← lintegral_indicator hs]
  apply lintegral_congr
  intro ω
  rw [Pi.mul_apply, ← variablePower_mul]
  by_cases h : a.1 ω = 0
  · rw [indicator_of_notMem (show ω ∉ s from fun h' => h' h)]
    simp [variablePower, h, ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le (p.one_le ω))]
  · rw [indicator_of_mem (show ω ∈ s from h)]
    simp [variablePower, mul_div_cancel₀ _ h]

/-- Multiplying by the anchor changes the weighted modular into the ambient
modular. -/
theorem modular_mul_anchor (a : p.Space μ) {u : Ω → ℝ} (hu : Measurable u) :
    modular μ p ((a.1 : Ω → ℝ) * u) = modular (anchorMeasure μ p a.1) p u := by
  unfold modular anchorMeasure
  rw [lintegral_withDensity_eq_lintegral_mul μ
    (variablePower_measurable p.measurable_toFun a.1.measurable p.one_le)
    (variablePower_measurable p.measurable_toFun hu p.one_le)]
  exact lintegral_congr fun ω => variablePower_mul p a.1 u ω

private def weightedCoordinate (hν : ν ≪ μ) (r : Ω → ℝ) (hr : Measurable r) :
    p.Space μ →ₗ[ℝ] (Ω →ₘ[ν] ℝ) where
  toFun f := AEEqFun.mk ((f.1 : Ω → ℝ) * r) (f.1.measurable.mul hr).aestronglyMeasurable
  map_add' f g := by
    apply AEEqFun.ext
    filter_upwards [AEEqFun.coeFn_mk (((f + g).1 : Ω → ℝ) * r)
      ((f + g).1.measurable.mul hr).aestronglyMeasurable,
      AEEqFun.coeFn_mk ((f.1 : Ω → ℝ) * r) (f.1.measurable.mul hr).aestronglyMeasurable,
      AEEqFun.coeFn_mk ((g.1 : Ω → ℝ) * r) (g.1.measurable.mul hr).aestronglyMeasurable,
      hν.ae_eq (AEEqFun.coeFn_add f.1 g.1), AEEqFun.coeFn_add
        (AEEqFun.mk ((f.1 : Ω → ℝ) * r) (f.1.measurable.mul hr).aestronglyMeasurable)
        (AEEqFun.mk ((g.1 : Ω → ℝ) * r) (g.1.measurable.mul hr).aestronglyMeasurable)]
      with ω hfg hf hg hsource htarget
    rw [hfg, htarget, Pi.add_apply, hf, hg, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply]
    change (f.1 + g.1) ω * r ω = _
    rw [hsource, Pi.add_apply, add_mul]
  map_smul' c f := by
    apply AEEqFun.ext
    filter_upwards [AEEqFun.coeFn_mk (((c • f).1 : Ω → ℝ) * r)
      ((c • f).1.measurable.mul hr).aestronglyMeasurable,
      AEEqFun.coeFn_mk ((f.1 : Ω → ℝ) * r) (f.1.measurable.mul hr).aestronglyMeasurable,
      hν.ae_eq (AEEqFun.coeFn_smul c f.1), AEEqFun.coeFn_smul c
        (AEEqFun.mk ((f.1 : Ω → ℝ) * r) (f.1.measurable.mul hr).aestronglyMeasurable)]
      with ω hcf hf hsource htarget
    simp only [RingHom.id_apply]
    rw [hcf, htarget, Pi.smul_apply, hf, Pi.mul_apply, Pi.mul_apply, smul_eq_mul]
    change (c • f.1) ω * r ω = _
    rw [hsource, Pi.smul_apply, smul_eq_mul, mul_assoc]

private theorem ae_weightedCoordinate (hν : ν ≪ μ) (r : Ω → ℝ) (hr : Measurable r) (f : p.Space μ) :
    (weightedCoordinate hν r hr f : Ω → ℝ) =ᵐ[ν] ((f.1 : Ω → ℝ) * r) :=
  AEEqFun.coeFn_mk _ _

private theorem weightedCoordinate_abs (hν : ν ≪ μ) (r : Ω → ℝ) (hr : Measurable r)
    (hr₀ : ∀ᵐ ω ∂ν, 0 ≤ r ω) (f : p.Space μ) :
    weightedCoordinate hν r hr |f| = |weightedCoordinate hν r hr f| := by
  apply AEEqFun.ext
  filter_upwards [ae_weightedCoordinate hν r hr |f|, ae_weightedCoordinate hν r hr f,
    hν.ae_eq (AEEqFun.coeFn_abs f.1), AEEqFun.coeFn_abs (weightedCoordinate hν r hr f), hr₀]
    with ω hl hf hsource htarget hnonneg
  rw [hl, htarget, hf, Pi.mul_apply, Pi.mul_apply, abs_mul, abs_of_nonneg hnonneg]
  change (|f.1| : Ω →ₘ[μ] ℝ) ω * r ω = _
  rw [hsource]

private def ratioCoordinate (a : p.Space μ) : p.Space μ →ₗ[ℝ] (Ω →ₘ[anchorMeasure μ p a.1] ℝ) :=
  weightedCoordinate (withDensity_absolutelyContinuous μ (variablePower p a.1))
    (fun ω => (a.1 ω)⁻¹) a.1.measurable.inv

private theorem ae_ratioCoordinate (a f : p.Space μ) :
    (ratioCoordinate a f : Ω → ℝ) =ᵐ[anchorMeasure μ p a.1] fun ω => f.1 ω / a.1 ω := by
  simpa only [div_eq_mul_inv, Pi.mul_apply] using ae_weightedCoordinate
    (withDensity_absolutelyContinuous μ (variablePower p a.1)) _ a.1.measurable.inv f

private theorem modular_ratioCoordinate (a f : p.Space μ) :
    p.modular (anchorMeasure μ p a.1) (ratioCoordinate a f) =
      ∫⁻ ω in {ω | a.1 ω ≠ 0}, variablePower p f.1 ω ∂μ :=
  (modular_congr_ae (ae_eq_rfl : (p : Ω → ℝ) =ᵐ[anchorMeasure μ p a.1] p)
    (ae_ratioCoordinate a f)).trans (modular_anchorMeasure_div a f.1.measurable)

/-- Division by the anchor as a linear map into the weighted Nakano space. -/
def anchorRatioLinear (a : p.Space μ) : p.Space μ →ₗ[ℝ] p.Space (anchorMeasure μ p a.1) :=
  (ratioCoordinate a).codRestrict _ fun f => by
    change p.modular (anchorMeasure μ p a.1) (ratioCoordinate a f) < ∞
    rw [modular_ratioCoordinate]
    exact (setLIntegral_le_lintegral _ _).trans_lt f.property

theorem ae_anchorRatioLinear (a f : p.Space μ) :
    ((anchorRatioLinear a f).1 : Ω → ℝ) =ᵐ[anchorMeasure μ p a.1] fun ω => f.1 ω / a.1 ω :=
  ae_ratioCoordinate a f

theorem modular_anchorRatioLinear (a f : p.Space μ) :
    p.modular (anchorMeasure μ p a.1) (anchorRatioLinear a f).1 =
      ∫⁻ ω in {ω | a.1 ω ≠ 0}, variablePower p f.1 ω ∂μ := modular_ratioCoordinate a f

theorem anchorRatioLinear_abs (a f : p.Space μ) (ha : 0 ≤ a) :
    anchorRatioLinear a |f| = |anchorRatioLinear a f| := by
  apply Subtype.ext
  have hν := withDensity_absolutelyContinuous μ (variablePower p a.1)
  exact weightedCoordinate_abs hν _ a.1.measurable.inv
    (hν.ae_le ((ae_nonneg_of_nakano_nonneg ha).mono fun ω hω => inv_nonneg.mpr hω)) f

private def complementCoordinate (a : p.Space μ) : p.Space μ →ₗ[ℝ] (Ω →ₘ[anchorComplementMeasure a] ℝ) :=
  weightedCoordinate (Measure.absolutelyContinuous_of_le Measure.restrict_le_self) (fun _ => 1) measurable_const

private theorem ae_complementCoordinate (a f : p.Space μ) :
    (complementCoordinate a f : Ω → ℝ) =ᵐ[anchorComplementMeasure a] (f.1 : Ω → ℝ) := by
  filter_upwards [ae_weightedCoordinate
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self : anchorComplementMeasure a ≪ μ)
    (fun _ => 1) measurable_const f] with ω hω
  simpa only [Pi.mul_apply, mul_one] using hω

private theorem modular_complementCoordinate (a f : p.Space μ) :
    p.modular (anchorComplementMeasure a) (complementCoordinate a f) =
      ∫⁻ ω in {ω | a.1 ω = 0}, variablePower p f.1 ω ∂μ :=
  modular_congr_ae (ae_eq_rfl : (p : Ω → ℝ) =ᵐ[anchorComplementMeasure a] p)
    (ae_complementCoordinate a f)

/-- Restriction to the complementary measure as a linear map of Nakano spaces. -/
def anchorComplementLinear (a : p.Space μ) : p.Space μ →ₗ[ℝ] p.Space (anchorComplementMeasure a) :=
  (complementCoordinate a).codRestrict _ fun f => by
    change p.modular (anchorComplementMeasure a) (complementCoordinate a f) < ∞
    rw [modular_complementCoordinate]
    exact (setLIntegral_le_lintegral _ _).trans_lt f.property

theorem ae_anchorComplementLinear (a f : p.Space μ) :
    ((anchorComplementLinear a f).1 : Ω → ℝ) =ᵐ[anchorComplementMeasure a] (f.1 : Ω → ℝ) :=
  ae_complementCoordinate a f

theorem anchorComplementLinear_abs (a f : p.Space μ) :
    anchorComplementLinear a |f| = |anchorComplementLinear a f| := by
  apply Subtype.ext
  exact weightedCoordinate_abs (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
    (fun _ => 1) measurable_const (Eventually.of_forall fun _ => zero_le_one) f

/-- The weighted ratio and the complementary restriction account for the
entire modular of an ambient vector. -/
theorem modular_anchorRatio_add_complement (a f : p.Space μ) :
    p.modular (anchorMeasure μ p a.1) (anchorRatioLinear a f).1 +
      p.modular (anchorComplementMeasure a) (anchorComplementLinear a f).1 = p.modular μ f.1 := by
  rw [modular_anchorRatioLinear]
  change (∫⁻ ω in {ω | a.1 ω ≠ 0}, variablePower p f.1 ω ∂μ) +
    p.modular (anchorComplementMeasure a) (complementCoordinate a f) = p.modular μ f.1
  rw [modular_complementCoordinate, add_comm]
  exact lintegral_add_compl _ (measurableSet_eq_fun a.1.measurable measurable_const)

/-- The complementary coordinate vanishes exactly on the principal band. -/
theorem anchorComplementLinear_eq_zero_iff (a f : p.Space μ) :
    anchorComplementLinear a f = 0 ↔ f ∈ principalBand a := by
  let s : Set Ω := {ω | a.1 ω = 0}
  have hs : MeasurableSet s := measurableSet_eq_fun a.1.measurable measurable_const
  have hvanish : f ∈ principalBand a ↔ (f.1 : Ω → ℝ) =ᵐ[anchorComplementMeasure a] (0 : Ω → ℝ) := by
    rw [mem_principalBand_iff_ae_vanishes]
    exact (ae_restrict_iff' hs).symm
  rw [hvanish]
  have hcoe := ae_anchorComplementLinear a f
  have hz := AEEqFun.coeFn_zero (α := Ω) (β := ℝ) (μ := anchorComplementMeasure a)
  constructor
  · intro h
    rw [h] at hcoe
    exact hcoe.symm.trans hz
  · intro h
    apply Subtype.ext
    apply AEEqFun.ext
    exact hcoe.trans (h.trans hz.symm)

/-- On the principal band, the full modular is the modular of the ratio. -/
theorem modular_anchorRatioLinear_of_mem_principalBand (a f : p.Space μ)
    (hf : f ∈ principalBand a) :
    p.modular (anchorMeasure μ p a.1) (anchorRatioLinear a f).1 = p.modular μ f.1 := by
  have h := modular_anchorRatio_add_complement a f
  rw [(anchorComplementLinear_eq_zero_iff a f).mpr hf] at h
  have hzero : p.modular (anchorComplementMeasure a) (0 : p.Space (anchorComplementMeasure a)).1 = 0 :=
    p.modular_zero _
  rwa [hzero, add_zero] at h

/-- Normalization on the principal band preserves the Luxemburg norm. -/
theorem norm_anchorRatioLinear_of_mem_principalBand (a f : p.Space μ)
    (hf : f ∈ principalBand a) : ‖anchorRatioLinear a f‖ = ‖f‖ := by
  have hscales : p.admissibleScales (anchorMeasure μ p a.1) (anchorRatioLinear a f) =
      p.admissibleScales μ f := by
    ext c
    have hcf : c⁻¹ • f ∈ principalBand a := by
      apply (anchorComplementLinear_eq_zero_iff a (c⁻¹ • f)).mp
      rw [map_smul, (anchorComplementLinear_eq_zero_iff a f).mpr hf, smul_zero]
    have hmod := modular_anchorRatioLinear_of_mem_principalBand a (c⁻¹ • f) hcf
    rw [map_smul] at hmod
    change (0 < c ∧ p.modular (anchorMeasure μ p a.1) (c⁻¹ • (anchorRatioLinear a f).1) ≤ 1) ↔
      (0 < c ∧ p.modular μ (c⁻¹ • f.1) ≤ 1)
    change p.modular (anchorMeasure μ p a.1) (c⁻¹ • (anchorRatioLinear a f).1) =
      p.modular μ (c⁻¹ • f.1) at hmod
    rw [hmod]
  rw [Exponent.Space.norm_eq_luxemburgGauge, Exponent.Space.norm_eq_luxemburgGauge,
    Exponent.luxemburgGauge, Exponent.luxemburgGauge, hscales]

/-- The normalized ratio map is onto the entire weighted space already
on the principal band of the anchor. -/
theorem exists_mem_principalBand_anchorRatio_eq (a : p.Space μ)
    (g : p.Space (anchorMeasure μ p a.1)) :
    ∃ f : p.Space μ, f ∈ principalBand a ∧ anchorRatioLinear a f = g := by
  let u : Ω → ℝ := (a.1 : Ω → ℝ) * g.1
  have hu : Measurable u := a.1.measurable.mul g.1.measurable
  let f : p.Space μ := ⟨AEEqFun.mk u hu.aestronglyMeasurable, by
    change p.modular μ (AEEqFun.mk u hu.aestronglyMeasurable) < ∞
    rw [p.modular_mk, modular_mul_anchor a g.1.measurable]
    exact g.property⟩
  have hfu : (f.1 : Ω → ℝ) =ᵐ[μ] u := AEEqFun.coeFn_mk _ _
  refine ⟨f, mem_principalBand_iff_ae_vanishes.mpr ?_, ?_⟩
  · filter_upwards [hfu] with ω hfω hzero
    rw [hfω]
    change a.1 ω * g.1 ω = 0
    rw [hzero, zero_mul]
  · apply Subtype.ext
    apply AEEqFun.ext
    have hν := withDensity_absolutelyContinuous μ (variablePower p a.1)
    have ha : ∀ᵐ ω ∂anchorMeasure μ p a.1, a.1 ω ≠ 0 := by
      rw [anchorMeasure, ae_withDensity_iff
        (variablePower_measurable p.measurable_toFun a.1.measurable p.one_le)]
      exact Eventually.of_forall fun ω hw hz => hw (by
        simp [variablePower, hz, ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le (p.one_le ω))])
    filter_upwards [ae_anchorRatioLinear a f, hν.ae_eq hfu, ha] with ω hratio hfω haω
    rw [hratio, hfω]
    change a.1 ω * g.1 ω / a.1 ω = g.1 ω
    rw [mul_div_cancel_left₀ _ haω]

/-- Each vector of the weighted space has a unique preimage on the
principal band. -/
theorem existsUnique_mem_principalBand_anchorRatio_eq (a : p.Space μ)
    (g : p.Space (anchorMeasure μ p a.1)) :
    ∃! f : p.Space μ, f ∈ principalBand a ∧ anchorRatioLinear a f = g := by
  obtain ⟨f, hf, hfg⟩ := exists_mem_principalBand_anchorRatio_eq a g
  refine ⟨f, ⟨hf, hfg⟩, ?_⟩
  rintro x ⟨hx, hxg⟩
  have hd : x - f ∈ principalBand a := by
    apply (anchorComplementLinear_eq_zero_iff a (x - f)).mp
    rw [map_sub, (anchorComplementLinear_eq_zero_iff a x).mpr hx,
      (anchorComplementLinear_eq_zero_iff a f).mpr hf, sub_self]
  have hnorm := norm_anchorRatioLinear_of_mem_principalBand a (x - f) hd
  rw [map_sub, hxg, hfg, sub_self, norm_zero] at hnorm
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm.symm)

end
end ConditionalKernelsNondividing
