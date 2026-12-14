import ConditionalKernelsNondividing.ConditionalQuantiles
import ConditionalKernelsNondividing.CoveringAnchorKernels
import ConditionalKernelsNondividing.ParameterBand

/-! Conditional slices as Nakano vectors. -/

namespace ConditionalKernelsNondividing

open Filter GurarijBanachLattice MeasureTheory Nakano.Analysis ProbabilityTheory Set
open scoped ENNReal Topology

noncomputable section

/-- A measurable observation pushes the conditional law forward. -/
theorem conditionalKernel_comp_measurable_ae {Ω Z Y : Type*}
    {m mΩ : MeasurableSpace Ω} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {ν : @Measure Ω mΩ} [IsFiniteMeasure ν] (hm : m ≤ mΩ)
    {f : Ω → Z} (hf : AEMeasurable f ν) {g : Z → Y} (hg : Measurable g) :
    conditionalKernel m ν (g ∘ f) =ᵐ[ν] fun ω => (conditionalKernel m ν f ω).map g := by
  have h := condDistrib_comp (μ := ν) (mβ := m) id hf hg
  rw [← trim_eq_map (μ := ν) hm] at h
  apply ae_eq_of_ae_eq_trim (hm := hm)
  filter_upwards [h] with ω hω
  exact hω.trans (Kernel.map_apply _ hg ω)

universe v

variable {Ω : Type v} [mΩ : MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}
  {ι : Type*} (c : ι → p.Space μ)

local instance : RealBanachLattice (p.Space μ) where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

local instance (a : p.Space μ) : IsFiniteMeasure (anchorMeasure μ p a.1) :=
  isFiniteMeasure_anchorMeasure a.property

/-- The conditioning algebra used by the scalar slice kernel. -/
@[implicit_reducible] def sliceConditioning (a : p.Space μ) : MeasurableSpace Ω :=
  anchorConditioning a.1 p (fun i ω => (c i).1 ω)

local notation "H(" a ")" => sliceConditioning c a

/-- The slice conditioning algebra is contained in the ambient measurable space. -/
theorem sliceConditioning_le_ambient (a : p.Space μ) : H(a) ≤ mΩ :=
  anchorConditioning_le_ambient a.1.measurable p.measurable_toFun (fun i => (c i).1.measurable)

/-- The conditional law of the normalized scalar on the anchor weight. -/
def anchoredScalarKernel (a u : p.Space μ) : @Kernel Ω ℝ H(a) _ :=
  conditionalKernel H(a) (anchorMeasure μ p a.1) (fun ω => u.1 ω / a.1 ω)

instance (a u : p.Space μ) : IsMarkovKernel (anchoredScalarKernel c a u) := by
  unfold anchoredScalarKernel
  infer_instance

namespace RealLevel

/-- The pointwise lower quantile of the scalar supported law. -/
def anchoredQuantile (t : QuantileLevel) (a u : p.Space μ) : Ω → ℝ :=
  fun ω => lowerQuantile t (anchoredScalarKernel c a u ω)

theorem measurable_anchoredQuantile (t : QuantileLevel) (a u : p.Space μ) :
    Measurable[H(a)] (anchoredQuantile c t a u) :=
  @measurable_lowerQuantile_kernel Ω H(a) t (anchoredScalarKernel c a u) _

private theorem lintegral_anchoredScalarKernel_moment (a u : p.Space μ) (ha : 0 ≤ a) :
    (∫⁻ ω, ∫⁻ z, ENNReal.ofReal |z| ^ p ω ∂anchoredScalarKernel c a u ω ∂anchorMeasure μ p a.1) =
      Nakano.Analysis.modular (anchorMeasure μ p a.1) p (fun ω => u.1 ω / a.1 ω) := by
  let ν := anchorMeasure μ p a.1
  let h := fun ω => u.1 ω / a.1 ω
  have hh : Measurable h := u.1.measurable.div a.1.measurable
  let r := {ω | 0 < a.1 ω}.indicator (p : Ω → ℝ)
  have hr : Measurable[H(a)] r := measurable_anchorExponent a.1 p (fun i ω => (c i).1 ω)
  have hrp : r =ᵐ[ν] (p : Ω → ℝ) :=
    (ae_anchorWeight_pos a ha).mono fun ω hω => indicator_of_mem (show ω ∈ {y | 0 < a.1 y} from hω) _
  let F (x : Ω × ℝ) := ENNReal.ofReal |x.2| ^ r x.1
  have hF : @Measurable (Ω × ℝ) ℝ≥0∞ (H(a).prod inferInstance) _ F := by
    letI : MeasurableSpace Ω := H(a)
    exact (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp measurable_snd)).pow
      (hr.comp measurable_fst)
  calc
    _ = ∫⁻ ω, ∫⁻ z, F (ω, z) ∂anchoredScalarKernel c a u ω ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [hrp] with ω hpω
      simp only [F, hpω]
    _ = ∫⁻ ω, F (ω, h ω) ∂ν :=
      lintegral_conditionalKernel (sliceConditioning_le_ambient c a) hh.aemeasurable hF
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [hrp] with ω hpω
      simp only [F, hpω, variablePower, h]

private theorem modular_anchor_mul_quantile_le (t : QuantileLevel) (a u : p.Space μ) (ha : 0 ≤ a) :
    Nakano.Analysis.modular μ p ((a.1 : Ω → ℝ) * anchoredQuantile c t a u) ≤
      t.tailMass⁻¹ * p.modular μ u.1 := by
  let ν := anchorMeasure μ p a.1
  let q := anchoredQuantile c t a u
  have hq : Measurable q := (measurable_anchoredQuantile c t a u).mono
    (sliceConditioning_le_ambient c a) le_rfl
  rw [modular_mul_anchor a hq]
  let F (ω : Ω) := ∫⁻ z, ENNReal.ofReal |z| ^ p ω ∂anchoredScalarKernel c a u ω
  change (∫⁻ ω, ENNReal.ofReal |q ω| ^ p ω ∂ν) ≤ _
  calc
    _ ≤ ∫⁻ ω, t.tailMass⁻¹ * F ω ∂ν := lintegral_mono fun ω =>
      lowerQuantile_moment_le t (anchoredScalarKernel c a u ω) (p ω) (p.nonneg ω)
    _ = t.tailMass⁻¹ * ∫⁻ ω, F ω ∂ν := lintegral_const_mul' _ _
      (ENNReal.inv_ne_top.mpr t.tailMass_pos.ne')
    _ = t.tailMass⁻¹ * Nakano.Analysis.modular ν p (fun ω => u.1 ω / a.1 ω) :=
      congrArg (fun n => t.tailMass⁻¹ * n) (lintegral_anchoredScalarKernel_moment c a u ha)
    _ ≤ _ := by
      rw [modular_anchorMeasure_div a u.1.measurable]
      exact mul_le_mul_right (setLIntegral_le_lintegral _ _) _

/-- Multiply the conditional quantile by the anchor, with value zero off its support. -/
def anchoredConditionalSlice (t : QuantileLevel) (a u : p.Space μ) (ha : 0 ≤ a) : p.Space μ :=
  let f := (a.1 : Ω → ℝ) * anchoredQuantile c t a u
  let hf : Measurable f := a.1.measurable.mul
    ((measurable_anchoredQuantile c t a u).mono (sliceConditioning_le_ambient c a) le_rfl)
  ⟨AEEqFun.mk f hf.aestronglyMeasurable, by
    change p.modular μ (AEEqFun.mk f hf.aestronglyMeasurable) < ∞
    rw [p.modular_mk]
    exact (modular_anchor_mul_quantile_le c t a u ha).trans_lt
      (ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr t.tailMass_pos) u.property)⟩

theorem ae_anchoredConditionalSlice (t : QuantileLevel) (a u : p.Space μ) (ha : 0 ≤ a) :
    ((anchoredConditionalSlice c t a u ha).1 : Ω → ℝ) =ᵐ[μ]
      fun ω => a.1 ω * anchoredQuantile c t a u ω :=
  AEEqFun.coeFn_mk _ _

theorem anchoredConditionalSlice_mem_principalBand (t : QuantileLevel) (a u : p.Space μ) (ha : 0 ≤ a) :
    anchoredConditionalSlice c t a u ha ∈ principalBand a := by
  apply mem_principalBand_iff_ae_vanishes.mpr
  filter_upwards [ae_anchoredConditionalSlice c t a u ha] with ω hω hz
  rw [hω, hz, zero_mul]

theorem ae_anchoredConditionalSlice_ratio (t : QuantileLevel) (a u : p.Space μ) (ha : 0 ≤ a) :
    (fun ω => (anchoredConditionalSlice c t a u ha).1 ω / a.1 ω) =ᵐ[anchorMeasure μ p a.1]
      anchoredQuantile c t a u := by
  have hAC := withDensity_absolutelyContinuous μ (variablePower p a.1)
  filter_upwards [hAC.ae_eq (ae_anchoredConditionalSlice c t a u ha), ae_anchorWeight_pos a ha]
    with ω hω haω
  rw [hω, mul_div_cancel_left₀ _ haω.ne']

theorem modular_anchoredConditionalSlice_le (t : QuantileLevel) (a u : p.Space μ) (ha : 0 ≤ a) :
    p.modular μ (anchoredConditionalSlice c t a u ha).1 ≤ t.tailMass⁻¹ * p.modular μ u.1 := by
  unfold anchoredConditionalSlice
  rw [p.modular_mk]
  exact modular_anchor_mul_quantile_le c t a u ha

/-- Multiplication by the anchor removes any dependence on the kernel's version. -/
theorem ae_anchoredConditionalSlice_of_ae_eq_kernel (t : QuantileLevel) (a u : p.Space μ)
    (ha : 0 ≤ a) {K : Ω → Measure ℝ}
    (hK : anchoredScalarKernel c a u =ᵐ[anchorMeasure μ p a.1] K) :
    ((anchoredConditionalSlice c t a u ha).1 : Ω → ℝ) =ᵐ[μ] fun ω => a.1 ω * lowerQuantile t (K ω) := by
  change ∀ᵐ ω ∂anchorMeasure μ p a.1, anchoredScalarKernel c a u ω = K ω at hK
  rw [anchorMeasure, ae_withDensity_iff
    (variablePower_measurable p.measurable_toFun a.1.measurable p.one_le)] at hK
  filter_upwards [hK, ae_anchoredConditionalSlice c t a u ha] with ω hω hs
  rw [hs]
  by_cases hzero : a.1 ω = 0
  · rw [hzero, zero_mul, zero_mul]
  · have hpos := ENNReal.rpow_pos_of_nonneg (ENNReal.ofReal_pos.mpr (abs_pos.mpr hzero)) (p.nonneg ω)
    rw [anchoredQuantile, hω hpos.ne']

/-- The anchored slice depends only on the conditioning events modulo the anchor weight. -/
theorem anchoredConditionalSlice_eq_of_conditioningWithNullSets_eq {κ : Type*} (d : κ → p.Space μ)
    (t : QuantileLevel) (a u : p.Space μ) (ha : 0 ≤ a)
    (h : conditioningWithNullSets H(a) (anchorMeasure μ p a.1) =
      conditioningWithNullSets (sliceConditioning d a) (anchorMeasure μ p a.1)) :
    anchoredConditionalSlice c t a u ha = anchoredConditionalSlice d t a u ha := by
  let ν := anchorMeasure μ p a.1
  have hK : anchoredScalarKernel c a u =ᵐ[ν] anchoredScalarKernel d a u :=
    conditionalKernel_ae_eq_of_same_aeEvents (sliceConditioning_le_ambient c a)
      (sliceConditioning_le_ambient d a) ((le_conditioningWithNullSets _ ν).trans_eq h)
      ((le_conditioningWithNullSets _ ν).trans_eq h.symm) (u.1.measurable.div a.1.measurable).aemeasurable
  apply Subtype.ext
  apply AEEqFun.ext
  exact (ae_anchoredConditionalSlice_of_ae_eq_kernel c t a u ha hK).trans
    (ae_anchoredConditionalSlice d t a u ha).symm

private theorem conditionalKernel_scalar_changeAnchor_on_overlap (a b u : p.Space μ) (ha : 0 ≤ a)
    {r : Ω → ℝ} (hr : Measurable[H(a)] r)
    (hre : r =ᵐ[anchorMeasure μ p a.1] fun ω => b.1 ω / a.1 ω) :
    let ρ := (anchorMeasure μ p b.1).restrict {ω | 0 < a.1 ω}
    conditionalKernel H(a) ρ (fun ω => u.1 ω / b.1 ω) =ᵐ[ρ] fun ω =>
      (anchoredScalarKernel c a u ω).map (fun z => z / r ω) := by
  dsimp only
  let ρ := (anchorMeasure μ p b.1).restrict {ω | 0 < a.1 ω}
  let U (_ : Fin 1) : p.Space μ := u
  let eval (z : Fin 1 → ℝ) := z 0
  have heval : Measurable eval := measurable_pi_apply _
  have hm := sliceConditioning_le_ambient c a
  have hnew := conditionalKernel_comp_measurable_ae (ν := ρ) hm
    (measurable_anchoredRatios b U).aemeasurable heval
  have hold := conditionalKernel_comp_measurable_ae (ν := anchorMeasure μ p a.1) hm
    (measurable_anchoredRatios a U).aemeasurable heval
  have hchange := conditionalKernel_changeAnchor_on_overlap a b ha hm
    (measurable_anchorExponent a.1 p (fun i ω => (c i).1 ω)) hr hre U
  have hAC : ρ ≪ anchorMeasure μ p a.1 := by
    change (anchorMeasure μ p b.1).restrict {ω | 0 < a.1 ω} ≪ _
    rw [← anchorMeasure_withDensity_ratio_eq_restrict a b ha]
    exact withDensity_absolutelyContinuous _ _
  filter_upwards [hnew, hchange, hAC.ae_eq hold] with ω hn hc ho
  change conditionalKernel H(a) ρ (fun ω => u.1 ω / b.1 ω) ω = _ at hn
  change anchoredScalarKernel c a u ω = _ at ho
  have hscale : Measurable (fun (z : Fin 1 → ℝ) (i : Fin 1) => z i / r ω) := by
    apply measurable_pi_iff.mpr
    intro i
    have hi : Measurable (fun (z : Fin 1 → ℝ) => z i) := measurable_pi_apply i
    exact hi.div_const (r ω)
  have hdivide : Measurable (fun z : ℝ => z / r ω) := measurable_id.div_const (r ω)
  rw [hn, hc, ho, Measure.map_map heval hscale, Measure.map_map hdivide heval]
  rfl

set_option maxHeartbeats 800000 in
private theorem anchor_mul_quantile_ae_on_second_weight (t : QuantileLevel) (a b u : p.Space μ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haS : a ∈ ClosedBanachSublattice.generated (range c))
    (hbS : b ∈ ClosedBanachSublattice.generated (range c)) (hu : u ∈ principalBand a) :
    (fun ω => b.1 ω * anchoredQuantile c t b u ω) =ᵐ[anchorMeasure μ p b.1]
      fun ω => a.1 ω * anchoredQuantile c t a u ω := by
  let νa := anchorMeasure μ p a.1
  let νb := anchorMeasure μ p b.1
  let e : Set Ω := {ω | 0 < a.1 ω}
  let ρ := νb.restrict e
  have hρ : ρ = νa.withDensity (variablePower p (fun ω => b.1 ω / a.1 ω)) :=
    (anchorMeasure_withDensity_ratio_eq_restrict a b ha).symm
  have hACa : ρ ≪ νa := by rw [hρ]; exact withDensity_absolutelyContinuous _ _
  have hACb : ρ ≪ νb := Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hposA := hACa.ae_le (ae_anchorWeight_pos a ha)
  have hposB := hACb.ae_le (ae_anchorWeight_pos b hb)
  obtain ⟨r, hr, hre⟩ := exists_measurable_anchorRatio_of_mem_generated a ha c hbS
  obtain ⟨s, hs, hse⟩ := exists_measurable_anchorRatio_of_mem_generated b hb c haS
  have hab := anchorConditioning_le_of_ratio_ae a b c hposA hposB hr (hACa.ae_eq hre)
  have hba := anchorConditioning_le_of_ratio_ae b a c hposB hposA hs (hACb.ae_eq hse)
  have hobs : Measurable (fun ω => u.1 ω / b.1 ω) := u.1.measurable.div b.1.measurable
  have hcond := conditionalKernel_ae_eq_of_same_aeEvents
    (sliceConditioning_le_ambient c b) (sliceConditioning_le_ambient c a) hab hba
    (hobs.aemeasurable (μ := ρ))
  have hscale := hcond.trans (conditionalKernel_scalar_changeAnchor_on_overlap c a b u ha hr hre)
  let d : Set Ω := {ω | 0 < s ω}
  have hd : MeasurableSet[H(b)] d := measurableSet_lt measurable_const hs
  have hde : d =ᵐ[νb] e := by
    filter_upwards [hse, ae_anchorWeight_pos b hb] with ω hω hbω
    change (0 < s ω) = (0 < a.1 ω)
    rw [hω, div_pos_iff_of_pos_right hbω]
  have hrestrict : νb.restrict d = ρ := Measure.restrict_congr_set hde
  apply ae_of_ae_restrict_of_ae_restrict_compl d
  · have htest (τ : Measure Ω) [IsFiniteMeasure τ] (hτ : τ = ρ) :
        conditionalKernel H(b) τ (fun ω => u.1 ω / b.1 ω) =ᵐ[τ] fun ω =>
          (anchoredScalarKernel c a u ω).map (fun z => z / r ω) := by
      subst τ
      exact hscale
    have hkernel := (conditionalKernel_restrict_ae_eq (sliceConditioning_le_ambient c b) hobs hd).symm.trans
      (htest _ hrestrict)
    have ha' : ∀ᵐ ω ∂νb.restrict d, 0 < a.1 ω := hrestrict.symm ▸ hposA
    have hb' : ∀ᵐ ω ∂νb.restrict d, 0 < b.1 ω := hrestrict.symm ▸ hposB
    have hre' : r =ᵐ[νb.restrict d] fun ω => b.1 ω / a.1 ω := hrestrict.symm ▸ hACa.ae_eq hre
    filter_upwards [hkernel, ha', hb', hre'] with ω hω haω hbω hrω
    have hrpos : 0 < r ω := hrω.symm ▸ div_pos hbω haω
    have hmul : b.1 ω * (r ω)⁻¹ = a.1 ω := by
      rw [hrω, inv_div, mul_comm, div_mul_cancel₀ _ hbω.ne']
    change b.1 ω * lowerQuantile t (anchoredScalarKernel c b u ω) =
      a.1 ω * lowerQuantile t (anchoredScalarKernel c a u ω)
    change anchoredScalarKernel c b u ω = _ at hω
    have hfun : (fun z : ℝ => z / r ω) = fun z => (r ω)⁻¹ * z := by
      funext z
      rw [div_eq_mul_inv, mul_comm]
    rw [hω, hfun, lowerQuantile_map_mul t _ (inv_pos.mpr hrpos), ← mul_assoc, hmul]
  · have hzeroA : ∀ᵐ ω ∂νb.restrict dᶜ, a.1 ω = 0 := by
      have hmem := ae_restrict_mem (μ := νb) ((sliceConditioning_le_ambient c b d hd).compl)
      have hn := (withDensity_absolutelyContinuous μ (variablePower p b.1)).ae_le
        (ae_nonneg_of_nakano_nonneg ha)
      filter_upwards [hmem, ae_restrict_of_ae hde, ae_restrict_of_ae hn] with ω hω he hnω
      exact le_antisymm (le_of_not_gt fun hp => hω ((Iff.of_eq he).mpr hp)) hnω
    have hzeroObs : (fun ω => u.1 ω / b.1 ω) =ᵐ[νb.restrict dᶜ] fun _ => 0 := by
      have hvanish := (withDensity_absolutelyContinuous μ (variablePower p b.1)).ae_le
        (mem_principalBand_iff_ae_vanishes.mp hu)
      filter_upwards [hzeroA, ae_restrict_of_ae hvanish] with ω hω huω
      rw [huω hω, zero_div]
    have hzero := (conditionalKernel_restrict_ae_eq (sliceConditioning_le_ambient c b) hobs hd.compl).symm.trans
      (conditionalKernel_ae_eq_dirac_of_ae_eq_const (sliceConditioning_le_ambient c b) hzeroObs)
    filter_upwards [hzeroA, hzero] with ω haω hk
    change anchoredScalarKernel c b u ω = Measure.dirac 0 at hk
    simp only [anchoredQuantile, hk, lowerQuantile_dirac_zero, mul_zero, haω, zero_mul]

/-- The anchored formula gives the same Nakano vector for any two covering anchors
in the closed parameter lattice. -/
theorem anchoredConditionalSlice_eq_of_coveringAnchors (t : QuantileLevel) (a b u : p.Space μ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haS : a ∈ ClosedBanachSublattice.generated (range c))
    (hbS : b ∈ ClosedBanachSublattice.generated (range c))
    (hua : u ∈ principalBand a) (hub : u ∈ principalBand b) :
    anchoredConditionalSlice c t a u ha = anchoredConditionalSlice c t b u hb := by
  have hA := anchor_mul_quantile_ae_on_second_weight c t b a u hb ha hbS haS hub
  have hB := anchor_mul_quantile_ae_on_second_weight c t a b u ha hb haS hbS hua
  change ∀ᵐ ω ∂anchorMeasure μ p a.1,
    a.1 ω * anchoredQuantile c t a u ω = b.1 ω * anchoredQuantile c t b u ω at hA
  change ∀ᵐ ω ∂anchorMeasure μ p b.1,
    b.1 ω * anchoredQuantile c t b u ω = a.1 ω * anchoredQuantile c t a u ω at hB
  rw [anchorMeasure, ae_withDensity_iff
    (variablePower_measurable p.measurable_toFun a.1.measurable p.one_le)] at hA
  rw [anchorMeasure, ae_withDensity_iff
    (variablePower_measurable p.measurable_toFun b.1.measurable p.one_le)] at hB
  apply Subtype.ext
  apply AEEqFun.ext
  filter_upwards [hA, hB, ae_anchoredConditionalSlice c t a u ha, ae_anchoredConditionalSlice c t b u hb]
    with ω hAω hBω hsA hsB
  rw [hsA, hsB]
  by_cases hza : a.1 ω = 0
  · by_cases hzb : b.1 ω = 0
    · rw [hza, hzb, zero_mul, zero_mul]
    · exact (hBω (ENNReal.rpow_pos_of_nonneg (ENNReal.ofReal_pos.mpr (abs_pos.mpr hzb)) (p.nonneg ω)).ne').symm
  · exact hAω (ENNReal.rpow_pos_of_nonneg (ENNReal.ofReal_pos.mpr (abs_pos.mpr hza)) (p.nonneg ω)).ne'

end RealLevel

/-- A finite-modular anchor in the parameter lattice covers the supported part. -/
theorem exists_coveringAnchor_parameterBandPart (f : p.Space μ) :
    ∃ a ∈ ClosedBanachSublattice.generated (range c), 0 ≤ a ∧
      parameterBandPart (ClosedBanachSublattice.generated (range c) : Set (p.Space μ)) f ∈ principalBand a := by
  let S := ClosedBanachSublattice.generated (range c)
  obtain ⟨a, haS, ha, hcover, _⟩ := exists_coveringAnchor_tuple S
    (fun _ : Unit => parameterBandPart (S : Set (p.Space μ)) f)
    (fun _ => parameterBandPart_mem (S : Set (p.Space μ)) f)
  exact ⟨a, haS, ha, hcover ()⟩

namespace RealLevel

/-- The conditional slice of a vector uses its part supported by the parameter band. -/
def conditionalSlice (t : QuantileLevel) (f : p.Space μ) : p.Space μ :=
  let cover := exists_coveringAnchor_parameterBandPart c f
  anchoredConditionalSlice c t cover.choose
    (parameterBandPart (ClosedBanachSublattice.generated (range c) : Set (p.Space μ)) f) cover.choose_spec.2.1

theorem conditionalSlice_eq_anchoredConditionalSlice (t : QuantileLevel) (a f : p.Space μ)
    (ha : 0 ≤ a) (haS : a ∈ ClosedBanachSublattice.generated (range c))
    (hf : parameterBandPart (ClosedBanachSublattice.generated (range c) : Set (p.Space μ)) f ∈ principalBand a) :
    conditionalSlice c t f = anchoredConditionalSlice c t a
      (parameterBandPart (ClosedBanachSublattice.generated (range c) : Set (p.Space μ)) f) ha := by
  let cover := exists_coveringAnchor_parameterBandPart c f
  exact anchoredConditionalSlice_eq_of_coveringAnchors c t cover.choose a _
    cover.choose_spec.2.1 ha cover.choose_spec.1 haS cover.choose_spec.2.2 hf

theorem conditionalSlice_eq_zero_of_parameterBandPart_eq_zero (t : QuantileLevel) (f : p.Space μ)
    (hf : parameterBandPart (ClosedBanachSublattice.generated (range c) : Set (p.Space μ)) f = 0) :
    conditionalSlice c t f = 0 := by
  have hcover : parameterBandPart (ClosedBanachSublattice.generated (range c) : Set (p.Space μ)) f ∈
      principalBand (0 : p.Space μ) := by
    rw [hf]
    exact zero_mem_principalBand 0
  rw [conditionalSlice_eq_anchoredConditionalSlice c t 0 f le_rfl
    (ClosedBanachSublattice.generated (range c)).toClosedSubmodule.zero_mem hcover, hf]
  apply Subtype.ext
  apply AEEqFun.ext
  filter_upwards [ae_anchoredConditionalSlice c t 0 0 le_rfl, AEEqFun.coeFn_zero (μ := μ) (β := ℝ)]
    with ω hw hzero
  change ((anchoredConditionalSlice c t 0 0 le_rfl).1 : Ω → ℝ) ω = (0 : Ω →ₘ[μ] ℝ) ω
  change (0 : Ω →ₘ[μ] ℝ) ω = 0 at hzero
  rw [hw, show ((0 : p.Space μ).1 : Ω → ℝ) ω = 0 from hzero, zero_mul, hzero]

end RealLevel

/-- The original rational API is the specialization of the real-level slice. -/
abbrev anchoredQuantile (t : QuantileLevel) (a u : p.Space μ) : Ω → ℝ :=
  RealLevel.anchoredQuantile c t.toReal a u

theorem measurable_anchoredQuantile (t : QuantileLevel) (a u : p.Space μ) :
    Measurable[H(a)] (anchoredQuantile c t a u) :=
  RealLevel.measurable_anchoredQuantile c t.toReal a u

abbrev anchoredConditionalSlice (t : QuantileLevel) (a u : p.Space μ) (ha : 0 ≤ a) : p.Space μ :=
  RealLevel.anchoredConditionalSlice c t.toReal a u ha

theorem ae_anchoredConditionalSlice (t : QuantileLevel) (a u : p.Space μ) (ha : 0 ≤ a) :
    ((anchoredConditionalSlice c t a u ha).1 : Ω → ℝ) =ᵐ[μ]
      fun ω => a.1 ω * anchoredQuantile c t a u ω :=
  RealLevel.ae_anchoredConditionalSlice c t.toReal a u ha

theorem anchoredConditionalSlice_mem_principalBand (t : QuantileLevel) (a u : p.Space μ) (ha : 0 ≤ a) :
    anchoredConditionalSlice c t a u ha ∈ principalBand a :=
  RealLevel.anchoredConditionalSlice_mem_principalBand c t.toReal a u ha

theorem ae_anchoredConditionalSlice_ratio (t : QuantileLevel) (a u : p.Space μ) (ha : 0 ≤ a) :
    (fun ω => (anchoredConditionalSlice c t a u ha).1 ω / a.1 ω) =ᵐ[anchorMeasure μ p a.1]
      anchoredQuantile c t a u :=
  RealLevel.ae_anchoredConditionalSlice_ratio c t.toReal a u ha

theorem modular_anchoredConditionalSlice_le (t : QuantileLevel) (a u : p.Space μ) (ha : 0 ≤ a) :
    p.modular μ (anchoredConditionalSlice c t a u ha).1 ≤ t.tailMass⁻¹ * p.modular μ u.1 :=
  RealLevel.modular_anchoredConditionalSlice_le c t.toReal a u ha

theorem ae_anchoredConditionalSlice_of_ae_eq_kernel (t : QuantileLevel) (a u : p.Space μ)
    (ha : 0 ≤ a) {K : Ω → Measure ℝ}
    (hK : anchoredScalarKernel c a u =ᵐ[anchorMeasure μ p a.1] K) :
    ((anchoredConditionalSlice c t a u ha).1 : Ω → ℝ) =ᵐ[μ] fun ω => a.1 ω * lowerQuantile t (K ω) :=
  RealLevel.ae_anchoredConditionalSlice_of_ae_eq_kernel c t.toReal a u ha hK

theorem anchoredConditionalSlice_eq_of_conditioningWithNullSets_eq {κ : Type*} (d : κ → p.Space μ)
    (t : QuantileLevel) (a u : p.Space μ) (ha : 0 ≤ a)
    (h : conditioningWithNullSets H(a) (anchorMeasure μ p a.1) =
      conditioningWithNullSets (sliceConditioning d a) (anchorMeasure μ p a.1)) :
    anchoredConditionalSlice c t a u ha = anchoredConditionalSlice d t a u ha :=
  RealLevel.anchoredConditionalSlice_eq_of_conditioningWithNullSets_eq c d t.toReal a u ha h

theorem anchoredConditionalSlice_eq_of_coveringAnchors (t : QuantileLevel) (a b u : p.Space μ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haS : a ∈ ClosedBanachSublattice.generated (range c))
    (hbS : b ∈ ClosedBanachSublattice.generated (range c))
    (hua : u ∈ principalBand a) (hub : u ∈ principalBand b) :
    anchoredConditionalSlice c t a u ha = anchoredConditionalSlice c t b u hb :=
  RealLevel.anchoredConditionalSlice_eq_of_coveringAnchors c t.toReal a b u ha hb haS hbS hua hub

abbrev conditionalSlice (t : QuantileLevel) (f : p.Space μ) : p.Space μ :=
  RealLevel.conditionalSlice c t.toReal f

theorem conditionalSlice_toReal (t : QuantileLevel) (f : p.Space μ) :
    RealLevel.conditionalSlice c t.toReal f = conditionalSlice c t f := rfl

theorem conditionalSlice_eq_anchoredConditionalSlice (t : QuantileLevel) (a f : p.Space μ)
    (ha : 0 ≤ a) (haS : a ∈ ClosedBanachSublattice.generated (range c))
    (hf : parameterBandPart (ClosedBanachSublattice.generated (range c) : Set (p.Space μ)) f ∈ principalBand a) :
    conditionalSlice c t f = anchoredConditionalSlice c t a
      (parameterBandPart (ClosedBanachSublattice.generated (range c) : Set (p.Space μ)) f) ha :=
  RealLevel.conditionalSlice_eq_anchoredConditionalSlice c t.toReal a f ha haS hf

/-- A supported vector vanishes wherever all its conditional slices vanish, almost everywhere. -/
theorem ae_parameterBandPart_eq_zero_of_forall_conditionalSlice_eq_zero (f : p.Space μ) :
    let u := parameterBandPart (ClosedBanachSublattice.generated (range c) : Set (p.Space μ)) f
    ∀ᵐ ω ∂μ, (∀ t : QuantileLevel, (conditionalSlice c t f).1 ω = 0) → u.1 ω = 0 := by
  intro u
  obtain ⟨a, haS, ha, hcover⟩ := exists_coveringAnchor_parameterBandPart c f
  let ν := anchorMeasure μ p a.1
  let F := fun ω => u.1 ω / a.1 ω
  let Z : Set Ω := ⋂ t : QuantileLevel, {ω | anchoredQuantile c t a u ω = 0}
  have hZ : MeasurableSet[H(a)] Z := MeasurableSet.iInter fun t =>
    measurableSet_eq_fun (measurable_anchoredQuantile c t a u) measurable_const
  have hF : Measurable F := u.1.measurable.div a.1.measurable
  have hne : MeasurableSet ({0}ᶜ : Set ℝ) := (measurableSet_singleton 0).compl
  have hnull : ν (Z ∩ F ⁻¹' ({0}ᶜ : Set ℝ)) = 0 := by
    rw [← setLIntegral_conditionalKernel (sliceConditioning_le_ambient c a) hF.aemeasurable hZ hne]
    calc
      _ = ∫⁻ _ in Z, (0 : ℝ≥0∞) ∂ν := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (μ := ν) (sliceConditioning_le_ambient c a Z hZ)] with ω hω
        change anchoredScalarKernel c a u ω ({0}ᶜ : Set ℝ) = 0
        have hk : anchoredScalarKernel c a u ω = Measure.dirac 0 :=
          measure_eq_of_forall_lowerQuantile_eq _ _ fun t => by
            rw [lowerQuantile_dirac_zero]
            exact mem_iInter.mp hω t
        rw [hk, Measure.dirac_apply' _ hne]
        simp
      _ = 0 := lintegral_zero
  have hratio : ∀ᵐ ω ∂ν, ∀ t : QuantileLevel,
      (conditionalSlice c t f).1 ω / a.1 ω = anchoredQuantile c t a u ω := by
    apply ae_all_iff.mpr
    intro t
    rw [conditionalSlice_eq_anchoredConditionalSlice c t a f ha haS hcover]
    exact ae_anchoredConditionalSlice_ratio c t a u ha
  have hweighted : ∀ᵐ ω ∂ν, (∀ t : QuantileLevel, (conditionalSlice c t f).1 ω = 0) →
      u.1 ω = 0 := by
    have hsafe : ∀ᵐ ω ∂ν, ω ∉ Z ∩ F ⁻¹' ({0}ᶜ : Set ℝ) := by
      rw [ae_iff]
      simpa only [not_not, setOf_mem_eq] using hnull
    filter_upwards [hsafe, hratio, ae_anchorWeight_pos a ha] with ω hsafeω hr haω hz
    have hZω : ω ∈ Z := mem_iInter.mpr fun t => by
      change anchoredQuantile c t a u ω = 0
      rw [← hr t, hz t, zero_div]
    have hFω : F ω = 0 := by simpa using (fun h => hsafeω ⟨hZω, h⟩ :
      ¬ (ω ∈ F ⁻¹' ({0}ᶜ : Set ℝ)))
    exact (div_eq_zero_iff.mp hFω).resolve_right haω.ne'
  have hweighted' := (ae_withDensity_iff
    (variablePower_measurable p.measurable_toFun a.1.measurable p.one_le)).mp hweighted
  filter_upwards [hweighted', mem_principalBand_iff_ae_vanishes.mp hcover] with ω hw hv hz
  by_cases hzero : a.1 ω = 0
  · exact hv hzero
  · have hpos : 0 < variablePower p a.1 ω :=
      ENNReal.rpow_pos_of_nonneg (ENNReal.ofReal_pos.mpr (abs_pos.mpr hzero)) (p.nonneg ω)
    exact hw hpos.ne' hz

theorem conditionalSlice_eq_zero_of_parameterBandPart_eq_zero (t : QuantileLevel) (f : p.Space μ)
    (hf : parameterBandPart (ClosedBanachSublattice.generated (range c) : Set (p.Space μ)) f = 0) :
    conditionalSlice c t f = 0 :=
  RealLevel.conditionalSlice_eq_zero_of_parameterBandPart_eq_zero c t.toReal f hf

end

end ConditionalKernelsNondividing
