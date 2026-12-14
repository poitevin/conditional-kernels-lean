import ConditionalKernelsPaper.WeightedLaws
import NakanoLattices.MetricImaginaries.BinaryProductLaw
import NakanoLattices.Conditioning.BooleanOrbitGeneration
import NakanoLattices.Stability.WeightedCoordinates
import Mathlib.MeasureTheory.Measure.WithDensity

/-! The three-coordinate example of §5. The exponent law is the same
dense atomic probability as in the unordered-pair example. -/
namespace NakanoLattices.WeightedProduct

open MeasureTheory Set BooleanNakanoSpace MetricImaginaries.BinaryProduct
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1400000

local notation "I" => unitInterval
local notation "m" => (volume : Measure unitInterval)
local notation "j" => fun f : ℕ → _ => ⨆ n, f n
local notation "lub" => fun _ => isLUB_iSup

def tilted : Measure I := (m).withDensity fun x => ENNReal.ofReal (2 * (x : ℝ))

theorem tilted_Iic (t : I) : tilted (Iic t) = ENNReal.ofReal ((t : ℝ)^2) := by
  let F := fun x : ℝ => 2*x
  have hm : Measurable F := measurable_id.const_mul _
  have hi : IntegrableOn F (Icc 0 (t:ℝ)) := (continuous_const.mul continuous_id).continuousOn.integrableOn_Icc
  have hn : 0 ≤ᵐ[volume.restrict (Icc 0 (t:ℝ))] F := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact mul_nonneg (by norm_num) hx.1
  have h := setLIntegral_map (μ := m) (s := Iic (t:ℝ)) measurableSet_Iic hm.ennreal_ofReal
    unitInterval.measurePreserving_coe.measurable
  have he : Iic (t:ℝ) ∩ unitInterval = Icc 0 (t:ℝ) := by
    ext x
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans t.2.2⟩⟩
  rw [unitInterval.measurePreserving_coe.map_eq, Measure.restrict_restrict measurableSet_Iic, he,
    ← ofReal_integral_eq_lintegral_ofReal hi hn, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le t.2.1] at h
  unfold tilted
  rw [withDensity_apply _ measurableSet_Iic]
  refine h.symm.trans (congrArg ENNReal.ofReal ?_)
  unfold F
  rw [intervalIntegral.integral_const_mul, integral_id]
  ring

instance tilted_probability : IsProbabilityMeasure tilted where
  measure_univ := by
    have h := tilted_Iic 1
    rw [show Iic (1:I) = univ from Iic_top] at h
    simpa using h

def xHalf : I := ⟨1 / Real.sqrt 2, by
  have h := paper_weighted_threshold.2.2
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  exact ⟨by linarith, (div_le_one (by positivity : 0 < Real.sqrt 2)).mpr
    (by nlinarith [Real.sqrt_nonneg 2])⟩⟩
def yHalf : I := ⟨1/2, by constructor <;> norm_num⟩

theorem xHalf_sq : (xHalf : ℝ)^2 = 1/2 := by
  change ((1:ℝ) / Real.sqrt 2)^2 = _
  rw [div_pow, Real.sq_sqrt (by norm_num), one_pow]

variable (K : CompactNakanoRange)
abbrev Space := (K.values × I) × I
def original : Measure (Space K) := ((ρ K).prod m).prod m
def weighted : Measure (Space K) := ((ρ K).prod tilted).prod m

instance original_probability : IsProbabilityMeasure (original K) := by unfold original; infer_instance
instance weighted_probability : IsProbabilityMeasure (weighted K) := by unfold weighted; infer_instance

def anchor (z : Space K) := (2 * (z.1.2 : ℝ)) ^ ((z.1.1 : ℝ)⁻¹)
theorem measurable_anchor : Measurable (anchor K) := by unfold anchor; fun_prop
theorem anchor_nonneg (z : Space K) : 0 ≤ anchor K z :=
  Real.rpow_nonneg (mul_nonneg (by norm_num) z.1.2.2.1) _

theorem anchor_power (z : Space K) :
    |anchor K z| ^ max 1 (z.1.1 : ℝ) = 2 * (z.1.2 : ℝ) := by
  have hq : 1 ≤ (z.1.1 : ℝ) := K.one_le z.1.1.2
  rw [abs_of_nonneg (anchor_nonneg K z), max_eq_right hq, anchor,
    ← Real.rpow_mul (mul_nonneg (by norm_num) z.1.2.2.1), inv_mul_cancel₀ (by linarith),
    Real.rpow_one]

theorem change_of_weight :
    (original K).withDensity (fun z => ENNReal.ofReal (|anchor K z| ^ max 1 (z.1.1 : ℝ))) =
      weighted K := by
  simp_rw [anchor_power]
  have h : Measurable (fun x : I => ENNReal.ofReal (2 * (x:ℝ))) := by fun_prop
  unfold weighted tilted original
  rw [prod_withDensity_right h]
  exact (prod_withDensity_left (μ := (ρ K).prod m) (ν := m) (h.comp measurable_snd)).symm

variable {K} {C : Type*} [CompleteBooleanAlgebra C]
  (γ : SigmaBooleanEvaluation (Space K) C (fun f : ℕ → C => ⨆ n, f n))

def region (β : ℝ) : C :=
  γ.value ((fun z => (z.1.1 : ℝ)) ⁻¹' Ioi β)
    ((measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)) measurableSet_Ioi)

def xEvent (t : I) : C :=
  γ.value ((fun z => z.1.2) ⁻¹' Iic t) ((measurable_snd.comp measurable_fst) measurableSet_Iic)
def yEvent (t : I) : C := γ.value (Prod.snd ⁻¹' Iic t) (measurable_snd measurableSet_Iic)

def qAlgebra := coordinateEventAlgebra (γ.comap (fun z => z.1.1) (measurable_fst.comp measurable_fst))
def qxAlgebra := coordinateEventAlgebra (γ.comap Prod.fst measurable_fst)

theorem region_mem (β : ℝ) : region γ β ∈ qAlgebra γ :=
  ⟨Subtype.val ⁻¹' Ioi β, measurable_subtype_coe measurableSet_Ioi, rfl⟩

theorem q_le_qx : qAlgebra γ ≤ qxAlgebra γ := by
  rintro _ ⟨S,hS,rfl⟩
  exact ⟨Prod.fst ⁻¹' S, measurable_fst hS, rfl⟩

theorem x_mem (t : I) : xEvent γ t ∈ qxAlgebra γ :=
  ⟨Prod.snd ⁻¹' Iic t, measurable_snd measurableSet_Iic, rfl⟩

variable {ν : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {ξ : Measure I} [IsProbabilityMeasure ξ]
  (hγ : coordinateDistribution γ (fun _ => isLUB_iSup) ν = ((ρ K).prod ξ).prod m)
include hγ

theorem x_factor (t : I) (z : C) (hz : z ∈ qAlgebra γ) :
    ν.mass (z ⊓ xEvent γ t) = ξ (Iic t) * ν.mass z := by
  obtain ⟨S,hS,rfl⟩ := hz
  let D : Set (Space K) := (fun z => z.1.1) ⁻¹' S
  let E : Set (Space K) := (fun z => z.1.2) ⁻¹' Iic t
  have hD : MeasurableSet D := (measurable_fst.comp measurable_fst) hS
  have hE : MeasurableSet E := (measurable_snd.comp measurable_fst) measurableSet_Iic
  have he : D ∩ E = (S ×ˢ Iic t) ×ˢ univ := by ext z; simp [D, E]
  have hd : D = (S ×ˢ univ) ×ˢ univ := by ext z; simp [D]
  change ν.mass (γ.value D hD ⊓ γ.value E hE) = ξ (Iic t) * ν.mass (γ.value D hD)
  rw [← γ.map_inter lub D E hD hE, ← coordinateDistribution_apply γ lub ν (hD.inter hE),
    ← coordinateDistribution_apply γ lub ν hD, hγ, he, hd]
  simp only [Measure.prod_prod, measure_univ, mul_one]
  exact mul_comm _ _

omit [IsProbabilityMeasure ξ] in
theorem y_factor (t : I) (z : C) (hz : z ∈ qxAlgebra γ) :
    ν.mass (z ⊓ yEvent γ t) = ENNReal.ofReal (t:ℝ) * ν.mass z := by
  obtain ⟨S,hS,rfl⟩ := hz
  let D : Set (Space K) := Prod.fst ⁻¹' S
  let E : Set (Space K) := Prod.snd ⁻¹' Iic t
  have hD : MeasurableSet D := measurable_fst hS
  have hE : MeasurableSet E := measurable_snd measurableSet_Iic
  have he : D ∩ E = S ×ˢ Iic t := rfl
  have hd : D = S ×ˢ univ := by ext z; simp [D]
  change ν.mass (γ.value D hD ⊓ γ.value E hE) = ENNReal.ofReal (t:ℝ) * ν.mass (γ.value D hD)
  rw [← γ.map_inter lub D E hD hE, ← coordinateDistribution_apply γ lub ν (hD.inter hE),
    ← coordinateDistribution_apply γ lub ν hD, hγ, he, hd]
  simp only [Measure.prod_prod, measure_univ, mul_one, unitInterval.volume_Iic]
  exact mul_comm _ _

theorem region_ne_bot (β : ℝ) (hβ : β < K.upper) : region γ β ≠ ⊥ := by
  let S : Set K.values := Subtype.val ⁻¹' Ioi β
  have ho : IsOpen S := isOpen_Ioi.preimage continuous_subtype_val
  have hpos := positive_open K ho ⟨⟨K.upper,K.isGreatest_upper.1⟩,hβ⟩
  have hD : MeasurableSet ((fun z : Space K => z.1.1) ⁻¹' S) := (measurable_fst.comp measurable_fst) ho.measurableSet
  have he : (fun z : Space K => z.1.1) ⁻¹' S = (S ×ˢ univ) ×ˢ univ := by ext z; simp
  apply mt (ν.mass_eq_zero_iff _).mpr
  change ν.mass (γ.value _ hD) ≠ 0
  rw [← coordinateDistribution_apply γ lub ν hD, hγ, he]
  simpa only [Measure.prod_prod, measure_univ, mul_one] using hpos.ne'

theorem region_ne_top (β : ℝ) (hβ : K.lower < β) : region γ β ≠ ⊤ := by
  let S : Set K.values := Subtype.val ⁻¹' Ioi β
  have hS : MeasurableSet S := measurable_subtype_coe measurableSet_Ioi
  have hpos : 0 < ρ K Sᶜ := by
    refine lt_of_lt_of_le (positive_open K (isOpen_Iio.preimage continuous_subtype_val)
      ⟨⟨K.lower,K.isLeast_lower.1⟩,hβ⟩) (measure_mono ?_)
    exact fun z hz => (show (z : ℝ) < β from hz).not_gt
  let D := (fun z : Space K => z.1.1) ⁻¹' S
  have hD : MeasurableSet D := (measurable_fst.comp measurable_fst) hS
  have he : Dᶜ = (Sᶜ ×ˢ univ) ×ˢ univ := by ext z; simp [D]
  intro ht
  have hz : γ.value Dᶜ hD.compl = ⊥ :=
    (γ.map_compl D hD).trans (by rw [show γ.value D hD = ⊤ from ht, compl_top])
  have hm := (ν.mass_eq_zero_iff _).mpr hz
  rw [← coordinateDistribution_apply γ lub ν hD.compl, hγ, he] at hm
  exact hpos.ne' (by simpa only [Measure.prod_prod, measure_univ, mul_one] using hm)

end
end NakanoLattices.WeightedProduct
