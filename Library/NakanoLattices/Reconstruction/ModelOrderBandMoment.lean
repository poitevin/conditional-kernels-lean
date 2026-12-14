import NakanoLattices.MeasureAlgebras.BooleanEventDistribution
import NakanoLattices.Reconstruction.ModelPrincipalBand

/-! Scaled indicator profiles on the original principal-band algebra. -/

namespace NakanoLattices

open Axioms2 ConditionalKernelsNondividing GurarijBanachLattice Filter MeasureTheory Set
open ContinuousLogic Nakano.ContinuousLogic BanachLatticeTheory
open scoped ENNReal Topology

noncomputable section

section Approximation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  {r s : ℝ} (Θ : ScalingModular E r s)

/-- The power bounds and the supporting line of the normalized log profile
control the error from replacing the profile by the exponential at its
right derivative. Zero vectors have zero error. -/
theorem exponentialProfile_approximation_error (hr : 0 ≤ r) (hrs : r ≤ s) (x : E) (q t : ℝ)
    (hprofile : 0 < Θ.value x →
      ConvexOn ℝ univ (normalizedExponentialLogProfile Θ x) ∧
      HasDerivWithinAt (normalizedExponentialLogProfile Θ x) q (Ioi 0) 0) :
    let error := exponentialProfile Θ x t - Θ.value x * Real.exp (t * q)
    0 ≤ error ∧ error ≤ Real.exp (s * |t|) * weightedExponentialLogDefect Θ x t := by
  by_cases hx : x = 0
  · simp [exponentialProfile, weightedExponentialLogDefect, hx, (Θ.eq_zero_iff 0).mpr rfl]
  have hm : 0 < Θ.value x := lt_of_le_of_ne (Θ.nonneg x)
    (fun h => hx ((Θ.eq_zero_iff x).mp h.symm))
  obtain ⟨hG, hd⟩ := hprofile hm
  have hbound (b : ℝ) (hb : 0 ≤ b) (hbs : b ≤ s) :
      (Real.exp t) ^ b ≤ Real.exp (s * |t|) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos t), Real.log_exp, mul_comm t, Real.exp_le_exp]
    exact (mul_le_mul_of_nonneg_left (le_abs_self t) hb).trans
      (mul_le_mul_of_nonneg_right hbs (abs_nonneg t))
  have hexp : exponentialProfile Θ x t ≤ Real.exp (s * |t|) * Θ.value x :=
    (Θ.power_window (Real.exp t) (Real.exp_pos t) x).2.trans
      (mul_le_mul_of_nonneg_right (max_le (hbound r hr hrs) (hbound s (hr.trans hrs) le_rfl)) hm.le)
  have hwindow : normalizedExponentialLogProfile Θ x t ≤ s * |t| := by
    apply Real.exp_le_exp.mp
    apply (mul_le_mul_iff_left₀ hm).mp
    rw [mul_comm (Real.exp (normalizedExponentialLogProfile Θ x t)),
      exp_normalizedExponentialLogProfile_mul_mass]
    exact hexp
  have hzero : normalizedExponentialLogProfile Θ x 0 = 0 := by
    simp [normalizedExponentialLogProfile, exponentialProfile]
  have h := indicator_moment_error hG hzero hm.le hwindow
  simpa only [hd.derivWithin (uniqueDiffWithinAt_Ioi 0),
    exp_normalizedExponentialLogProfile_mul_mass, ← mul_assoc, weightedExponentialLogDefect] using h

end Approximation

section IntervalAverages

private theorem exp_mul_le_of_nonneg_le {s x t : ℝ} (hx : 0 ≤ x) (hxs : x ≤ s) :
    Real.exp (t * x) ≤ Real.exp (s * |t|) := by
  apply Real.exp_le_exp.mpr
  rw [mul_comm s]
  exact (mul_le_mul_of_nonneg_right (le_abs_self t) hx).trans
    (mul_le_mul_of_nonneg_left hxs (abs_nonneg t))

private theorem integrable_exp_mul_of_ae_mem_Icc {μ : Measure ℝ} [IsFiniteMeasure μ]
    {l v s : ℝ} (hl : 0 ≤ l) (hs : v ≤ s)
    (hinterval : ∀ᵐ x ∂μ, x ∈ Icc l v) (t : ℝ) :
    Integrable (fun x => Real.exp (t * x)) μ := by
  apply (integrable_const (Real.exp (s * |t|))).mono' ((measurable_const.mul measurable_id).exp.aestronglyMeasurable)
  filter_upwards [hinterval] with x hx
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact exp_mul_le_of_nonneg_le (hl.trans hx.1) (hx.2.trans hs)

/-- A measure concentrated on a short interval has its average in that
interval. The derivative bound for the exponential controls the error
from evaluating the exponential at the average. -/
theorem exp_mul_integral_average_error {μ : Measure ℝ} [IsFiniteMeasure μ]
    {l v s : ℝ} (hl : 0 ≤ l) (hs : v ≤ s)
    (hinterval : ∀ᵐ x ∂μ, x ∈ Icc l v) (t : ℝ) :
    let q := (∫ x, x ∂μ) / μ.real univ
    |μ.real univ * Real.exp (t * q) - ∫ x, Real.exp (t * x) ∂μ| ≤
      |t| * Real.exp (s * |t|) * (v - l) * μ.real univ := by
  by_cases hzero : μ = 0
  · simp [hzero, Measure.real]
  have hmass : 0 < μ.real univ :=
    ENNReal.toReal_pos (fun h => hzero (Measure.measure_univ_eq_zero.mp h)) (measure_ne_top _ _)
  have hid : Integrable (fun x : ℝ => x) μ := by
    apply (integrable_const v).mono' measurable_id.aestronglyMeasurable
    filter_upwards [hinterval] with x hx
    exact (Real.norm_of_nonneg (hl.trans hx.1)).trans_le hx.2
  let q := (∫ x, x ∂μ) / μ.real univ
  have hq : q ∈ Icc l v := by
    constructor
    · apply (le_div_iff₀ hmass).mpr
      have h := integral_mono_ae (integrable_const l) hid (hinterval.mono fun _ hx => hx.1)
      simpa only [integral_const, smul_eq_mul, mul_comm (μ.real univ)] using h
    · apply (div_le_iff₀ hmass).mpr
      have h := integral_mono_ae hid (integrable_const v) (hinterval.mono fun _ hx => hx.2)
      simpa only [integral_const, smul_eq_mul, mul_comm (μ.real univ)] using h
  let g := fun x : ℝ => Real.exp (t * x)
  let c := |t| * Real.exp (s * |t|)
  have hderiv (x : ℝ) : HasDerivAt g (Real.exp (t * x) * t) x := by
    simpa only [g, mul_one] using (Real.hasDerivAt_exp (t * x)).comp x ((hasDerivAt_id x).const_mul t)
  have hLip {x : ℝ} (hx : x ∈ Icc l v) : ‖g q - g x‖ ≤ c * (v - l) := by
    have h := (convex_Icc l v).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun x => Real.exp (t * x) * t)
      (fun x _ => (hderiv x).hasDerivWithinAt) (C := c) (by
        intro x hx
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
        exact mul_le_mul_of_nonneg_left (exp_mul_le_of_nonneg_le (hl.trans hx.1) (hx.2.trans hs))
          (abs_nonneg t)) hx hq
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (abs_nonneg t) (Real.exp_nonneg _))
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hq.1, hx.2], by linarith [hq.2, hx.1]⟩
  change |μ.real univ * g q - ∫ x, g x ∂μ| ≤ c * (v - l) * μ.real univ
  rw [← Real.norm_eq_abs, ← smul_eq_mul, ← integral_const,
    ← integral_sub (integrable_const (g q)) (integrable_exp_mul_of_ae_mem_Icc hl hs hinterval t)]
  exact norm_integral_le_of_norm_le_const (hinterval.mono fun _ hx => hLip hx)

end IntervalAverages

universe v

variable {L : LanguageParameters} {I : WeightedDefect.ExponentInterval}
  {M : Structure.{0, 0, 0, v} (nakanoSignature L)}
  (hM : Theory.Models (reconstructionTheory L I) M.toPrestructure)
  [∀ n, CompleteSpace (M.Carrier n)]

local notation "E" => ClosedBallModel.CompletedSeparatedDirectedPoint (modelReduct hM)

local instance : RealBanachLattice E where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

local instance : ConditionallyCompleteLattice E := modelConditionallyCompleteLattice hM

variable (u : ClosedBallModel.CompletedSeparatedDirectedPoint (modelReduct hM)) (hu : 0 ≤ u)
include hM u hu

set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 800000

local notation "U" => (principalBandSublattice u hu).Space
local notation "Θ" => modelPrincipalBandScalingModular hM u hu
local notation "unit" => principalBandUnit u hu
local notation "ν" => modelOrderBandMeasureData hM u hu
local notation "p" => modelOrderBandExponent hM u hu
local notation "joinSeq" => fun a : ℕ → BandEvents U => ⨆ n : ℕ, a n
local notation "joinLUB" => fun _ => isLUB_iSup

local instance : RealBanachLattice U := (principalBandSublattice u hu).spaceRealBanachLattice

local instance : ConditionallyCompleteLattice U :=
  conditionallyCompleteLatticeOfDisjointSequences
    (principalBand_disjointSequences_normNull (model_disjointSequences_normNull hM) hu)

/-- The modular of the original indicator multiplied by the exponential
at the cell's average exponent. -/
def modelOrderBand_averageMoment (A : BandEvents U) (t : ℝ) : ℝ := by
  letI := modelOrderBandAlgebra hM u hu
  let mass := ((ν).mass A).toReal
  let q := (booleanPositiveIntegral (fun a => ⨆ n : ℕ, a n) (fun _ => isLUB_iSup)
    (modelOrderBandMeasureData hM u hu)
    (booleanPositivePartOn A (modelOrderBandExponent hM u hu))).toReal / mass
  exact mass * Real.exp (t * q)

/-- The single-cell estimate from the manuscript, including zero cells. -/
theorem modelOrderBand_indicatorMoment_cell_error (A : BandEvents U) (t : ℝ) :
    let error := exponentialProfile Θ (modelOrderBandIndicator hM u hu A) t -
      modelOrderBand_averageMoment hM u hu A t
    0 ≤ error ∧ error ≤ Real.exp (I.upper * |t|) * BandEvents.weightedIndicatorLogDefect Θ unit A t := by
  letI := modelOrderBandAlgebra hM u hu
  let f := modelOrderBandIndicator hM u hu A
  have hmass : ((ν).mass A).toReal = (Θ).value f := by
    rw [modelOrderBandMeasureData_mass, ENNReal.toReal_ofReal (modelModular_nonneg hM _)]
    rfl
  let q := (booleanPositiveIntegral joinSeq joinLUB ν (booleanPositivePartOn A p)).toReal /
    ((ν).mass A).toReal
  have h := exponentialProfile_approximation_error Θ (zero_le_one.trans I.one_le_lower)
    I.lower_le_upper f q t (by
      intro hm
      have hG : (fun t => Real.log (modelModular hM (Real.exp t • f.1)) -
          Real.log ((ν).mass A).toReal) = normalizedExponentialLogProfile Θ f := by
        funext t
        rw [hmass]
        rfl
      have hprofile := modelOrderBand_normalizedLogProfile hM u hu A (hmass.symm ▸ hm)
      rw [hG] at hprofile
      exact hprofile)
  have heq : modelOrderBand_averageMoment hM u hu A t = (Θ).value f * Real.exp (t * q) :=
    congrArg (· * Real.exp (t * q)) hmass
  dsimp only
  rw [heq]
  exact h

/-- Summing the single-cell bound compares the scaled modular with the
partition sum at the cell averages. -/
theorem modelOrderBand_indicatorMoment_partition_error {ι : Type*} [Fintype ι]
    (b : ι → BandEvents U)
    (hd : letI := modelOrderBandAlgebra hM u hu; Pairwise fun i j => Disjoint (b i) (b j))
    (t : ℝ) :
    letI := modelOrderBandAlgebra hM u hu
    let error := exponentialProfile Θ (modelOrderBandIndicator hM u hu (⨆ i, b i)) t -
      ∑ i, modelOrderBand_averageMoment hM u hu (b i) t
    0 ≤ error ∧ error ≤ Real.exp (I.upper * |t|) *
      (∑ i, BandEvents.weightedIndicatorLogDefect Θ unit (b i) t) := by
  letI := modelOrderBandAlgebra hM u hu
  dsimp only
  have hadd : (∑ i, exponentialProfile Θ (modelOrderBandIndicator hM u hu (b i)) t) =
      exponentialProfile Θ (modelOrderBandIndicator hM u hu (⨆ i, b i)) t :=
    BandEvents.exponentialProfile_iSup Θ (u := unit) (by exact hu) b hd t
  rw [← hadd, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact ⟨Finset.sum_nonneg fun i _ => (modelOrderBand_indicatorMoment_cell_error hM u hu (b i) t).1,
    Finset.sum_le_sum fun i _ => (modelOrderBand_indicatorMoment_cell_error hM u hu (b i) t).2⟩

/-- The Borel distribution of the recovered exponent on an original band. -/
def modelOrderBand_exponentDistribution (A : BandEvents U) : Measure ℝ := by
  letI := modelOrderBandAlgebra hM u hu
  exact coordinateEventDistribution
    (booleanScalarEvaluation (fun a => ⨆ n : ℕ, a n) (fun _ => isLUB_iSup)
      (modelOrderBandExponent hM u hu)) (modelOrderBandMeasureData hM u hu) A

local notation "law" => modelOrderBand_exponentDistribution hM u hu

theorem modelOrderBand_exponentDistribution_univ (A : BandEvents U) :
    letI := modelOrderBandAlgebra hM u hu
    law A univ = ((ν).mass A) := by
  letI := modelOrderBandAlgebra hM u hu
  exact coordinateEventDistribution_univ _ _ _

instance modelOrderBand_exponentDistribution_finite (A : BandEvents U) :
    IsFiniteMeasure (law A) := by
  letI := modelOrderBandAlgebra hM u hu
  have hm : (ν).mass ⊤ ≠ ∞ := by
    rw [modelOrderBandMeasureData_mass]
    exact ENNReal.ofReal_ne_top
  exact isFiniteMeasure_coordinateEventDistribution _ _ hm _

theorem modelOrderBand_exponentDistribution_ae_mem (A : BandEvents U) :
    ∀ᵐ q ∂law A, q ∈ Icc I.lower I.upper := by
  letI := modelOrderBandAlgebra hM u hu
  apply ae_mem_coordinateEventDistribution _ _ measurableSet_Icc
  rw [modelOrderBandExponent_value_Icc]
  exact le_top

/-- The first moment of the band distribution is the original derivative
integral. The concentration in the exponent interval makes the positive
cut integral equal to the real integral of the identity. -/
theorem modelOrderBand_exponentDistribution_firstMoment (A : BandEvents U) :
    letI := modelOrderBandAlgebra hM u hu
    (∫ q, q ∂law A) =
      (booleanPositiveIntegral joinSeq joinLUB ν (booleanPositivePartOn A p)).toReal := by
  letI := modelOrderBandAlgebra hM u hu
  let β := booleanScalarEvaluation joinSeq joinLUB p
  have hp : (coordinateScalar β joinLUB id measurable_id).toRational = p :=
    IntrinsicRationalScalar.ext fun q => booleanScalarEvaluation_cut joinSeq joinLUB p q
  have h := booleanPositiveIntegral_on_coordinate β ν A id measurable_id
  rw [hp] at h
  have hnonneg : 0 ≤ᵐ[law A] (fun q : ℝ => q) :=
    (modelOrderBand_exponentDistribution_ae_mem hM u hu A).mono
      (fun _ hx => zero_le_one.trans (I.one_le_lower.trans hx.1))
  rw [h]
  exact integral_eq_lintegral_of_nonneg_ae hnonneg measurable_id.aestronglyMeasurable

/-- The partition-sum term is the exponential at the mean of the
event's Borel law, multiplied by its original mass. -/
theorem modelOrderBand_averageMoment_eq_distribution (A : BandEvents U) (t : ℝ) :
    modelOrderBand_averageMoment hM u hu A t =
      (law A).real univ * Real.exp (t * ((∫ q, q ∂law A) / (law A).real univ)) := by
  letI := modelOrderBandAlgebra hM u hu
  rw [Measure.real, modelOrderBand_exponentDistribution_univ hM u hu A,
    modelOrderBand_exponentDistribution_firstMoment hM u hu A]
  rfl

/-- On disjoint bands the exponent law of the join is the sum of the
individual Borel laws. -/
theorem modelOrderBand_exponentDistribution_iSup {ι : Type*} [Fintype ι]
    (b : ι → BandEvents U)
    (hd : letI := modelOrderBandAlgebra hM u hu; Pairwise fun i j => Disjoint (b i) (b j)) :
    letI := modelOrderBandAlgebra hM u hu
    law (⨆ i, b i) = ∑ i, law (b i) := by
  letI := modelOrderBandAlgebra hM u hu
  exact coordinateEventDistribution_iSup _ _ _ hd

/-- The candidate integral for the scaled-indicator moment on an original
band, computed by its Borel exponent distribution. -/
def modelOrderBand_integralMoment (A : BandEvents U) (t : ℝ) : ℝ :=
  ∫ q, Real.exp (t * q) ∂law A

theorem modelOrderBand_integrable_exp_mul (A : BandEvents U) (t : ℝ) :
    Integrable (fun q => Real.exp (t * q)) (law A) :=
  integrable_exp_mul_of_ae_mem_Icc (zero_le_one.trans I.one_le_lower) le_rfl
    (modelOrderBand_exponentDistribution_ae_mem hM u hu A) t

theorem modelOrderBand_integralMoment_eq_cutIntegral (A : BandEvents U) (t : ℝ) :
    letI := modelOrderBandAlgebra hM u hu
    let β := booleanScalarEvaluation joinSeq joinLUB p
    modelOrderBand_integralMoment hM u hu A t =
      (booleanPositiveIntegral joinSeq joinLUB ν (booleanPositivePartOn A
        (coordinateScalar β joinLUB (fun q => Real.exp (t * q))
          ((measurable_const.mul measurable_id).exp)).toRational)).toReal := by
  letI := modelOrderBandAlgebra hM u hu
  let β := booleanScalarEvaluation joinSeq joinLUB p
  let g (q : ℝ) := Real.exp (t * q)
  have hg : Measurable g := (measurable_const.mul measurable_id).exp
  change (∫ q, g q ∂law A) =
    (booleanPositiveIntegral joinSeq joinLUB ν
      (booleanPositivePartOn A (coordinateScalar β joinLUB g hg).toRational)).toReal
  rw [booleanPositiveIntegral_on_coordinate β ν A g hg]
  exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun q => Real.exp_nonneg _)
    hg.aestronglyMeasurable

theorem modelOrderBand_integralMoment_iSup {ι : Type*} [Fintype ι] (b : ι → BandEvents U)
    (hd : letI := modelOrderBandAlgebra hM u hu; Pairwise fun i j => Disjoint (b i) (b j))
    (t : ℝ) :
    letI := modelOrderBandAlgebra hM u hu
    modelOrderBand_integralMoment hM u hu (⨆ i, b i) t =
      ∑ i, modelOrderBand_integralMoment hM u hu (b i) t := by
  letI := modelOrderBandAlgebra hM u hu
  simp only [modelOrderBand_integralMoment, modelOrderBand_exponentDistribution_iSup hM u hu b hd]
  apply integral_finset_sum_measure
  intro i _
  exact modelOrderBand_integrable_exp_mul hM u hu (b i) t

/-- On a cell contained in the Boolean value of a short interval, the
integral differs from the exponential at the mean by at most the
interval length times the exponential's Lipschitz bound and the mass. -/
theorem modelOrderBand_integralMoment_cell_error (A : BandEvents U) (t : ℝ) {l v : ℝ}
    (hl : I.lower ≤ l) (hv : v ≤ I.upper)
    (hcell : letI := modelOrderBandAlgebra hM u hu
      A ≤ (booleanScalarEvaluation joinSeq joinLUB p).value (Icc l v) measurableSet_Icc) :
    letI := modelOrderBandAlgebra hM u hu
    |modelOrderBand_averageMoment hM u hu A t - modelOrderBand_integralMoment hM u hu A t| ≤
      |t| * Real.exp (I.upper * |t|) * (v - l) * ((ν).mass A).toReal := by
  letI := modelOrderBandAlgebra hM u hu
  have hpos : 0 ≤ l := zero_le_one.trans (I.one_le_lower.trans hl)
  have hae : ∀ᵐ q ∂law A, q ∈ Icc l v :=
    ae_mem_coordinateEventDistribution _ _ measurableSet_Icc hcell
  rw [modelOrderBand_averageMoment_eq_distribution, modelOrderBand_integralMoment]
  have h := exp_mul_integral_average_error hpos hv hae t
  simpa only [Measure.real, modelOrderBand_exponentDistribution_univ hM u hu A] using h

/-- The two cell errors combine to compare the scaled modular directly
with the integral on an original band with short exponent interval. -/
theorem modelOrderBand_indicatorMoment_shortCell_error (A : BandEvents U) (t : ℝ) {l v δ : ℝ}
    (hl : I.lower ≤ l) (hv : v ≤ I.upper) (hδ : v - l ≤ δ)
    (hcell : letI := modelOrderBandAlgebra hM u hu
      A ≤ (booleanScalarEvaluation joinSeq joinLUB p).value (Icc l v) measurableSet_Icc) :
    letI := modelOrderBandAlgebra hM u hu
    |exponentialProfile Θ (modelOrderBandIndicator hM u hu A) t -
      modelOrderBand_integralMoment hM u hu A t| ≤
        Real.exp (I.upper * |t|) * BandEvents.weightedIndicatorLogDefect Θ unit A t +
          |t| * Real.exp (I.upper * |t|) * δ * ((ν).mass A).toReal := by
  letI := modelOrderBandAlgebra hM u hu
  let f := exponentialProfile Θ (modelOrderBandIndicator hM u hu A) t
  let q := modelOrderBand_averageMoment hM u hu A t
  let g := modelOrderBand_integralMoment hM u hu A t
  obtain ⟨hne, hleft⟩ := modelOrderBand_indicatorMoment_cell_error hM u hu A t
  have hright := modelOrderBand_integralMoment_cell_error hM u hu A t hl hv hcell
  have hwidth := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hδ (mul_nonneg (abs_nonneg t) (Real.exp_nonneg (I.upper * |t|))))
    (show 0 ≤ ((ν).mass A).toReal from ENNReal.toReal_nonneg)
  change |f - g| ≤ _
  calc
    |f - g| = |(f - q) + (q - g)| := by rw [sub_add_sub_cancel]
    _ ≤ |f - q| + |q - g| := abs_add_le _ _
    _ = f - q + |q - g| := by rw [abs_of_nonneg (show 0 ≤ f - q from hne)]
    _ ≤ _ := add_le_add hleft (hright.trans hwidth)

/-- Continuity of the original-band integral as a function of log scale. -/
theorem modelOrderBand_integralMoment_continuous (A : BandEvents U) :
    Continuous (modelOrderBand_integralMoment hM u hu A) := by
  let clamp := fun q : ℝ => min (max 0 q) I.upper
  have hs : 0 ≤ I.upper := zero_le_one.trans (I.one_le_lower.trans I.lower_le_upper)
  have hc : Measurable clamp := (measurable_const.max measurable_id).min measurable_const
  have hb : ∀ q, clamp q ∈ Icc 0 I.upper := fun q =>
    ⟨le_min (le_max_left _ _) hs, min_le_right _ _⟩
  have heq : (fun t : ℝ => ∫ q in univ, Real.exp (t * clamp q) ∂law A) =
      modelOrderBand_integralMoment hM u hu A := by
    funext t
    rw [Measure.restrict_univ]
    apply integral_congr_ae
    filter_upwards [modelOrderBand_exponentDistribution_ae_mem hM u hu A] with q hq
    rw [show clamp q = q by
      exact (congrArg (min · I.upper) (max_eq_right (zero_le_one.trans
        (I.one_le_lower.trans hq.1)))).trans (min_eq_left hq.2)]
  rw [← heq]
  exact continuous_setIntegral_exp_mul_of_mem_Icc hc hs hb univ

omit hM u hu in
private theorem exists_finite_borel_interval_partition {r s δ : ℝ} (hrs : r ≤ s) (hδ : 0 < δ) :
    ∃ (n : ℕ) (l v : Fin n → ℝ) (d : Fin n → Set ℝ),
      0 < n ∧ (∀ j, MeasurableSet (d j)) ∧ Pairwise (fun i j => Disjoint (d i) (d j)) ∧
        (⋃ j, d j) = Icc r s ∧
        ∀ j, r ≤ l j ∧ v j ≤ s ∧ v j - l j ≤ δ ∧ d j ⊆ Icc (l j) (v j) := by
  classical
  have hδ' : 0 < δ / 2 := by positivity
  obtain ⟨centers, _, hc, hcover⟩ := (isCompact_Icc (a := r) (b := s)).finite_cover_balls hδ'
  letI := hc.fintype
  let e := Fintype.equivFin centers
  let c (j : Fin (Fintype.card centers)) : ℝ := (e.symm j : centers)
  let l j := max r (c j - δ / 2)
  let v j := min s (c j + δ / 2)
  let a j := Icc (l j) (v j)
  let d := disjointed a
  have hmem {x : ℝ} (hx : x ∈ Icc r s) : ∃ j, x ∈ a j := by
    obtain ⟨w, hw⟩ := mem_iUnion.mp (hcover hx)
    obtain ⟨hwc, hwδ⟩ := mem_iUnion.mp hw
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hwδ
    have he : c (e ⟨w, hwc⟩) = w := by simp [c]
    refine ⟨e ⟨w, hwc⟩, ⟨?_, ?_⟩⟩
    · exact max_le hx.1 (by rw [he]; linarith [hwδ.1])
    · exact le_min hx.2 (by rw [he]; linarith [hwδ.2])
  have hn : 0 < Fintype.card centers := by
    obtain ⟨j, _⟩ := hmem (left_mem_Icc.mpr hrs)
    exact Nat.zero_lt_of_lt j.2
  have hMeas (j : Fin (Fintype.card centers)) : MeasurableSet (d j) := by
    change MeasurableSet (disjointed a j)
    rw [disjointed_eq_inter_compl]
    exact measurableSet_Icc.inter (MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => measurableSet_Icc.compl)
  refine ⟨_, l, v, d, hn, hMeas, disjoint_disjointed a, ?_, ?_⟩
  · rw [iUnion_disjointed]
    exact subset_antisymm (iUnion_subset fun j x hx =>
      ⟨(le_max_left _ _).trans hx.1, hx.2.trans (min_le_left _ _)⟩)
      (fun x hx => mem_iUnion.mpr (hmem hx))
  · intro j
    refine ⟨le_max_left _ _, min_le_left _ _, ?_, disjointed_subset _ _⟩
    have hl : c j - δ / 2 ≤ l j := le_max_right _ _
    have hv : v j ≤ c j + δ / 2 := min_le_right _ _
    linarith

/-- Refining by the exponent gives a finite original Boolean partition
on each cell of which the exponent lies in a short closed interval. -/
theorem modelOrderBand_exists_short_exponent_partition {δ : ℝ} (hδ : 0 < δ) :
    letI := modelOrderBandAlgebra hM u hu
    let β := booleanScalarEvaluation joinSeq joinLUB p
    ∃ (n : ℕ) (l v : Fin n → ℝ) (c : Fin n → BandEvents U),
      Pairwise (fun i j => Disjoint (c i) (c j)) ∧ (⨆ j, c j) = ⊤ ∧
      ∀ j, I.lower ≤ l j ∧ v j ≤ I.upper ∧ v j - l j ≤ δ ∧
        c j ≤ β.value (Icc (l j) (v j)) measurableSet_Icc := by
  letI := modelOrderBandAlgebra hM u hu
  let β := booleanScalarEvaluation joinSeq joinLUB p
  obtain ⟨n, l, v, d, hn, hm, hd, hcover, hinterval⟩ :=
    exists_finite_borel_interval_partition I.lower_le_upper hδ
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let c j := β.value (d j) (hm j)
  refine ⟨n, l, v, c, ?_, ?_, ?_⟩
  · intro i j hij
    apply disjoint_iff.mpr
    rw [← β.map_inter joinLUB _ _ (hm i) (hm j)]
    trans β.value ∅ MeasurableSet.empty
    · congr 1
      exact Set.disjoint_iff_inter_eq_empty.mp (hd hij)
    · exact β.map_empty
  · have hj := (coordinate_isLUB_iUnion β joinLUB d hm).unique isLUB_iSup
    have hb : β.value (⋃ j, d j) (MeasurableSet.iUnion hm) =
        β.value (Icc I.lower I.upper) measurableSet_Icc := by congr 1
    exact hj.symm.trans (hb.trans (modelOrderBandExponent_value_Icc hM u hu))
  · intro j
    obtain ⟨hl, hv, hwidth, hsub⟩ := hinterval j
    refine ⟨hl, hv, hwidth, ?_⟩
    apply inf_eq_left.mp
    rw [← β.map_inter joinLUB _ _ (hm j) measurableSet_Icc]
    congr 1
    exact inter_eq_left.mpr hsub

/-- Small-defect partitions and sufficiently short exponent intervals give
the original-band moment at a fixed log scale. -/
theorem modelOrderBand_indicatorMoment_of_small_defect (A : BandEvents U) (t : ℝ)
    (hsmall : letI := modelOrderBandAlgebra hM u hu
      ∀ η > 0, ∃ (m : ℕ) (b : Fin m → BandEvents U),
        Pairwise (fun i j => Disjoint (b i) (b j)) ∧ (⨆ i, b i) = A ∧
        (∑ i, BandEvents.weightedIndicatorLogDefect Θ unit (b i) t) < η) :
    exponentialProfile Θ (modelOrderBandIndicator hM u hu A) t =
      modelOrderBand_integralMoment hM u hu A t := by
  letI := modelOrderBandAlgebra hM u hu
  let F (B : BandEvents U) := exponentialProfile Θ (modelOrderBandIndicator hM u hu B) t
  let J (B : BandEvents U) := modelOrderBand_integralMoment hM u hu B t
  let W (B : BandEvents U) := BandEvents.weightedIndicatorLogDefect Θ unit B t
  let mass (B : BandEvents U) := ((ν).mass B).toReal
  let K := Real.exp (I.upper * |t|)
  let L₀ := |t| * K
  have hK : 0 < K := Real.exp_pos _
  have hL : 0 ≤ L₀ := mul_nonneg (abs_nonneg _) hK.le
  have hm : 0 ≤ mass A := ENNReal.toReal_nonneg
  change F A = J A
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  by_contra! hgap
  let ε := |F A - J A|
  have hε : 0 < ε := hgap
  let η := (ε / 3) / (K + 1)
  let δ := (ε / 3) / (L₀ * mass A + 1)
  have hη : 0 < η := div_pos (by positivity) (by positivity)
  have hδ : 0 < δ := div_pos (by positivity) (by positivity)
  obtain ⟨m, b, hbd, hbj, hbW⟩ := hsmall η hη
  obtain ⟨n, l, v, c, hcd, hcj, hcI⟩ := modelOrderBand_exists_short_exponent_partition hM u hu hδ
  let d (i : Fin m × Fin n) := b i.1 ⊓ c i.2
  have hd : Pairwise fun i j => Disjoint (d i) (d j) := by
    intro i j hij
    by_cases h : i.1 = j.1
    · exact (hcd (fun h' => hij (Prod.ext h h'))).mono inf_le_right inf_le_right
    · exact (hbd h).mono inf_le_left inf_le_left
  have hdj : (⨆ i, d i) = A := by
    rw [iSup_prod]
    simp only [d, ← inf_iSup_eq, hcj, inf_top_eq, hbj]
  have hWd : (∑ i, W (d i)) < η := by
    rw [Fintype.sum_prod_type]
    exact (BandEvents.sum_weightedIndicatorLogDefect_refine Θ (u := unit)
      (by exact hu) b c hcd hcj t).trans_lt hbW
  have hsum : (∑ i, mass (d i)) = mass A := by
    have h := BandEvents.exponentialProfile_iSup Θ (u := unit) (by exact hu) d hd 0
    rw [hdj] at h
    simp only [mass, modelOrderBandMeasureData_mass, ENNReal.toReal_ofReal (modelModular_nonneg hM _)]
    simpa only [exponentialProfile_zero] using h
  have hcell (i : Fin m × Fin n) : |F (d i) - J (d i)| ≤
      K * W (d i) + L₀ * δ * mass (d i) := by
    obtain ⟨hl, hv, hwidth, hc⟩ := hcI i.2
    exact modelOrderBand_indicatorMoment_shortCell_error hM u hu (d i) t hl hv hwidth
      (inf_le_right.trans hc)
  have hF : (∑ i, F (d i)) = F A := by
    have h := BandEvents.exponentialProfile_iSup Θ (u := unit) (by exact hu) d hd t
    rw [hdj] at h
    exact h
  have hJ : (∑ i, J (d i)) = J A := by
    have h := modelOrderBand_integralMoment_iSup hM u hu d hd t
    rw [hdj] at h
    exact h.symm
  have hbound : ε ≤ K * (∑ i, W (d i)) + L₀ * δ * mass A := by
    change |F A - J A| ≤ _
    rw [← hF, ← hJ, ← Finset.sum_sub_distrib, ← hsum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hcell i)
  have hfirst : K * (∑ i, W (d i)) ≤ ε / 3 := by
    apply (mul_le_mul_of_nonneg_left hWd.le hK.le).trans
    calc
      K * η ≤ (K + 1) * η := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hη.le
      _ = ε / 3 := by rw [mul_comm]; exact div_mul_cancel₀ _ (by positivity)
  have hsecond : L₀ * δ * mass A ≤ ε / 3 := by
    calc
      L₀ * δ * mass A = (L₀ * mass A) * δ := by ring
      _ ≤ (L₀ * mass A + 1) * δ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le
      _ = ε / 3 := by rw [mul_comm]; exact div_mul_cancel₀ _ (by positivity)
  linarith

/-- The modular of a scaled original indicator is the exponential moment
of the exponent recovered on the same Boolean band algebra. -/
theorem modelOrderBand_indicatorMoment (A : BandEvents U) (t : ℝ) :
    exponentialProfile Θ (modelOrderBandIndicator hM u hu A) t =
      modelOrderBand_integralMoment hM u hu A t := by
  letI := modelOrderBandAlgebra hM u hu
  have hrat (scale : ℚ) (hscale : 0 < scale) :
      exponentialProfile Θ (modelOrderBandIndicator hM u hu A) (Real.log (scale : ℝ)) =
        modelOrderBand_integralMoment hM u hu A (Real.log (scale : ℝ)) := by
    apply modelOrderBand_indicatorMoment_of_small_defect hM u hu A
    intro η hη
    let q : Fin 2 → ℚ := ![scale, scale⁻¹]
    have hq (j : Fin 2) : 0 < q j := by
      fin_cases j
      · exact hscale
      · exact inv_pos.mpr hscale
    have hinv (j : Fin 2) : ∃ i, q i = (q j)⁻¹ := by
      fin_cases j
      · exact ⟨1, rfl⟩
      · exact ⟨0, (inv_inv scale).symm⟩
    obtain ⟨m, b, hd, hcover, hsmall⟩ :=
      modelOrderBand_exists_small_indicatorDefect_partition hM u hu A q hq hinv hη
    exact ⟨m, b, hd, hcover, hsmall 0⟩
  let q (n : ℕ) := positiveDyadicCeiling (Real.exp t) n
  let z (n : ℕ) := Real.log ((q n).value : ℝ)
  have hz : Tendsto z atTop (𝓝 t) := by
    have h := (Real.continuousAt_log (Real.exp_pos t).ne').tendsto.comp
      (tendsto_positiveDyadicCeiling (Real.exp_nonneg t))
    rwa [Real.log_exp] at h
  have hleft : Continuous (exponentialProfile Θ (modelOrderBandIndicator hM u hu A)) := by
    change Continuous (fun t : ℝ => modelModular hM (Real.exp t • (modelOrderBandIndicator hM u hu A).1))
    exact (continuous_modelModular hM).comp (Real.continuous_exp.smul continuous_const)
  have hright := modelOrderBand_integralMoment_continuous hM u hu A
  exact tendsto_nhds_unique (hleft.continuousAt.tendsto.comp hz)
    ((hright.continuousAt.tendsto.comp hz).congr fun n => (hrat _ (q n).value_pos).symm)

/-- The same original-band identity stated with the Chapter 1 cut integral. -/
theorem modelOrderBand_indicatorMoment_eq_cutIntegral (A : BandEvents U) (t : ℝ) :
    letI := modelOrderBandAlgebra hM u hu
    let β := booleanScalarEvaluation joinSeq joinLUB p
    exponentialProfile Θ (modelOrderBandIndicator hM u hu A) t =
      (booleanPositiveIntegral joinSeq joinLUB ν (booleanPositivePartOn A
        (coordinateScalar β joinLUB (fun q => Real.exp (t * q))
          ((measurable_const.mul measurable_id).exp)).toRational)).toReal := by
  rw [modelOrderBand_indicatorMoment, modelOrderBand_integralMoment_eq_cutIntegral]

end
end NakanoLattices
