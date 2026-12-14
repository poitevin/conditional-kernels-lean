import NakanoLattices.ParameterBands.BandProjectionTransport
import NakanoLattices.MeasureAlgebras.CoordinateModel
import NakanoLattices.MeasureAlgebras.BooleanCoordinateConvergence
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Separability of bounded-exponent lattices on original finite Borel measure algebras. -/

namespace NakanoLattices

open BooleanNakanoSpace ConditionalKernelsNondividing Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

variable {Z : Type*} [MeasurableSpace Z] (ρ : Measure Z) [IsFiniteMeasure ρ]

local notation "joins" => coordinateModelCountableSup ρ
local notation "hjoins" => coordinateModelCountableSup_isLUB ρ
local notation "massData" => coordinateModelMeasureData ρ
local notation "β" => canonicalCoordinate ρ
local notation "Cut" => coordinateModelScalar ρ
local notation "Θ" => booleanNakanoModular joins hjoins massData

local instance separabilityCoordinateComplete : CompleteBooleanAlgebra (MeasureAlgebra ρ) :=
  coordinateModelBooleanAlgebra ρ
local instance separabilityCoordinateBoolean : BooleanAlgebra (MeasureAlgebra ρ) :=
  (coordinateModelBooleanAlgebra ρ).toBooleanAlgebra

/-- An original cut exponent supplied by a bounded Borel function. -/
structure FiniteCoordinateExponent where
  exponent : BooleanNakanoExponent (coordinateModelCountableSup ρ) (coordinateModelCountableSup_isLUB ρ)
  exponentFunction : Z → ℝ
  measurable_exponentFunction : Measurable exponentFunction
  exponentScalar : exponent.scalar = (coordinateModelScalar ρ exponentFunction measurable_exponentFunction).toRational
  exponentFunction_mem : ∀ z, exponentFunction z ∈ Icc exponent.lower exponent.upper

namespace FiniteCoordinateExponent

variable {ρ} (D : FiniteCoordinateExponent ρ)

private def lpExponent : ℕ := ⌈D.exponent.upper⌉₊

private theorem lpExponent_pos : 0 < D.lpExponent :=
  Nat.one_le_ceil_iff.mpr ((zero_lt_one.trans_le D.exponent.one_le_lower).trans_le D.exponent.lower_le_upper)

local notation "k" => D.lpExponent
local notation "X" => BooleanNakanoSpace massData D.exponent
local notation "Y" => Lp ℝ (k : ℝ≥0∞) ρ
local instance separabilityLpExponentAtLeastOne : Fact ((1 : ℝ≥0∞) ≤ (D.lpExponent : ℝ≥0∞)) :=
  ⟨by exact_mod_cast D.lpExponent_pos⟩
local instance separabilityLpExponentFinite : Fact ((D.lpExponent : ℝ≥0∞) ≠ ∞) :=
  ⟨ENNReal.natCast_ne_top _⟩

private theorem cut_eq_of_ae {f g : Z → ℝ} (hf : Measurable f) (hg : Measurable g)
    (h : f =ᵐ[ρ] g) : (Cut f hf).toRational = (Cut g hg).toRational := by
  apply IntrinsicRationalScalar.ext
  intro q
  rw [IntrinsicRealScalar.toRational_cut, IntrinsicRealScalar.toRational_cut,
    coordinateModelScalar_cut, coordinateModelScalar_cut]
  apply (MeasureAlgebra.ofSet_eq_iff ρ _ _).mpr
  exact h.mono fun _ he => congrArg (fun t : ℝ => (q : ℝ) < t) he

private theorem coordinate_modular (f : Z → ℝ) (hf : Measurable f) :
    Θ (Cut f hf).toRational D.exponent.scalar =
      ∫⁻ z, ENNReal.ofReal (|f z| ^ D.exponentFunction z) ∂ρ := by
  rw [D.exponentScalar]
  rw [booleanNakanoModular_coordinate, canonicalCoordinate_distribution]
  simp only [max_eq_right ((D.exponent.one_le_lower).trans (D.exponentFunction_mem _).1)]

private def lpRepresentative (f : Y) : Z → ℝ :=
  (Lp.aestronglyMeasurable f).mk f

private theorem lpRepresentative_measurable (f : Y) : Measurable (D.lpRepresentative f) :=
  (Lp.aestronglyMeasurable f).measurable_mk

private theorem lpRepresentative_ae (f : Y) : D.lpRepresentative f =ᵐ[ρ] f :=
  (Lp.aestronglyMeasurable f).ae_eq_mk.symm

private theorem lp_power_integral (f : Y) :
    (∫⁻ z, ‖f z‖ₑ ^ k ∂ρ) = ‖f‖ₑ ^ k := by
  have he := eLpNorm_nnreal_pow_eq_lintegral (f := (f : Z → ℝ))
    (μ := ρ) (p := (k : ℝ≥0)) (by exact_mod_cast (Nat.ne_of_gt D.lpExponent_pos))
  simpa only [NNReal.coe_natCast, ENNReal.coe_natCast, ENNReal.rpow_natCast, Lp.enorm_def] using he.symm

private theorem lp_cut_modular_bound (f : Y) :
    Θ (Cut (D.lpRepresentative f) (D.lpRepresentative_measurable f)).toRational D.exponent.scalar ≤
      ρ univ + ‖f‖ₑ ^ k := by
  have hOne : (∫⁻ _ : Z, (1 : ℝ≥0∞) ∂ρ) = ρ univ := by simp
  rw [D.coordinate_modular, ← D.lp_power_integral, ← hOne, ← lintegral_add_left measurable_const]
  apply lintegral_mono_ae
  filter_upwards [D.lpRepresentative_ae f] with z hz
  rw [hz]
  have hp := D.exponentFunction_mem z
  by_cases h : |f z| ≤ 1
  · calc
      ENNReal.ofReal (|f z| ^ D.exponentFunction z) ≤ 1 :=
        (ENNReal.ofReal_le_ofReal (Real.rpow_le_one (abs_nonneg _) h
          (zero_le_one.trans (D.exponent.one_le_lower.trans hp.1)))).trans_eq ENNReal.ofReal_one
      _ ≤ 1 + ‖f z‖ₑ ^ k := by simp
  · refine le_add_left ?_
    rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) (hp.2.trans (Nat.le_ceil D.exponent.upper))

private def lpVector (f : Y) : X :=
  ⟨(Cut (D.lpRepresentative f) (D.lpRepresentative_measurable f)).toRational,
    (D.lp_cut_modular_bound f).trans_lt
      (ENNReal.add_lt_top.mpr ⟨measure_lt_top ρ univ, ENNReal.pow_lt_top ENNReal.coe_lt_top⟩)⟩

private theorem scalar_lpVector_of_ae (f : Y) {g : Z → ℝ} (hg : Measurable g)
    (h : (f : Z → ℝ) =ᵐ[ρ] g) :
    (D.lpVector f).scalar = (Cut g hg).toRational :=
  cut_eq_of_ae (D.lpRepresentative_measurable f) hg ((D.lpRepresentative_ae f).trans h)

private def lpLinearMap : Y →ₗ[ℝ] X where
  toFun := D.lpVector
  map_add' f g := by
    apply BooleanNakanoSpace.ext
    change (D.lpVector (f + g)).scalar =
      booleanScalarAdd joins hjoins (D.lpVector f).scalar (D.lpVector g).scalar
    change _ = booleanScalarAdd joins hjoins
      (Cut (D.lpRepresentative f) (D.lpRepresentative_measurable f)).toRational
      (Cut (D.lpRepresentative g) (D.lpRepresentative_measurable g)).toRational
    rw [booleanScalarAdd_coordinate]
    apply D.scalar_lpVector_of_ae
    filter_upwards [Lp.coeFn_add f g, D.lpRepresentative_ae f, D.lpRepresentative_ae g] with z hz hf hg
    simpa only [Pi.add_apply, hf, hg] using hz
  map_smul' t f := by
    apply BooleanNakanoSpace.ext
    change (D.lpVector (t • f)).scalar = booleanScalarSmul joins hjoins t
      (Cut (D.lpRepresentative f) (D.lpRepresentative_measurable f)).toRational
    rw [booleanScalarSmul_coordinate]
    apply D.scalar_lpVector_of_ae
    filter_upwards [Lp.coeFn_smul t f, D.lpRepresentative_ae f] with z hz hf
    simpa only [Pi.smul_apply, smul_eq_mul, hf] using hz

private theorem lpLinearMap_unit_bound (f : Y) (hf : ‖f‖ ≤ 1) :
    ‖D.lpLinearMap f‖ ≤ (ρ univ).toReal + 1 := by
  let c := (ρ univ).toReal + 1
  have hc : 0 < c := by dsimp [c]; positivity
  have hc₁ : 1 ≤ c := by dsimp [c]; linarith [ENNReal.toReal_nonneg (a := ρ univ)]
  have hfn : ‖f‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hf
  have hbound : Θ (D.lpLinearMap f).scalar D.exponent.scalar ≤ ENNReal.ofReal c := by
    refine (D.lp_cut_modular_bound f).trans ?_
    rw [show ENNReal.ofReal c = ρ univ + 1 by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one,
        ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_one]]
    gcongr
    simpa using pow_le_pow_left' hfn k
  apply (norm_le_iff_modular_inv_smul_le_one _ hc).mpr
  have hinv := inv_le_one_of_one_le₀ hc₁
  have hmax : max (c⁻¹ ^ D.exponent.lower) (c⁻¹ ^ D.exponent.upper) ≤ c⁻¹ := by
    rw [max_le_iff]
    constructor
    · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
        (inv_pos.mpr hc) hinv D.exponent.one_le_lower
    · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
        (inv_pos.mpr hc) hinv (D.exponent.one_le_lower.trans D.exponent.lower_le_upper)
  have hscale := (booleanNakanoModular_scale_bounds joins hjoins massData D.exponent.scalar
    D.exponent.one_le_lower D.exponent.full (D.lpLinearMap f).scalar
    (inv_pos.mpr hc)).2
  rw [scalar_smul]
  refine hscale.trans (le_trans (b := ENNReal.ofReal c⁻¹ * ENNReal.ofReal c) (by gcongr) ?_)
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le), inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one]

private def lpContinuousLinearMap : Y →L[ℝ] X :=
  D.lpLinearMap.mkContinuousOfExistsBound
    (D.lpLinearMap.bound_of_ball_bound one_pos ((ρ univ).toReal + 1)
      (fun f hf => D.lpLinearMap_unit_bound f (mem_ball_zero_iff.mp hf).le))

set_option maxHeartbeats 1000000 in
private theorem lpContinuousLinearMap_dense : DenseRange D.lpContinuousLinearMap := by
  intro x
  obtain ⟨f, hf, he⟩ := exists_coordinateModelScalar_toRational_eq ρ x.scalar
  let A (n : ℕ) : Set Z := {z | |f z| ≤ (n : ℝ)}
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_le hf.abs measurable_const
  let u (n : ℕ) := (A n).indicator f
  have hu (n : ℕ) : Measurable (u n) := hf.indicator (hA n)
  have hLp (n : ℕ) : MemLp (u n) k ρ :=
    MemLp.of_bound (hu n).aestronglyMeasurable (n : ℝ) (Eventually.of_forall fun z => by
      change ‖(A n).indicator f z‖ ≤ (n : ℝ)
      by_cases hz : z ∈ A n
      · simpa only [indicator_of_mem hz, Real.norm_eq_abs] using (show |f z| ≤ (n : ℝ) from hz)
      · rw [indicator_of_notMem hz, norm_zero]
        exact Nat.cast_nonneg _)
  let v (n : ℕ) : Y := (hLp n).toLp (u n)
  let y (n : ℕ) := D.lpContinuousLinearMap (v n)
  have hy (n : ℕ) : (y n).scalar = (Cut (u n) (hu n)).toRational :=
    D.scalar_lpVector_of_ae (v n) (hu n) (MemLp.coeFn_toLp (hLp n))
  let d (n : ℕ) (z : Z) := u n z - f z
  have hd (n : ℕ) : Measurable (d n) := (hu n).sub hf
  have hdz (n : ℕ) (z : Z) : |d n z| ≤ |f z| := by
    change |(A n).indicator f z - f z| ≤ |f z|
    by_cases hz : z ∈ A n
    · rw [indicator_of_mem hz, sub_self, abs_zero]
      exact abs_nonneg _
    · rw [indicator_of_notMem hz, zero_sub, abs_neg]
  have hdz₀ (z : Z) : ∀ᶠ n in atTop, d n z = 0 := by
    obtain ⟨N, hN⟩ := exists_nat_ge |f z|
    filter_upwards [eventually_ge_atTop N] with n hn
    have hz : z ∈ A n := hN.trans (Nat.cast_le.mpr hn)
    change (A n).indicator f z - f z = 0
    rw [indicator_of_mem hz, sub_self]
  let power (g : Z → ℝ) (z : Z) := |g z| ^ D.exponentFunction z
  have hpower (g : Z → ℝ) (hg : Measurable g) : Measurable (power g) :=
    hg.abs.pow D.measurable_exponentFunction
  have hmodal (g : Z → ℝ) (hg : Measurable g) :
      booleanPositiveIntegral joins hjoins massData (Cut (power g) (hpower g hg)).toRational =
        Θ (Cut g hg).toRational D.exponent.scalar := by
    rw [booleanPositiveIntegral_coordinate, canonicalCoordinate_distribution, D.coordinate_modular]
  have hfinite : booleanPositiveIntegral joins hjoins massData
      (Cut (power f) (hpower f hf)).toRational < ∞ := by
    rw [hmodal f hf, he]
    exact x.finite_modular
  have ht (z : Z) : Tendsto (fun n => power (d n) z) atTop (𝓝 0) := by
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [hdz₀ z] with n hn
    simp only [power, hn, abs_zero,
      Real.zero_rpow (zero_lt_one.trans_le (D.exponent.one_le_lower.trans (D.exponentFunction_mem z).1)).ne']
  have hmod : Tendsto (fun n => cutModular (y n - x)) atTop (𝓝 0) := by
    apply (booleanPositiveIntegral_tendsto_zero_of_nonnegative_coordinate joins hjoins β massData
      (fun n => power (d n)) (fun n => hpower _ (hd n)) (power f) (hpower f hf)
      (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
      (fun n z => Real.rpow_le_rpow (abs_nonneg _) (hdz n z)
        (zero_le_one.trans (D.exponent.one_le_lower.trans (D.exponentFunction_mem z).1))) hfinite ht).congr
    intro n
    rw [hmodal (d n) (hd n), cutModular, scalar_sub, hy, ← he, booleanScalarSub_coordinate]
  have hnorm : Tendsto y atTop (𝓝 x) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (norm_tendsto_zero_of_cutModular_tendsto_zero _ hmod)
  exact mem_closure_of_tendsto hnorm (Eventually.of_forall fun n => mem_range_self (v n))

/-- Bounded Borel truncations lie in the dense image of the separable
coordinate Lp space at an integer at least as large as the upper exponent. -/
theorem cutSpace_separable [MeasurableSpace.CountablyGenerated Z] : TopologicalSpace.SeparableSpace X :=
  D.lpContinuousLinearMap_dense.separableSpace D.lpContinuousLinearMap.continuous

end FiniteCoordinateExponent
end
end NakanoLattices
