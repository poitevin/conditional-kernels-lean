import NakanoLattices.Signatures.BooleanExponentDistribution
import Mathlib.Topology.Order.IntermediateValue

/-! Normalization and the Luxemburg norm inequalities on the original Boolean cuts. -/

namespace NakanoLattices

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

set_option autoImplicit false

/-- The infimum of positive scales at which the Boolean modular of the scaled
vector is at most one. -/
noncomputable def booleanNakanoLuxemburgGauge {C : Type*} [BooleanAlgebra C]
    (cSup : (ℕ → C) → C) (hcSup : ∀ a, IsLUB (range a) (cSup a))
    (m : BooleanSigmaMeasureData C cSup) (f p : IntrinsicRationalScalar C ⊥ ⊤) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ booleanNakanoModular cSup hcSup m (booleanScalarSmul cSup hcSup t⁻¹ f) p ≤ 1}

variable {C : Type*} [BooleanAlgebra C]
  (cSup : (ℕ → C) → C) (hcSup : ∀ a, IsLUB (range a) (cSup a))
  (m : BooleanSigmaMeasureData C cSup)

local notation "S" => IntrinsicRationalScalar C ⊥ ⊤
local notation "Θ" => booleanNakanoModular cSup hcSup m
local notation "scale" => booleanScalarSmul cSup hcSup
local notation "zeroScalar" => booleanScalarConst cSup hcSup 0
local notation "gauge" => booleanNakanoLuxemburgGauge cSup hcSup m

private theorem scalar_id_coordinate (f : S) :
    (coordinateScalar (booleanScalarEvaluation cSup hcSup f) hcSup id measurable_id).toRational = f :=
  IntrinsicRationalScalar.ext fun q => booleanScalarEvaluation_cut cSup hcSup f q

/-- A nonzero scalar multiplier leaves the original Boolean support unchanged. -/
theorem booleanScalarSupport_smul_of_ne_zero {t : ℝ} (ht : t ≠ 0) (f : S) :
    booleanScalarSupport cSup hcSup (scale t f) = booleanScalarSupport cSup hcSup f := by
  let β := booleanScalarEvaluation cSup hcSup f
  rw [← scalar_id_coordinate cSup hcSup f, booleanScalarSmul_coordinate, booleanScalarSupport_coordinate,
    booleanScalarSupport_coordinate]
  congr 1
  ext z
  simp [ht]

theorem booleanScalarSmul_mul (a b : ℝ) (f : S) : scale a (scale b f) = scale (a * b) f := by
  rw [← scalar_id_coordinate cSup hcSup f, booleanScalarSmul_coordinate, booleanScalarSmul_coordinate,
    booleanScalarSmul_coordinate]
  apply IntrinsicRationalScalar.ext
  intro q
  simp only [IntrinsicRealScalar.toRational, coordinateScalar, mul_assoc]

theorem booleanScalarSmul_const (a b : ℝ) : scale a (booleanScalarConst cSup hcSup b) =
    booleanScalarConst cSup hcSup (a * b) := by
  let β := booleanScalarEvaluation cSup hcSup zeroScalar
  rw [booleanScalarConst_coordinate cSup hcSup β b, booleanScalarSmul_coordinate,
    booleanScalarConst_coordinate cSup hcSup β (a * b)]

theorem booleanScalarSmul_zero (f : S) : scale 0 f = zeroScalar := by
  let β := booleanScalarEvaluation cSup hcSup f
  rw [← scalar_id_coordinate cSup hcSup f, booleanScalarSmul_coordinate,
    booleanScalarConst_coordinate cSup hcSup β 0]
  apply IntrinsicRationalScalar.ext
  intro q
  simp only [IntrinsicRealScalar.toRational, coordinateScalar, zero_mul, β]

theorem booleanScalarSmul_add (t : ℝ) (f g : S) :
    scale t (booleanScalarAdd cSup hcSup f g) =
      booleanScalarAdd cSup hcSup (scale t f) (scale t g) := by
  let u : Fin 2 → S := ![f, g]
  let β := intrinsicJointBorel cSup hcSup u
  let x : (Fin 2 → ℝ) → ℝ := Function.eval 0
  let y : (Fin 2 → ℝ) → ℝ := Function.eval 1
  have hx : Measurable x := measurable_pi_apply 0
  have hy : Measurable y := measurable_pi_apply 1
  have hfx : (coordinateScalar β hcSup x hx).toRational = f :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut cSup hcSup u 0)
  have hgy : (coordinateScalar β hcSup y hy).toRational = g :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut cSup hcSup u 1)
  rw [← hfx, ← hgy, booleanScalarAdd_coordinate, booleanScalarSmul_coordinate,
    booleanScalarSmul_coordinate, booleanScalarSmul_coordinate, booleanScalarAdd_coordinate]
  apply IntrinsicRationalScalar.ext
  intro q
  simp only [IntrinsicRealScalar.toRational, coordinateScalar, mul_add]

theorem booleanScalarAbs_smul (t : ℝ) (f : S) :
    booleanScalarAbs cSup hcSup (scale t f) = scale |t| (booleanScalarAbs cSup hcSup f) := by
  rw [← scalar_id_coordinate cSup hcSup f, booleanScalarSmul_coordinate, booleanScalarAbs_coordinate,
    booleanScalarAbs_coordinate, booleanScalarSmul_coordinate]
  apply IntrinsicRationalScalar.ext
  intro q
  simp only [IntrinsicRealScalar.toRational, coordinateScalar, abs_mul]

theorem booleanScalarSmul_mono {t : ℝ} (ht : 0 ≤ t) {f g : S} (hle : f ≤ g) :
    scale t f ≤ scale t g := by
  let u : Fin 2 → S := ![f, g]
  let β := intrinsicJointBorel cSup hcSup u
  let x : (Fin 2 → ℝ) → ℝ := Function.eval 0
  let y : (Fin 2 → ℝ) → ℝ := Function.eval 1
  have hx : Measurable x := measurable_pi_apply 0
  have hy : Measurable y := measurable_pi_apply 1
  have hfx : (coordinateScalar β hcSup x hx).toRational = f :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut cSup hcSup u 0)
  have hgy : (coordinateScalar β hcSup y hy).toRational = g :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut cSup hcSup u 1)
  rw [← hfx, ← hgy] at hle
  have hbad := (coordinateScalar_le_iff cSup hcSup β x y hx hy).mp hle
  rw [← hfx, ← hgy, booleanScalarSmul_coordinate, booleanScalarSmul_coordinate,
    coordinateScalar_le_iff]
  apply le_bot_iff.mp
  exact (coordinateValue_mono cSup hcSup β (measurableSet_lt (hy.const_mul t) (hx.const_mul t))
    (measurableSet_lt hy hx) (fun z hz => lt_of_not_ge fun h => hz.not_ge
      (mul_le_mul_of_nonneg_left h ht))).trans_eq hbad

private theorem scalar_eq_zero_of_support_eq_bot (f : S)
    (hf : booleanScalarSupport cSup hcSup f = ⊥) : f = zeroScalar := by
  let β := booleanScalarEvaluation cSup hcSup f
  have hz : β.value ({0} : Set ℝ) (measurableSet_singleton 0) = ⊤ := by
    change β.value ({0} : Set ℝ)ᶜ (measurableSet_singleton 0).compl = ⊥ at hf
    rw [β.map_compl, compl_eq_bot] at hf
    exact hf
  apply IntrinsicRationalScalar.ext
  intro q
  rw [booleanScalarConst_cut, ← booleanScalarEvaluation_cut cSup hcSup f q]
  by_cases hq : (q : ℝ) < 0
  · rw [if_pos hq]
    apply top_le_iff.mp
    exact hz ▸ coordinateValue_mono cSup hcSup β (measurableSet_singleton 0) measurableSet_Ioi
      (singleton_subset_iff.mpr hq)
  · rw [if_neg hq]
    apply le_bot_iff.mp
    exact (coordinateValue_mono cSup hcSup β measurableSet_Ioi (measurableSet_singleton 0).compl
      (fun x hx hx0 => hq (by simpa only [mem_singleton_iff.mp hx0] using hx))).trans_eq hf

variable (p : IntrinsicRationalScalar C ⊥ ⊤) {r s : ℝ} (hr : 1 ≤ r) (hrs : r ≤ s)
variable (hfull : (booleanScalarEvaluation cSup hcSup p).value (Icc r s) measurableSet_Icc = ⊤)

include hr in
private theorem interval_one_le (q : Icc r s) : 1 ≤ (q : ℝ) := hr.trans q.2.1

include hr hfull in
/-- The modular separates scalars on the original algebra. -/
theorem booleanNakanoModular_eq_zero_iff (f : S) : Θ f p = 0 ↔ f = zeroScalar := by
  refine ⟨fun hf => ?_, fun h => h.symm ▸ booleanNakanoModular_zero cSup hcSup m p⟩
  apply scalar_eq_zero_of_support_eq_bot cSup hcSup f
  have hz : booleanExponentDistribution cSup hcSup m f p (Icc r s) univ = 0 :=
    (booleanExponentDistribution_univ cSup hcSup m f p measurableSet_Icc
      (fun q hq => interval_one_le hr ⟨q, hq⟩) hfull).trans hf
  have hb := (booleanExponentDistribution_apply_eq_zero_iff cSup hcSup m f p measurableSet_Icc
    MeasurableSet.univ).mp hz
  change _ ⊓ booleanScalarSupport cSup hcSup f = ⊥ at hb
  simpa only [image_univ, Subtype.range_coe, hfull, top_inf_eq] using hb

private theorem rpow_mem_bounds {t q : ℝ} (ht : 0 < t) (hq : q ∈ Icc r s) :
    min (t ^ r) (t ^ s) ≤ t ^ q ∧ t ^ q ≤ max (t ^ r) (t ^ s) := by
  by_cases h : 1 ≤ t
  · exact ⟨(min_le_left _ _).trans (Real.rpow_le_rpow_of_exponent_le h hq.1),
      (Real.rpow_le_rpow_of_exponent_le h hq.2).trans (le_max_right _ _)⟩
  · have ht₁ := (le_of_not_ge h)
    exact ⟨(min_le_right _ _).trans (Real.rpow_le_rpow_of_exponent_ge ht ht₁ hq.2),
      (Real.rpow_le_rpow_of_exponent_ge ht ht₁ hq.1).trans (le_max_left _ _)⟩


include hr hfull in
/-- The exact scaling bounds use only the exponent interval on the original
support. They also hold at infinite modular mass. -/
theorem booleanNakanoModular_scale_bounds_on_support (f : S) {a b t : ℝ} (ht : 0 < t)
    (hsupport : booleanScalarSupport cSup hcSup f ≤
      (booleanScalarEvaluation cSup hcSup p).value (Icc a b) measurableSet_Icc) :
    ENNReal.ofReal (min (t ^ a) (t ^ b)) * Θ f p ≤ Θ (scale t f) p ∧
      Θ (scale t f) p ≤ ENNReal.ofReal (max (t ^ a) (t ^ b)) * Θ f p := by
  have h₁ : Icc r s ⊆ Ici 1 := fun q hq => interval_one_le hr ⟨q, hq⟩
  have hAE := ae_mem_of_support_le_exponentEvent cSup hcSup m f p measurableSet_Icc hfull
    measurableSet_Icc hsupport
  rw [booleanNakanoModular_smul_eq_lintegral cSup hcSup m f p measurableSet_Icc h₁ hfull ht,
    ← booleanExponentDistribution_univ cSup hcSup m f p measurableSet_Icc h₁ hfull, ← lintegral_one,
    ← lintegral_const_mul _ measurable_const, ← lintegral_const_mul _ measurable_const]
  constructor <;> apply lintegral_mono_ae <;> filter_upwards [hAE] with q hq
  · simpa only [mul_one] using ENNReal.ofReal_le_ofReal (rpow_mem_bounds ht hq).1
  · simpa only [mul_one] using ENNReal.ofReal_le_ofReal (rpow_mem_bounds ht hq).2

include hr hfull in
/-- The global exponent interval gives the two exact modular bounds. -/
theorem booleanNakanoModular_scale_bounds (f : S) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (min (t ^ r) (t ^ s)) * Θ f p ≤ Θ (scale t f) p ∧
      Θ (scale t f) p ≤ ENNReal.ofReal (max (t ^ r) (t ^ s)) * Θ f p :=
  booleanNakanoModular_scale_bounds_on_support cSup hcSup m p hr hfull f ht
    (a := r) (b := s) (by rw [hfull]; exact le_top)

include hr hfull in
theorem booleanNakanoModular_smul_lt_top (f : S) (hf : Θ f p < ∞) {t : ℝ} (ht : 0 < t) :
    Θ (scale t f) p < ∞ :=
  (booleanNakanoModular_scale_bounds cSup hcSup m p hr hfull f ht).2.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)


include hr hfull in
/-- The real modular satisfies the exact power bounds from the exponent
interval on the vector's original support. -/
theorem booleanNakanoModular_toReal_scale_bounds_on_support (f : S) (hf : Θ f p < ∞)
    {a b t : ℝ} (ht : 0 < t)
    (hsupport : booleanScalarSupport cSup hcSup f ≤
      (booleanScalarEvaluation cSup hcSup p).value (Icc a b) measurableSet_Icc) :
    min (t ^ a) (t ^ b) * (Θ f p).toReal ≤ (Θ (scale t f) p).toReal ∧
      (Θ (scale t f) p).toReal ≤ max (t ^ a) (t ^ b) * (Θ f p).toReal := by
  have h := booleanNakanoModular_scale_bounds_on_support cSup hcSup m p hr hfull f ht hsupport
  have hscaled := booleanNakanoModular_smul_lt_top cSup hcSup m p hr hfull f hf ht
  have hlo : 0 ≤ min (t ^ a) (t ^ b) := le_min (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg ht.le _)
  have hhi : 0 ≤ max (t ^ a) (t ^ b) := hlo.trans ((min_le_left _ _).trans (le_max_left _ _))
  constructor
  · simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hlo] using ENNReal.toReal_mono hscaled.ne h.1
  · simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hhi] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.ne) h.2

include hr hfull in
/-- The real modular on scalings of a finite scalar satisfies the global
power bounds. -/
theorem booleanNakanoModular_toReal_scale_bounds (f : S) (hf : Θ f p < ∞) {t : ℝ} (ht : 0 < t) :
    min (t ^ r) (t ^ s) * (Θ f p).toReal ≤ (Θ (scale t f) p).toReal ∧
      (Θ (scale t f) p).toReal ≤ max (t ^ r) (t ^ s) * (Θ f p).toReal :=
  booleanNakanoModular_toReal_scale_bounds_on_support cSup hcSup m p hr hfull f hf ht
    (a := r) (b := s) (by rw [hfull]; exact le_top)

private def realScaleModular (f : S) (t : ℝ) : ℝ := (Θ (scale t f) p).toReal

local notation "F" => realScaleModular cSup hcSup m p

include hr hfull in
/-- Applying the scaling bounds at `t/u` squeezes the modular to its value at `u`. -/
theorem continuousOn_booleanNakanoModular_scale (f : S) (hf : Θ f p < ∞) :
    ContinuousOn (F f) (Ioi 0) := by
  intro u hu
  have hu' : 0 < u := hu
  have hfu := booleanNakanoModular_smul_lt_top cSup hcSup m p hr hfull f hf hu'
  have hdiv : ContinuousAt (fun t : ℝ => t / u) u := continuousAt_id.div_const u
  have hpow (q : ℝ) : ContinuousAt (fun t : ℝ => (t / u) ^ q) u :=
    (Real.continuousAt_rpow_const (u / u) q (Or.inl (div_ne_zero hu'.ne' hu'.ne'))).comp
      (f := fun t : ℝ => t / u)
      hdiv
  have hlo : Tendsto (fun t : ℝ => min ((t / u) ^ r) ((t / u) ^ s) * (F f) u) (𝓝 u) (𝓝 ((F f) u)) := by
    simpa only [div_self hu'.ne', Real.one_rpow, min_self, one_mul] using
      ((hpow r).min (hpow s)).mul (continuousAt_const (y := (F f) u))
  have hhi : Tendsto (fun t : ℝ => max ((t / u) ^ r) ((t / u) ^ s) * (F f) u) (𝓝 u) (𝓝 ((F f) u)) := by
    simpa only [div_self hu'.ne', Real.one_rpow, max_self, one_mul] using
      ((hpow r).max (hpow s)).mul (continuousAt_const (y := (F f) u))
  have hn : ∀ᶠ t in 𝓝 u, 0 < t := eventually_gt_nhds hu'
  have hcomp (t : ℝ) (ht : 0 < t) := booleanNakanoModular_toReal_scale_bounds cSup hcSup m p hr hfull
    (scale u f) hfu (div_pos ht hu')
  have hscale (t : ℝ) : scale (t / u) (scale u f) = scale t f := by
    rw [booleanScalarSmul_mul, div_mul_cancel₀ _ hu'.ne']
  apply ContinuousAt.continuousWithinAt
  exact hlo.squeeze' hhi (hn.mono fun t ht => by simpa only [realScaleModular, hscale t] using (hcomp t ht).1)
    (hn.mono fun t ht => by simpa only [realScaleModular, hscale t] using (hcomp t ht).2)

include hr hrs hfull in
/-- The real modular of a nonzero finite scalar is strictly increasing in the positive scale. -/
theorem strictMonoOn_booleanNakanoModular_scale (f : S) (hf : Θ f p < ∞) (hne : f ≠ zeroScalar) :
    StrictMonoOn (F f) (Ioi 0) := by
  intro u hu t ht hut
  have hu' : 0 < u := hu
  have hM := ENNReal.toReal_pos (fun hz => hne ((booleanNakanoModular_eq_zero_iff
    cSup hcSup m p hr hfull f).mp hz)) hf.ne
  have hfu := booleanNakanoModular_smul_lt_top cSup hcSup m p hr hfull f hf hu'
  have hpos : 0 < (F f) u := by
    refine (mul_pos (lt_min (Real.rpow_pos_of_pos hu' r) (Real.rpow_pos_of_pos hu' s)) hM).trans_le ?_
    exact (booleanNakanoModular_toReal_scale_bounds cSup hcSup m p hr hfull f hf hu').1
  have hratio : 1 < t / u := (lt_div_iff₀ hu').mpr (by rwa [one_mul])
  have hlow : t / u ≤ min ((t / u) ^ r) ((t / u) ^ s) :=
    le_min (Real.self_le_rpow_of_one_le hratio.le hr) (Real.self_le_rpow_of_one_le hratio.le (hr.trans hrs))
  have h := (booleanNakanoModular_toReal_scale_bounds cSup hcSup m p hr hfull (scale u f) hfu
    (zero_lt_one.trans hratio)).1
  rw [booleanScalarSmul_mul, div_mul_cancel₀ _ hu'.ne'] at h
  exact (lt_mul_of_one_lt_left hpos hratio).trans_le
    ((mul_le_mul_of_nonneg_right hlow hpos.le).trans h)

include hr hrs hfull in
private theorem exists_booleanNakanoModular_scale_eq_one (f : S) (hf : Θ f p < ∞) (hne : f ≠ zeroScalar) :
    ∃ t > 0, (F f) t = 1 := by
  let M := (Θ f p).toReal
  have hM : 0 < M := ENNReal.toReal_pos (fun hz => hne ((booleanNakanoModular_eq_zero_iff
    cSup hcSup m p hr hfull f).mp hz)) hf.ne
  let a := (1 + M)⁻¹
  let b := 1 + M⁻¹
  have ha : 0 < a := inv_pos.mpr (by positivity)
  have hb : 0 < b := by dsimp [b]; positivity
  have ha₁ : a ≤ 1 := (inv_le_one₀ (by positivity)).mpr (by linarith)
  have hb₁ : 1 ≤ b := by dsimp [b]; linarith [inv_pos.mpr hM]
  have hfa : (F f) a ≤ 1 := by
    have hmax : max (a ^ r) (a ^ s) ≤ a := max_le
      (Real.rpow_le_self_of_le_one ha.le ha₁ hr) (Real.rpow_le_self_of_le_one ha.le ha₁ (hr.trans hrs))
    refine ((booleanNakanoModular_toReal_scale_bounds cSup hcSup m p hr hfull f hf ha).2.trans
      (mul_le_mul_of_nonneg_right hmax hM.le)).trans ?_
    calc
      a * M ≤ a * (1 + M) := mul_le_mul_of_nonneg_left (by linarith) ha.le
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hfb : 1 ≤ (F f) b := by
    have hmin : b ≤ min (b ^ r) (b ^ s) := le_min (Real.self_le_rpow_of_one_le hb₁ hr)
      (Real.self_le_rpow_of_one_le hb₁ (hr.trans hrs))
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right hmin hM.le).trans
      (booleanNakanoModular_toReal_scale_bounds cSup hcSup m p hr hfull f hf hb).1)
    calc
      1 = M⁻¹ * M := (inv_mul_cancel₀ hM.ne').symm
      _ ≤ b * M := mul_le_mul_of_nonneg_right (by dsimp [b]; linarith) hM.le
  have hsubset : Icc a b ⊆ Ioi 0 := fun _ hx => ha.trans_le hx.1
  obtain ⟨t, ht, hval⟩ := intermediate_value_Icc (ha₁.trans hb₁)
    ((continuousOn_booleanNakanoModular_scale cSup hcSup m p hr hfull f hf).mono hsubset) ⟨hfa, hfb⟩
  exact ⟨t, hsubset ht, hval⟩

include hr hrs hfull in
private theorem exists_booleanNakano_admissibleScales_eq_Ici (f : S) (hf : Θ f p < ∞) (hne : f ≠ zeroScalar) :
    ∃ d > 0, Θ (scale d⁻¹ f) p = 1 ∧
      {t : ℝ | 0 < t ∧ Θ (scale t⁻¹ f) p ≤ 1} = Ici d := by
  obtain ⟨u, hu, hunit⟩ := exists_booleanNakanoModular_scale_eq_one cSup hcSup m p hr hrs hfull f hf hne
  have hfu := booleanNakanoModular_smul_lt_top cSup hcSup m p hr hfull f hf hu
  have hu₁ : Θ (scale u f) p = 1 :=
    (ENNReal.toReal_eq_toReal_iff' hfu.ne ENNReal.one_ne_top).mp (by simpa [realScaleModular] using hunit)
  refine ⟨u⁻¹, inv_pos.mpr hu, by simpa only [inv_inv] using hu₁, ?_⟩
  ext t
  constructor
  · rintro ⟨ht, htmod⟩
    have hle : t⁻¹ ≤ u := by
      apply le_of_not_gt
      intro hlt
      have hstrict := strictMonoOn_booleanNakanoModular_scale cSup hcSup m p hr hrs hfull f hf hne
        (show u ∈ Ioi 0 from hu) (show t⁻¹ ∈ Ioi 0 from inv_pos.mpr ht) hlt
      rw [hunit] at hstrict
      exact hstrict.not_ge (by simpa only [realScaleModular, ENNReal.toReal_one] using
        (ENNReal.toReal_mono ENNReal.one_ne_top htmod))
    simpa only [mem_Ici, inv_inv] using (inv_le_inv₀ hu (inv_pos.mpr ht)).mpr hle
  · intro ht
    have ht' : 0 < t := (inv_pos.mpr hu).trans_le ht
    have htu : t⁻¹ ≤ u := by
      simpa only [inv_inv] using (inv_le_inv₀ ht' (inv_pos.mpr hu)).mpr ht
    have hmono := (strictMonoOn_booleanNakanoModular_scale cSup hcSup m p hr hrs hfull f hf hne).monotoneOn
    refine ⟨ht', (ENNReal.toReal_le_toReal (booleanNakanoModular_smul_lt_top
      cSup hcSup m p hr hfull f hf (inv_pos.mpr ht')).ne ENNReal.one_ne_top).mp ?_⟩
    have hreal := hmono (show t⁻¹ ∈ Ioi 0 from inv_pos.mpr ht') hu htu
    rw [hunit] at hreal
    simpa only [realScaleModular, ENNReal.toReal_one] using hreal

theorem booleanNakanoLuxemburgGauge_zero : gauge zeroScalar p = 0 := by
  unfold booleanNakanoLuxemburgGauge
  have hset : {t : ℝ | 0 < t ∧ Θ (scale t⁻¹ zeroScalar) p ≤ 1} = Ioi 0 := by
    ext t
    simp [booleanScalarSmul_const]
  rw [hset, csInf_Ioi]

include hr hrs hfull in
/-- The infimum of admissible scales is itself admissible and normalizes each nonzero finite scalar. -/
theorem booleanNakanoLuxemburgGauge_normalizes (f : S) (hf : Θ f p < ∞) (hne : f ≠ zeroScalar) :
    0 < gauge f p ∧ Θ (scale (gauge f p)⁻¹ f) p = 1 := by
  obtain ⟨d, hd, hunit, hset⟩ := exists_booleanNakano_admissibleScales_eq_Ici cSup hcSup m p hr hrs hfull f hf hne
  unfold booleanNakanoLuxemburgGauge
  rw [hset, csInf_Ici]
  exact ⟨hd, hunit⟩

include hr hrs hfull in
/-- A positive scale is admissible precisely when it is at least the Luxemburg gauge. -/
theorem booleanNakanoLuxemburgGauge_le_iff (f : S) (hf : Θ f p < ∞) {t : ℝ} (ht : 0 < t) :
    gauge f p ≤ t ↔ Θ (scale t⁻¹ f) p ≤ 1 := by
  by_cases hz : f = zeroScalar
  · rw [hz, booleanNakanoLuxemburgGauge_zero, booleanScalarSmul_const, mul_zero, booleanNakanoModular_zero]
    exact iff_of_true ht.le (by simp)
  · obtain ⟨d, _, _, hset⟩ := exists_booleanNakano_admissibleScales_eq_Ici cSup hcSup m p hr hrs hfull f hf hz
    unfold booleanNakanoLuxemburgGauge
    rw [hset, csInf_Ici]
    have htmem : t ∈ {v : ℝ | 0 < v ∧ Θ (scale v⁻¹ f) p ≤ 1} ↔ t ∈ Ici d := by rw [hset]
    simpa only [mem_setOf_eq, ht, true_and, mem_Ici] using htmem.symm

include hr hrs hfull in
theorem booleanNakanoLuxemburgGauge_unitBall (f : S) (hf : Θ f p < ∞) :
    gauge f p ≤ 1 ↔ Θ f p ≤ 1 := by
  simpa only [inv_one, booleanScalarSmul_one] using
    booleanNakanoLuxemburgGauge_le_iff cSup hcSup m p hr hrs hfull f hf zero_lt_one

include hr hrs hfull in
/-- The finite cut modular satisfies the manuscript's sharp min/max bounds in terms of its gauge. -/
theorem booleanNakanoLuxemburgGauge_modular_bounds (f : S) (hf : Θ f p < ∞) :
    ENNReal.ofReal (min ((gauge f p) ^ r) ((gauge f p) ^ s)) ≤ Θ f p ∧
      Θ f p ≤ ENNReal.ofReal (max ((gauge f p) ^ r) ((gauge f p) ^ s)) := by
  by_cases hz : f = zeroScalar
  · rw [hz, booleanNakanoLuxemburgGauge_zero, booleanNakanoModular_zero, Real.zero_rpow (by linarith : r ≠ 0),
      Real.zero_rpow (by linarith : s ≠ 0)]
    simp
  · obtain ⟨hpos, hunit⟩ := booleanNakanoLuxemburgGauge_normalizes cSup hcSup m p hr hrs hfull f hf hz
    have hscale := booleanNakanoModular_scale_bounds cSup hcSup m p hr hfull (scale (gauge f p)⁻¹ f) hpos
    rw [booleanScalarSmul_mul, mul_inv_cancel₀ hpos.ne', booleanScalarSmul_one, hunit, mul_one, mul_one] at hscale
    exact hscale

include hr hrs hfull in
theorem booleanNakanoLuxemburgGauge_nonneg (f : S) (hf : Θ f p < ∞) : 0 ≤ gauge f p := by
  by_cases hz : f = zeroScalar
  · rw [hz, booleanNakanoLuxemburgGauge_zero]
  · exact (booleanNakanoLuxemburgGauge_normalizes cSup hcSup m p hr hrs hfull f hf hz).1.le

include hr hrs hfull in
theorem booleanNakanoLuxemburgGauge_eq_zero_iff (f : S) (hf : Θ f p < ∞) :
    gauge f p = 0 ↔ f = zeroScalar := by
  refine ⟨fun hg => ?_, fun hz => hz.symm ▸ booleanNakanoLuxemburgGauge_zero cSup hcSup m p⟩
  by_contra hz
  exact (booleanNakanoLuxemburgGauge_normalizes cSup hcSup m p hr hrs hfull f hf hz).1.ne' hg

include hr hfull in
theorem booleanNakanoModular_realSmul_lt_top (f : S) (hf : Θ f p < ∞) (t : ℝ) :
    Θ (scale t f) p < ∞ := by
  by_cases ht : t = 0
  · simp [ht, booleanScalarSmul_zero]
  rw [booleanNakanoModular_smul_abs]
  exact booleanNakanoModular_smul_lt_top cSup hcSup m p hr hfull f hf (abs_pos.mpr ht)

include hr hrs hfull in
private theorem booleanNakanoLuxemburgGauge_eq_of_scaled_modular_eq_one (f : S) (hf : Θ f p < ∞)
    {d : ℝ} (hd : 0 < d) (hone : Θ (scale d⁻¹ f) p = 1) : gauge f p = d := by
  have hne : f ≠ zeroScalar := by
    rintro rfl
    simp [booleanScalarSmul_const] at hone
  obtain ⟨hpos, hunit⟩ := booleanNakanoLuxemburgGauge_normalizes cSup hcSup m p hr hrs hfull f hf hne
  have he : (F f) (gauge f p)⁻¹ = (F f) d⁻¹ := by simp only [realScaleModular, hunit, hone]
  have hinv := (strictMonoOn_booleanNakanoModular_scale cSup hcSup m p hr hrs hfull f hf hne).injOn
    (show (gauge f p)⁻¹ ∈ Ioi 0 from inv_pos.mpr hpos) (show d⁻¹ ∈ Ioi 0 from inv_pos.mpr hd) he
  exact inv_injective hinv

include hr hrs hfull in
/-- The gauge is absolutely homogeneous for the original scalar operations. -/
theorem booleanNakanoLuxemburgGauge_smul (f : S) (hf : Θ f p < ∞) (t : ℝ) :
    gauge (scale t f) p = |t| * gauge f p := by
  by_cases ht : t = 0
  · simp [ht, booleanScalarSmul_zero, booleanNakanoLuxemburgGauge_zero]
  by_cases hz : f = zeroScalar
  · simp [hz, booleanScalarSmul_const, booleanNakanoLuxemburgGauge_zero]
  obtain ⟨hpos, hunit⟩ := booleanNakanoLuxemburgGauge_normalizes cSup hcSup m p hr hrs hfull f hf hz
  have htpos := abs_pos.mpr ht
  apply booleanNakanoLuxemburgGauge_eq_of_scaled_modular_eq_one cSup hcSup m p hr hrs hfull
    (scale t f) (booleanNakanoModular_realSmul_lt_top cSup hcSup m p hr hfull f hf t) (mul_pos htpos hpos)
  rw [booleanScalarSmul_mul, booleanNakanoModular_smul_abs, abs_mul, abs_of_pos (inv_pos.mpr (mul_pos htpos hpos))]
  have hcancel : (|t| * gauge f p)⁻¹ * |t| = (gauge f p)⁻¹ := by field_simp
  rwa [hcancel]

include hr hrs hfull in
private theorem booleanNakanoModular_inv_smul_add_le_one (f g : S) (hf : Θ f p < ∞) (hg : Θ g p < ∞)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hfa : gauge f p ≤ a) (hgb : gauge g p ≤ b) :
    Θ (scale (a + b)⁻¹ (booleanScalarAdd cSup hcSup f g)) p ≤ 1 := by
  have hfa' := (booleanNakanoLuxemburgGauge_le_iff cSup hcSup m p hr hrs hfull f hf ha).mp hfa
  have hgb' := (booleanNakanoLuxemburgGauge_le_iff cSup hcSup m p hr hrs hfull g hg hb).mp hgb
  have hab := add_pos ha hb
  have hc : 0 ≤ a / (a + b) := div_nonneg ha.le hab.le
  have hd : 0 ≤ b / (a + b) := div_nonneg hb.le hab.le
  have hsum : a / (a + b) + b / (a + b) = 1 := by rw [← add_div, div_self hab.ne']
  have hac : (a / (a + b)) * a⁻¹ = (a + b)⁻¹ := by field_simp
  have hbc : (b / (a + b)) * b⁻¹ = (a + b)⁻¹ := by field_simp
  have h := booleanNakanoModular_convex cSup hcSup m (scale a⁻¹ f) (scale b⁻¹ g) p hc hd hsum
  rw [booleanScalarSmul_mul, booleanScalarSmul_mul, hac, hbc, ← booleanScalarSmul_add] at h
  refine h.trans ?_
  calc
    _ ≤ ENNReal.ofReal (a / (a + b)) * 1 + ENNReal.ofReal (b / (a + b)) * 1 := by gcongr
    _ = 1 := by rw [mul_one, mul_one, ← ENNReal.ofReal_add hc hd, hsum, ENNReal.ofReal_one]

include hr hrs hfull in
theorem booleanNakanoModular_add_lt_top (f g : S) (hf : Θ f p < ∞) (hg : Θ g p < ∞) :
    Θ (booleanScalarAdd cSup hcSup f g) p < ∞ := by
  let a := gauge f p + 1
  let b := gauge g p + 1
  have ha : 0 < a := add_pos_of_nonneg_of_pos
    (booleanNakanoLuxemburgGauge_nonneg cSup hcSup m p hr hrs hfull f hf) one_pos
  have hb : 0 < b := add_pos_of_nonneg_of_pos
    (booleanNakanoLuxemburgGauge_nonneg cSup hcSup m p hr hrs hfull g hg) one_pos
  have hsmall := booleanNakanoModular_inv_smul_add_le_one cSup hcSup m p hr hrs hfull f g hf hg ha hb
    (le_add_of_nonneg_right zero_le_one) (le_add_of_nonneg_right zero_le_one)
  have hrescale := booleanNakanoModular_smul_lt_top cSup hcSup m p hr hfull
    (scale (a + b)⁻¹ (booleanScalarAdd cSup hcSup f g)) (hsmall.trans_lt ENNReal.one_lt_top) (add_pos ha hb)
  rwa [booleanScalarSmul_mul, mul_inv_cancel₀ (add_pos ha hb).ne', booleanScalarSmul_one] at hrescale

include hr hrs hfull in
/-- Convexity at two admissible scales gives the triangle inequality on the original algebra. -/
theorem booleanNakanoLuxemburgGauge_add_le (f g : S) (hf : Θ f p < ∞) (hg : Θ g p < ∞) :
    gauge (booleanScalarAdd cSup hcSup f g) p ≤ gauge f p + gauge g p := by
  by_contra h
  obtain ⟨d, hd, hlt⟩ := exists_between (lt_of_not_ge h)
  let e := (d - (gauge f p + gauge g p)) / 2
  have he : 0 < e := half_pos (sub_pos.mpr hd)
  let a := gauge f p + e
  let b := gauge g p + e
  have ha : 0 < a := add_pos_of_nonneg_of_pos
    (booleanNakanoLuxemburgGauge_nonneg cSup hcSup m p hr hrs hfull f hf) he
  have hb : 0 < b := add_pos_of_nonneg_of_pos
    (booleanNakanoLuxemburgGauge_nonneg cSup hcSup m p hr hrs hfull g hg) he
  have hab : a + b = d := by dsimp [a, b, e]; ring
  apply hlt.not_ge
  rw [← hab]
  apply (booleanNakanoLuxemburgGauge_le_iff cSup hcSup m p hr hrs hfull _
    (booleanNakanoModular_add_lt_top cSup hcSup m p hr hrs hfull f g hf hg) (add_pos ha hb)).mpr
  exact booleanNakanoModular_inv_smul_add_le_one cSup hcSup m p hr hrs hfull f g hf hg ha hb
    (le_add_of_nonneg_right he.le) (le_add_of_nonneg_right he.le)

include hr hrs hfull in
/-- Absolute-value domination between cut scalars gives the solid norm inequality. -/
theorem booleanNakanoLuxemburgGauge_mono_abs (f g : S) (hg : Θ g p < ∞)
    (hfg : booleanScalarAbs cSup hcSup f ≤ booleanScalarAbs cSup hcSup g) : gauge f p ≤ gauge g p := by
  have hf : Θ f p < ∞ := (booleanNakanoModular_mono_abs cSup hcSup m f g p hfg).trans_lt hg
  by_contra h
  obtain ⟨d, hdg, hdf⟩ := exists_between (lt_of_not_ge h)
  have hd := (booleanNakanoLuxemburgGauge_nonneg cSup hcSup m p hr hrs hfull g hg).trans_lt hdg
  apply hdf.not_ge
  apply (booleanNakanoLuxemburgGauge_le_iff cSup hcSup m p hr hrs hfull f hf hd).mpr
  refine (booleanNakanoModular_mono_abs cSup hcSup m _ _ p ?_).trans
    ((booleanNakanoLuxemburgGauge_le_iff cSup hcSup m p hr hrs hfull g hg hd).mp hdg.le)
  rw [booleanScalarAbs_smul, booleanScalarAbs_smul]
  exact booleanScalarSmul_mono cSup hcSup (abs_nonneg _) hfg

end

end NakanoLattices
