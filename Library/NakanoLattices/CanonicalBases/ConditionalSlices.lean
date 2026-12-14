import NakanoLattices.ParameterBands.PositiveGeneratorIsometry
import NakanoLattices.Conditioning.ConditionalQuantileAffine

/-! Conditional slices on the original Boolean measure algebra. -/

namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing GurarijBanachLattice MeasureTheory Set
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

universe u

variable {C : Type u} [CompleteBooleanAlgebra C]
  {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}

local notation "X" => BooleanNakanoSpace μ p
local notation "joins" => fun f : ℕ → _ => ⨆ n, f n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "σ" => fun v : X => booleanScalarSupport joins joinLUB v.scalar
local notation "Θ" => cutModular (m := μ) (p := p)
local notation "proj[" A "]" => eventProjection (parameterSupport A)
local notation "Q[" A "," a "]" =>
  booleanConditionalLowerQuantile (conditionalScaleSupportMeasure a)
    (conditionalScaleSupportMeasure_finite a) (supportRatioAlgebra A a)
    (supportRatioAlgebra_countablyClosed A a)

local instance conditionalSliceIdeal (e : C) : CompleteBooleanAlgebra (Iic e) :=
  principalIdealCompleteBooleanAlgebra e

/-- Compute a slice of the already projected vector using a covering anchor. -/
def conditionalSliceAtAnchor (A : Set X) (a u : X) (hu : σ u ≤ σ a)
    (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) : X :=
  rescaledQuantile a (supportRatioAlgebra A a) (supportRatioAlgebra_countablyClosed A a)
    (fun q => subset_booleanSigmaClosure (Or.inl (mem_range_self q))) u hu t ht₀ ht₁

theorem conditionalSliceAtAnchor_scalar (A : Set X) (a u : X) (hu : σ u ≤ σ a)
    (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    (conditionalSliceAtAnchor A a u hu t ht₀ ht₁).scalar =
      fromSupportScalar a (Q[A,a] (supportRatio a u) t ht₀ ht₁) := rfl

/-- Dividing the slice by the anchor on its support gives back the lower quantile. -/
theorem conditionalSliceAtAnchor_ratio (A : Set X) (a u : X) (hu : σ u ≤ σ a)
    (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    supportRatio a (conditionalSliceAtAnchor A a u hu t ht₀ ht₁) =
      Q[A,a] (supportRatio a u) t ht₀ ht₁ :=
  supportRatio_eq_of_scalar_eq_fromSupportScalar a _ _
    (conditionalSliceAtAnchor_scalar A a u hu t ht₀ ht₁)

theorem conditionalSliceAtAnchor_support_le (A : Set X) (a u : X) (hu : σ u ≤ σ a)
    (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    σ (conditionalSliceAtAnchor A a u hu t ht₀ ht₁) ≤ σ a := by
  change booleanScalarSupport joins joinLUB (conditionalSliceAtAnchor A a u hu t ht₀ ht₁).scalar ≤ σ a
  rw [conditionalSliceAtAnchor_scalar]
  rw [(fromSupportScalar_spec a (Q[A,a] (supportRatio a u) t ht₀ ht₁)).1]
  exact (booleanScalarSupport joins joinLUB (Q[A,a] (supportRatio a u) t ht₀ ht₁)).2

/-- The manuscript's modular estimate for the slice at any covering anchor. -/
theorem conditionalSliceAtAnchor_modular_le (A : Set X) (a u : X) (hu : σ u ≤ σ a)
    (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    Θ (conditionalSliceAtAnchor A a u hu t ht₀ ht₁) ≤
      ENNReal.ofReal ((min t (1 - t))⁻¹) * Θ u :=
  (rescaledQuantile_spec a (supportRatioAlgebra A a) (supportRatioAlgebra_countablyClosed A a)
    (fun q => subset_booleanSigmaClosure (Or.inl (mem_range_self q))) u hu t ht₀ ht₁).2.2.2.2

theorem conditionalSliceAtAnchor_zero (A : Set X) (a : X) (hu : σ (0 : X) ≤ σ a)
    (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    conditionalSliceAtAnchor A a 0 hu t ht₀ ht₁ = 0 := by
  have h := conditionalSliceAtAnchor_modular_le A a 0 hu t ht₀ ht₁
  have h₀ : Θ (0 : X) = 0 := by
    simp only [cutModular, scalar_zero, booleanNakanoModular_zero]
  rw [h₀, mul_zero] at h
  apply ext
  rw [scalar_zero]
  exact (booleanNakanoModular_eq_zero_iff joins joinLUB μ p.scalar p.one_le_lower p.full _).mp
    (le_bot_iff.mp h)

private theorem exists_sliceAnchor (A : Set X) (f : X) :
    ∃ a ∈ ClosedBanachSublattice.generated A, 0 ≤ a ∧ σ (proj[A] f) ≤ σ a ∧
      (proj[A] f ≠ 0 → a ≠ 0) := by
  obtain ⟨a, ha, ha₀, hcover, hne⟩ := exists_parameterCoveringAnchor A
    (fun _ : Unit => proj[A] f) (fun _ => by
      change booleanScalarSupport joins joinLUB (proj[A] f).scalar ≤ parameterSupport A
      rw [support_eventProjection]
      exact inf_le_left)
  exact ⟨a, ha, ha₀, (mem_principalBand_iff_support_le a (proj[A] f)).mp (hcover ()),
    fun hf => hne ⟨(), hf⟩⟩

/-- Definition 10.1 using a positive covering element of the closed generated
sublattice. The slice is zero when the band projection is zero. -/
def conditionalSlice (A : Set X) (f : X) (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) : X :=
  let a := (exists_sliceAnchor A f).choose
  conditionalSliceAtAnchor A a (proj[A] f)
    (exists_sliceAnchor A f).choose_spec.2.2.1 t ht₀ ht₁

theorem conditionalSlice_exists_generatedAnchor (A : Set X) (f : X)
    (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    ∃ a ∈ ClosedBanachSublattice.generated A, 0 ≤ a ∧
      ∃ hu : σ (proj[A] f) ≤ σ a, (proj[A] f ≠ 0 → a ≠ 0) ∧
        conditionalSlice A f t ht₀ ht₁ = conditionalSliceAtAnchor A a (proj[A] f) hu t ht₀ ht₁ := by
  let a := (exists_sliceAnchor A f).choose
  have ha := (exists_sliceAnchor A f).choose_spec
  exact ⟨a, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2, rfl⟩

theorem conditionalSlice_zero_projection (A : Set X) (f : X) (hf : proj[A] f = 0)
    (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    conditionalSlice A f t ht₀ ht₁ = 0 := by
  obtain ⟨a, _, _, hu, _, h⟩ := conditionalSlice_exists_generatedAnchor A f t ht₀ ht₁
  rw [h]
  generalize proj[A] f = u at hu hf ⊢
  subst u
  exact conditionalSliceAtAnchor_zero A a hu t ht₀ ht₁

theorem conditionalSlice_modular_le (A : Set X) (f : X)
    (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    Θ (conditionalSlice A f t ht₀ ht₁) ≤ ENNReal.ofReal ((min t (1 - t))⁻¹) * Θ (proj[A] f) := by
  obtain ⟨a, _, _, hu, _, h⟩ := conditionalSlice_exists_generatedAnchor A f t ht₀ ht₁
  rw [h]
  exact conditionalSliceAtAnchor_modular_le A a _ hu t ht₀ ht₁

private theorem lowerQuantile_smul {D : Type u} [CompleteBooleanAlgebra D]
    (ν : BooleanSigmaMeasureData D (fun f : ℕ → D => ⨆ n, f n))
    (hν : ν.mass ⊤ ≠ ∞) (H : BooleanSubalgebra D)
    (hH : IsCountableSupClosed joins H) (z : IntrinsicRationalScalar D ⊥ ⊤)
    {c : ℝ} (hc : 0 < c) (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    booleanConditionalLowerQuantile ν hν H hH (booleanScalarSmul joins joinLUB c z) t ht₀ ht₁ =
      booleanScalarSmul joins joinLUB c (booleanConditionalLowerQuantile ν hν H hH z t ht₀ ht₁) := by
  have hcuts (x : ℝ) (q : ℚ) : (booleanScalarConst joins joinLUB x).cut q ∈ H := by
    rw [booleanScalarConst_cut]
    split <;> simp
  have hpos : (booleanScalarConst joins joinLUB c : IntrinsicRationalScalar D ⊥ ⊤).cut 0 = ⊤ := by
    simp only [booleanScalarConst_cut, Rat.cast_zero, if_pos hc]
  have hform (f : IntrinsicRationalScalar D ⊥ ⊤) :
      booleanScalarAdd joins joinLUB (booleanScalarMul joins joinLUB
        (booleanScalarConst joins joinLUB c) f) (booleanScalarConst joins joinLUB 0) =
          booleanScalarSmul joins joinLUB c f := by
    let β := booleanScalarEvaluation joins joinLUB f
    have hf : (coordinateScalar β joinLUB id measurable_id).toRational = f :=
      IntrinsicRationalScalar.ext (booleanScalarEvaluation_cut joins joinLUB f)
    rw [← hf, booleanScalarConst_coordinate joins joinLUB β c,
      booleanScalarConst_coordinate joins joinLUB β 0, booleanScalarMul_coordinate,
      booleanScalarAdd_coordinate, booleanScalarSmul_coordinate]
    apply IntrinsicRationalScalar.ext
    intro q
    simp only [IntrinsicRealScalar.toRational, coordinateScalar, add_zero]
  have h := booleanConditionalLowerQuantile_affine ν hν H hH z
    (booleanScalarConst joins joinLUB c) (booleanScalarConst joins joinLUB 0)
    (hcuts c) (hcuts 0) hpos t ht₀ ht₁
  simpa only [hform] using h

theorem conditionalSliceAtAnchor_smul (A : Set X) (a u : X) (hu : σ u ≤ σ a)
    {c : ℝ} (hc : 0 < c) (hcu : σ (c • u) ≤ σ a) (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    conditionalSliceAtAnchor A a (c • u) hcu t ht₀ ht₁ =
      c • conditionalSliceAtAnchor A a u hu t ht₀ ht₁ := by
  let v := conditionalSliceAtAnchor A a u hu t ht₀ ht₁
  let w := conditionalSliceAtAnchor A a (c • u) hcu t ht₀ ht₁
  have hv : σ (c • v) ≤ σ a := by
    change booleanScalarSupport joins joinLUB (c • v).scalar ≤ σ a
    rw [scalar_smul, booleanScalarSupport_smul_of_ne_zero _ _ hc.ne']
    exact conditionalSliceAtAnchor_support_le A a u hu t ht₀ ht₁
  have hw : σ w ≤ σ a := conditionalSliceAtAnchor_support_le A a (c • u) hcu t ht₀ ht₁
  have hratio : supportRatio a w = supportRatio a (c • v) := by
    dsimp only [w, v]
    rw [conditionalSliceAtAnchor_ratio, supportRatio_smul, supportRatio_smul,
      conditionalSliceAtAnchor_ratio]
    exact lowerQuantile_smul _ _ _ _ _ hc t ht₀ ht₁
  have heq := principalProjection_eq_of_supportRatio_eq a w (c • v) hratio
  rwa [(eventProjection_eq_self_iff _ _).mpr hw, (eventProjection_eq_self_iff _ _).mpr hv] at heq

/-- Normalizing the projected vector and then scaling the slice by
`min(t, 1-t) ^ (1 / p.lower)` puts it in the unit ball. -/
theorem conditionalSliceAtAnchor_norm_le (A : Set X) (a u : X) (hu : σ u ≤ σ a)
    (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    ‖conditionalSliceAtAnchor A a u hu t ht₀ ht₁‖ ≤
      (min t (1 - t)) ^ (-1 / p.lower) * ‖u‖ := by
  by_cases hu₀ : u = 0
  · subst u
    simp [conditionalSliceAtAnchor_zero]
  let m := min t (1 - t)
  have hm : 0 < m := lt_min ht₀ (sub_pos.mpr ht₁)
  have hm₁ : m ≤ 1 := (min_le_left _ _).trans ht₁.le
  have hr : 0 < p.lower := zero_lt_one.trans_le p.one_le_lower
  let c := m ^ p.lower⁻¹
  have hc : 0 < c := Real.rpow_pos_of_pos hm _
  have hc₁ : c ≤ 1 := Real.rpow_le_one hm.le hm₁ (inv_nonneg.mpr hr.le)
  have hmcr : c ^ p.lower = m := Real.rpow_inv_rpow hm.le hr.ne'
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu₀
  let u' := ‖u‖⁻¹ • u
  have hu' : σ u' ≤ σ a := by
    change booleanScalarSupport joins joinLUB (‖u‖⁻¹ • u).scalar ≤ σ a
    rw [scalar_smul, booleanScalarSupport_smul_of_ne_zero _ _ (inv_ne_zero hn.ne')]
    exact hu
  have hunit : Θ u' = 1 := by
    change booleanNakanoModular joins joinLUB μ (‖u‖⁻¹ • u).scalar p.scalar = 1
    rw [scalar_smul, norm_eq_gauge]
    apply (booleanNakanoLuxemburgGauge_normalizes joins joinLUB μ p.scalar
      p.one_le_lower p.lower_le_upper p.full u.scalar u.finite_modular ?_).2
    intro he
    exact hu₀ (ext he)
  let v := conditionalSliceAtAnchor A a u' hu' t ht₀ ht₁
  have hv : Θ v ≤ ENNReal.ofReal (m⁻¹) := by
    have hb := conditionalSliceAtAnchor_modular_le A a u' hu' t ht₀ ht₁
    rwa [hunit, mul_one] at hb
  have hscaled : Θ (c • v) ≤ ENNReal.ofReal m * Θ v := by
    have h := (booleanNakanoModular_scale_bounds joins joinLUB μ p.scalar
      p.one_le_lower p.full v.scalar hc).2
    rw [max_eq_left (Real.rpow_le_rpow_of_exponent_ge hc hc₁ p.lower_le_upper), hmcr] at h
    simpa only [cutModular, scalar_smul] using h
  have hb : ‖c • v‖ ≤ 1 := (norm_le_one_iff_modular_le_one _).mpr (calc
    Θ (c • v) ≤ ENNReal.ofReal m * Θ v := hscaled
    _ ≤ ENNReal.ofReal m * ENNReal.ofReal (m⁻¹) := mul_le_mul_right hv _
    _ = 1 := by rw [← ENNReal.ofReal_mul hm.le, mul_inv_cancel₀ hm.ne', ENNReal.ofReal_one])
  have he : v = ‖u‖⁻¹ • conditionalSliceAtAnchor A a u hu t ht₀ ht₁ :=
    conditionalSliceAtAnchor_smul A a u hu (inv_pos.mpr hn) hu' t ht₀ ht₁
  rw [he, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hc, abs_of_pos (inv_pos.mpr hn), ← mul_assoc] at hb
  have hle : ‖conditionalSliceAtAnchor A a u hu t ht₀ ht₁‖ ≤ 1 / (c * ‖u‖⁻¹) :=
    (le_div_iff₀ (mul_pos hc (inv_pos.mpr hn))).2
      (by rwa [mul_comm ‖conditionalSliceAtAnchor A a u hu t ht₀ ht₁‖])
  rw [one_div, mul_inv_rev, inv_inv, show c⁻¹ = m ^ (-1 / p.lower) by
    rw [show -1 / p.lower = -(p.lower⁻¹) by simp [div_eq_mul_inv], Real.rpow_neg hm.le]] at hle
  simpa only [mul_comm ‖u‖] using hle

theorem conditionalSlice_norm_le (A : Set X) (f : X)
    (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    ‖conditionalSlice A f t ht₀ ht₁‖ ≤
      (min t (1 - t)) ^ (-1 / p.lower) * ‖proj[A] f‖ := by
  obtain ⟨a, _, _, hu, _, h⟩ := conditionalSlice_exists_generatedAnchor A f t ht₀ ht₁
  rw [h]
  exact conditionalSliceAtAnchor_norm_le A a _ hu t ht₀ ht₁

end
end NakanoLattices.BooleanNakanoSpace
