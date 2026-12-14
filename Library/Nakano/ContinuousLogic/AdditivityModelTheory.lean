import Nakano.ContinuousLogic.MonotonicityModelTheory
import Nakano.ContinuousLogic.OrliczTheory

/-!
# Canonical satisfaction of scheduled disjoint additivity

This file uses the analysis-level exact modular additivity theorem for
disjoint finite-modular functions, constructs an explicit two-vector
disjointification with exact norm displacement, derives a quantitative
modular-defect estimate, and proves the manuscript's scheduled `(OL4)`
clauses in the canonical many-ball model.
-/

open scoped ENNReal NNReal
open MeasureTheory

namespace Nakano.Analysis

noncomputable section

variable {Ω : Type*}

def signedResidualReal (a h : ℝ) : ℝ :=
  (a⁺ - h)⁺ - (a⁻ - h)⁺

theorem abs_signedResidualReal {a h : ℝ} (hh0 : 0 ≤ h) (hha : h ≤ |a|) :
    |signedResidualReal a h| = |a| - h := by
  by_cases ha : 0 ≤ a
  · have hres : 0 ≤ a - h := sub_nonneg.mpr (by
      simpa [abs_of_nonneg ha] using hha)
    simp [signedResidualReal, posPart, negPart, ha,
      max_eq_left hres, max_eq_right (neg_nonpos.mpr hh0),
      abs_of_nonneg hres]
    exact (abs_of_nonneg ha).symm
  · have ha' : a < 0 := lt_of_not_ge ha
    have hneg : 0 ≤ -a := neg_nonneg.mpr ha'.le
    have hhneg : h ≤ -a := by simpa [abs_of_neg ha'] using hha
    have hres : 0 ≤ -a - h := sub_nonneg.mpr hhneg
    simp [signedResidualReal, posPart, negPart, ha'.le, abs_of_neg ha',
      max_eq_left hres, max_eq_right (neg_nonpos.mpr hh0)]
    rw [abs_of_nonpos (by linarith)]
    ring

theorem abs_sub_signedResidualReal {a h : ℝ} (hh0 : 0 ≤ h) (hha : h ≤ |a|) :
    |a - signedResidualReal a h| = h := by
  by_cases ha : 0 ≤ a
  · have hres : 0 ≤ a - h := sub_nonneg.mpr (by
      simpa [abs_of_nonneg ha] using hha)
    simp [signedResidualReal, posPart, negPart, ha,
      max_eq_left hres, max_eq_right (neg_nonpos.mpr hh0),
      abs_of_nonneg hh0]
  · have ha' : a < 0 := lt_of_not_ge ha
    have hneg : 0 ≤ -a := neg_nonneg.mpr ha'.le
    have hhneg : h ≤ -a := by simpa [abs_of_neg ha'] using hha
    have hres : 0 ≤ -a - h := sub_nonneg.mpr hhneg
    simp [signedResidualReal, posPart, negPart, ha'.le, hneg,
      max_eq_left hres, max_eq_right (neg_nonpos.mpr hh0),
      abs_of_nonneg hh0]

theorem min_abs_signedResidualReal_eq_zero (a b : ℝ) :
    let h := min |a| |b|
    min |signedResidualReal a h| |signedResidualReal b h| = 0 := by
  dsimp
  have hh0 : 0 ≤ min |a| |b| := le_min (abs_nonneg _) (abs_nonneg _)
  rw [abs_signedResidualReal hh0 (min_le_left _ _),
    abs_signedResidualReal hh0 (min_le_right _ _)]
  rcases le_total |a| |b| with hab | hba
  · simp [min_eq_left hab, sub_nonneg.mpr hab]
  · simp [min_eq_right hba, sub_nonneg.mpr hba]

end

end Nakano.Analysis

namespace Nakano.Analysis.Exponent

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Remove a nonnegative magnitude `h` from both the positive and negative
parts of `f`, preserving the sign of the surviving part. -/
def signedResidual (p : Exponent Ω) (μ : Measure Ω)
    (f h : p.Space μ) : p.Space μ :=
  (((f ⊔ 0) - h) ⊔ 0) - (((-f ⊔ 0) - h) ⊔ 0)

theorem signedResidual_coe_ae (p : Exponent Ω) (μ : Measure Ω)
    (f h : p.Space μ) :
    (((p.signedResidual μ f h : p.Space μ) : Ω →ₘ[μ] ℝ) : Ω → ℝ) =ᵐ[μ]
      fun omega ↦ Nakano.Analysis.signedResidualReal (f.1 omega) (h.1 omega) := by
  change ((((((f.1 ⊔ 0) - h.1) ⊔ 0) -
    (((-f.1 ⊔ 0) - h.1) ⊔ 0) : Ω →ₘ[μ] ℝ)) : Ω → ℝ) =ᵐ[μ] _
  filter_upwards [AEEqFun.coeFn_sub (((f.1 ⊔ 0) - h.1) ⊔ 0)
      (((-f.1 ⊔ 0) - h.1) ⊔ 0),
    AEEqFun.coeFn_sup ((f.1 ⊔ 0) - h.1) 0,
    AEEqFun.coeFn_sup ((-f.1 ⊔ 0) - h.1) 0,
    AEEqFun.coeFn_sub (f.1 ⊔ 0) h.1,
    AEEqFun.coeFn_sub (-f.1 ⊔ 0) h.1,
    AEEqFun.coeFn_sup f.1 0, AEEqFun.coeFn_sup (-f.1) 0,
    AEEqFun.coeFn_neg f.1, (AEEqFun.coeFn_zero :
      ((0 : Ω →ₘ[μ] ℝ) : Ω → ℝ) =ᵐ[μ] 0)] with
      omega houter hleft hright hleftSub hrightSub hfp hfn hneg hzero
  rw [houter, Pi.sub_apply, hleft, hright, hleftSub, hrightSub,
    Pi.sub_apply, Pi.sub_apply, hfp, hfn, hneg, Pi.neg_apply, hzero]
  rfl

theorem abs_signedResidual (p : Exponent Ω) (μ : Measure Ω)
    (f h : p.Space μ) (hh0 : 0 ≤ h) (hhf : h ≤ |f|) :
    |p.signedResidual μ f h| = |f| - h := by
  apply Subtype.ext
  change |(p.signedResidual μ f h).1| = |f.1| - h.1
  apply AEEqFun.ext
  have hh0ae := AEEqFun.coeFn_le.mpr (show (0 : p.Space μ).1 ≤ h.1 from hh0)
  have hhf' : h.1 ≤ |f.1| := by simpa only [Space.coe_abs] using hhf
  have hhfae := AEEqFun.coeFn_le.mpr hhf'
  filter_upwards [p.signedResidual_coe_ae μ f h,
    AEEqFun.coeFn_abs (p.signedResidual μ f h).1,
    AEEqFun.coeFn_sub |f.1| h.1,
    AEEqFun.coeFn_abs f.1, hh0ae, hhfae,
    (AEEqFun.coeFn_zero : (((0 : p.Space μ).1 : Ω →ₘ[μ] ℝ) : Ω → ℝ) =ᵐ[μ] 0)] with
      omega hres habs hsub hfabs hh0omega hhfomega hzero
  rw [habs, hres, hsub, Pi.sub_apply, hfabs]
  apply Nakano.Analysis.abs_signedResidualReal
  · simpa [hzero] using hh0omega
  · simpa [hfabs] using hhfomega

theorem abs_sub_signedResidual (p : Exponent Ω) (μ : Measure Ω)
    (f h : p.Space μ) (hh0 : 0 ≤ h) (hhf : h ≤ |f|) :
    |f - p.signedResidual μ f h| = h := by
  apply Subtype.ext
  change |f.1 - (p.signedResidual μ f h).1| = h.1
  apply AEEqFun.ext
  have hh0ae := AEEqFun.coeFn_le.mpr (show (0 : p.Space μ).1 ≤ h.1 from hh0)
  have hhf' : h.1 ≤ |f.1| := by simpa only [Space.coe_abs] using hhf
  have hhfae := AEEqFun.coeFn_le.mpr hhf'
  filter_upwards [p.signedResidual_coe_ae μ f h,
    AEEqFun.coeFn_abs (f.1 - (p.signedResidual μ f h).1),
    AEEqFun.coeFn_sub f.1 (p.signedResidual μ f h).1,
    AEEqFun.coeFn_abs f.1, hh0ae, hhfae,
    (AEEqFun.coeFn_zero : (((0 : p.Space μ).1 : Ω →ₘ[μ] ℝ) : Ω → ℝ) =ᵐ[μ] 0)] with
      omega hres habs hsub hfabs hh0omega hhfomega hzero
  rw [habs, hsub, Pi.sub_apply, hres]
  apply Nakano.Analysis.abs_sub_signedResidualReal
  · simpa [hzero] using hh0omega
  · simpa [hfabs] using hhfomega

/-- Correct two vectors by removing their common absolute-value magnitude.
The corrected vectors are disjoint and each moves by exactly that magnitude. -/
def disjointResidualPair (p : Exponent Ω) (μ : Measure Ω)
    (f g : p.Space μ) : p.Space μ × p.Space μ :=
  let h := |f| ⊓ |g|
  (p.signedResidual μ f h, p.signedResidual μ g h)

theorem disjointResidualPair_abs_inf_eq_zero
    (p : Exponent Ω) (μ : Measure Ω) (f g : p.Space μ) :
    |(p.disjointResidualPair μ f g).1| ⊓
        |(p.disjointResidualPair μ f g).2| = 0 := by
  let h : p.Space μ := |f| ⊓ |g|
  have hh0 : 0 ≤ h := le_inf (abs_nonneg _) (abs_nonneg _)
  have hf := p.abs_signedResidual μ f h hh0 inf_le_left
  have hg := p.abs_signedResidual μ g h hh0 inf_le_right
  change |p.signedResidual μ f h| ⊓ |p.signedResidual μ g h| = 0
  rw [hf, hg]
  apply le_antisymm
  · have hleft : ((|f| - h) ⊓ (|g| - h)) + h ≤ |f| := by
      calc
        ((|f| - h) ⊓ (|g| - h)) + h ≤ (|f| - h) + h :=
          add_le_add inf_le_left le_rfl
        _ = |f| := sub_add_cancel _ _
    have hright : ((|f| - h) ⊓ (|g| - h)) + h ≤ |g| := by
      calc
        ((|f| - h) ⊓ (|g| - h)) + h ≤ (|g| - h) + h :=
          add_le_add inf_le_right le_rfl
        _ = |g| := sub_add_cancel _ _
    have hsum : ((|f| - h) ⊓ (|g| - h)) + h ≤ h := le_inf hleft hright
    exact (add_le_add_iff_right h).mp (by simpa using hsum)
  · exact le_inf (sub_nonneg.mpr inf_le_left) (sub_nonneg.mpr inf_le_right)

theorem norm_sub_disjointResidualPair_left
    (p : Exponent Ω) (μ : Measure Ω) (f g : p.Space μ) :
    ‖f - (p.disjointResidualPair μ f g).1‖ = ‖|f| ⊓ |g|‖ := by
  let h : p.Space μ := |f| ⊓ |g|
  have hh0 : 0 ≤ h := le_inf (abs_nonneg _) (abs_nonneg _)
  change ‖f - p.signedResidual μ f h‖ = ‖h‖
  rw [← norm_abs_eq_norm (f - p.signedResidual μ f h),
    p.abs_sub_signedResidual μ f h hh0 inf_le_left]

theorem norm_sub_disjointResidualPair_right
    (p : Exponent Ω) (μ : Measure Ω) (f g : p.Space μ) :
    ‖g - (p.disjointResidualPair μ f g).2‖ = ‖|f| ⊓ |g|‖ := by
  let h : p.Space μ := |f| ⊓ |g|
  have hh0 : 0 ≤ h := le_inf (abs_nonneg _) (abs_nonneg _)
  change ‖g - p.signedResidual μ g h‖ = ‖h‖
  rw [← norm_abs_eq_norm (g - p.signedResidual μ g h),
    p.abs_sub_signedResidual μ g h hh0 inf_le_right]

theorem norm_disjointResidualPair_left_le
    (p : Exponent Ω) (μ : Measure Ω) (f g : p.Space μ) :
    ‖(p.disjointResidualPair μ f g).1‖ ≤ ‖f‖ := by
  let h : p.Space μ := |f| ⊓ |g|
  have hh0 : 0 ≤ h := le_inf (abs_nonneg _) (abs_nonneg _)
  have habs := p.abs_signedResidual μ f h hh0 inf_le_left
  change ‖p.signedResidual μ f h‖ ≤ ‖f‖
  apply HasSolidNorm.solid
  rw [habs]
  exact sub_le_self _ hh0

theorem norm_disjointResidualPair_right_le
    (p : Exponent Ω) (μ : Measure Ω) (f g : p.Space μ) :
    ‖(p.disjointResidualPair μ f g).2‖ ≤ ‖g‖ := by
  let h : p.Space μ := |f| ⊓ |g|
  have hh0 : 0 ≤ h := le_inf (abs_nonneg _) (abs_nonneg _)
  have habs := p.abs_signedResidual μ g h hh0 inf_le_right
  change ‖p.signedResidual μ g h‖ ≤ ‖g‖
  apply HasSolidNorm.solid
  rw [habs]
  exact sub_le_self _ hh0

/-- The raw Lipschitz coefficient controlling the three modular errors in
approximate disjoint additivity on `B_n`. -/
def disjointAdditivityCoefficient
    (parameters : ContinuousLogic.LanguageParameters)
    (n : ContinuousLogic.BallRadius) : ℝ :=
  2 * ((ContinuousLogic.modularBound parameters (n + n) : ℝ) / (n : ℕ)) +
    2 * ((ContinuousLogic.modularBound parameters ((n + n) + (n + n)) : ℝ) /
      ((n + n : ContinuousLogic.BallRadius) : ℕ))

/-- Quantitative `(OL4)`: the modular-additivity defect is Lipschitz in the
norm of the common absolute-value part. -/
theorem abs_realModular_add_defect_le
    (p : Exponent Ω) (μ : Measure Ω)
    (parameters : ContinuousLogic.LanguageParameters)
    (hparameters : parameters.Compatible p)
    (n : ContinuousLogic.BallRadius) (f g : p.Space μ)
    (hf : ‖f‖ ≤ (n : ℕ)) (hg : ‖g‖ ≤ (n : ℕ)) :
    |p.realModular μ (f + g) - p.realModular μ f - p.realModular μ g| ≤
      disjointAdditivityCoefficient parameters n * ‖|f| ⊓ |g|‖ := by
  let h : p.Space μ := |f| ⊓ |g|
  let u : p.Space μ := (p.disjointResidualPair μ f g).1
  let v : p.Space μ := (p.disjointResidualPair μ f g).2
  have huNorm : ‖u‖ ≤ (n : ℕ) :=
    (p.norm_disjointResidualPair_left_le μ f g).trans hf
  have hvNorm : ‖v‖ ≤ (n : ℕ) :=
    (p.norm_disjointResidualPair_right_le μ f g).trans hg
  have hfgNorm : ‖f + g‖ ≤ ((n + n : ContinuousLogic.BallRadius) : ℕ) := by
    calc
      ‖f + g‖ ≤ ‖f‖ + ‖g‖ := norm_add_le _ _
      _ ≤ (n : ℕ) + (n : ℕ) := add_le_add hf hg
      _ = ((n + n : ContinuousLogic.BallRadius) : ℕ) := by norm_cast
  have huvNorm : ‖u + v‖ ≤ ((n + n : ContinuousLogic.BallRadius) : ℕ) := by
    calc
      ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le _ _
      _ ≤ (n : ℕ) + (n : ℕ) := add_le_add huNorm hvNorm
      _ = ((n + n : ContinuousLogic.BallRadius) : ℕ) := by norm_cast
  have hfu : ‖f - u‖ = ‖h‖ :=
    p.norm_sub_disjointResidualPair_left μ f g
  have hgv : ‖g - v‖ = ‖h‖ :=
    p.norm_sub_disjointResidualPair_right μ f g
  have hsumDistance : ‖(f + g) - (u + v)‖ ≤ 2 * ‖h‖ := by
    calc
      ‖(f + g) - (u + v)‖ = ‖(f - u) + (g - v)‖ := by
        congr 1
        module
      _ ≤ ‖f - u‖ + ‖g - v‖ := norm_add_le _ _
      _ = 2 * ‖h‖ := by rw [hfu, hgv]; ring
  let Cn : ℝ :=
    (ContinuousLogic.modularBound parameters (n + n) : ℝ) / (n : ℕ)
  let C2n : ℝ :=
    (ContinuousLogic.modularBound parameters ((n + n) + (n + n)) : ℝ) /
      ((n + n : ContinuousLogic.BallRadius) : ℕ)
  have hCn : 0 ≤ Cn := by dsimp [Cn]; positivity
  have hC2n : 0 ≤ C2n := by dsimp [C2n]; positivity
  have hsumLip := p.abs_realModular_sub_le μ parameters hparameters (n + n)
    (f + g) (u + v) hfgNorm huvNorm
  have hsumBound :
      |p.realModular μ (f + g) - p.realModular μ (u + v)| ≤
        C2n * (2 * ‖h‖) := by
    exact hsumLip.trans (mul_le_mul_of_nonneg_left hsumDistance hC2n)
  have hfLip := p.abs_realModular_sub_le μ parameters hparameters n
    f u hf huNorm
  have hfBound : |p.realModular μ f - p.realModular μ u| ≤ Cn * ‖h‖ := by
    simpa [Cn, hfu] using hfLip
  have hgLip := p.abs_realModular_sub_le μ parameters hparameters n
    g v hg hvNorm
  have hgBound : |p.realModular μ g - p.realModular μ v| ≤ Cn * ‖h‖ := by
    simpa [Cn, hgv] using hgLip
  have huvDisjoint : |u| ⊓ |v| = 0 :=
    p.disjointResidualPair_abs_inf_eq_zero μ f g
  have hadditive := p.realModular_add_of_disjoint μ u v huvDisjoint
  have hrearrange :
      p.realModular μ (f + g) - p.realModular μ f - p.realModular μ g =
        (p.realModular μ (f + g) - p.realModular μ (u + v)) -
          (p.realModular μ f - p.realModular μ u) -
          (p.realModular μ g - p.realModular μ v) := by
    rw [hadditive]
    ring
  rw [hrearrange]
  calc
    |(p.realModular μ (f + g) - p.realModular μ (u + v)) -
        (p.realModular μ f - p.realModular μ u) -
        (p.realModular μ g - p.realModular μ v)| ≤
      |p.realModular μ (f + g) - p.realModular μ (u + v)| +
        |p.realModular μ f - p.realModular μ u| +
        |p.realModular μ g - p.realModular μ v| := by
      exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ C2n * (2 * ‖h‖) + Cn * ‖h‖ + Cn * ‖h‖ := by
      exact add_le_add (add_le_add hsumBound hfBound) hgBound
    _ = disjointAdditivityCoefficient parameters n * ‖|f| ⊓ |g|‖ := by
      dsimp [disjointAdditivityCoefficient, Cn, C2n, h]
      ring

end

end Nakano.Analysis.Exponent

namespace Nakano.ContinuousLogic

noncomputable section

open _root_.ContinuousLogic

namespace NakanoTheory

/-- The exact rational form of the analytic additivity coefficient. -/
def disjointAdditivityRationalCoefficient
    (parameters : LanguageParameters) (n : BallRadius) : ℚ :=
  2 * (parameters.k₀ ^ Nat.clog 2 ((n + n : BallRadius) : ℕ) : ℚ) /
      (n : ℕ) +
    2 * (parameters.k₀ ^
        Nat.clog 2 (((n + n) + (n + n) : BallRadius) : ℕ) : ℚ) /
      ((n + n : BallRadius) : ℕ)

theorem disjointAdditivityRationalCoefficient_pos
    (parameters : LanguageParameters) (n : BallRadius) :
    0 < disjointAdditivityRationalCoefficient parameters n := by
  unfold disjointAdditivityRationalCoefficient
  have hk : 0 < parameters.k₀ :=
    lt_of_lt_of_le (by norm_num) parameters.two_le_k₀
  have hn : (0 : ℚ) < (n : ℕ) := by exact_mod_cast n.pos
  have h2n : (0 : ℚ) < ((n + n : BallRadius) : ℕ) := by
    exact_mod_cast (n + n : BallRadius).pos
  have hpow₁ : (0 : ℚ) <
      (parameters.k₀ ^ Nat.clog 2 ((n + n : BallRadius) : ℕ) : ℚ) := by
    exact_mod_cast pow_pos hk _
  have hpow₂ : (0 : ℚ) <
      (parameters.k₀ ^ Nat.clog 2
        (((n + n) + (n + n) : BallRadius) : ℕ) : ℚ) := by
    exact_mod_cast pow_pos hk _
  exact add_pos (div_pos (mul_pos (by norm_num) hpow₁) hn)
    (div_pos (mul_pos (by norm_num) hpow₂) h2n)

theorem disjointAdditivityRationalCoefficient_realValue
    (parameters : LanguageParameters) (n : BallRadius) :
    (disjointAdditivityRationalCoefficient parameters n : ℝ) =
      Analysis.Exponent.disjointAdditivityCoefficient parameters n := by
  simp [disjointAdditivityRationalCoefficient,
    Analysis.Exponent.disjointAdditivityCoefficient, modularBound]
  ring

/-- The standard positive-rational `(OL4)` radius.  The ambient sum sort does
not affect the analytic coefficient, but remains an argument of the schedule
to match the syntax-level family. -/
def standardDisjointAdditivityGuardRadius
    (parameters : LanguageParameters) (n _m : BallRadius)
    (rho : PositiveRational) : PositiveRational where
  value := rho.value / disjointAdditivityRationalCoefficient parameters n
  positive := div_pos rho.positive
    (disjointAdditivityRationalCoefficient_pos parameters n)

def standardDisjointAdditivityGuardSchedule
    (parameters : LanguageParameters) : DisjointAdditivityGuardSchedule :=
  fun n m rho ↦ standardDisjointAdditivityGuardRadius parameters n m rho

@[simp]
theorem standardDisjointAdditivityGuardRadius_realValue
    (parameters : LanguageParameters) (n m : BallRadius)
    (rho : PositiveRational) :
    ((standardDisjointAdditivityGuardRadius parameters n m rho).value : ℝ) =
      (rho.value : ℝ) /
        Analysis.Exponent.disjointAdditivityCoefficient parameters n := by
  rw [standardDisjointAdditivityGuardRadius,
    Rat.cast_div, disjointAdditivityRationalCoefficient_realValue]

theorem disjointAdditivityCoefficient_mul_standardGuardRadius
    (parameters : LanguageParameters) (n m : BallRadius)
    (rho : PositiveRational) :
    Analysis.Exponent.disjointAdditivityCoefficient parameters n *
        ((standardDisjointAdditivityGuardRadius parameters n m rho).value : ℝ) =
      (rho.value : ℝ) := by
  rw [standardDisjointAdditivityGuardRadius_realValue]
  apply mul_div_cancel₀
  have hC : 0 < Analysis.Exponent.disjointAdditivityCoefficient parameters n := by
    rw [← disjointAdditivityRationalCoefficient_realValue]
    exact_mod_cast disjointAdditivityRationalCoefficient_pos parameters n
  exact hC.ne'

variable {Ω : Type*} [MeasurableSpace Ω]

@[simp]
theorem standard_disjointnessGuardTerm_val
    (parameters : LanguageParameters) (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p) (n : BallRadius)
    (assignment :
      (standardNakanoStructure parameters p μ hparameters).toPrestructure.Assignment
        (BanachLatticeTheory.binaryContext n)) :
    ((disjointnessGuardTerm parameters n).realize
        (standardNakanoStructure parameters p μ hparameters).toPrestructure
        assignment).1 = |(assignment 0).1| ⊓ |(assignment 1).1| := by
  rw [disjointnessGuardTerm, BanachLatticeTerm.realize_toNakano]
  change
    ((BanachLatticeTerm.inf
      (BanachLatticeTerm.abs
        (.variable (.ofIndex 0) : Term banachLatticeSignature
          (BanachLatticeTheory.binaryContext n) n))
      (BanachLatticeTerm.abs
        (.variable (.ofIndex 1) : Term banachLatticeSignature
          (BanachLatticeTheory.binaryContext n) n))).realize
        (standardBanachLatticeStructure (E := p.Space μ)).toPrestructure
        assignment).1 = _
  simp

@[simp]
theorem standard_disjointAdditivitySumTerm_val
    (parameters : LanguageParameters) (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p) {n m : BallRadius}
    (h : n + n ≤ m)
    (assignment :
      (standardNakanoStructure parameters p μ hparameters).toPrestructure.Assignment
        (BanachLatticeTheory.binaryContext n)) :
    ((disjointAdditivitySumTerm parameters h).realize
        (standardNakanoStructure parameters p μ hparameters).toPrestructure
        assignment).1 = (assignment 0).1 + (assignment 1).1 := by
  rw [disjointAdditivitySumTerm, BanachLatticeTerm.realize_toNakano]
  change
    ((BanachLatticeTerm.inclusion h
      (BanachLatticeTerm.add
        (.variable (.ofIndex 0) : Term banachLatticeSignature
          (BanachLatticeTheory.binaryContext n) n)
        (.variable (.ofIndex 1) : Term banachLatticeSignature
          (BanachLatticeTheory.binaryContext n) n))).realize
        (standardBanachLatticeStructure (E := p.Space μ)).toPrestructure
        assignment).1 = _
  simp

theorem standard_models_disjointAdditivityTheory
    (parameters : LanguageParameters) (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p) :
    Theory.Models
      (disjointAdditivityTheory parameters
        (standardDisjointAdditivityGuardSchedule parameters))
      (standardNakanoStructure parameters p μ hparameters).toPrestructure := by
  intro condition hcondition
  rcases hcondition with ⟨code, rfl⟩
  cases code with
  | atTolerance n m h rho =>
      rw [DisjointAdditivityAxiom.condition_satisfiedBy_iff]
      intro assignment hguard
      rw [standard_rawNormValue, standard_disjointnessGuardTerm_val] at hguard
      rw [standard_rawModularValue, standard_rawModularValue,
        standard_rawModularValue, standard_disjointAdditivitySumTerm_val]
      calc
        |p.realModular μ ((assignment 0).1 + (assignment 1).1) -
            p.realModular μ (assignment 0).1 -
            p.realModular μ (assignment 1).1| ≤
          Analysis.Exponent.disjointAdditivityCoefficient parameters n *
            ‖|(assignment 0).1| ⊓ |(assignment 1).1|‖ :=
          p.abs_realModular_add_defect_le μ parameters hparameters n
            (assignment 0).1 (assignment 1).1 (assignment 0).2 (assignment 1).2
        _ ≤ Analysis.Exponent.disjointAdditivityCoefficient parameters n *
            ((standardDisjointAdditivityGuardRadius parameters n m rho).value : ℝ) := by
          exact mul_le_mul_of_nonneg_left hguard.le (by
            unfold Analysis.Exponent.disjointAdditivityCoefficient
            positivity)
        _ = (rho.value : ℝ) :=
          disjointAdditivityCoefficient_mul_standardGuardRadius parameters n m rho

/-- The canonical many-ball structure models the proper core through the
explicit scheduled `(OL4)` family. -/
theorem standard_models_sigmaNakanoScheduledAdditivityCore
    (parameters : LanguageParameters) (interval : WeightedDefect.ExponentInterval)
    (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p) (hinterval : interval.Contains p) :
    Theory.Models
      (sigmaNakanoScheduledAdditivityCore parameters interval
        (standardMonotonicityGuardSchedule parameters)
        (standardDisjointAdditivityGuardSchedule parameters))
      (standardNakanoStructure parameters p μ hparameters).toPrestructure := by
  rw [models_sigmaNakanoScheduledAdditivityCore_iff]
  exact ⟨standard_models_sigmaNakanoScheduledMonotonicityCore parameters interval
      p μ hparameters hinterval,
    standard_models_disjointAdditivityTheory parameters p μ hparameters⟩

end NakanoTheory

end

end Nakano.ContinuousLogic
