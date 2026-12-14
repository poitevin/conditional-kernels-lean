import NakanoLattices.Signatures.BooleanExponentDistribution
import Nakano.ContinuousLogic.ManyBall
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Module

/-! Dyadic ball bounds and the convexity estimate on abstract normed spaces. -/

namespace NakanoLattices

open MeasureTheory Nakano.ContinuousLogic Set
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Iterating doubling from the unit ball gives the manuscript's normalizer `Mₙ`. -/
theorem modular_le_modularBound_of_doubling
    (L : LanguageParameters) (F : E → ℝ≥0∞)
    (hunit : ∀ x, ‖x‖ ≤ 1 → F x ≤ 1)
    (hdouble : ∀ x, F ((2 : ℝ) • x) ≤ L.k₀ * F x)
    (n : BallRadius) {x : E} (hx : ‖x‖ ≤ (n : ℕ)) :
    F x ≤ (modularBound L n : ℝ≥0∞) := by
  have hpow (j : ℕ) (y : E) : F (((2 : ℝ) ^ j) • y) ≤ (L.k₀ : ℝ≥0∞) ^ j * F y := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_smul, pow_succ', mul_assoc]
      exact (hdouble _).trans (mul_le_mul_of_nonneg_left ih (zero_le _))
  let j := Nat.clog 2 n
  let c : ℝ := 2 ^ j
  have hc : 0 < c := pow_pos (by norm_num) j
  have hnc : ((n : ℕ) : ℝ) ≤ c := by
    dsimp [c, j]
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (n : ℕ)
  let y : E := c⁻¹ • x
  have hy : ‖y‖ ≤ 1 := by
    rw [show y = c⁻¹ • x from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc)]
    exact (mul_le_mul_of_nonneg_left (hx.trans hnc) (inv_nonneg.mpr hc.le)).trans_eq
      (inv_mul_cancel₀ hc.ne')
  have hxy : c • y = x := by
    rw [show y = c⁻¹ • x from rfl, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  calc
    F x = F (c • y) := congrArg F hxy.symm
    _ ≤ (L.k₀ : ℝ≥0∞) ^ j * F y := hpow j y
    _ ≤ (L.k₀ : ℝ≥0∞) ^ j * 1 := mul_le_mul_of_nonneg_left (hunit y hy) (zero_le _)
    _ = (modularBound L n : ℝ≥0∞) := by simp [modularBound, j]

/-- The line-segment argument on closed balls gives the exact bound `M / r`
for a nonnegative convex function bounded by `M` on the ball of radius `2r`. -/
theorem abs_sub_le_of_convexOn_norm_le (F : E → ℝ) (hconv : ConvexOn ℝ univ F)
    (h₀ : ∀ x, 0 ≤ F x) {r M : ℝ} (hr : 0 < r)
    (hM : ∀ x, ‖x‖ ≤ r + r → F x ≤ M)
    {x y : E} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    |F x - F y| ≤ (M / r) * ‖x - y‖ := by
  have hdir (x y : E) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
      F x - F y ≤ (M / r) * ‖x - y‖ := by
    by_cases hxy : x = y
    · simp [hxy]
    let d := ‖x - y‖
    have hd : 0 < d := norm_sub_pos_iff.mpr hxy
    by_cases hdr : d ≤ r
    · let u := d / r
      let z := y + (r / d) • (x - y)
      have hu : 0 ≤ u := div_nonneg hd.le hr.le
      have hu₁ : u ≤ 1 := (div_le_one hr).2 hdr
      have hcoef : u * (r / d) = 1 := by dsimp [u]; field_simp
      have hz : ‖z‖ ≤ r + r := by
        calc
          ‖z‖ ≤ ‖y‖ + ‖(r / d) • (x - y)‖ := norm_add_le _ _
          _ = ‖y‖ + r := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hd),
              show ‖x - y‖ = d from rfl, div_mul_cancel₀ _ hd.ne']
          _ ≤ r + r := add_le_add hy le_rfl
      have hseg : (1 - u) • y + u • z = x := by
        dsimp only [z]
        rw [smul_add, smul_smul, hcoef]
        module
      have h := hconv.2 (mem_univ y) (mem_univ z) (sub_nonneg.mpr hu₁) hu
        (by ring : (1 - u) + u = 1)
      rw [hseg, smul_eq_mul, smul_eq_mul] at h
      calc
        F x - F y ≤ u * F z := by linarith [mul_nonneg hu (h₀ y)]
        _ ≤ u * M := mul_le_mul_of_nonneg_left (hM z hz) hu
        _ = (M / r) * ‖x - y‖ := by dsimp [u, d]; ring
    · have hxM := hM x (hx.trans (le_add_of_nonneg_right hr.le))
      have hMn := (h₀ x).trans hxM
      have hd₁ : 1 ≤ d / r := (le_div_iff₀ hr).2 (by simpa using le_of_not_ge hdr)
      calc
        F x - F y ≤ M := (sub_le_self _ (h₀ y)).trans hxM
        _ = 1 * M := (one_mul _).symm
        _ ≤ (d / r) * M := mul_le_mul_of_nonneg_right hd₁ hMn
        _ = (M / r) * ‖x - y‖ := by dsimp [d]; ring
  rw [abs_sub_le_iff]
  exact ⟨hdir x y hx hy, norm_sub_rev x y ▸ hdir y x hy hx⟩

section Original

variable {C : Type*} [BooleanAlgebra C]
  {cSup : (ℕ → C) → C} {hcSup : ∀ a, IsLUB (range a) (cSup a)}
  (m : BooleanSigmaMeasureData C cSup)

local notation "S" => IntrinsicRationalScalar C ⊥ ⊤

local notation "Θ" => booleanNakanoModular cSup hcSup m

/-- The real cut modular is convex on a vector space of finite-modular scalars. -/
theorem convexOn_booleanNakanoModular_toReal (value : E → S) (p : S)
    (hsmul : ∀ (t : ℝ) x, value (t • x) = booleanScalarSmul cSup hcSup t (value x))
    (hadd : ∀ x y, value (x + y) = booleanScalarAdd cSup hcSup (value x) (value y))
    (hfinite : ∀ x, Θ (value x) p < ∞) : ConvexOn ℝ univ (fun x => (Θ (value x) p).toReal) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have h := booleanNakanoModular_convex cSup hcSup m (value x) (value y) p ha hb hab
  rw [← hsmul, ← hsmul, ← hadd] at h
  have hx : ENNReal.ofReal a * Θ (value x) p ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfinite x).ne
  have hy : ENNReal.ofReal b * Θ (value y) p ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfinite y).ne
  simpa only [ENNReal.toReal_add hx hy, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha,
    ENNReal.toReal_ofReal hb, smul_eq_mul] using ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hx, hy⟩) h

/-- The upper bound `Mₙ` for the modular of a vector on the original cut algebra. -/
theorem booleanNakanoModular_le_modularBound (value : E → S) (p : S)
    (hsmul : ∀ (t : ℝ) x, value (t • x) = booleanScalarSmul cSup hcSup t (value x))
    {K : Set ℝ} (hK : MeasurableSet K) {R : ℝ} (hKR : K ⊆ Icc 1 R)
    (hfull : (booleanScalarEvaluation cSup hcSup p).value K hK = ⊤)
    (L : LanguageParameters) (hL : (2 : ℝ≥0∞) ^ R ≤ L.k₀)
    (hunit : ∀ x, ‖x‖ ≤ 1 → Θ (value x) p ≤ 1)
    (n : BallRadius) {x : E} (hx : ‖x‖ ≤ (n : ℕ)) :
    Θ (value x) p ≤ (modularBound L n : ℝ≥0∞) := by
  refine modular_le_modularBound_of_doubling L (fun x => Θ (value x) p) hunit (fun x => ?_) n hx
  have h := booleanNakanoModular_deltaTwo cSup hcSup m (value x) p hK hKR hfull
  rw [← hsmul] at h
  exact h.trans (mul_le_mul_of_nonneg_right hL (zero_le _))

/-- The exact ball continuity estimate for the real modular computed on the
original cut algebra. -/
theorem abs_booleanNakanoModular_toReal_sub_le_on_ball (value : E → S) (p : S)
    (hsmul : ∀ (t : ℝ) x, value (t • x) = booleanScalarSmul cSup hcSup t (value x))
    {K : Set ℝ} (hK : MeasurableSet K) {R : ℝ} (hKR : K ⊆ Icc 1 R)
    (hfull : (booleanScalarEvaluation cSup hcSup p).value K hK = ⊤)
    (L : LanguageParameters) (hL : (2 : ℝ≥0∞) ^ R ≤ L.k₀)
    (hunit : ∀ x, ‖x‖ ≤ 1 → Θ (value x) p ≤ 1)
    (hadd : ∀ x y, value (x + y) = booleanScalarAdd cSup hcSup (value x) (value y))
    (n : BallRadius) {x y : E} (hx : ‖x‖ ≤ (n : ℕ)) (hy : ‖y‖ ≤ (n : ℕ)) :
    |(Θ (value x) p).toReal - (Θ (value y) p).toReal| ≤
      ((modularBound L (n + n) : ℝ) / (n : ℕ)) * ‖x - y‖ := by
  have hn : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
  have hbound (k : BallRadius) (z : E) (hz : ‖z‖ ≤ (k : ℕ)) :
      Θ (value z) p ≤ (modularBound L k : ℝ≥0∞) :=
    booleanNakanoModular_le_modularBound m value p hsmul hK hKR hfull L hL hunit k hz
  have hfinite (z : E) : Θ (value z) p < ∞ := by
    obtain ⟨j, hj⟩ := exists_nat_ge ‖z‖
    let k : BallRadius := ⟨j + 1, Nat.succ_pos j⟩
    have hk : ‖z‖ ≤ (k : ℕ) := hj.trans (by exact_mod_cast Nat.le_succ j)
    exact (hbound k z hk).trans_lt ENNReal.coe_lt_top
  refine abs_sub_le_of_convexOn_norm_le _
    (convexOn_booleanNakanoModular_toReal m value p hsmul hadd hfinite)
    (fun _ => ENNReal.toReal_nonneg) hn (fun z hz => ?_) hx hy
  have h := hbound (n + n) z (by simpa using hz)
  simpa only [ENNReal.coe_toReal] using ENNReal.toReal_mono ENNReal.coe_ne_top h

end Original

end NakanoLattices
