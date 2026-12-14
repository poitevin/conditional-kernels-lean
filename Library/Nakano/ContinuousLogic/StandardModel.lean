import Nakano.Analysis.FiniteDisjointSpan
import Nakano.ContinuousLogic.ManyBall

/-!
# The canonical modular many-ball structure of a Nakano space

This file connects the finite-modular Luxemburg space to the literal
many-ball continuous-logic language.  A language parameter is compatible
when its `k₀` dominates `2 ^ p.upper`.  Under that exact manuscript
hypothesis, dyadic modular scaling bounds the modular on every named ball.
Convexity then proves the declared modular-predicate Lipschitz control, so the
closed balls form a genuine structure for the full Nakano signature.
-/

open scoped ENNReal NNReal
open MeasureTheory

namespace Nakano

noncomputable section

namespace ContinuousLogic

def LanguageParameters.Compatible {Ω : Type*} [MeasurableSpace Ω]
    (parameters : LanguageParameters) (p : Analysis.Exponent Ω) : Prop :=
  (2 : ℝ≥0∞) ^ p.upper ≤ (parameters.k₀ : ℝ≥0∞)

end ContinuousLogic

namespace Analysis.Exponent

variable {Ω : Type*} [MeasurableSpace Ω]

theorem modular_le_modularBound_of_norm_le (p : Exponent Ω) (μ : Measure Ω)
    (parameters : ContinuousLogic.LanguageParameters)
    (hparameters : parameters.Compatible p)
    (n : ContinuousLogic.BallRadius) (f : p.Space μ) (hf : ‖f‖ ≤ (n : ℕ)) :
    p.modular μ f ≤ (ContinuousLogic.modularBound parameters n : ℝ≥0∞) := by
  let j := Nat.clog 2 n
  let c : ℝ := (2 : ℝ) ^ j
  have hn : (n : ℕ) ≤ 2 ^ j := Nat.le_pow_clog (by norm_num) n
  have hc : 1 ≤ c := by
    dsimp [c]
    exact one_le_pow₀ (by norm_num)
  have hcpos : 0 < c := zero_lt_one.trans_le hc
  let g : p.Space μ := c⁻¹ • f
  have hgNorm : ‖g‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hcpos)]
    calc
      c⁻¹ * ‖f‖ ≤ c⁻¹ * (n : ℕ) :=
        mul_le_mul_of_nonneg_left hf (inv_nonneg.mpr hcpos.le)
      _ ≤ c⁻¹ * c := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hcpos.le)
        change ((n : ℕ) : ℝ) ≤ c
        dsimp [c]
        exact_mod_cast hn
      _ = 1 := inv_mul_cancel₀ hcpos.ne'
  have hgMod : p.modular μ g ≤ 1 :=
    p.modular_le_one_of_luxemburgGauge_le_one μ g (by
      simpa only [Space.norm_eq_luxemburgGauge] using hgNorm)
  have hscale : p.modular μ (((2 : ℝ) ^ j) • (g : Ω →ₘ[μ] ℝ)) ≤
      (parameters.k₀ : ℝ≥0∞) ^ j * p.modular μ g := by
    unfold Exponent.modular
    rw [Nakano.Analysis.modular_congr_ae (ae_eq_refl p)
      (AEEqFun.coeFn_smul ((2 : ℝ) ^ j) (g : Ω →ₘ[μ] ℝ))]
    exact Nakano.Analysis.modular_two_pow_smul_le μ p
      (g : Ω → ℝ)
      (s := p.upper) (k₀ := (parameters.k₀ : ℝ≥0∞))
      (zero_le_one.trans (p.one_le_lower.trans p.lower_le_upper))
      hparameters (ae_of_all μ p.nonneg) (ae_of_all μ p.le_upper) j
  calc
    p.modular μ f = p.modular μ (((2 : ℝ) ^ j) • (g : Ω →ₘ[μ] ℝ)) := by
      congr 1
      change (f : Ω →ₘ[μ] ℝ) = ((2 : ℝ) ^ j) • (c⁻¹ • (f : Ω →ₘ[μ] ℝ))
      rw [← mul_smul]
      simp only [c]
      rw [mul_inv_cancel₀]
      · exact (one_smul ℝ (f : Ω →ₘ[μ] ℝ)).symm
      · positivity
    _ ≤ (parameters.k₀ : ℝ≥0∞) ^ j * p.modular μ g := hscale
    _ ≤ (parameters.k₀ : ℝ≥0∞) ^ j * 1 :=
      mul_le_mul_of_nonneg_left hgMod (by positivity)
    _ = (ContinuousLogic.modularBound parameters n : ℝ≥0∞) := by
      simp [ContinuousLogic.modularBound, j]

theorem realModular_le_modularBound_of_norm_le
    (p : Exponent Ω) (μ : Measure Ω)
    (parameters : ContinuousLogic.LanguageParameters)
    (hparameters : parameters.Compatible p)
    (n : ContinuousLogic.BallRadius) (f : p.Space μ) (hf : ‖f‖ ≤ (n : ℕ)) :
    p.realModular μ f ≤ ContinuousLogic.modularBound parameters n := by
  have h := p.modular_le_modularBound_of_norm_le μ parameters hparameters n f hf
  have hreal := ENNReal.toReal_mono (by simp) h
  simpa [realModular] using hreal

theorem abs_realModular_sub_le (p : Exponent Ω) (μ : Measure Ω)
    (parameters : ContinuousLogic.LanguageParameters)
    (hparameters : parameters.Compatible p)
    (n : ContinuousLogic.BallRadius) (f g : p.Space μ)
    (hf : ‖f‖ ≤ (n : ℕ)) (hg : ‖g‖ ≤ (n : ℕ)) :
    |p.realModular μ f - p.realModular μ g| ≤
      ((ContinuousLogic.modularBound parameters (n + n) : ℝ) / (n : ℕ)) *
        ‖f - g‖ := by
  let R : ℝ := n
  let B : ℝ := ContinuousLogic.modularBound parameters (n + n)
  let d : ℝ := ‖f - g‖
  have hR : 0 < R := by
    dsimp [R]
    exact_mod_cast n.pos
  have hB : 0 ≤ B := by positivity
  have hd : 0 ≤ d := norm_nonneg _
  by_cases hd0 : d = 0
  · have hfg : f = g := by
      apply sub_eq_zero.mp
      exact norm_eq_zero.mp hd0
    simp [hfg]
  have hdpos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
  by_cases hdR : d ≤ R
  · have hdir : ∀ x y : p.Space μ, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖x - y‖ = d →
        p.realModular μ x - p.realModular μ y ≤ (B / R) * d := by
      intro x y hx hy hxy
      let t : ℝ := d / R
      let z : p.Space μ := y + (R / d) • (x - y)
      have ht0 : 0 ≤ t := div_nonneg hd hR.le
      have ht1 : t ≤ 1 := (div_le_one hR).2 hdR
      have hcoef : t * (R / d) = 1 := by
        dsimp [t]
        field_simp
      have hzNorm : ‖z‖ ≤ 2 * R := by
        calc
          ‖z‖ ≤ ‖y‖ + ‖(R / d) • (x - y)‖ := by
            dsimp [z]
            exact norm_add_le y ((R / d) • (x - y))
          _ = ‖y‖ + (R / d) * ‖x - y‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR hdpos)]
          _ ≤ R + R := by
            rw [hxy, div_mul_cancel₀ R hd0]
            exact add_le_add hy le_rfl
          _ = 2 * R := by ring
      have hzNorm' : ‖z‖ ≤ ((n + n : ContinuousLogic.BallRadius) : ℕ) := by
        calc
          ‖z‖ ≤ 2 * R := hzNorm
          _ = ((n + n : ContinuousLogic.BallRadius) : ℕ) := by simp [R, two_mul]
      have hzBound : p.realModular μ z ≤ B := by
        simpa [B] using p.realModular_le_modularBound_of_norm_le
          μ parameters hparameters (n + n) z hzNorm'
      have hrep : x = (1 - t) • y + t • z := by
        symm
        dsimp [z]
        rw [smul_add, smul_smul, hcoef]
        module
      have hconv := p.realModular_convex μ y z
        (sub_nonneg.mpr ht1) ht0 (by ring : (1 - t) + t = 1)
      rw [← hrep] at hconv
      calc
        p.realModular μ x - p.realModular μ y ≤
            ((1 - t) * p.realModular μ y + t * p.realModular μ z) -
              p.realModular μ y := sub_le_sub_right hconv _
        _ = t * (p.realModular μ z - p.realModular μ y) := by ring
        _ ≤ t * p.realModular μ z :=
          mul_le_mul_of_nonneg_left
            (sub_le_self _ (p.realModular_nonneg μ y)) ht0
        _ ≤ t * B := mul_le_mul_of_nonneg_left hzBound ht0
        _ = (B / R) * d := by dsimp [t]; ring
    have hforward := hdir f g (by simpa [R] using hf) (by simpa [R] using hg) rfl
    have hbackward := hdir g f (by simpa [R] using hg) (by simpa [R] using hf) (by
      rw [← norm_neg, neg_sub])
    rw [abs_le]
    constructor
    · linarith
    · simpa [B, R, d] using hforward
  · have hf2 : ‖f‖ ≤ ((n + n : ContinuousLogic.BallRadius) : ℕ) := by
      apply hf.trans
      exact_mod_cast Nat.le_add_right (n : ℕ) (n : ℕ)
    have hg2 : ‖g‖ ≤ ((n + n : ContinuousLogic.BallRadius) : ℕ) := by
      apply hg.trans
      exact_mod_cast Nat.le_add_right (n : ℕ) (n : ℕ)
    have hfBound : p.realModular μ f ≤ B := by
      simpa [B] using p.realModular_le_modularBound_of_norm_le
        μ parameters hparameters (n + n) f hf2
    have hgBound : p.realModular μ g ≤ B := by
      simpa [B] using p.realModular_le_modularBound_of_norm_le
        μ parameters hparameters (n + n) g hg2
    have habs : |p.realModular μ f - p.realModular μ g| ≤ B := by
      rw [abs_le]
      constructor <;> linarith [p.realModular_nonneg μ f, p.realModular_nonneg μ g]
    apply habs.trans
    have hone : 1 ≤ d / R := (le_div_iff₀ hR).2 (by simpa using le_of_not_ge hdR)
    calc
      B = 1 * B := (one_mul B).symm
      _ ≤ (d / R) * B := mul_le_mul_of_nonneg_right hone hB
      _ = (B / R) * d := by ring

end Analysis.Exponent

namespace ContinuousLogic

variable {Ω : Type*} [MeasurableSpace Ω]

def normalizedModularPredicate (parameters : LanguageParameters)
    (p : Analysis.Exponent Ω) (μ : Measure Ω) (hparameters : parameters.Compatible p)
    (n : BallRadius) (x : ClosedBall (p.Space μ) n) :
    _root_.ContinuousLogic.TruthValue :=
  ⟨p.realModular μ x / modularBound parameters n, by
    exact div_nonneg (p.realModular_nonneg μ x) (by positivity),
    by
      have hbound : 0 < (modularBound parameters n : ℝ) := by
        exact_mod_cast modularBound_pos parameters n
      exact (div_le_one hbound).2
        (p.realModular_le_modularBound_of_norm_le μ parameters hparameters n x x.property)⟩

@[simp]
theorem normalizedModularPredicate_val (parameters : LanguageParameters)
    (p : Analysis.Exponent Ω) (μ : Measure Ω) (hparameters : parameters.Compatible p)
    (n : BallRadius) (x : ClosedBall (p.Space μ) n) :
    (normalizedModularPredicate parameters p μ hparameters n x : ℝ) =
      p.realModular μ x / modularBound parameters n :=
  rfl

theorem modularBound_mul_normalizedModularPredicate
    (parameters : LanguageParameters) (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p) (n : BallRadius)
    (x : ClosedBall (p.Space μ) n) :
    (modularBound parameters n : ℝ) *
        (normalizedModularPredicate parameters p μ hparameters n x : ℝ) =
      p.realModular μ x := by
  rw [normalizedModularPredicate_val]
  apply mul_div_cancel₀
  exact_mod_cast (modularBound_pos parameters n).ne'

noncomputable def standardNakanoStructure
    (parameters : LanguageParameters) (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p) :
    _root_.ContinuousLogic.Structure (nakanoSignature parameters) where
  Carrier := ClosedBall (p.Space μ)
  carrierNonempty := fun n ↦ ⟨ballZero (E := p.Space μ) n⟩
  carrierPseudoMetric := fun _ ↦ inferInstance
  diameter_le := (standardBanachLatticeStructure (E := p.Space μ)).diameter_le
  functionInterpretation := standardFunctionInterpretation
  predicateInterpretation := by
    intro arity domain symbol
    change (Fin arity → BallRadius) at domain
    cases symbol with
    | norm n => exact fun a ↦ normalizedNormPredicate n (a 0)
    | modular n => exact fun a ↦ normalizedModularPredicate parameters p μ hparameters n (a 0)
  function_control := by
    intro arity domain codomain symbol a b
    exact (standardBanachLatticeStructure (E := p.Space μ)).function_control symbol a b
  predicate_control := by
    intro arity domain symbol a b
    change (Fin arity → BallRadius) at domain
    cases symbol with
    | norm n =>
        exact (standardBanachLatticeStructure (E := p.Space μ)).predicate_control
          (.norm n) a b
    | modular n =>
        rw [← NNReal.coe_le_coe]
        change |p.realModular μ (a 0).1 / (modularBound parameters n : ℝ) -
            p.realModular μ (b 0).1 / (modularBound parameters n : ℝ)| ≤
          ((modularBound parameters (n + n) /
              (radiusNNReal n * modularBound parameters n) : ℝ≥0) : ℝ) *
            (_root_.ContinuousLogic.tupleNNDist
              (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) a b : ℝ)
        have hraw := p.abs_realModular_sub_le μ parameters hparameters n
          (a 0).1 (b 0).1 (a 0).2 (b 0).2
        have hcoordinate := _root_.ContinuousLogic.nndist_le_tupleNNDist
          (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) a b 0
        have hcoordinateReal' : dist (a 0) (b 0) ≤
            (_root_.ContinuousLogic.tupleNNDist
              (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) a b : ℝ) := by
          exact_mod_cast hcoordinate
        have hcoordinateReal : ‖(a 0).1 - (b 0).1‖ ≤
            (_root_.ContinuousLogic.tupleNNDist
              (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) a b : ℝ) := by
          simpa only [Subtype.dist_eq, dist_eq_norm] using hcoordinateReal'
        have hn : 0 < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
        have hMn : 0 < (modularBound parameters n : ℝ) := by
          exact_mod_cast modularBound_pos parameters n
        rw [← sub_div, abs_div, abs_of_pos hMn]
        calc
          |p.realModular μ (a 0).1 - p.realModular μ (b 0).1| /
              (modularBound parameters n : ℝ) ≤
              (((modularBound parameters (n + n) : ℝ) / (n : ℕ)) *
                ‖(a 0).1 - (b 0).1‖) / (modularBound parameters n : ℝ) :=
            div_le_div_of_nonneg_right hraw hMn.le
          _ ≤ (((modularBound parameters (n + n) : ℝ) / (n : ℕ)) *
                (_root_.ContinuousLogic.tupleNNDist
                  (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) a b : ℝ)) /
              (modularBound parameters n : ℝ) := by
            gcongr
          _ = _ := by
            simp only [NNReal.coe_div, NNReal.coe_mul, radiusNNReal]
            norm_cast
            field_simp
  eq_of_nndist_eq_zero :=
    (standardBanachLatticeStructure (E := p.Space μ)).eq_of_nndist_eq_zero

@[simp]
theorem standardNakanoStructure_normPredicate
    (parameters : LanguageParameters) (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p) (n : BallRadius)
    (assignment : _root_.ContinuousLogic.Assignment (L := nakanoSignature parameters)
      (ClosedBall (p.Space μ)) (fun _ : Fin 1 ↦ n)) :
    ((standardNakanoStructure parameters p μ hparameters).predicateInterpretation
        (.norm n) assignment : ℝ) = ‖((assignment 0).1 : p.Space μ)‖ / (n : ℕ) :=
  rfl

@[simp]
theorem standardNakanoStructure_modularPredicate
    (parameters : LanguageParameters) (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p) (n : BallRadius)
    (assignment : _root_.ContinuousLogic.Assignment (L := nakanoSignature parameters)
      (ClosedBall (p.Space μ)) (fun _ : Fin 1 ↦ n)) :
    ((standardNakanoStructure parameters p μ hparameters).predicateInterpretation
        (.modular n) assignment : ℝ) =
      p.realModular μ (assignment 0).1 / modularBound parameters n :=
  rfl

theorem standardNakanoStructure_rawModularValue
    (parameters : LanguageParameters) (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p) (n : BallRadius)
    (assignment : _root_.ContinuousLogic.Assignment (L := nakanoSignature parameters)
      (ClosedBall (p.Space μ)) (fun _ : Fin 1 ↦ n)) :
    (modularBound parameters n : ℝ) *
        ((standardNakanoStructure parameters p μ hparameters).predicateInterpretation
          (.modular n) assignment : ℝ) = p.realModular μ (assignment 0).1 := by
  rw [standardNakanoStructure_modularPredicate]
  exact mul_div_cancel₀ _ (by exact_mod_cast (modularBound_pos parameters n).ne')

end ContinuousLogic

end

end Nakano
