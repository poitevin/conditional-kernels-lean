import ConditionalKernelsNondividing.FairBitJointKernels
import ConditionalKernelsNondividing.FiniteMeasureNormBounds
import Nakano.ContinuousLogic.StandardModel

/-! The fair-bit witnesses as actual Nakano vectors and original unit-ball
names, for every bounded exponent on the probability product. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter MeasureTheory Nakano.Analysis Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {q : Exponent Y}

theorem norm_eq_one_of_modular_eq_one (f : q.Space ν)
    (hf : q.modular ν f.1 = 1) : ‖f‖ = 1 := by
  have hle : ‖f‖ ≤ 1 := (q.luxemburgGauge_le_one_iff_modular_le_one ν f).mpr hf.le
  have hmargin := modular_inv_smul_le_norm_div f zero_lt_one hle
  simp only [inv_one, one_smul, div_one, hf] at hmargin
  exact le_antisymm hle (by simpa using (ENNReal.one_le_ofReal.mp hmargin))

def probabilityBoundedVector (q : Exponent Y) (ν : Measure Y) [IsProbabilityMeasure ν]
    (f : Y → ℝ) (hf : Measurable f) (hbound : ∀ y, |f y| ≤ 1) : q.Space ν :=
  boundedRepresentative q (AEEqFun.mk f hf.aestronglyMeasurable)
    (measure_lt_top ν univ) zero_le_one (by
      filter_upwards [AEEqFun.coeFn_mk f hf.aestronglyMeasurable] with y hy
      rw [hy]
      exact hbound y)

theorem probabilityBoundedVector_ae (q : Exponent Y) (ν : Measure Y)
    [IsProbabilityMeasure ν] (f : Y → ℝ) (hf : Measurable f)
    (hbound : ∀ y, |f y| ≤ 1) :
    ((probabilityBoundedVector q ν f hf hbound).1 : Y → ℝ) =ᵐ[ν] f :=
  AEEqFun.coeFn_mk f hf.aestronglyMeasurable

theorem norm_probabilityBoundedVector_le_one (q : Exponent Y) (ν : Measure Y)
    [IsProbabilityMeasure ν] (f : Y → ℝ) (hf : Measurable f)
    (hbound : ∀ y, |f y| ≤ 1) :
    ‖probabilityBoundedVector q ν f hf hbound‖ ≤ 1 := by
  apply (q.luxemburgGauge_le_one_iff_modular_le_one ν _).mpr
  have h := modular_le_const_mul_measure_of_ae_abs_le
    (p := q) (probabilityBoundedVector q ν f hf hbound).1 le_rfl (by
      filter_upwards [probabilityBoundedVector_ae q ν f hf hbound] with y hy
      rw [hy]
      exact hbound y)
  simpa only [ENNReal.ofReal_one, measure_univ, one_mul] using h

theorem norm_eq_one_of_ae_abs_eq_one [IsProbabilityMeasure ν] (f : q.Space ν)
    (hf : ∀ᵐ y ∂ν, |f.1 y| = 1) : ‖f‖ = 1 := by
  apply norm_eq_one_of_modular_eq_one
  change (∫⁻ y, ENNReal.ofReal |f.1 y| ^ q y ∂ν) = 1
  calc
    _ = ∫⁻ _y, (1 : ℝ≥0∞) ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [hf] with y hy
      simp only [hy, ENNReal.ofReal_one, ENNReal.one_rpow]
    _ = 1 := by simp

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (p : Exponent (Ω × Bool))

def fairBitAnchor : p.Space (μ.prod fairBitMeasure) :=
  probabilityBoundedVector p _ (fun _ => 1) measurable_const (by intro x; norm_num)

theorem fairBitAnchor_ae :
    ((fairBitAnchor μ p).1 : Ω × Bool → ℝ) =ᵐ[μ.prod fairBitMeasure] fun _ => 1 :=
  probabilityBoundedVector_ae p _ _ _ _

theorem norm_fairBitAnchor : ‖fairBitAnchor μ p‖ = 1 :=
  norm_eq_one_of_ae_abs_eq_one _ ((fairBitAnchor_ae μ p).mono fun _ hx => by simp [hx])

def fairBitVector (flip : Bool) : p.Space (μ.prod fairBitMeasure) :=
  probabilityBoundedVector p _
    (fun x => if flip then 1 - fairBitReal x.2 else fairBitReal x.2)
    (((measurable_of_countable (fun b =>
      if flip then 1 - fairBitReal b else fairBitReal b))).comp measurable_snd)
    (by intro x; cases flip <;> cases hbit : x.2 <;> norm_num [fairBitReal, hbit])

theorem fairBitVector_ae (flip : Bool) :
    ((fairBitVector μ p flip).1 : Ω × Bool → ℝ) =ᵐ[μ.prod fairBitMeasure]
      fun x => if flip then 1 - fairBitReal x.2 else fairBitReal x.2 :=
  probabilityBoundedVector_ae p _ _ _ _

theorem norm_fairBitVector_le_one (flip : Bool) : ‖fairBitVector μ p flip‖ ≤ 1 :=
  norm_probabilityBoundedVector_le_one p _ _ _ _

theorem norm_fairBitVector_difference :
    ‖fairBitVector μ p false - fairBitVector μ p true‖ = 1 := by
  apply norm_eq_one_of_ae_abs_eq_one
  filter_upwards [fairBitVector_ae μ p false, fairBitVector_ae μ p true,
    AEEqFun.coeFn_sub (fairBitVector μ p false).1 (fairBitVector μ p true).1]
      with x hx hy hsub
  change |((fairBitVector μ p false).1 - (fairBitVector μ p true).1) x| = 1
  rw [hsub, Pi.sub_apply, hx, hy]
  cases hbit : x.2 <;> norm_num [fairBitReal, hbit]

def fairBitVectorName (flip : Bool) :
    ClosedBall (p.Space (μ.prod fairBitMeasure)) (1 : BallRadius) :=
  ⟨fairBitVector μ p flip, by simpa using norm_fairBitVector_le_one μ p flip⟩

def diagonalBitNames : Fin 2 → ClosedBall (p.Space (μ.prod fairBitMeasure)) (1 : BallRadius) :=
  fun _ => fairBitVectorName μ p false

def oppositeBitNames : Fin 2 → ClosedBall (p.Space (μ.prod fairBitMeasure)) (1 : BallRadius) :=
  ![fairBitVectorName μ p false, fairBitVectorName μ p true]

theorem diagonalBitNames_norm_difference :
    ‖(diagonalBitNames μ p 0).1 - (diagonalBitNames μ p 1).1‖ = 0 := by
  simp [diagonalBitNames]

theorem oppositeBitNames_norm_difference :
    ‖(oppositeBitNames μ p 0).1 - (oppositeBitNames μ p 1).1‖ = 1 :=
  norm_fairBitVector_difference μ p

end
end ConditionalKernelsNondividing
