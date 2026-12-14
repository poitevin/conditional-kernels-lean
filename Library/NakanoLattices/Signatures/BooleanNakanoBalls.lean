import NakanoLattices.MeasureAlgebras.BooleanNakanoCompleteness
import NakanoLattices.Signatures.ManyBall
import Nakano.ContinuousLogic.LogConvexityModelTheory
import Nakano.ContinuousLogic.StandardModelTheory

/-! The many-ball signature and its unguarded axioms on the original cut lattice. -/

namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing ContinuousLogic MeasureTheory Set
  Nakano.ContinuousLogic Nakano.ContinuousLogic.NakanoTheory
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

variable {C : Type*} [BooleanAlgebra C] {cSup : (ℕ → C) → C}
  {hcSup : ∀ a, IsLUB (range a) (cSup a)}
  {m : BooleanSigmaMeasureData C cSup} {p : BooleanNakanoExponent cSup hcSup}

local notation "X" => BooleanNakanoSpace m p

local notation "Θ" => cutModular (m := m) (p := p)

private theorem exponentInterval_subset : Icc p.lower p.upper ⊆ Icc 1 p.upper :=
  fun _ h => ⟨p.one_le_lower.trans h.1, h.2⟩

theorem convexOn_realCutModular : ConvexOn ℝ univ (fun x : X => (Θ x).toReal) :=
  convexOn_booleanNakanoModular_toReal m scalar p.scalar scalar_smul scalar_add finite_modular

local notation "E" => Icc p.lower p.upper

/-- Hölder on the original exponent law gives the geometric modular inequality. -/
theorem cutModular_geometric_scale_le (x : X) {a b d w : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hw : 0 < w) (hw₁ : w < 1)
    (hlog : Real.log d = w * Real.log a + (1 - w) * Real.log b) :
    Θ (d • x) ≤ Θ (a • x) ^ w * Θ (b • x) ^ (1 - w) := by
  let σ := booleanExponentDistribution cSup hcSup m x.scalar p.scalar E
  have h₁ : E ⊆ Ici 1 := fun _ h => p.one_le_lower.trans h.1
  have htest (t : ℝ) (ht : 0 < t) :
      Θ (t • x) = ∫⁻ q : E, ENNReal.ofReal (t ^ (q : ℝ)) ∂σ := by
    exact booleanNakanoModular_smul_eq_lintegral cSup hcSup m x.scalar p.scalar measurableSet_Icc h₁ p.full ht
  have htestMeas (t : ℝ) (ht : 0 < t) : AEMeasurable (fun q : E => ENNReal.ofReal (t ^ (q : ℝ))) σ :=
    ((Real.continuous_const_rpow ht.ne').comp continuous_subtype_val).measurable.ennreal_ofReal.aemeasurable
  have he (q : E) : ENNReal.ofReal (d ^ (q : ℝ)) =
      ENNReal.ofReal (a ^ (q : ℝ)) ^ w * ENNReal.ofReal (b ^ (q : ℝ)) ^ (1 - w) := by
    have hwd : 0 ≤ 1 - w := sub_nonneg.mpr hw₁.le
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg ha.le _) hw.le,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hb.le _) hwd,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.rpow_nonneg ha.le _) _)]
    congr 1
    rw [Nakano.Analysis.scale_eq_rpow_mul_rpow ha hd hb hlog,
      Real.mul_rpow (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg hb.le _),
      ← Real.rpow_mul ha.le, ← Real.rpow_mul hb.le, ← Real.rpow_mul ha.le, ← Real.rpow_mul hb.le]
    rw [mul_comm w (q : ℝ), mul_comm (1 - w) (q : ℝ)]
  rw [htest d hd, htest a ha, htest b hb, lintegral_congr he]
  exact ENNReal.lintegral_mul_norm_pow_le (htestMeas a ha) (htestMeas b hb)
    hw.le (sub_nonneg.mpr hw₁.le) (by ring)

/-- The real modular has the corresponding truncated logarithmic bound. -/
theorem log_max_cutModular_geometric_scale_le (x : X) {a b d δ w : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hδ : 0 < δ) (hw : 0 < w) (hw₁ : w < 1)
    (hlog : Real.log d = w * Real.log a + (1 - w) * Real.log b) :
    Real.log (max (Θ (d • x)).toReal δ) ≤
      w * Real.log (max (Θ (a • x)).toReal δ) + (1 - w) * Real.log (max (Θ (b • x)).toReal δ) := by
  have h := cutModular_geometric_scale_le x ha hb hd hw hw₁ hlog
  have hfin : Θ (a • x) ^ w * Θ (b • x) ^ (1 - w) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hw.le (a • x).finite_modular.ne)
      (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hw₁.le) (b • x).finite_modular.ne)
  apply Nakano.Analysis.log_max_geometric_le ENNReal.toReal_nonneg ENNReal.toReal_nonneg hδ hw hw₁
  simpa only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] using ENNReal.toReal_mono hfin h

variable (L : LanguageParameters) (hL : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)

include hL in
theorem cutModular_toReal_le_modularBound (n : BallRadius) (x : ClosedBall X n) :
    (Θ x.1).toReal ≤ modularBound L n := by
  have h := booleanNakanoModular_le_modularBound m (fun f : X => f.scalar) p.scalar scalar_smul
    measurableSet_Icc exponentInterval_subset p.full L hL
    (fun f hf => (norm_le_one_iff_modular_le_one f).mp hf) n x.2
  simpa only [ENNReal.coe_toReal] using ENNReal.toReal_mono ENNReal.coe_ne_top h

include hL in
theorem abs_cutModular_toReal_sub_le_on_ball (n : BallRadius) (x y : ClosedBall X n) :
    |(Θ x.1).toReal - (Θ y.1).toReal| ≤
      ((modularBound L (n + n) : ℝ) / (n : ℕ)) * ‖x.1 - y.1‖ :=
  abs_booleanNakanoModular_toReal_sub_le_on_ball m (fun f : X => f.scalar) p.scalar scalar_smul
    measurableSet_Icc exponentInterval_subset p.full L hL
    (fun f hf => (norm_le_one_iff_modular_le_one f).mp hf) scalar_add n x.2 y.2

/-- The metric sorts are the closed balls of the original finite-modular cut lattice. -/
def originalBallStructure : Structure (nakanoSignature L) :=
  modularLatticeStructure L Θ (cutModular_toReal_le_modularBound L hL)
    (abs_cutModular_toReal_sub_le_on_ball L hL)

local notation "P" => (originalBallStructure (m := m) L hL).toPrestructure

theorem originalBallStructure_rawModularValue (n : BallRadius) (x : ClosedBall X n) :
    rawModularValue L P n x = (Θ x.1).toReal := by
  change (modularBound L n : ℝ) * ((Θ x.1).toReal / (modularBound L n : ℝ)) = _
  have hn : (modularBound L n : ℝ) ≠ 0 := by exact_mod_cast (modularBound_pos L n).ne'
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ hn]

theorem originalBallStructure_rawNormValue (n : BallRadius) (x : ClosedBall X n) :
    rawNormValue L P n x = ‖x.1‖ := by
  change ((n : ℕ) : ℝ) * (‖x.1‖ / (n : ℕ)) = _
  have hn : ((n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast n.pos.ne'
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ hn]

local notation "interval" => (⟨p.lower, p.upper, p.one_le_lower, p.lower_le_upper⟩ :
  WeightedDefect.ExponentInterval)

private theorem faithfulness_bound (x : X) (e : PositiveRational) (he : (e.value : ℝ) < ‖x‖) :
    faithfulnessLowerBound interval e ≤ (Θ x).toReal := by
  have hscale := (booleanNakanoLuxemburgGauge_modular_bounds cSup hcSup m p.scalar p.one_le_lower
    p.lower_le_upper p.full x.scalar x.finite_modular).1
  rw [← norm_eq_gauge x] at hscale
  have hr : 0 ≤ p.lower := zero_le_one.trans p.one_le_lower
  have hs : 0 ≤ p.upper := hr.trans p.lower_le_upper
  have hmin := min_le_min (Real.rpow_le_rpow e.realValue_pos.le he.le hr)
    (Real.rpow_le_rpow e.realValue_pos.le he.le hs)
  have hnonneg : 0 ≤ faithfulnessLowerBound interval e :=
    le_min (Real.rpow_nonneg e.realValue_pos.le _) (Real.rpow_nonneg e.realValue_pos.le _)
  rw [← ENNReal.toReal_ofReal hnonneg]
  exact ENNReal.toReal_mono x.finite_modular.ne ((ENNReal.ofReal_le_ofReal hmin).trans hscale)

/-- The lattice axioms, modular normalization and faithfulness, convexity,
power bounds, and doubling hold on the intrinsic many-ball structure. -/
theorem originalBallStructure_models_nonanalyticCore :
    Theory.Models (sigmaNakanoNonanalyticCore L interval) P := by
  rw [models_sigmaNakanoNonanalyticCore_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [models_sigmaBL_iff]
    exact BanachLatticeTheory.standard_models_closedBallCoreTheory
  · rintro _ ⟨⟨n⟩, rfl⟩
    rw [ModularZeroAxiom.condition_satisfiedBy_iff, originalBallStructure_rawModularValue]
    change (Θ (0 : X)).toReal = 0
    simp only [cutModular, scalar_zero, booleanNakanoModular_zero, ENNReal.toReal_zero]
  · rintro _ ⟨⟨e, n⟩, rfl⟩
    rw [FaithfulnessAxiom.condition_satisfiedBy_iff]
    intro assignment
    rw [originalBallStructure_rawNormValue, originalBallStructure_rawModularValue]
    exact or_iff_not_imp_left.mpr fun h => faithfulness_bound (assignment 0).1 e (lt_of_not_ge h)
  · rintro _ ⟨⟨w, n, k, hl, hr⟩, rfl⟩
    rw [ConvexityAxiom.condition_satisfiedBy_iff]
    intro assignment
    simp only [originalBallStructure_rawModularValue]
    change (Θ (((1 - (w.value : ℚ) : ℚ) : ℝ) • (assignment 0).1 +
      ((w.value : ℚ) : ℝ) • (assignment 1).1)).toReal ≤
      (1 - (w.value : ℝ)) * (Θ (assignment 0).1).toReal + (w.value : ℝ) * (Θ (assignment 1).1).toReal
    have hw₀ : 0 ≤ (w.value : ℝ) := by exact_mod_cast w.value_nonneg
    have hw₁ : 0 ≤ 1 - (w.value : ℝ) := sub_nonneg.mpr (by exact_mod_cast w.value_le_one)
    have hc := (convexOn_realCutModular (m := m) (p := p)).2
      (mem_univ (assignment 0).1) (mem_univ (assignment 1).1) hw₁ hw₀ (by ring)
    simpa only [Rat.cast_sub, Rat.cast_one, smul_eq_mul] using hc
  · rintro _ ⟨⟨scale, n, k, hscale⟩, rfl⟩
    rw [ScalingWindowAxiom.condition_satisfiedBy_iff]
    intro assignment
    simp only [originalBallStructure_rawModularValue]
    let x := (assignment 0).1
    change min ((scale.value : ℝ) ^ p.lower) ((scale.value : ℝ) ^ p.upper) * (Θ x).toReal ≤
        (Θ ((scale.value : ℝ) • x)).toReal ∧
      (Θ ((scale.value : ℝ) • x)).toReal ≤
        max ((scale.value : ℝ) ^ p.lower) ((scale.value : ℝ) ^ p.upper) * (Θ x).toReal
    exact booleanNakanoModular_toReal_scale_bounds cSup hcSup m p.scalar p.one_le_lower p.full
      x.scalar x.finite_modular (by exact_mod_cast scale.value_pos)
  · rintro _ ⟨⟨n, k, hscale⟩, rfl⟩
    rw [DeltaTwoAxiom.condition_satisfiedBy_iff]
    intro assignment
    simp only [originalBallStructure_rawModularValue]
    let x := (assignment 0).1
    change (Θ ((2 : ℝ) • x)).toReal ≤ (L.k₀ : ℝ) * (Θ x).toReal
    have h := booleanNakanoModular_deltaTwo cSup hcSup m x.scalar p.scalar measurableSet_Icc
      exponentInterval_subset p.full
    have hle : Θ ((2 : ℝ) • x) ≤ (L.k₀ : ℝ≥0∞) * Θ x :=
      h.trans (mul_le_mul_of_nonneg_right hL (zero_le _))
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast] using
      (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) x.finite_modular.ne) hle)

/-- The logarithmic-convexity target vanishes on the original modular balls. -/
theorem originalBallStructure_rawLogConvexityTargetValue_eq_zero
    (weight : InteriorDyadicWeight) (scales : LogConvexityScaleTriple weight)
    {n N : BallRadius} (ambient : LogConvexityAmbientBounds scales n N) (δ : PositiveRational)
    (assignment : (P).Assignment (logConvexityContext L n)) :
    rawLogConvexityTargetValue L weight scales ambient δ P assignment = 0 := by
  let x : X := (assignment 0).1
  have hw₀ : 0 < (weight.1.value : ℝ) := by exact_mod_cast weight.2.1
  have hw₁ : (weight.1.value : ℝ) < 1 := by exact_mod_cast weight.2.2
  have hconv := log_max_cutModular_geometric_scale_le x scales.left.realValue_pos
    scales.right.realValue_pos scales.middle.realValue_pos δ.realValue_pos hw₀ hw₁ scales.logarithmicRelation
  have hterm (i : Fin 3) : ((logConvexityScaledTerm L scales ambient i).realize P assignment).1 =
      (((scales.scale i).value : ℚ) : ℝ) • x := rfl
  unfold rawLogConvexityTargetValue rawLogConvexityProfileValue
  simp only [originalBallStructure_rawModularValue, hterm, LogConvexityScaleTriple.scale,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  change max
    ((Real.log (max (Θ ((scales.middle.value : ℝ) • x)).toReal (δ.value : ℝ)) -
        Real.log (max (Θ x).toReal (δ.value : ℝ))) -
      (weight.1.value : ℝ) *
        (Real.log (max (Θ ((scales.left.value : ℝ) • x)).toReal (δ.value : ℝ)) -
          Real.log (max (Θ x).toReal (δ.value : ℝ))) -
      (1 - (weight.1.value : ℝ)) *
        (Real.log (max (Θ ((scales.right.value : ℝ) • x)).toReal (δ.value : ℝ)) -
          Real.log (max (Θ x).toReal (δ.value : ℝ)))) 0 = 0
  rw [max_eq_right]
  linarith

theorem originalBallStructure_models_logConvexityTheory :
    Theory.Models (logConvexityTheory L standardLogConvexityGuardSchedule) P := by
  rintro _ ⟨⟨w, scales, n, N, ambient, δ, ρ⟩, rfl⟩
  rw [LogConvexityAxiom.condition_satisfiedBy_iff]
  intro assignment _
  rw [originalBallStructure_rawLogConvexityTargetValue_eq_zero]
  exact ρ.realValue_pos.le

end
end NakanoLattices.BooleanNakanoSpace
