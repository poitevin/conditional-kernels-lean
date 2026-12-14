import Axioms2.ModelPartitionWitnesses

/-! Remove the truncation in the compiled logarithmic-convexity clauses
and pass from the scheduled tests to real logarithmic scales. -/

namespace Axioms2

open Set Filter ContinuousLogic Nakano.ContinuousLogic Nakano.ContinuousLogic.NakanoTheory
open BanachLatticeTheory
open scoped Topology

noncomputable section

universe v

variable {parameters : LanguageParameters} {interval : WeightedDefect.ExponentInterval}
  {M : Structure.{0, 0, 0, v} (nakanoSignature parameters)}
  (hM : Theory.Models (reconstructionTheory parameters interval) M.toPrestructure)
  [∀ n, CompleteSpace (M.Carrier n)]

local notation "A" => modelReduct hM
local notation "E" => ClosedBallModel.CompletedSeparatedDirectedPoint (modelReduct hM)
local notation "embed" => ClosedBallModel.ballToCompletedSeparatedDirectedPoint (modelReduct hM)

/-- The logarithm of the modular along a positive exponential ray. -/
def modelLogProfile (x : E) (t : ℝ) : ℝ :=
  Real.log (modelModular hM (Real.exp t • x))

private theorem model_scaled_modular_pos (x : E) (hx : x ≠ 0) {c : ℝ} (hc : 0 < c) :
    0 < modelModular hM (c • x) :=
  lt_of_le_of_ne (modelModular_nonneg hM _)
    (fun h => (smul_ne_zero hc.ne' hx) ((modelModular_eq_zero_iff hM _).mp h.symm))

private theorem continuous_modelLogProfile (x : E) (hx : x ≠ 0) :
    Continuous (modelLogProfile hM x) := by
  apply Continuous.log ((continuous_modelModular hM).comp (Real.continuous_exp.smul continuous_const))
  exact fun t => (model_scaled_modular_pos hM x hx (Real.exp_pos t)).ne'

private theorem modelLogProfile_triple {x : E} (hx : 0 ≤ x) (hx' : x ≠ 0)
    (w : InteriorDyadicWeight) (q : LogConvexityScaleTriple w) :
    modelLogProfile hM x (Real.log (q.middle.value : ℝ)) ≤
      (w.1.value : ℝ) * modelLogProfile hM x (Real.log (q.left.value : ℝ)) +
        (1 - (w.1.value : ℝ)) * modelLogProfile hM x (Real.log (q.right.value : ℝ)) := by
  obtain ⟨n, a, _, ha, _⟩ := model_exists_common_ball hM x x
  let R i := ClosedBallModel.scalarRadius (q.scale i).value n
  let N := max (R 0) (max (R 1) (R 2))
  have hR (i : Fin 3) : R i ≤ N := by
    fin_cases i
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  let bounds : LogConvexityAmbientBounds q n N :=
    ⟨fun i => (ClosedBallModel.scalarRadius_bound (q.scale i).value n).trans (by exact_mod_cast hR i)⟩
  let m := modelModular hM x
  let b (i : Fin 3) := modelModular hM (((q.scale i).value : ℝ) • x)
  have hm : 0 < m := lt_of_le_of_ne (modelModular_nonneg hM x)
    (fun he => hx' ((modelModular_eq_zero_iff hM x).mp he.symm))
  have hb (i : Fin 3) : 0 < b i := model_scaled_modular_pos hM x hx' (q.scale i).realValue_pos
  obtain ⟨d, hd₀, hd⟩ := exists_rat_btwn
    (lt_min hm (lt_min (hb 0) (lt_min (hb 1) (hb 2))))
  let δ : PositiveRational := ⟨d, by exact_mod_cast hd₀⟩
  have hd_m : (δ.value : ℝ) ≤ m := hd.le.trans (min_le_left _ _)
  have hd_b (i : Fin 3) : (δ.value : ℝ) ≤ b i := by
    have h := hd.le.trans (min_le_right m _)
    fin_cases i
    · exact h.trans (min_le_left _ _)
    · exact h.trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact h.trans ((min_le_right _ _).trans (min_le_right _ _))
  have htheory : Theory.Models (logConvexityTheory parameters standardLogConvexityGuardSchedule)
      M.toPrestructure := (models_reconstructionTheory_iff.mp hM).2.1
  have hprofile (i : Fin 3) :
      rawLogConvexityProfileValue parameters q bounds δ i M.toPrestructure (fun _ => a) =
        modelLogProfile hM x (Real.log ((q.scale i).value : ℝ)) - Real.log m := by
    unfold rawLogConvexityProfileValue modelLogProfile
    change Real.log (max (rawModularValue parameters M.toPrestructure N
      ((A).ballSmul (q.scale i).value n N (bounds.scaleBound i) a)) (δ.value : ℝ)) -
        Real.log (max (rawModularValue parameters M.toPrestructure n a) (δ.value : ℝ)) = _
    rw [← modelModular_ball hM, (A).ballToCompleted_ballSmul, ← modelModular_ball hM, ha,
      max_eq_left (hd_b i), max_eq_left hd_m, Real.exp_log (q.scale i).realValue_pos]
  apply le_of_rational_tolerances
  intro ρ
  let σ := standardLogConvexityGuardSchedule w q n N δ ρ
  have h := (LogConvexityAxiom.condition_satisfiedBy_iff parameters
    standardLogConvexityGuardSchedule w q n N bounds δ ρ M.toPrestructure).mp
      (htheory _ ⟨.atTolerance w q n N bounds δ ρ, rfl⟩) (fun _ => a)
  have hguard := model_positivity_guard_zero hM n a (ha.symm ▸ hx)
  have hmod : rawModularValue parameters M.toPrestructure n a = m := by
    rw [← modelModular_ball hM, ha]
  have hdefect := h ⟨hguard ▸ σ.realValue_pos, by
    have hp := σ.realValue_pos
    simpa only [hmod, max_eq_right (sub_nonpos.mpr hd_m)] using hp⟩
  unfold rawLogConvexityTargetValue at hdefect
  rw [hprofile 0, hprofile 1, hprofile 2] at hdefect
  change max (modelLogProfile hM x (Real.log (q.middle.value : ℝ)) - Real.log m -
      (w.1.value : ℝ) * (modelLogProfile hM x (Real.log (q.left.value : ℝ)) - Real.log m) -
      (1 - (w.1.value : ℝ)) *
        (modelLogProfile hM x (Real.log (q.right.value : ℝ)) - Real.log m)) 0 ≤ _ at hdefect
  linarith only [(le_max_left _ _).trans hdefect]

/-- Positive rational bases raised to integer powers supply exact scale
triples for the prescribed dyadic interpolation weight. -/
private def rationalScaleTriple (w : InteriorDyadicWeight) (a b : PositiveRational) :
    LogConvexityScaleTriple w := by
  let D := 2 ^ w.1.exponent
  let k := w.1.numerator
  have hD : 0 < D := by dsimp [D]; positivity
  have hk : k ≤ D := w.1.numerator_le
  refine ⟨⟨a.value ^ D, pow_pos a.positive _⟩,
    ⟨a.value ^ k * b.value ^ (D - k), mul_pos (pow_pos a.positive _) (pow_pos b.positive _)⟩,
    ⟨b.value ^ D, pow_pos b.positive _⟩, ?_⟩
  simp only [Rat.cast_mul, Rat.cast_pow]
  rw [Real.log_mul (pow_ne_zero _ a.realValue_pos.ne') (pow_ne_zero _ b.realValue_pos.ne')]
  simp only [Real.log_pow, DyadicWeight.value, Rat.cast_div, Rat.cast_natCast, Nat.cast_sub hk]
  change _ = (k : ℝ) / D * ((D : ℝ) * _) + (1 - (k : ℝ) / D) * ((D : ℝ) * _)
  have hn : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  field_simp

/-- Rational tests at an interior dyadic weight give the inequality at
arbitrary real log scales for the same weight. -/
private theorem modelLogProfile_dyadic_interior {x : E} (hx : 0 ≤ x) (hx' : x ≠ 0)
    (w : InteriorDyadicWeight) (s t : ℝ) :
    modelLogProfile hM x ((w.1.value : ℝ) * s + (1 - (w.1.value : ℝ)) * t) ≤
      (w.1.value : ℝ) * modelLogProfile hM x s + (1 - (w.1.value : ℝ)) * modelLogProfile hM x t := by
  let D : ℕ := 2 ^ w.1.exponent
  have hD : (D : ℝ) ≠ 0 := by dsimp [D]; positivity
  let a (v : ℝ) (n : ℕ) : PositiveRational :=
    ⟨(positiveDyadicCeiling (Real.exp (v / D)) n).value, (positiveDyadicCeiling _ _).value_pos⟩
  let u (v : ℝ) (n : ℕ) := (D : ℝ) * Real.log ((a v n).value : ℝ)
  have hu (v : ℝ) : Tendsto (u v) atTop (𝓝 v) := by
    have ha : Tendsto (fun n => ((a v n).value : ℝ)) atTop (𝓝 (Real.exp (v / D))) :=
      tendsto_positiveDyadicCeiling (Real.exp_nonneg _)
    have h := ((Real.continuousAt_log (Real.exp_pos (v / D)).ne').tendsto.comp ha).const_mul (D : ℝ)
    have hv : (D : ℝ) * (v / D) = v := by rw [mul_comm, div_mul_cancel₀ _ hD]
    rw [Real.log_exp, hv] at h
    exact h
  have hc := continuous_modelLogProfile hM x hx'
  have hleft := hc.continuousAt.tendsto.comp
    (((hu s).const_mul (w.1.value : ℝ)).add ((hu t).const_mul (1 - (w.1.value : ℝ))))
  have hs := hc.continuousAt.tendsto.comp (hu s)
  have ht := hc.continuousAt.tendsto.comp (hu t)
  apply le_of_tendsto_of_tendsto' hleft
    ((hs.const_mul (w.1.value : ℝ)).add (ht.const_mul (1 - (w.1.value : ℝ))))
  intro n
  let q := rationalScaleTriple w (a s n) (a t n)
  have h := modelLogProfile_triple hM hx hx' w q
  rw [q.logarithmicRelation] at h
  simpa only [q, rationalScaleTriple, Rat.cast_pow, Real.log_pow, u, D] using h

private theorem modelLogProfile_dyadic {x : E} (hx : 0 ≤ x) (hx' : x ≠ 0)
    (w : DyadicWeight) (s t : ℝ) :
    modelLogProfile hM x ((w.value : ℝ) * s + (1 - (w.value : ℝ)) * t) ≤
      (w.value : ℝ) * modelLogProfile hM x s + (1 - (w.value : ℝ)) * modelLogProfile hM x t := by
  rcases w.value_nonneg.eq_or_lt with h₀ | h₀
  · simp [← h₀]
  rcases w.value_le_one.eq_or_lt with h₁ | h₁
  · simp [h₁]
  exact modelLogProfile_dyadic_interior hM hx hx' ⟨w, h₀, h₁⟩ s t

/-- The exact logarithmic profile of a nonzero positive vector is convex
on the entire real log scale. -/
theorem modelLogProfile_convex {x : E} (hx : 0 ≤ x) (hx' : x ≠ 0) :
    ConvexOn ℝ univ (modelLogProfile hM x) := by
  refine ⟨convex_univ, fun s _ t _ c d hc hd hcd => ?_⟩
  have hc' : c ≤ 1 := by linarith
  let w (n : ℕ) := dyadicWeightFloor c hc' n
  have hw := tendsto_dyadic_weight hc hc'
  let G := modelLogProfile hM x
  have hG := continuous_modelLogProfile hM x hx'
  have hleft : Continuous (fun q : ℝ => G (q * s + (1 - q) * t)) :=
    hG.comp ((continuous_id.mul continuous_const).add
      ((continuous_const.sub continuous_id).mul continuous_const))
  have hright : Continuous (fun q : ℝ => q * G s + (1 - q) * G t) :=
    (continuous_id.mul continuous_const).add ((continuous_const.sub continuous_id).mul continuous_const)
  have h := le_of_tendsto_of_tendsto' (hleft.continuousAt.tendsto.comp hw)
    (hright.continuousAt.tendsto.comp hw) (fun n => modelLogProfile_dyadic hM hx hx' (w n) s t)
  change G (c * s + (1 - c) * t) ≤ c * G s + (1 - c) * G t at h
  simpa only [smul_eq_mul, show 1 - c = d by linarith] using h

end
end Axioms2
