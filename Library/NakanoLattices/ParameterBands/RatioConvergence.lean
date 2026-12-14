import NakanoLattices.Conditioning.ConditionalQuantileRescaling
import NakanoLattices.ParameterBands.CutLimits

/-! Norm convergence controls the ratio cuts on the original weighted support. -/

namespace NakanoLattices.BooleanNakanoSpace

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

set_option quotPrecheck false

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joins" => fun a : ℕ → _ => ⨆ j, a j
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤
local instance ratioConvergenceComplete (e : C) : CompleteBooleanAlgebra (Iic e) :=
  principalIdealCompleteBooleanAlgebra e

variable {μ : BooleanSigmaMeasureData C (fun a : ℕ → C => ⨆ j, a j)}
  {p : BooleanNakanoExponent (fun a : ℕ → C => ⨆ j, a j) (fun _ => isLUB_iSup)}
  (a : BooleanNakanoSpace μ p)

local notation "X" => BooleanNakanoSpace μ p
local notation "e" => booleanScalarSupport joins joinLUB a.scalar
local notation "ν" => conditionalScaleSupportMeasure a
local notation "θ" => cutModular (m := μ) (p := p)

/-- Evaluate a ratio in joint Borel coordinates and restrict the resulting
scalar to the anchor's original support. -/
theorem supportRatio_coordinate {Z : Type*} [MeasurableSpace Z]
    (β : SigmaBooleanEvaluation Z C (fun x : ℕ → C => ⨆ j, x j))
    (A F : Z → ℝ) (hA : Measurable A) (hF : Measurable F) (x : X)
    (ha : (coordinateScalar β joinLUB A hA).toRational = a.scalar)
    (hx : (coordinateScalar β joinLUB F hF).toRational = x.scalar) :
    supportRatio a x =
      (coordinateScalar (supportEvaluation a β) joinLUB (fun z => F z / A z) (hF.div hA)).toRational := by
  have hdiv : booleanScalarDiv joins joinLUB x.scalar a.scalar =
      (coordinateScalar β joinLUB (fun z => F z / A z) (hF.div hA)).toRational := by
    rw [← hx, ← ha, booleanScalarDiv_coordinate]
  rw [supportRatio, hdiv]
  exact supportEvaluation_scalar a β _ _

/-- Division by the anchor absorbs its density in the modular, with the
original vector projected onto the anchor's support. -/
theorem supportRatio_modular_eq_projection (x : X) :
    booleanNakanoModular joins joinLUB ν (supportRatio a x) (supportNakanoExponent a).scalar =
      θ (eventProjection e x) := by
  change booleanNakanoModular joins joinLUB ν (supportRatio a x) (conditionalScaleSupportExponent a) =
    θ (eventProjection e x)
  unfold supportRatio
  rw [← modular_mul_restrict, mul_div_eq_projection]

private theorem ratioError_eq_normalizedCut (x y : X) {ε : ℝ} (hε : 0 < ε) :
    booleanStrictErrorCut joins joinLUB (supportRatio a x) (supportRatio a y) ε =
      (booleanScalarAbs joins joinLUB (supportRatio a (ε⁻¹ • (x - y)))).cut 1 := by
  let u : Fin 3 → Scalar := ![a.scalar, x.scalar, y.scalar]
  let β := intrinsicJointBorel joins joinLUB u
  let A : (Fin 3 → ℝ) → ℝ := Function.eval 0
  let F : (Fin 3 → ℝ) → ℝ := Function.eval 1
  let G : (Fin 3 → ℝ) → ℝ := Function.eval 2
  have hA : Measurable A := measurable_pi_apply 0
  have hF : Measurable F := measurable_pi_apply 1
  have hG : Measurable G := measurable_pi_apply 2
  have ea : (coordinateScalar β joinLUB A hA).toRational = a.scalar := jointCoordinate_eq u 0
  have ef : (coordinateScalar β joinLUB F hF).toRational = x.scalar := jointCoordinate_eq u 1
  have eg : (coordinateScalar β joinLUB G hG).toRational = y.scalar := jointCoordinate_eq u 2
  let H z := ε⁻¹ * (F z - G z)
  have hH : Measurable H := (hF.sub hG).const_mul _
  have eh : (coordinateScalar β joinLUB H hH).toRational = (ε⁻¹ • (x - y)).scalar := by
    rw [scalar_smul, scalar_sub, ← ef, ← eg, booleanScalarSub_coordinate, booleanScalarSmul_coordinate]
  rw [supportRatio_coordinate a β A F hA hF x ea ef,
    supportRatio_coordinate a β A G hA hG y ea eg,
    supportRatio_coordinate a β A H hA hH _ ea eh, booleanStrictErrorCut_coordinate,
    booleanScalarAbs_coordinate]
  change (supportEvaluation a β).value {z | ε < |F z / A z - G z / A z|} _ =
    (supportEvaluation a β).value {z | ((1 : ℚ) : ℝ) < |H z / A z|} _
  congr 1
  ext z
  change (ε < |F z / A z - G z / A z|) ↔ ((1 : ℚ) : ℝ) < |H z / A z|
  rw [Rat.cast_one, ← sub_div]
  change (ε < |(F z - G z) / A z|) ↔ 1 < |(ε⁻¹ * (F z - G z)) / A z|
  rw [mul_div_assoc, abs_mul, abs_of_pos (inv_pos.mpr hε), inv_mul_eq_div,
    lt_div_iff₀ hε, one_mul]

/-- On the finite weighted support, the strict ratio-error mass is bounded
by the modular difference at the reciprocal error scale. -/
theorem supportRatio_error_mass_le (x y : X) {ε : ℝ} (hε : 0 < ε) :
    (ν).mass (booleanStrictErrorCut joins joinLUB (supportRatio a x) (supportRatio a y) ε) ≤
      θ (eventProjection e (ε⁻¹ • (x - y))) := by
  rw [ratioError_eq_normalizedCut a x y hε]
  have h := mass_cut_mul_lowerPower_le_modular (m := ν) (p := supportNakanoExponent a)
    (booleanScalarAbs joins joinLUB (supportRatio a (ε⁻¹ • (x - y)))) (t := 1) le_rfl
  rw [Rat.cast_one, Real.one_rpow, ENNReal.ofReal_one, one_mul, booleanNakanoModular_abs,
    supportRatio_modular_eq_projection] at h
  exact h

private theorem modular_le_of_norm_le_one (x : X) (hx : ‖x‖ ≤ 1) : θ x ≤ ENNReal.ofReal ‖x‖ := by
  have h := (booleanNakanoLuxemburgGauge_modular_bounds joins joinLUB μ p.scalar
    p.one_le_lower p.lower_le_upper p.full x.scalar x.finite_modular).2
  rw [← norm_eq_gauge x] at h
  exact h.trans (ENNReal.ofReal_le_ofReal (max_le
    (Real.rpow_le_self_of_le_one (norm_nonneg _) hx p.one_le_lower)
    (Real.rpow_le_self_of_le_one (norm_nonneg _) hx (p.one_le_lower.trans p.lower_le_upper))))

/-- Norm convergence implies convergence in the weighted measure on the
original relative Boolean algebra. -/
theorem supportRatio_error_mass_tendsto_zero {x : ℕ → X} {y : X} (h : Tendsto x atTop (𝓝 y))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (ν).mass
      (booleanStrictErrorCut joins joinLUB (supportRatio a (x n)) (supportRatio a y) ε))
      atTop (𝓝 0) := by
  have hz : Tendsto (fun n => ε⁻¹ • (x n - y)) atTop (𝓝 (0 : X)) := by
    have hy : Tendsto (fun _ : ℕ => y) atTop (𝓝 y) := tendsto_const_nhds
    simpa only [sub_self, smul_zero] using (h.sub hy).const_smul (ε⁻¹)
  have hn : Tendsto (fun n => ‖ε⁻¹ • (x n - y)‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hz.norm
  have he := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hn
  rw [ENNReal.ofReal_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hn.eventually (gt_mem_nhds zero_lt_one)] with n hn₁
  have hproj := norm_eventProjection_le e (ε⁻¹ • (x n - y))
  exact (supportRatio_error_mass_le a _ _ hε).trans
    ((modular_le_of_norm_le_one _ (hproj.trans (le_of_lt hn₁))).trans (ENNReal.ofReal_le_ofReal hproj))

/-- Norm limits retain measurability of the ratios in an original sigma
subalgebra of the weighted support. -/
theorem supportRatio_cut_mem_of_tendsto {x : ℕ → X} {y : X} (h : Tendsto x atTop (𝓝 y))
    (H : BooleanSubalgebra (Iic e)) (hH : IsCountableSupClosed joins H)
    (hcuts : ∀ n q, (supportRatio a (x n)).cut q ∈ H) (q : ℚ) :
    (supportRatio a y).cut q ∈ H := by
  obtain ⟨k, _, hk⟩ := exists_subsequence_cut_eq_tailJoins ν (fun n => supportRatio a (x n))
    (supportRatio a y) (fun ε hε => supportRatio_error_mass_tendsto_zero a h hε)
  let T := {t : ℚ // q < t}
  letI : Nonempty T := ⟨⟨q + 1, lt_add_of_pos_right _ zero_lt_one⟩⟩
  obtain ⟨levels, hlevels⟩ := exists_surjective_nat T
  rw [hk q, ← hlevels.iSup_comp]
  apply hH
  intro j
  apply hH
  intro N
  let f n := (supportRatio a (x (k (N + n)))).cut (levels j).1
  have hcompl := H.compl_mem (hH (fun n => (f n)ᶜ) fun n => H.compl_mem (hcuts _ _))
  simpa only [compl_iSup, compl_compl] using hcompl

end
end NakanoLattices.BooleanNakanoSpace
