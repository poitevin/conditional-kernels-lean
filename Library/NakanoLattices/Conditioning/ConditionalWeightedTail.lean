import NakanoLattices.Conditioning.ConditionalQuantileThresholds

/-! A conditional lower bound for an event controls the mass contributed
by that event under any conditioning-measurable weight. -/

namespace NakanoLattices

open Filter MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joinSeq" => fun a : ℕ → C => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤
local notation "constS" => booleanScalarConst joinSeq joinLUB
local notation "χ" => booleanScalarIndicator joinSeq joinLUB
local notation "mulS" => booleanScalarMul joinSeq joinLUB
local notation "weight" => booleanWeightedEventMass joinSeq joinLUB

variable (μ : BooleanSigmaMeasureData C (fun a : ℕ → C => ⨆ n, a n))
  (hμ : μ.mass ⊤ ≠ ∞) (H : BooleanSubalgebra C)
  (hH : IsCountableSupClosed (fun a : ℕ → C => ⨆ n, a n) H)

local notation "PrH" => booleanEventProbability μ hμ H hH

private theorem ofReal_truncate_iSup (x : ℝ) :
    (⨆ n : ℕ, ENNReal.ofReal (max 0 (min x n))) = ENNReal.ofReal x := by
  refine le_antisymm (iSup_le fun n => ?_) ?_
  · by_cases hx : 0 ≤ x
    · exact ENNReal.ofReal_le_ofReal (max_le hx (min_le_left _ _))
    · rw [max_eq_left ((min_le_left _ _).trans (le_of_not_ge hx)), ENNReal.ofReal_zero]
      exact bot_le
  · obtain ⟨n, hn⟩ := exists_nat_ge x
    exact (ENNReal.ofReal_le_ofReal (le_max_right 0 x)).trans
      (by simpa only [min_eq_left hn] using
        le_iSup (fun k : ℕ => ENNReal.ofReal (max 0 (min x k))) n)

/-- If an event has conditional probability at least `k`, it captures at
least the fraction `k` of a conditioning-measurable weight on each original
conditioning event. Bounded pullout is applied to truncations, and the
resulting bound allows infinite positive integrals. -/
theorem booleanWeightedEventMass_of_conditionalProbability_ge (w : Scalar)
    (hw : ∀ q, w.cut q ∈ H) (a c : C) (hc : c ∈ H) (k : ℝ) (hk : 0 ≤ k)
    (hprob : constS k ≤ PrH a) :
    ENNReal.ofReal k * weight μ w c ≤ weight μ w (c ⊓ a) := by
  let z : Fin 3 → Scalar := ![w, PrH a, χ a]
  let β := intrinsicJointBorel joinSeq joinLUB z
  let W : (Fin 3 → ℝ) → ℝ := Function.eval 0
  let U : (Fin 3 → ℝ) → ℝ := Function.eval 1
  let F : (Fin 3 → ℝ) → ℝ := Function.eval 2
  have hW : Measurable W := measurable_pi_apply 0
  have hU : Measurable U := measurable_pi_apply 1
  have hF : Measurable F := measurable_pi_apply 2
  have eW : (coordinateScalar β joinLUB W hW).toRational = w := jointCoordinate_eq z 0
  have eU : (coordinateScalar β joinLUB U hU).toRational = PrH a := jointCoordinate_eq z 1
  let A := F ⁻¹' Ioi 0
  have hA : MeasurableSet A := hF measurableSet_Ioi
  have ea : β.value A hA = a := by
    simpa [A, F, β, z] using intrinsicJointBorel_coordinateCut joinSeq joinLUB z 2 0
  let J := A.indicator (fun _ => (1 : ℝ))
  have hJ : Measurable J := measurable_const.indicator hA
  have eJ : (coordinateScalar β joinLUB J hJ).toRational = χ a := by
    have h := (booleanScalarIndicator_coordinate β A hA).symm
    rw [ea] at h
    exact h
  let ρ := coordinateEventDistribution β μ c
  have hρε : ρ.restrict A = coordinateEventDistribution β μ (c ⊓ a) := by
    rw [coordinateEventDistribution_restrict μ β c hA, ea]
  have hUk : ∀ᵐ x ∂ρ, k ≤ U x :=
    coordinateEventDistribution_ae_le β μ c (f := fun _ => k) measurable_const hU
      ((booleanScalarConst_coordinate joinSeq joinLUB β k).ge.trans (hprob.trans eU.ge))
  have hUbd : BooleanScalarBoundedBy 1 (PrH a) := (booleanEventProbability_spec μ hμ H hH a).1
  have hJbd : BooleanScalarBoundedBy 1 (χ a) := by
    rw [← eJ]
    exact coordinate_boundedBy_of_pointwise β J hJ 1 (fun x => by
      by_cases hx : x ∈ A <;> simp [J, hx])
  let B (n : ℕ) (x : Fin 3 → ℝ) := max 0 (min (W x) n)
  have hB (n : ℕ) : Measurable (B n) := measurable_const.max (hW.min measurable_const)
  have hB₀ (n : ℕ) (x : Fin 3 → ℝ) : 0 ≤ B n x := le_max_left _ _
  have htrunc (n : ℕ) :
      ENNReal.ofReal k * (∫⁻ x, ENNReal.ofReal (B n x) ∂ρ) ≤
        ∫⁻ x, ENNReal.ofReal (W x) ∂ρ.restrict A := by
    let ψ := (coordinateScalar β joinLUB (B n) (hB n)).toRational
    have hψbd : BooleanScalarBoundedBy (n : ℝ≥0) ψ :=
      coordinate_boundedBy_of_pointwise β (B n) (hB n) _ (fun x => by
        rw [abs_of_nonneg (hB₀ n x), NNReal.coe_natCast]
        exact max_le (Nat.cast_nonneg _) (min_le_right _ _))
    have hψH (q : ℚ) : ψ.cut q ∈ H := by
      let G (s : ℝ) := max 0 (min s n)
      have hG : Measurable G := measurable_const.max (measurable_id.min measurable_const)
      exact conditioning_coordinateValue_mem μ hμ H hH β W hW (eW.symm ▸ hw)
        (hG (measurableSet_Ioi (a := (q : ℝ))))
    have hpull := booleanSignedEventIntegral_mul_of_conditioning μ hμ H hH ψ (χ a) (PrH a)
      (n : ℝ≥0) 1 hψbd hJbd hUbd hψH (booleanEventProbability_spec μ hμ H hH a).2 c hc
    have eu := booleanScalarMul_coordinate joinSeq joinLUB β (B n) U (hB n) hU
    have ej := booleanScalarMul_coordinate joinSeq joinLUB β (B n) J (hB n) hJ
    change mulS ψ (coordinateScalar β joinLUB U hU).toRational =
      (coordinateScalar β joinLUB (fun x => B n x * U x) ((hB n).mul hU)).toRational at eu
    change mulS ψ (coordinateScalar β joinLUB J hJ).toRational =
      (coordinateScalar β joinLUB (fun x => B n x * J x) ((hB n).mul hJ)).toRational at ej
    rw [eU] at eu
    rw [eJ] at ej
    have hiU := eventCoordinate_integrable μ hμ β c ((hB n).mul hU)
      (eu ▸ booleanScalarBoundedBy_mul μ hψbd hUbd)
    have hiJ := eventCoordinate_integrable μ hμ β c ((hB n).mul hJ)
      (ej ▸ booleanScalarBoundedBy_mul μ hψbd hJbd)
    rw [eu, ej, booleanSignedEventIntegral_coordinate β μ c _ _ hiU,
      booleanSignedEventIntegral_coordinate β μ c _ _ hiJ] at hpull
    have hposU : 0 ≤ᵐ[ρ] (fun x => B n x * U x) := by
      filter_upwards [hUk] with x hx
      exact mul_nonneg (hB₀ n x) (hk.trans hx)
    have hposJ : 0 ≤ᵐ[ρ] (fun x => B n x * J x) :=
      ae_of_all _ fun x => mul_nonneg (hB₀ n x) (by by_cases hx : x ∈ A <;> simp [J, hx])
    have hlin := congrArg ENNReal.ofReal hpull
    rw [ofReal_integral_eq_lintegral_ofReal hiU hposU, ofReal_integral_eq_lintegral_ofReal hiJ hposJ] at hlin
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal (B n x * U x) ∂ρ := by
        rw [← lintegral_const_mul _ (hB n).ennreal_ofReal]
        apply lintegral_mono_ae
        filter_upwards [hUk] with x hx
        rw [← ENNReal.ofReal_mul hk, mul_comm k]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hx (hB₀ n x))
      _ = ∫⁻ x, ENNReal.ofReal (B n x * J x) ∂ρ := hlin
      _ = ∫⁻ x, ENNReal.ofReal (B n x) ∂ρ.restrict A := by
        rw [← lintegral_indicator hA]
        apply lintegral_congr
        intro x
        by_cases hx : x ∈ A <;> simp [J, hx]
      _ ≤ _ := by
        apply lintegral_mono
        intro x
        by_cases hx : 0 ≤ W x
        · exact ENNReal.ofReal_le_ofReal (max_le hx (min_le_left _ _))
        · simp [B, max_eq_left ((min_le_left _ _).trans (le_of_not_ge hx)), ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hx)]
  have hlimit : (∫⁻ x, ENNReal.ofReal (W x) ∂ρ) =
      ⨆ n : ℕ, ∫⁻ x, ENNReal.ofReal (B n x) ∂ρ := by
    rw [← lintegral_iSup (fun n => (hB n).ennreal_ofReal)]
    · exact lintegral_congr (fun x => (ofReal_truncate_iSup (W x)).symm)
    · intro i j hij x
      exact ENNReal.ofReal_le_ofReal (max_le_max_left _ (min_le_min_left _ (by exact_mod_cast hij)))
  rw [← eW, booleanWeightedEventMass, booleanWeightedEventMass, booleanPositiveIntegral_on_coordinate,
    booleanPositiveIntegral_on_coordinate]
  change ENNReal.ofReal k * (∫⁻ x, ENNReal.ofReal (W x) ∂ρ) ≤
    ∫⁻ x, ENNReal.ofReal (W x) ∂coordinateEventDistribution β μ (c ⊓ a)
  rw [← hρε, hlimit, ENNReal.mul_iSup]
  exact iSup_le htrunc

end
end NakanoLattices
