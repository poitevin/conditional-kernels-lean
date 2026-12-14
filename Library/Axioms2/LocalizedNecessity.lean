import Axioms2.LocalizedModular
import Axioms2.Theory

/-! Necessity of the scheduled theory on arbitrary strictly localizable
atomless bases. -/

namespace Axioms2

open ContinuousLogic MeasureTheory Set
open Nakano.Analysis Nakano.ContinuousLogic Nakano.ContinuousLogic.NakanoTheory
open BanachLatticeTheory
open scoped ENNReal

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]
  (parameters : LanguageParameters) (p : Exponent Ω) (μ : Measure Ω)
  (hparameters : parameters.Compatible p) (D : StrictLocalization μ)

local notation "P" => ContinuousLogic.Structure.toPrestructure (standardNakanoStructure parameters p μ hparameters)
local notation "X" => p.Space μ

/-- The scheduled fragmentation axioms hold on every atomless base. -/
theorem atomless_standard_models_fragmentationTheory (hμ : IsAtomlessMeasure μ) :
    Theory.Models (fragmentationTheory parameters standardFragmentationGuardSchedule) P := by
  intro condition hcondition
  rcases hcondition with ⟨⟨weight, n, N, hN, ε, ρ⟩, rfl⟩
  rw [FragmentationAxiom.condition_satisfiedBy_iff]
  intro a ha
  have hpos := ha.1
  simp only [standardFragmentationGuardSchedule] at hpos
  rw [standard_rawNormValue, standard_fragmentationPositivityGuardTerm_val] at hpos
  let f : X := (a 0).1
  have hτ0 : 0 ≤ (weight.1.value : ℝ) := by exact_mod_cast weight.2.1.le
  have hτ1 : (weight.1.value : ℝ) ≤ 1 := by exact_mod_cast weight.2.2.le
  obtain ⟨s, hs, hymod, hzmod⟩ := exists_indicatorPart_modular_split hμ p |f| hτ0 hτ1
  let y : X := Exponent.Space.indicatorPart p |f| s hs
  let z : X := Exponent.Space.indicatorPart p |f| sᶜ hs.compl
  let yBall : (P).Carrier n := ⟨y, (Exponent.Space.norm_indicatorPart_abs_le p f s hs).trans (a 0).2⟩
  let zBall : (P).Carrier n :=
    ⟨z, (Exponent.Space.norm_indicatorPart_abs_le p f sᶜ hs.compl).trans (a 0).2⟩
  let ξ : (P).Assignment (fragmentationTargetContext (parameters := parameters) n) :=
    Fin.cons yBall (Fin.cons zBall a)
  have hdrop : Context.dropPrepend P (fragmentationWitnessSorts (parameters := parameters) n) ξ = a :=
    rfl
  have habs : (0 : Ω →ₘ[μ] ℝ) ≤ |f.1| := by
    rw [← AEEqFun.coeFn_le]
    filter_upwards [AEEqFun.coeFn_zero (α := Ω) (μ := μ) (β := ℝ),
      AEEqFun.coeFn_abs f.1] with ω hzero habs
    rw [hzero, habs]
    exact abs_nonneg _
  have hdec : rawFragmentationDecompositionValue parameters hN P ξ ≤ 7 * ‖|f| - f‖ := by
    apply standard_rawFragmentationDecompositionValue_le parameters p μ hparameters hN
    · exact Exponent.Space.indicatorPart_add_compl p |f| s hs
    · exact Exponent.Space.indicatorPart_nonneg p habs s hs
    · exact Exponent.Space.indicatorPart_nonneg p habs sᶜ hs.compl
    · exact Exponent.Space.norm_indicatorPart_abs_componentOrder_le p f s hs
    · exact Exponent.Space.norm_indicatorPart_abs_componentDisjointness_le p f s hs
    · exact Exponent.Space.norm_indicatorPart_abs_componentOrder_le p f sᶜ hs.compl
    · exact Exponent.Space.norm_indicatorPart_abs_componentDisjointness_le p f sᶜ hs.compl
    · exact Exponent.Space.indicatorPart_abs_inf_compl_eq_zero p f s hs
  have hbal : rawFragmentationBalanceValue parameters weight P ξ = 0 := by
    simp only [rawFragmentationBalanceValue, standard_rawModularValue]
    change |p.realModular μ y - (weight.1.value : ℝ) * p.realModular μ f| +
      |p.realModular μ z - (1 - (weight.1.value : ℝ)) * p.realModular μ f| = 0
    change p.realModular μ y = _ at hymod
    change p.realModular μ z = _ at hzmod
    rw [hymod, hzmod, p.realModular_abs]
    simp
  have htarget : rawFragmentationDecompositionValue parameters hN P ξ +
      rawFragmentationBalanceValue parameters weight P ξ ≤ (ρ.value : ℝ) := by
    rw [hbal, add_zero]
    apply hdec.trans
    rw [← seven_mul_standardFragmentationGuardRadius weight n N ε ρ]
    exact mul_le_mul_of_nonneg_left hpos.le (by norm_num)
  unfold fragmentationResidualFormula
  let excess := Formula.rawExcess
    (Connective.rawSumBound (fragmentationTargetBounds parameters hN))
    ρ.value (fragmentationTargetFormula parameters weight hN)
  have hle := Formula.iInfList_realize_le
    (fragmentationWitnessSorts (parameters := parameters) n)
    (fragmentationOuterContext (parameters := parameters) n) excess P ξ
  rw [hdrop] at hle
  have heq : excess.realize P ξ = trueValue := by
    unfold excess
    rw [Formula.realize_rawExcess, Connective.rawExcess_eq_trueValue_iff]
    simp only [Matrix.cons_val_zero]
    rw [fragmentationTargetFormula_scaledValue]
    exact htarget
  exact le_antisymm (hle.trans_eq heq) bot_le

theorem exists_normOne_supported {s : Set Ω} (hs : MeasurableSet s)
    (hpos : 0 < μ s) (hfin : μ s < ∞) :
    ∃ x : X, ‖x‖ = 1 ∧ 0 ≤ x ∧ ∀ᵐ ω ∂μ, (x : Ω → ℝ) ω ≠ 0 → ω ∈ s := by
  let u : X := ⟨aeIndicator s hs 1, by
    change p.modular μ (aeIndicator s hs 1) < ∞
    rwa [p.modular_aeIndicator_one μ s hs]⟩
  have hne : u ≠ 0 := by
    intro h
    have hzero : p.modular μ u.1 = 0 := h ▸ Exponent.Space.modular_zero p μ
    change p.modular μ (aeIndicator s hs 1) = 0 at hzero
    rw [p.modular_aeIndicator_one μ s hs] at hzero
    exact hpos.ne' hzero
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hne
  let x : X := ‖u‖⁻¹ • u
  have hxnorm : ‖x‖ = 1 := by
    dsimp only [x]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  have hu : 0 ≤ u := by
    change (0 : Ω →ₘ[μ] ℝ) ≤ aeIndicator s hs 1
    apply aeIndicator_nonneg s hs
    rw [← AEEqFun.coeFn_le]
    filter_upwards [AEEqFun.coeFn_zero (α := Ω) (μ := μ) (β := ℝ),
      AEEqFun.coeFn_one (α := Ω) (μ := μ) (β := ℝ)] with ω hzero hone
    rw [hzero, hone]
    exact zero_le_one
  refine ⟨x, hxnorm, smul_nonneg (inv_nonneg.mpr hn.le) hu, ?_⟩
  filter_upwards [AEEqFun.coeFn_smul ‖u‖⁻¹ u.1,
    aeIndicator_coeFn s hs (1 : Ω →ₘ[μ] ℝ)] with ω hsmul hind hne
  by_contra hω
  apply hne
  change ((‖u‖⁻¹ • u.1 : Ω →ₘ[μ] ℝ) : Ω → ℝ) ω = 0
  rw [hsmul]
  change ‖u‖⁻¹ * (aeIndicator s hs (1 : Ω →ₘ[μ] ℝ) : Ω → ℝ) ω = 0
  rw [hind, indicator_of_notMem hω, mul_zero]

include D in
/-- An essential exponent in the given window supplies an exact witness
for the whole test family, on one finite positive-measure element. -/
theorem strictlyLocalizable_standard_satisfies_window
    {interval : WeightedDefect.ExponentInterval} {K : Set ℝ}
    (hessential : p.HasEssentialRange μ K) (window : PinningInterval interval)
    {N : BallRadius} {extraCount : ℕ} (tests : WindowTestFamily N extraCount)
    {t : ℝ} (ht : t ∈ K) (hlo : (window.lower : ℝ) < t) (hhi : t < (window.upper : ℝ)) :
    (pinningCondition parameters window tests).SatisfiedBy P := by
  rw [pinningCondition_satisfiedBy_iff]
  intro η hη
  obtain ⟨s, hs, hspos, hsrange⟩ := p.exists_positive_measure_exponent_between μ hessential
    ht hlo hhi
  obtain ⟨b, hbs, hb, hbpos, hbfin⟩ := D.exists_finite_positive_subset hs hspos
  obtain ⟨x, hxnorm, hx0, hsupport⟩ := exists_normOne_supported p μ hb hbpos hbfin
  have hlower : ∀ᵐ ω ∂μ, (x : Ω → ℝ) ω ≠ 0 → (window.lower : ℝ) ≤ p ω :=
    hsupport.mono fun ω hω hne => (hsrange ω (hbs (hω hne))).1.le
  have hupper : ∀ᵐ ω ∂μ, (x : Ω → ℝ) ω ≠ 0 → p ω ≤ (window.upper : ℝ) :=
    hsupport.mono fun ω hω hne => (hsrange ω (hbs (hω hne))).2.le
  let xBall : ClosedBall X 1 := ⟨x, by simp [hxnorm]⟩
  let ξ : (P).Assignment (pinningContext parameters) := fun _ => xBall
  have hscale (i : Fin (extraCount + 1)) :
      rawPinningScaleDefectValue parameters window tests i P ξ = 0 :=
    standard_rawPinningScaleDefectValue_eq_zero parameters p μ hparameters window tests i
      x hlower hupper ξ rfl
  have hwindow : rawPinningWindowValue parameters window tests P ξ = 0 := by
    unfold rawPinningWindowValue
    simp_rw [hscale]
    simp
  have htarget : rawPinningTargetValue parameters window tests P ξ = 0 := by
    unfold rawPinningTargetValue
    rw [standard_rawNormValue, standard_fragmentationPositivityGuardTerm_val,
      standard_rawNormValue, hwindow]
    change ‖|x| - x‖ + |‖x‖ - 1| + 0 = 0
    rw [abs_of_nonneg hx0, sub_self, norm_zero, hxnorm]
    norm_num
  exact ⟨ξ, htarget ▸ hη⟩

include D in
private theorem localized_models_windowPinningTheory
    (interval : WeightedDefect.ExponentInterval)
    (hessential : p.HasEssentialRange μ (Icc interval.lower interval.upper)) :
    Theory.Models (windowPinningTheory parameters interval) P := by
  rintro condition ⟨⟨window, N, extraCount, tests⟩, rfl⟩
  obtain ⟨t, htLower, htUpper, hlo, hhi⟩ := window.meets
  exact strictlyLocalizable_standard_satisfies_window parameters p μ hparameters D
    hessential window tests ⟨htLower, htUpper⟩ hlo hhi

include D in
/-- Proposition `prop:necessity` for any strictly localizable atomless base. -/
theorem strictlyLocalizable_standard_models (interval : WeightedDefect.ExponentInterval)
    (hμ : IsAtomlessMeasure μ) (hinterval : interval.Contains p)
    (hessential : p.HasEssentialRange μ (Icc interval.lower interval.upper)) :
    Theory.Models (theory parameters interval) P := by
  rw [theory, models_sigmaNakanoScheduledCore_iff,
    models_sigmaNakanoScheduledLogConvexityCore_iff, models_sigmaNakanoScheduledWindowPinningCore_iff,
    models_sigmaNakanoScheduledFragmentationCore_iff]
  exact ⟨⟨⟨⟨standard_models_sigmaNakanoScheduledOrliczCore parameters interval p μ hparameters hinterval,
    atomless_standard_models_fragmentationTheory parameters p μ hparameters hμ⟩,
    localized_models_windowPinningTheory parameters p μ hparameters D interval hessential⟩,
    standard_models_logConvexityTheory parameters p μ hparameters⟩,
    standard_models_partitionTheory parameters interval p μ hparameters hinterval⟩

end
end Axioms2
