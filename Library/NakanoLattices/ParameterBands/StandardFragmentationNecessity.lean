import Axioms2.PartitionCorrection
import Axioms2.LocalizedNecessity
import ConditionalKernelsNondividing.RegularAtomlessness
import Nakano.Analysis.EssentialRange

/-! The splitting obstruction on a positive singleton of a coordinate measure. -/

namespace NakanoLattices

open Axioms2 ConditionalKernelsNondividing ContinuousLogic GurarijBanachLattice MeasureTheory
  Nakano.Analysis Nakano.ContinuousLogic Nakano.ContinuousLogic.NakanoTheory Set
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

variable {Ω : Type*} [MeasurableSpace Ω] (p : Exponent Ω) (μ : Measure Ω)
  (L : LanguageParameters) (hL : L.Compatible p)

local notation "X" => p.Space μ
local notation "P" => (standardNakanoStructure L p μ hL).toPrestructure
local notation "Θ" => p.realModular μ
local instance fragmentationCoordinateBanachLattice : RealBanachLattice X where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

private theorem standard_exists_approx_half_component
    (hfrag : Theory.Models (fragmentationTheory L standardFragmentationGuardSchedule) P)
    {n : BallRadius} (a : ClosedBall X n) (ha : 0 ≤ a.1)
    (hmass : 0 < Θ a.1) {η : ℝ} (hη : 0 < η) :
    ∃ y : ClosedBall X n,
      ‖|y.1| - y.1‖ + ‖y.1 - (y.1 ⊓ a.1)‖ ≤ η ∧
      ‖y.1 ⊓ (a.1 - y.1)‖ ≤ η ∧
      |Θ y.1 - Θ a.1 / 2| < η := by
  let weight : InteriorDyadicWeight := ⟨⟨1, 1, by norm_num⟩, by norm_num [DyadicWeight.value]⟩
  have hweight : (weight.1.value : ℝ) = 1 / 2 := by norm_num [weight, DyadicWeight.value]
  obtain ⟨q, hq₀, hq⟩ := exists_rat_btwn hmass
  obtain ⟨r, hr₀, hr⟩ := exists_rat_btwn (half_pos hη)
  let ε : PositiveRational := ⟨q, by exact_mod_cast hq₀⟩
  let ρ : PositiveRational := ⟨r, by exact_mod_cast hr₀⟩
  let hN := le_refl (n + n)
  let schedule := standardFragmentationGuardSchedule
  have hclause := (FragmentationAxiom.condition_satisfiedBy_iff L schedule weight
    n (n + n) hN ε ρ P).mp (hfrag _ ⟨.atTolerance weight n (n + n) hN ε ρ, rfl⟩) (fun _ => a)
  have hres := hclause (by
    constructor
    · simp only [standard_rawNormValue, standard_fragmentationPositivityGuardTerm_val]
      rw [abs_of_nonneg ha, sub_self, norm_zero]
      exact PositiveRational.realValue_pos _
    · rw [standard_rawModularValue]
      change max ((q : ℝ) - Θ a.1) 0 < _
      rw [max_eq_right (sub_nonpos.mpr hq.le)]
      exact PositiveRational.realValue_pos _)
  obtain ⟨ξ, hdrop, hξ⟩ := exists_fragmentationTarget_lt_add_of_residual L
    weight hN ρ P (fun _ => a) hres (η / 2) (half_pos hη)
  have hwhole : ξ 2 = a := congrFun hdrop 0
  rw [standard_rawFragmentationDecompositionValue L p μ hL] at hξ
  simp only [rawFragmentationBalanceValue, standard_rawModularValue, hweight, hwhole] at hξ
  have hhalf : (1 / 2 : ℝ) * Θ a.1 = Θ a.1 / 2 := by ring
  rw [hhalf] at hξ
  have htotal : (ρ.value : ℝ) + η / 2 < η := by change (r : ℝ) + η / 2 < η; linarith
  refine ⟨ξ 0, ?_, ?_, ?_⟩
  all_goals linarith only [hξ, htotal, abs_nonneg (Θ (ξ 0).1 - Θ a.1 / 2),
    abs_nonneg (Θ (ξ 1).1 - (1 - 1 / 2) * Θ a.1), norm_nonneg (a.1 - ((ξ 0).1 + (ξ 1).1)),
    norm_nonneg (|a.1| - a.1), norm_nonneg (|(ξ 0).1| - (ξ 0).1),
    norm_nonneg ((ξ 0).1 - ((ξ 0).1 ⊓ a.1)), norm_nonneg ((ξ 0).1 ⊓ (a.1 - (ξ 0).1)),
    norm_nonneg (|(ξ 1).1| - (ξ 1).1), norm_nonneg ((ξ 1).1 - ((ξ 1).1 ⊓ a.1)),
    norm_nonneg ((ξ 1).1 ⊓ (a.1 - (ξ 1).1)), norm_nonneg ((ξ 0).1 ⊓ (ξ 1).1)]

private theorem ae_eq_zero_off_singleton_of_le {t : Ω} {x f : X}
    (hxs : ∀ᵐ ω ∂μ, x.1 ω ≠ 0 → ω ∈ ({t} : Set Ω))
    (hf : 0 ≤ f) (hfx : f ≤ x) : ∀ᵐ ω ∂μ, ω ≠ t → f.1 ω = 0 := by
  change (0 : Ω →ₘ[μ] ℝ) ≤ f.1 at hf
  change f.1 ≤ x.1 at hfx
  rw [← AEEqFun.coeFn_le] at hf hfx
  filter_upwards [hxs, hf, hfx, AEEqFun.coeFn_zero (α := Ω) (μ := μ) (β := ℝ)] with ω hs hl hu hz hω
  have hx : x.1 ω = 0 := by by_contra h; exact hω (hs h)
  change (0 : Ω →ₘ[μ] ℝ) ω ≤ f.1 ω at hl
  rw [hz] at hl
  exact le_antisymm (hu.trans_eq hx) hl

private theorem le_or_ge_below_singleton {t : Ω} {x f g : X}
    (hxs : ∀ᵐ ω ∂μ, x.1 ω ≠ 0 → ω ∈ ({t} : Set Ω))
    (hf : 0 ≤ f) (hfx : f ≤ x) (hg : 0 ≤ g) (hgx : g ≤ x) : f ≤ g ∨ g ≤ f := by
  have hfo := ae_eq_zero_off_singleton_of_le p μ hxs hf hfx
  have hgo := ae_eq_zero_off_singleton_of_le p μ hxs hg hgx
  have hle (u v : X) (hu : ∀ᵐ ω ∂μ, ω ≠ t → u.1 ω = 0)
      (hv : ∀ᵐ ω ∂μ, ω ≠ t → v.1 ω = 0) (h : u.1 t ≤ v.1 t) : u ≤ v := by
    change u.1 ≤ v.1
    rw [← AEEqFun.coeFn_le]
    filter_upwards [hu, hv] with ω huω hvω
    by_cases he : ω = t
    · simpa only [he] using h
    · rw [huω he, hvω he]
  exact (le_total (f.1 t) (g.1 t)).imp (hle f g hfo hgo) (hle g f hgo hfo)

set_option maxHeartbeats 1000000 in
/-- An atom supported on a singleton violates the scheduled splitting axioms
in the literal exponent-coordinate balls. -/
theorem standard_not_models_fragmentationTheory_of_positive_singleton
    [IsFiniteMeasure μ] [MeasurableSingletonClass Ω] {t : Ω} (ht : 0 < μ {t}) :
    ¬ Theory.Models (fragmentationTheory L standardFragmentationGuardSchedule) P := by
  intro hmodels
  let s : Set Ω := {t}
  have hs : MeasurableSet s := measurableSet_singleton t
  let x := Exponent.Space.normalizedIndicatorOne p μ s hs
  have hx : 0 ≤ x := Exponent.Space.normalizedIndicatorOne_nonneg p μ s hs
  have hnorm : ‖x‖ = 1 := Exponent.Space.norm_normalizedIndicatorOne p μ s hs ht
  have hxs := Exponent.Space.normalizedIndicatorOne_supported p μ s hs
  let a : ClosedBall X 1 := ⟨x, by simp [hnorm]⟩
  let m := Θ x
  have hm : 0 < m := by
    apply ENNReal.toReal_pos _ x.2.ne
    intro hz
    have hzero := (p.modular_eq_zero_iff μ x.1).mp hz
    have hxzero : x = 0 := Subtype.ext hzero
    simp [hxzero] at hnorm
  let D : ℝ := (modularBound L ((1 : BallRadius) + 1) : ℝ) / ((1 : BallRadius) : ℕ)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let η : ℝ := m / (16 * (D + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hid : 16 * (D + 1) * η = m := by dsimp [η]; field_simp
  have hsmall : D * (4 * η) + η < m / 2 := by nlinarith [mul_nonneg hD hη.le]
  obtain ⟨y, hclip, hcomp, hbalance⟩ := standard_exists_approx_half_component p μ L hL
    hmodels a hx hm hη
  let z := (y.1 ⊔ 0) ⊓ x
  have hz : 0 ≤ z := le_inf le_sup_right hx
  have hzx : z ≤ x := inf_le_right
  have hez : ‖y.1 - z‖ ≤ η := (componentClipping_norm_le y.1 x).trans hclip
  have he' : ‖z - y.1‖ ≤ η := by rwa [norm_sub_rev]
  have he'' : ‖(x - z) - (x - y.1)‖ ≤ η := by
    rw [show (x - z) - (x - y.1) = y.1 - z by abel]
    exact hez
  have hinf : ‖z ⊓ (x - z)‖ ≤ 3 * η := by
    have h := (norm_le_norm_sub_add (z ⊓ (x - z)) (y.1 ⊓ (x - y.1))).trans
      (add_le_add (norm_inf_sub_inf_le_add_norm _ _ _ _) hcomp)
    linarith
  have hend : ∃ b : ClosedBall X 1, (b.1 = 0 ∨ b.1 = x) ∧ ‖y.1 - b.1‖ ≤ 4 * η := by
    rcases le_or_ge_below_singleton p μ hxs hz hzx (sub_nonneg.mpr hzx)
        (sub_le_self _ hz) with h | h
    · rw [inf_eq_left.mpr h] at hinf
      refine ⟨⟨0, by simp⟩, Or.inl rfl, ?_⟩
      simpa only [sub_zero] using
        (norm_le_norm_sub_add y.1 z).trans (by linarith)
    · rw [inf_eq_right.mpr h] at hinf
      refine ⟨a, Or.inr rfl, ?_⟩
      change ‖y.1 - x‖ ≤ 4 * η
      have h := norm_sub_le_norm_sub_add_norm_sub y.1 z x
      rw [norm_sub_rev z x] at h
      linarith
  obtain ⟨b, hb, hnear⟩ := hend
  have hlip := (p.abs_realModular_sub_le μ L hL 1 y.1 b.1 y.2 b.2).trans
    (mul_le_mul_of_nonneg_left hnear hD)
  change |Θ y.1 - Θ b.1| ≤ D * (4 * η) at hlip
  change |Θ y.1 - m / 2| < η at hbalance
  have hzmod : Θ (0 : X) = 0 := by
    change (p.modular μ (0 : Ω →ₘ[μ] ℝ)).toReal = 0
    rw [p.modular_zero, ENNReal.toReal_zero]
  rcases hb with hb | hb
  · rw [hb, hzmod] at hlip
    linarith [(abs_le.mp hlip).2, (abs_lt.mp hbalance).1]
  · rw [hb] at hlip
    change |Θ y.1 - m| ≤ D * (4 * η) at hlip
    linarith [(abs_le.mp hlip).1, (abs_lt.mp hbalance).2]

/-- For an outer regular coordinate measure, splitting sentences force
measure-algebra atomlessness. -/
theorem standard_atomlessMeasure_of_models_fragmentationTheory
    [TopologicalSpace Ω] [LindelofSpace Ω] [OpensMeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [IsFiniteMeasure μ] [Measure.OuterRegular μ]
    (hfrag : Theory.Models (fragmentationTheory L standardFragmentationGuardSchedule) P) :
    IsAtomlessMeasure μ := by
  letI : NoAtoms μ := ⟨fun t => by
    apply nonpos_iff_eq_zero.mp
    apply le_of_not_gt
    intro ht
    exact standard_not_models_fragmentationTheory_of_positive_singleton p μ L hL ht hfrag⟩
  exact isAtomlessMeasure_of_outerRegular_noAtoms μ

end
end NakanoLattices
