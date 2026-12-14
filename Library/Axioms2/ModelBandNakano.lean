import Axioms2.BandNakano
import Axioms2.ModelIndicatorIntegral
import Axioms2.ModelLuxemburg

/-! The full principal-band Nakano representation of a complete model. -/

namespace Axioms2

open Set Filter MeasureTheory GurarijBanachLattice Nakano.Analysis
open ContinuousLogic Nakano.ContinuousLogic BanachLatticeTheory
open scoped ENNReal

noncomputable section

universe v

variable {parameters : LanguageParameters} {interval : WeightedDefect.ExponentInterval}
  {M : Structure.{0, 0, 0, v} (nakanoSignature parameters)}
  (hM : Theory.Models (reconstructionTheory parameters interval) M.toPrestructure)
  [∀ n, CompleteSpace (M.Carrier n)]

local notation "E" => ClosedBallModel.CompletedSeparatedDirectedPoint (modelReduct hM)

local instance modelBandNakanoBanachLattice : RealBanachLattice E where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

local instance modelBandNakanoOrder : ConditionallyCompleteLattice E :=
  modelConditionallyCompleteLattice hM

set_option maxHeartbeats 800000 in
/-- The original principal-band coordinates give a surjective
Luxemburg isometry with the recovered bounded measurable exponent.
This is `thm:direct-local` of the manuscript. -/
def modelPrincipalBandNakanoRepresentation (u : E) (hu : 0 ≤ u) :
    BandNakanoRepresentation (principalBandSublattice u hu).Space (principalBandUnit u hu)
      (fun x => modelModular hM x.1) := by
  let S := principalBandSublattice u hu
  letI := S.spaceRealBanachLattice
  let R := modelPrincipalBandRepresentation hM u hu
  letI := R.measurable
  let Θ := modelPrincipalBandScalingModular hM u hu
  let hE := principalBand_disjointSequences_normNull (model_disjointSequences_normNull hM) hu
  let hr : 0 ≤ interval.lower := zero_le_one.trans interval.one_le_lower
  let hrs := interval.lower_le_upper
  let ν := indicatorMeasure R Θ.toIndicatorModular hE
  let p : Exponent R.carrier :=
    { lower := interval.lower
      upper := interval.upper
      one_le_lower := interval.one_le_lower
      lower_le_upper := hrs
      toFun := indicatorExponent R Θ hE hr hrs
      measurable_toFun := measurable_indicatorExponent R Θ hE hr hrs
      lower_le := fun ω => (indicatorExponent_mem R Θ hE hr hrs ω).1
      le_upper := fun ω => (indicatorExponent_mem R Θ hE hr hrs ω).2 }
  have hindicator {a : Set R.carrier} (ha : MeasurableSet a) (c : ℝ) (hc : 0 ≤ c) :
      ENNReal.ofReal (Θ.value (c • R.indicator ha)) =
        ∫⁻ ω in a, ENNReal.ofReal c ^ p ω ∂ ν := by
    rcases hc.eq_or_lt with hc₀ | hc₀
    · subst c
      have hpos (ω : R.carrier) : 0 < p ω := zero_lt_one.trans_le (p.one_le ω)
      simp [(Θ.eq_zero_iff 0).mpr rfl, ENNReal.zero_rpow_of_pos (hpos _)]
    · have he := model_indicator_moment hM u hu ha (Real.log c)
      change Θ.value (Real.exp (Real.log c) • R.indicator ha) =
        ∫ ω in a, Real.exp (Real.log c * p ω) ∂ ν at he
      rw [Real.exp_log hc₀] at he
      simp_rw [← Real.rpow_def_of_pos hc₀] at he
      have hf : Measurable (fun ω : R.carrier => c ^ p ω) := by
        have hl : Measurable (fun _ : R.carrier => Real.log c) := measurable_const
        simpa only [Real.rpow_def_of_pos hc₀] using (hl.mul p.measurable_toFun).exp
      have hb (ω : R.carrier) : ‖c ^ p ω‖ ≤ max (c ^ p.lower) (c ^ p.upper) := by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hc₀.le _)]
        by_cases h : c ≤ 1
        · exact (Real.rpow_le_rpow_of_exponent_ge hc₀ h (p.lower_le ω)).trans (le_max_left _ _)
        · exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) (p.le_upper ω)).trans (le_max_right _ _)
      have hi : Integrable (fun ω : R.carrier => c ^ p ω) (ν.restrict a) :=
        (integrable_const (max (c ^ p.lower) (c ^ p.upper))).mono' hf.aestronglyMeasurable
          (Eventually.of_forall hb)
      rw [he, ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall fun ω => Real.rpow_nonneg hc₀.le (p ω))]
      simp only [ENNReal.ofReal_rpow_of_nonneg hc₀.le (p.nonneg _)]
  have hν : ν ≪ R.measure := indicatorMeasure_absolutelyContinuous R Θ.toIndicatorModular hE
  have hm := band_modular_eq R Θ hE ν hν p @hindicator
  have hunit (x : S.Space) : ‖x‖ ≤ 1 ↔ Θ.value x ≤ 1 :=
    model_norm_le_one_iff_modular_le_one hM x.1
  exact
    { coordinates := R
      measure := ν
      finite := inferInstance
      absolutelyContinuous := hν
      control_absolutelyContinuous := absolutelyContinuous_indicatorMeasure R Θ.toIndicatorModular hE
      exponent := p
      map := bandNakanoIsometry R ν hν p Θ.value hm hunit
      surjective := bandNakanoIsometry_surjective R ν hν p Θ.value hm hunit
      modular_eq := bandNakanoIsometry_modular R ν hν p Θ.value hm hunit
      coordinate_ae := ae_bandNakanoIsometry R ν hν p Θ.value hm hunit }

end
end Axioms2
