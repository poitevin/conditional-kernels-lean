import Axioms2.ModelLogConvexity
import Axioms2.ModelDefectPartitions
import Axioms2.IndicatorIntegral

/-! The indicator moment identity in the principal-band representation
of a complete model of the compiled Nakano theory. -/

namespace Axioms2

open Set Filter MeasureTheory GurarijBanachLattice
open ContinuousLogic Nakano.ContinuousLogic BanachLatticeTheory
open scoped ENNReal Topology

noncomputable section

universe v

variable {parameters : LanguageParameters} {interval : WeightedDefect.ExponentInterval}
  {M : Structure.{0, 0, 0, v} (nakanoSignature parameters)}
  (hM : Theory.Models (reconstructionTheory parameters interval) M.toPrestructure)
  [∀ n, CompleteSpace (M.Carrier n)]

local notation "E" => ClosedBallModel.CompletedSeparatedDirectedPoint (modelReduct hM)

local instance modelIndicatorIntegralBanachLattice : RealBanachLattice E where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

local instance modelIndicatorIntegralOrder : ConditionallyCompleteLattice E :=
  modelConditionallyCompleteLattice hM

set_option maxHeartbeats 800000 in
/-- For every measurable coordinate set and real log scale, the modular
of the scaled indicator is the exponential moment of the recovered
exponent. This is `thm:direct-indicators` of the manuscript. -/
theorem model_indicator_moment (u : E) (hu : 0 ≤ u)
    {a : Set (modelPrincipalBandRepresentation hM u hu).carrier}
    (ha : @MeasurableSet _ (modelPrincipalBandRepresentation hM u hu).measurable a)
    (t : ℝ) :
    let R := modelPrincipalBandRepresentation hM u hu
    letI := R.measurable
    let Θ := modelPrincipalBandScalingModular hM u hu
    let data := modelPrincipalBandIndicatorMeasures hM u hu
    exponentialProfile Θ (R.indicator ha) t = ∫ ω in a, Real.exp (t * data.2.2 ω) ∂ data.1 := by
  let S := principalBandSublattice u hu
  letI := S.spaceRealBanachLattice
  let R := modelPrincipalBandRepresentation hM u hu
  letI := R.measurable
  let Θ := modelPrincipalBandScalingModular hM u hu
  let hE := principalBand_disjointSequences_normNull (model_disjointSequences_normNull hM) hu
  let hr : 0 ≤ interval.lower := zero_le_one.trans interval.one_le_lower
  let hrs := interval.lower_le_upper
  let ν := indicatorMeasure R Θ.toIndicatorModular hE
  let p := indicatorExponent R Θ hE hr hrs
  change exponentialProfile Θ (R.indicator ha) t = ∫ ω in a, Real.exp (t * p ω) ∂ ν
  have hG {b : Set R.carrier} (hb : MeasurableSet b) (hν : ν b ≠ 0) :
      ConvexOn ℝ univ (indicatorLogProfile R Θ hb) := by
    have hx : 0 ≤ (R.indicator hb).1 := R.indicator_nonneg hb
    have hx' : (R.indicator hb).1 ≠ 0 := by
      intro h
      have hzero : R.indicator hb = 0 := Subtype.ext h
      have hm := (Θ.eq_zero_iff _).mpr hzero
      apply hν
      rw [show ν b = indicatorMeasure R Θ.toIndicatorModular hE b from rfl,
        indicatorMeasure_apply R Θ.toIndicatorModular hE hb, hm, ENNReal.ofReal_zero]
    have hconv := modelLogProfile_convex hM hx hx'
    change ConvexOn ℝ univ (modelLogProfile hM (R.indicator hb).1 -
      fun _ => Real.log (modelModular hM (R.indicator hb).1))
    exact hconv.sub (concaveOn_const _ convex_univ)
  have hrat (scale : ℚ) (hscale : 0 < scale) :
      exponentialProfile Θ (R.indicator ha) (Real.log (scale : ℝ)) =
        ∫ ω in a, Real.exp (Real.log (scale : ℝ) * p ω) ∂ ν := by
    apply indicator_moment_of_small_defect R Θ hE hr hrs hG ha
    intro η hη
    let q : Fin 2 → ℚ := ![scale, scale⁻¹]
    have hq (i : Fin 2) : 0 < q i := by
      fin_cases i
      · exact hscale
      · exact inv_pos.mpr hscale
    have hinv (i : Fin 2) : ∃ j, q j = (q i)⁻¹ := by
      fin_cases i
      · exact ⟨1, rfl⟩
      · exact ⟨0, (inv_inv scale).symm⟩
    have hpart := model_exists_small_indicatorDefect_partition hM u hu
      (a := a) ha (count := 2) q hq hinv hη
    dsimp only at hpart
    obtain ⟨m, b, hb, hd, hcover, hsmall⟩ := hpart
    exact ⟨m, b, hb, hd, hcover, hsmall 0⟩
  let q (n : ℕ) := positiveDyadicCeiling (Real.exp t) n
  let z (n : ℕ) := Real.log ((q n).value : ℝ)
  have hz : Tendsto z atTop (𝓝 t) := by
    have h := (Real.continuousAt_log (Real.exp_pos t).ne').tendsto.comp
      (tendsto_positiveDyadicCeiling (Real.exp_nonneg t))
    rwa [Real.log_exp] at h
  have hleft : Continuous (exponentialProfile Θ (R.indicator ha)) := by
    change Continuous (fun t : ℝ => modelModular hM (Real.exp t • (R.indicator ha).1))
    exact (continuous_modelModular hM).comp (Real.continuous_exp.smul continuous_const)
  have hright : Continuous (fun t : ℝ => ∫ ω in a, Real.exp (t * p ω) ∂ ν) :=
    continuous_setIntegral_exp_mul_of_mem_Icc (μ := ν)
      (measurable_indicatorExponent R Θ hE hr hrs) (hr.trans hrs)
      (fun ω => ⟨hr.trans (indicatorExponent_mem R Θ hE hr hrs ω).1,
        (indicatorExponent_mem R Θ hE hr hrs ω).2⟩) a
  exact tendsto_nhds_unique (hleft.continuousAt.tendsto.comp hz)
    ((hright.continuousAt.tendsto.comp hz).congr fun n => (hrat _ (q n).value_pos).symm)

end
end Axioms2
