import NakanoLattices.MeasureAlgebras.BooleanCoordinateConvergence
import NakanoLattices.QuantifierElimination.ModelBandFiniteCoordinate
import NakanoLattices.QuantifierElimination.SignedRatioRounding

/-! Signed approximations by components of a positive model vector. -/

namespace NakanoLattices

open Axioms2 ConditionalKernelsNondividing ContinuousLogic Filter GurarijBanachLattice
  MeasureTheory Nakano.ContinuousLogic Nakano.ContinuousLogic.NakanoTheory BanachLatticeTheory Set
open scoped ENNReal Topology

noncomputable section

private theorem booleanNakanoModular_coordinate_sub_signedDyadicRatio_tendsto
    {C Z : Type*} [BooleanAlgebra C] [MeasurableSpace Z]
    (join : (ℕ → C) → C) (hjoin : ∀ a, IsLUB (range a) (join a))
    (ν : BooleanSigmaMeasureData C join) (β : SigmaBooleanEvaluation Z C join)
    (f p : Z → ℝ) (hf : Measurable f) (hp : Measurable p)
    (hfinite : booleanNakanoModular join hjoin ν (coordinateScalar β hjoin f hf).toRational
      (coordinateScalar β hjoin p hp).toRational < ∞) :
    Tendsto (fun n => booleanNakanoModular join hjoin ν
      (booleanScalarSub join hjoin
        (coordinateScalar β hjoin (fun z => signedDyadicRatio n (f z))
          ((measurable_signedDyadicRatio n).comp hf)).toRational
        (coordinateScalar β hjoin f hf).toRational)
      (coordinateScalar β hjoin p hp).toRational) atTop (𝓝 0) := by
  let err (n : ℕ) (z : Z) := signedDyadicRatio n (f z) - f z
  have herr (n : ℕ) : Measurable (err n) := ((measurable_signedDyadicRatio n).comp hf).sub hf
  let pow (g : Z → ℝ) (z : Z) := |g z| ^ max 1 (p z)
  have hpow (g : Z → ℝ) (hg : Measurable g) : Measurable (pow g) := by
    have htuple : Measurable (fun z => (![g z, p z] : Fin 2 → ℝ)) := by
      apply measurable_pi_iff.mpr
      intro i
      fin_cases i <;> assumption
    exact continuous_intrinsicVariablePowerGate.measurable.comp htuple
  have hintegral (g : Z → ℝ) (hg : Measurable g) :
      booleanPositiveIntegral join hjoin ν (coordinateScalar β hjoin (pow g) (hpow g hg)).toRational =
        booleanNakanoModular join hjoin ν (coordinateScalar β hjoin g hg).toRational
          (coordinateScalar β hjoin p hp).toRational := by
    rw [booleanPositiveIntegral_coordinate, booleanNakanoModular_coordinate]
  have hdom (n : ℕ) (z : Z) : pow (err n) z ≤ pow f z :=
    Real.rpow_le_rpow (abs_nonneg _) (by
      change |signedDyadicRatio n (f z) - f z| ≤ |f z|
      rw [abs_sub_comm]
      exact abs_sub_signedDyadicRatio_le n (f z)) (zero_le_one.trans (le_max_left _ _))
  have hlim (z : Z) : Tendsto (fun n => pow (err n) z) atTop (𝓝 0) := by
    have he := ((tendsto_signedDyadicRatio (f z)).sub
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => f z) atTop (𝓝 (f z)))).abs
    rw [sub_self, abs_zero] at he
    have hpow := Real.continuousAt_rpow_const 0 (max 1 (p z))
      (Or.inr (zero_le_one.trans (le_max_left _ _)))
    have hzero := zero_lt_one.trans_le (le_max_left 1 (p z))
    simpa only [pow, err, Function.comp_apply, Real.zero_rpow hzero.ne'] using hpow.tendsto.comp he
  have hfin : booleanPositiveIntegral join hjoin ν
      (coordinateScalar β hjoin (pow f) (hpow f hf)).toRational < ∞ := by
    rw [hintegral f hf]
    exact hfinite
  have h := booleanPositiveIntegral_tendsto_zero_of_nonnegative_coordinate join hjoin β ν
    (fun n => pow (err n)) (fun n => hpow (err n) (herr n)) (pow f) (hpow f hf)
    (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) hdom hfin hlim
  refine h.congr fun n => ?_
  rw [hintegral (err n) (herr n), booleanScalarSub_coordinate join hjoin β]

section Model

universe v

variable {L : LanguageParameters} {I : WeightedDefect.ExponentInterval}
  {M : Structure.{0, 0, 0, v} (nakanoSignature L)}
  (hM : Theory.Models (reconstructionTheory L I) M.toPrestructure)
  [∀ n, CompleteSpace (M.Carrier n)]

set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

local notation "E" => ClosedBallModel.CompletedSeparatedDirectedPoint (modelReduct hM)

local instance ratioApproximationAmbientLattice : RealBanachLattice E where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

local instance ratioApproximationAmbientOrder : ConditionallyCompleteLattice E := modelConditionallyCompleteLattice hM

variable (u : ClosedBallModel.CompletedSeparatedDirectedPoint (modelReduct hM)) (hu : 0 ≤ u)
include hM u hu

local notation "U" => (principalBandSublattice u hu).Space
local notation "unit" => principalBandUnit u hu
local notation "ν" => modelOrderBandMeasureData hM u hu
local notation "p" => modelOrderBandExponent hM u hu
local notation "coord" => modelOrderBand_cutScalar hM u hu
local notation "χ" => modelOrderBandIndicator hM u hu
local notation "S" => IntrinsicRationalScalar (BandEvents U) ⊥ ⊤
local notation "join" => fun a : ℕ → BandEvents U => ⨆ i, a i
local notation "joins" => fun (_ : ℕ → BandEvents U) => isLUB_iSup

local instance ratioApproximationBandLattice : RealBanachLattice U := (principalBandSublattice u hu).spaceRealBanachLattice

local instance ratioApproximationBandOrder : ConditionallyCompleteLattice U :=
  conditionallyCompleteLatticeOfDisjointSequences
    (principalBand_disjointSequences_normNull (model_disjointSequences_normNull hM) hu)

private theorem modelOrderBand_signedDyadicRatio_tendsto (x : U) (w : ℕ → U)
    (hw : letI := modelOrderBandAlgebra hM u hu
      ∀ n, coord (w n) = (coordinateScalar (booleanScalarEvaluation join joins (coord x)) joins
        (signedDyadicRatio n) (measurable_signedDyadicRatio n)).toRational) :
    Tendsto w atTop (𝓝 x) := by
  letI := modelOrderBandAlgebra hM u hu
  let s : Fin 2 → S := ![coord x, p]
  let β := intrinsicJointBorel join joins s
  let X : (Fin 2 → ℝ) → ℝ := Function.eval 0
  let P : (Fin 2 → ℝ) → ℝ := Function.eval 1
  have hX : Measurable X := measurable_pi_apply 0
  have hP : Measurable P := measurable_pi_apply 1
  have hx : (coordinateScalar β joins X hX).toRational = coord x :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut join joins s 0)
  have hp : (coordinateScalar β joins P hP).toRational = p :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut join joins s 1)
  let Q (n : ℕ) (z : Fin 2 → ℝ) := signedDyadicRatio n (X z)
  have hQ (n : ℕ) : Measurable (Q n) := (measurable_signedDyadicRatio n).comp hX
  have hW (n : ℕ) : coord (w n) = (coordinateScalar β joins (Q n) (hQ n)).toRational := by
    rw [hw n, ← hx, booleanScalarEvaluation,
      intrinsicJointBorel_of_coordinate join joins β (fun _ : Fin 1 => X) (fun _ => hX)]
    rfl
  have hfin : booleanNakanoModular join joins ν
      (coordinateScalar β joins X hX).toRational (coordinateScalar β joins P hP).toRational < ∞ := by
    rw [hx, hp, modelOrderBand_modular hM u hu x]
    exact ENNReal.ofReal_lt_top
  have hb := booleanNakanoModular_coordinate_sub_signedDyadicRatio_tendsto
    join joins ν β X P hX hP hfin
  have hlim : Tendsto (fun n => ENNReal.ofReal (modelModular hM (w n - x).1)) atTop (𝓝 0) := by
    apply hb.congr
    intro n
    have hsub : booleanScalarSub join joins
        (coordinateScalar β joins (Q n) (hQ n)).toRational
        (coordinateScalar β joins X hX).toRational = coord (w n - x) :=
      (congrArg₂ (booleanScalarSub join joins) (hW n).symm hx).trans
        (modelOrderBand_cutScalar_sub hM u hu (w n) x).symm
    exact (congrArg₂ (booleanNakanoModular join joins ν) hsub hp).trans
      (modelOrderBand_modular hM u hu (w n - x))
  have ht : Tendsto (fun n => modelModular hM (w n - x).1) atTop (𝓝 0) := by
    convert (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim using 1
    funext n
    exact (ENNReal.toReal_ofReal (modelModular_nonneg hM _)).symm
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let r := min (ε ^ I.lower) (ε ^ I.upper)
  have hr : 0 < r := lt_min (Real.rpow_pos_of_pos hε _) (Real.rpow_pos_of_pos hε _)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht r hr
  refine ⟨N, fun n hn => ?_⟩
  have herr : modelModular hM (w n - x).1 < r := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (modelModular_nonneg hM _)] using hN n hn
  have hnorm : ‖(w n - x).1‖ < ε := lt_of_not_ge fun hn' =>
    herr.not_ge (modelModular_threshold hM ε hε (w n - x).1 hn')
  exact (dist_eq_norm (w n) x).trans_lt hnorm

/-- On the original principal band of a positive anchor, the manuscript's
signed dyadic ratio approximants are finite combinations of its components.
Their absolute values are bounded by that of the input, and they converge in norm. -/
theorem exists_modelOrderBand_signedDyadicRatio_approximation (x : U) :
    letI := modelOrderBandAlgebra hM u hu
    ∃ (m : ℕ → ℕ) (a : ∀ n, Fin (m n) → BandEvents U) (c : ∀ n, Fin (m n) → ℝ),
      (∀ n, Pairwise fun i j => a n i ⊓ a n j = ⊥) ∧
      (∀ n, (⨆ i, a n i) = ⊤) ∧
      (∀ n, (∑ i, χ (a n i)) = unit) ∧
      let w (n : ℕ) := ∑ i, c n i • χ (a n i)
      (∀ n, coord (w n) = (coordinateScalar (booleanScalarEvaluation join joins (coord x)) joins
        (signedDyadicRatio n) (measurable_signedDyadicRatio n)).toRational) ∧
      (∀ n, |w n| ≤ |x|) ∧ Tendsto w atTop (𝓝 x) := by
  letI := modelOrderBandAlgebra hM u hu
  have hap (n : ℕ) := modelOrderBand_finiteCoordinate hM u hu x (signedDyadicRatio n)
    (measurable_signedDyadicRatio n) (finite_range_signedDyadicRatio n)
  choose m c a _ _ _ hd hcover hsum hcoord using hap
  let w (n : ℕ) := ∑ i, c n i • χ (a n i)
  let β := booleanScalarEvaluation join joins (coord x)
  have hx : (coordinateScalar β joins id measurable_id).toRational = coord x :=
    IntrinsicRationalScalar.ext (booleanScalarEvaluation_cut join joins (coord x))
  have hdom (n : ℕ) : |w n| ≤ |x| := by
    apply (modelOrderBand_cutScalar_le_iff hM u hu _ _).mp
    have hleft : coord |w n| =
        (coordinateScalar β joins (fun t => |signedDyadicRatio n t|)
          (measurable_signedDyadicRatio n).abs).toRational :=
      (modelOrderBand_cutScalar_abs hM u hu (w n)).trans
        ((congrArg (booleanScalarAbs join joins) (hcoord n)).trans
          (booleanScalarAbs_coordinate join joins β _ _))
    have hright : coord |x| =
        (coordinateScalar β joins (fun t : ℝ => |id t|) measurable_id.abs).toRational :=
      (modelOrderBand_cutScalar_abs hM u hu x).trans
        ((congrArg (booleanScalarAbs join joins) hx.symm).trans
          (booleanScalarAbs_coordinate join joins β _ _))
    rw [hleft, hright]
    exact coordinateScalar_le_of_le join joins β _ _ _ _ (abs_signedDyadicRatio_le n)
  exact ⟨m, a, c, hd, hcover, hsum, hcoord, hdom,
    modelOrderBand_signedDyadicRatio_tendsto hM u hu x w hcoord⟩

end Model
end
end NakanoLattices
