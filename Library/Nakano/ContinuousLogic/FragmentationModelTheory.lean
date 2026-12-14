import Nakano.ContinuousLogic.LuxemburgModelTheory
import Nakano.ContinuousLogic.FragmentationTheory
import Nakano.Analysis.ModularIndicator

/-!
# Canonical satisfaction of scheduled atomless fragmentation

This file constructs the explicit positive-rational schedule for the
manuscript's `Sigma_atm` clauses.  Given a possibly signed guarded vector `x`,
we split `|x|` by complementary measurable indicators with the prescribed
modular weights.  Balance is exact, while the literal ten-term decomposition
defect is at most seven times `‖|x| - x‖`; division of the requested tolerance
by seven therefore gives a canonical schedule.
-/

open scoped ENNReal NNReal
open MeasureTheory

namespace Nakano.ContinuousLogic

noncomputable section

open _root_.ContinuousLogic

namespace NakanoTheory

set_option maxHeartbeats 800000

variable {Ω : Type*} [MeasurableSpace Ω]

@[simp]
theorem standard_banachLatticeReduct_realize
    (parameters : LanguageParameters) (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p) {arity : ℕ}
    {Γ : Context banachLatticeSignature arity} {sort : BallRadius}
    (term : Term banachLatticeSignature Γ sort)
    (assignment :
      (standardNakanoStructure parameters p μ hparameters).toPrestructure.Assignment Γ) :
    (term.realize
        (banachLatticeReduct parameters
          (standardNakanoStructure parameters p μ hparameters).toPrestructure)
        assignment).1 =
      (term.realize
        (standardBanachLatticeStructure (E := p.Space μ)).toPrestructure
        assignment).1 := by
  rfl

/-- In the standard model, the raw decomposition value is the literal sum of
the ten manuscript norm defects. -/
theorem standard_rawFragmentationDecompositionValue
    (parameters : LanguageParameters) (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p)
    {n N : BallRadius} (h : n + n ≤ N)
    (assignment :
      (standardNakanoStructure parameters p μ hparameters).toPrestructure.Assignment
        (fragmentationTargetContext (parameters := parameters) n)) :
    rawFragmentationDecompositionValue parameters h
        (standardNakanoStructure parameters p μ hparameters).toPrestructure assignment =
      ‖(assignment 2).1 - ((assignment 0).1 + (assignment 1).1)‖ +
      ‖|(assignment 2).1| - (assignment 2).1‖ +
      ‖|(assignment 0).1| - (assignment 0).1‖ +
      ‖(assignment 0).1 - ((assignment 0).1 ⊓ (assignment 2).1)‖ +
      ‖(assignment 0).1 ⊓ ((assignment 2).1 - (assignment 0).1)‖ +
      ‖|(assignment 2).1| - (assignment 2).1‖ +
      ‖|(assignment 1).1| - (assignment 1).1‖ +
      ‖(assignment 1).1 - ((assignment 1).1 ⊓ (assignment 2).1)‖ +
      ‖(assignment 1).1 ⊓ ((assignment 2).1 - (assignment 1).1)‖ +
      ‖(assignment 0).1 ⊓ (assignment 1).1‖ := by
  unfold rawFragmentationDecompositionValue
  simp [Fin.sum_univ_succ, fragmentationNormTerm, standard_rawNormValue,
    BanachLatticeTerm.realize_toNakano, standard_banachLatticeReduct_realize,
    Context.Variable.lookup]
  ring

@[simp]
theorem standard_fragmentationPositivityGuardTerm_val
    (parameters : LanguageParameters) (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p) (n : BallRadius)
    (assignment :
      (standardNakanoStructure parameters p μ hparameters).toPrestructure.Assignment
        (fragmentationOuterContext (parameters := parameters) n)) :
    ((fragmentationPositivityGuardTerm parameters n).realize
        (standardNakanoStructure parameters p μ hparameters).toPrestructure
        assignment).1 = |(assignment 0).1| - (assignment 0).1 := by
  rw [fragmentationPositivityGuardTerm, BanachLatticeTerm.realize_toNakano]
  change
    ((BanachLatticeTerm.positivityDifference
      (.variable (.ofIndex 0) : Term banachLatticeSignature
        (fragmentationOuterContext (parameters := parameters) n) n)).realize
      (standardBanachLatticeStructure (E := p.Space μ)).toPrestructure
      assignment).1 = _
  simp

/-- Any positive disjoint pair reconstructing `|x|` and whose four component
defects are controlled by the positivity defect of `x` has literal
decomposition value at most seven times that defect. -/
theorem standard_rawFragmentationDecompositionValue_le
    (parameters : LanguageParameters) (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p)
    {n N : BallRadius} (h : n + n ≤ N)
    (assignment :
      (standardNakanoStructure parameters p μ hparameters).toPrestructure.Assignment
        (fragmentationTargetContext (parameters := parameters) n))
    (hsum : (assignment 0).1 + (assignment 1).1 = |(assignment 2).1|)
    (hy0 : 0 ≤ (assignment 0).1) (hz0 : 0 ≤ (assignment 1).1)
    (hyOrder : ‖(assignment 0).1 -
        ((assignment 0).1 ⊓ (assignment 2).1)‖ ≤
      ‖|(assignment 2).1| - (assignment 2).1‖)
    (hyDisjoint : ‖(assignment 0).1 ⊓
        ((assignment 2).1 - (assignment 0).1)‖ ≤
      ‖|(assignment 2).1| - (assignment 2).1‖)
    (hzOrder : ‖(assignment 1).1 -
        ((assignment 1).1 ⊓ (assignment 2).1)‖ ≤
      ‖|(assignment 2).1| - (assignment 2).1‖)
    (hzDisjoint : ‖(assignment 1).1 ⊓
        ((assignment 2).1 - (assignment 1).1)‖ ≤
      ‖|(assignment 2).1| - (assignment 2).1‖)
    (hyz : (assignment 0).1 ⊓ (assignment 1).1 = 0) :
    rawFragmentationDecompositionValue parameters h
        (standardNakanoStructure parameters p μ hparameters).toPrestructure
        assignment ≤ 7 * ‖|(assignment 2).1| - (assignment 2).1‖ := by
  rw [standard_rawFragmentationDecompositionValue parameters p μ hparameters h
    assignment]
  rw [hsum]
  have hreconstruction :
      ‖(assignment 2).1 - |(assignment 2).1|‖ =
        ‖|(assignment 2).1| - (assignment 2).1‖ := by
    rw [show (assignment 2).1 - |(assignment 2).1| =
      -(|(assignment 2).1| - (assignment 2).1) by abel, norm_neg]
  rw [hreconstruction, abs_of_nonneg hy0, sub_self, norm_zero,
    abs_of_nonneg hz0, sub_self, norm_zero, hyz, norm_zero]
  linarith

/-- A guarded standard vector has indicator witnesses whose literal raw
fragmentation target is at most seven times its positivity defect.  The
modular-balance summand is exactly zero. -/
theorem exists_standard_fragmentationTarget_le
    (parameters : LanguageParameters) (p : Analysis.Exponent Ω) (μ : Measure Ω)
    [IsFiniteMeasure μ] (hμ : IsAtomlessMeasure μ)
    (hparameters : parameters.Compatible p)
    (weight : InteriorDyadicWeight) {n N : BallRadius} (h : n + n ≤ N)
    (assignment :
      (standardNakanoStructure parameters p μ hparameters).toPrestructure.Assignment
        (fragmentationOuterContext (parameters := parameters) n)) :
    ∃ targetAssignment :
        (standardNakanoStructure parameters p μ hparameters).toPrestructure.Assignment
          (fragmentationTargetContext (parameters := parameters) n),
      Context.dropPrepend
          (standardNakanoStructure parameters p μ hparameters).toPrestructure
          (fragmentationWitnessSorts (parameters := parameters) n)
          targetAssignment = assignment ∧
        rawFragmentationDecompositionValue parameters h
            (standardNakanoStructure parameters p μ hparameters).toPrestructure
            targetAssignment +
          rawFragmentationBalanceValue parameters weight
            (standardNakanoStructure parameters p μ hparameters).toPrestructure
            targetAssignment ≤
          7 * ‖|(assignment 0).1| - (assignment 0).1‖ := by
  let f : p.Space μ := (assignment 0).1
  have hτ0 : 0 ≤ (weight.1.value : ℝ) := by
    exact_mod_cast weight.2.1.le
  have hτ1 : (weight.1.value : ℝ) ≤ 1 := by
    exact_mod_cast weight.2.2.le
  obtain ⟨s, hs, hsum, hymod, hzmod⟩ :=
    p.exists_indicatorPart_modular_split hμ |f| hτ0 hτ1
  let y : p.Space μ := Analysis.Exponent.Space.indicatorPart p |f| s hs
  let z : p.Space μ := Analysis.Exponent.Space.indicatorPart p |f| sᶜ hs.compl
  have hsum' : y + z = |f| := hsum
  have habs0 : (0 : Ω →ₘ[μ] ℝ) ≤ |f.1| := by
    rw [← AEEqFun.coeFn_le]
    filter_upwards [AEEqFun.coeFn_zero (α := Ω) (μ := μ) (β := ℝ),
      AEEqFun.coeFn_abs f.1] with ω hzero habs
    rw [hzero, habs]
    positivity
  have hy0 : 0 ≤ y := by
    change (0 : Ω →ₘ[μ] ℝ) ≤ y.1
    exact Analysis.Exponent.Space.indicatorPart_nonneg p habs0 s hs
  have hz0 : 0 ≤ z := by
    change (0 : Ω →ₘ[μ] ℝ) ≤ z.1
    exact Analysis.Exponent.Space.indicatorPart_nonneg p habs0 sᶜ hs.compl
  have hyNorm : ‖y‖ ≤ (n : ℕ) := by
    exact (Analysis.Exponent.Space.norm_indicatorPart_abs_le p f s hs).trans
      (assignment 0).2
  have hzNorm : ‖z‖ ≤ (n : ℕ) := by
    exact (Analysis.Exponent.Space.norm_indicatorPart_abs_le p f sᶜ hs.compl).trans
      (assignment 0).2
  let yBall : ClosedBall (p.Space μ) n := ⟨y, hyNorm⟩
  let zBall : ClosedBall (p.Space μ) n := ⟨z, hzNorm⟩
  let targetAssignment :
      (standardNakanoStructure parameters p μ hparameters).toPrestructure.Assignment
        (fragmentationTargetContext (parameters := parameters) n) :=
    Fin.cons yBall (Fin.cons zBall assignment)
  have hdrop : Context.dropPrepend
      (standardNakanoStructure parameters p μ hparameters).toPrestructure
      (fragmentationWitnessSorts (parameters := parameters) n)
      targetAssignment = assignment := by
    rfl
  have hdec :
      rawFragmentationDecompositionValue parameters h
          (standardNakanoStructure parameters p μ hparameters).toPrestructure
          targetAssignment ≤ 7 * ‖|f| - f‖ := by
    apply standard_rawFragmentationDecompositionValue_le parameters p μ
      hparameters h
    · simpa [targetAssignment, yBall, zBall] using hsum'
    · simpa [targetAssignment, yBall] using hy0
    · simpa [targetAssignment, zBall] using hz0
    · simpa [targetAssignment, yBall, f] using
        (Analysis.Exponent.Space.norm_indicatorPart_abs_componentOrder_le p f s hs)
    · simpa [targetAssignment, yBall, f] using
        (Analysis.Exponent.Space.norm_indicatorPart_abs_componentDisjointness_le
          p f s hs)
    · simpa [targetAssignment, zBall, f] using
        (Analysis.Exponent.Space.norm_indicatorPart_abs_componentOrder_le
          p f sᶜ hs.compl)
    · simpa [targetAssignment, zBall, f] using
        (Analysis.Exponent.Space.norm_indicatorPart_abs_componentDisjointness_le
          p f sᶜ hs.compl)
    · simpa [targetAssignment, yBall, zBall] using
        (Analysis.Exponent.Space.indicatorPart_abs_inf_compl_eq_zero p f s hs)
  have hymod' : p.realModular μ y =
      (weight.1.value : ℝ) * p.realModular μ |f| := hymod
  have hzmod' : p.realModular μ z =
      (1 - (weight.1.value : ℝ)) * p.realModular μ |f| := hzmod
  have hbal : rawFragmentationBalanceValue parameters weight
      (standardNakanoStructure parameters p μ hparameters).toPrestructure
      targetAssignment = 0 := by
    simp only [rawFragmentationBalanceValue, standard_rawModularValue]
    change |p.realModular μ y -
        (weight.1.value : ℝ) * p.realModular μ f| +
      |p.realModular μ z -
        (1 - (weight.1.value : ℝ)) * p.realModular μ f| = 0
    rw [hymod', hzmod', p.realModular_abs]
    simp
  refine ⟨targetAssignment, hdrop, ?_⟩
  rw [hbal, add_zero]
  simpa [f] using hdec

/-- The standard fragmentation guard divides the target tolerance by seven,
the coefficient in `standard_rawFragmentationDecompositionValue_le`. -/
def standardFragmentationGuardRadius
    (_weight : InteriorDyadicWeight) (_n _N : BallRadius)
    (_epsilon : PositiveRational) (rho : PositiveRational) :
    PositiveRational where
  value := rho.value / 7
  positive := div_pos rho.positive (by norm_num)

/-- The explicit `Sigma_atm` guard schedule used by canonical atomless Nakano
structures. -/
def standardFragmentationGuardSchedule : FragmentationGuardSchedule :=
  fun weight n N epsilon rho ↦
    standardFragmentationGuardRadius weight n N epsilon rho

@[simp]
theorem standardFragmentationGuardRadius_realValue
    (weight : InteriorDyadicWeight) (n N : BallRadius)
    (epsilon rho : PositiveRational) :
    ((standardFragmentationGuardRadius weight n N epsilon rho).value : ℝ) =
      (rho.value : ℝ) / 7 := by
  rw [standardFragmentationGuardRadius, Rat.cast_div]
  norm_num

theorem seven_mul_standardFragmentationGuardRadius
    (weight : InteriorDyadicWeight) (n N : BallRadius)
    (epsilon rho : PositiveRational) :
    7 * ((standardFragmentationGuardRadius weight n N epsilon rho).value : ℝ) =
      (rho.value : ℝ) := by
  rw [standardFragmentationGuardRadius_realValue]
  ring

/-- Every canonical Nakano structure over a finite atomless base models the
literal scheduled atomless-fragmentation theory. -/
theorem standard_models_fragmentationTheory
    (parameters : LanguageParameters) (p : Analysis.Exponent Ω) (μ : Measure Ω)
    [IsFiniteMeasure μ] (hμ : IsAtomlessMeasure μ)
    (hparameters : parameters.Compatible p) :
    Theory.Models
      (fragmentationTheory parameters standardFragmentationGuardSchedule)
      (standardNakanoStructure parameters p μ hparameters).toPrestructure := by
  intro condition hcondition
  rcases hcondition with ⟨code, rfl⟩
  cases code with
  | atTolerance weight n N h epsilon rho =>
      rw [FragmentationAxiom.condition_satisfiedBy_iff]
      intro assignment hguards
      rcases hguards with ⟨hpos, _hthreshold⟩
      simp only [standardFragmentationGuardSchedule] at hpos
      rw [standard_rawNormValue,
        standard_fragmentationPositivityGuardTerm_val] at hpos
      obtain ⟨targetAssignment, hdrop, htarget⟩ :=
        exists_standard_fragmentationTarget_le parameters p μ hμ hparameters
          weight h assignment
      have htargetRho :
          rawFragmentationDecompositionValue parameters h
              (standardNakanoStructure parameters p μ hparameters).toPrestructure
              targetAssignment +
            rawFragmentationBalanceValue parameters weight
              (standardNakanoStructure parameters p μ hparameters).toPrestructure
              targetAssignment ≤ (rho.value : ℝ) := by
        apply le_of_lt
        calc
          rawFragmentationDecompositionValue parameters h
                (standardNakanoStructure parameters p μ hparameters).toPrestructure
                targetAssignment +
              rawFragmentationBalanceValue parameters weight
                (standardNakanoStructure parameters p μ hparameters).toPrestructure
                targetAssignment ≤
              7 * ‖|(assignment 0).1| - (assignment 0).1‖ := htarget
          _ < 7 *
              ((standardFragmentationGuardRadius weight n N epsilon rho).value : ℝ) :=
            mul_lt_mul_of_pos_left hpos (by norm_num)
          _ = (rho.value : ℝ) :=
            seven_mul_standardFragmentationGuardRadius weight n N epsilon rho
      unfold fragmentationResidualFormula
      have hle := Formula.iInfList_realize_le
        (fragmentationWitnessSorts (parameters := parameters) n)
        (fragmentationOuterContext (parameters := parameters) n)
        (Formula.rawExcess
          (Connective.rawSumBound (fragmentationTargetBounds parameters h))
          rho.value (fragmentationTargetFormula parameters weight h))
        (standardNakanoStructure parameters p μ hparameters).toPrestructure
        targetAssignment
      rw [hdrop] at hle
      have hexcess :
          (Formula.rawExcess
            (Connective.rawSumBound (fragmentationTargetBounds parameters h))
            rho.value (fragmentationTargetFormula parameters weight h)).realize
              (standardNakanoStructure parameters p μ hparameters).toPrestructure
              targetAssignment = trueValue := by
        rw [Formula.realize_rawExcess,
          Connective.rawExcess_eq_trueValue_iff]
        simp only [Matrix.cons_val_zero]
        rw [fragmentationTargetFormula_scaledValue]
        exact htargetRho
      apply le_antisymm
      · exact hle.trans_eq hexcess
      · exact bot_le

/-- The canonical atomless Nakano structure models the scheduled Orlicz core
together with atomless fragmentation for the explicit standard schedules. -/
theorem standard_models_sigmaNakanoScheduledFragmentationCore
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval)
    (p : Analysis.Exponent Ω) (μ : Measure Ω)
    [IsFiniteMeasure μ] (hμ : IsAtomlessMeasure μ)
    (hparameters : parameters.Compatible p) (hinterval : interval.Contains p) :
    Theory.Models
      (sigmaNakanoScheduledFragmentationCore parameters interval
        (standardMonotonicityGuardSchedule parameters)
        (standardDisjointAdditivityGuardSchedule parameters)
        (standardLuxemburgGuardSchedule parameters)
        standardFragmentationGuardSchedule)
      (standardNakanoStructure parameters p μ hparameters).toPrestructure := by
  rw [models_sigmaNakanoScheduledFragmentationCore_iff]
  exact ⟨standard_models_sigmaNakanoScheduledOrliczCore parameters interval p μ
      hparameters hinterval,
    standard_models_fragmentationTheory parameters p μ hμ hparameters⟩

end NakanoTheory

end

end Nakano.ContinuousLogic
