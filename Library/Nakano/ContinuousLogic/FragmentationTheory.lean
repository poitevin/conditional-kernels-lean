import Nakano.ContinuousLogic.OrliczTheory

/-!
# Scheduled atomless fragmentation

This module compiles the manuscript's `Sigma_atm` scheme.  Its target keeps
the literal raw sum `Dec + Bal`; in particular, it does not replace the
summands by a merely zero-equivalent maximum.  Guard schedules remain syntax
data and carry no assertion about canonical Nakano lattices.
-/

namespace Nakano.ContinuousLogic

noncomputable section

open _root_.ContinuousLogic

namespace NakanoTheory

/-- Dyadic interpolation weights strictly between zero and one. -/
abbrev InteriorDyadicWeight :=
  {weight : DyadicWeight // 0 < weight.value ∧ weight.value < 1}

/-- The one outer variable `x : B_n` in the fragmentation clause. -/
def fragmentationOuterContext (n : BallRadius) :
    Context (nakanoSignature parameters) 1 :=
  BanachLatticeTheory.unaryContext n

/-- The two witness sorts, in the manuscript order `y,z`. -/
def fragmentationWitnessSorts (n : BallRadius) :
    List (nakanoSignature parameters).SortType :=
  [n, n]

/-- The target context consists of `y,z` followed by the outer variable `x`. -/
def fragmentationTargetContext (n : BallRadius) :
    Context (nakanoSignature parameters) 3 :=
  Context.prepend (fragmentationWitnessSorts (parameters := parameters) n)
    (fragmentationOuterContext (parameters := parameters) n)

/-- Apply the normalized norm predicate to an arbitrary full-language term. -/
def normFormula {parameters : LanguageParameters} {arity : ℕ}
    {domain : Context (nakanoSignature parameters) arity} {n : BallRadius}
    (term : Term (nakanoSignature parameters) domain n) :
    Formula (nakanoSignature parameters) domain :=
  .predicate (.norm n) (fun _ ↦ term)

theorem normFormula_scaledValue {parameters : LanguageParameters} {arity : ℕ}
    {domain : Context (nakanoSignature parameters) arity} {n : BallRadius}
    (term : Term (nakanoSignature parameters) domain n)
    (M : Prestructure (nakanoSignature parameters))
    (assignment : M.Assignment domain) :
    ((n : ℕ) : ℝ) * ((normFormula term).realize M assignment : ℝ) =
      rawNormValue parameters M n (term.realize M assignment) :=
  rfl

/-- The ten norm terms, with their typed result balls, whose raw sum is the
literal two-piece decomposition defect `Dec^N_(2,n)(x;y,z)`.

The enumeration is: reconstruction; the four `pcomp(y,x)` summands; the four
`pcomp(z,x)` summands; and the pairwise-disjointness norm. -/
def fragmentationNormTerm (parameters : LanguageParameters)
    {n N : BallRadius} (h : n + n ≤ N) (i : Fin 10) :
    Σ sort : BallRadius,
      Term (nakanoSignature parameters)
        (fragmentationTargetContext (parameters := parameters) n) sort := by
  let Γ : Context banachLatticeSignature 3 :=
    fragmentationTargetContext (parameters := parameters) n
  let y : Term banachLatticeSignature Γ n := .variable (.ofIndex 0)
  let z : Term banachLatticeSignature Γ n := .variable (.ofIndex 1)
  let x : Term banachLatticeSignature Γ n := .variable (.ofIndex 2)
  let xN : Term banachLatticeSignature Γ N :=
    BanachLatticeTerm.inclusion
      ((PNat.lt_add_right n n).le.trans h) x
  exact (![
    ⟨N + N, BanachLatticeTerm.toNakano parameters
      (BanachLatticeTerm.reconstructionDifference (k := 1) h xN ![y, z])⟩,
    ⟨n + n, BanachLatticeTerm.toNakano parameters
      (BanachLatticeTerm.positivityDifference x)⟩,
    ⟨n + n, BanachLatticeTerm.toNakano parameters
      (BanachLatticeTerm.positivityDifference y)⟩,
    ⟨(n + n) + (n + n), BanachLatticeTerm.toNakano parameters
      (BanachLatticeTerm.componentOrderDifference y x)⟩,
    ⟨(n + n) + (n + n), BanachLatticeTerm.toNakano parameters
      (BanachLatticeTerm.componentDisjointness y x)⟩,
    ⟨n + n, BanachLatticeTerm.toNakano parameters
      (BanachLatticeTerm.positivityDifference x)⟩,
    ⟨n + n, BanachLatticeTerm.toNakano parameters
      (BanachLatticeTerm.positivityDifference z)⟩,
    ⟨(n + n) + (n + n), BanachLatticeTerm.toNakano parameters
      (BanachLatticeTerm.componentOrderDifference z x)⟩,
    ⟨(n + n) + (n + n), BanachLatticeTerm.toNakano parameters
      (BanachLatticeTerm.componentDisjointness z x)⟩,
    ⟨n + n, BanachLatticeTerm.toNakano parameters
      (BanachLatticeTerm.inf y z)⟩] i)

/-- The raw bound of each norm summand in the literal decomposition defect. -/
def fragmentationNormBound (parameters : LanguageParameters)
    {n N : BallRadius} (h : n + n ≤ N) (i : Fin 10) : ℝ :=
  (((fragmentationNormTerm parameters h i).1 : ℕ) : ℝ)

/-- The normalized literal raw two-piece decomposition defect. -/
def fragmentationDecompositionFormula (parameters : LanguageParameters)
    {n N : BallRadius} (h : n + n ≤ N) :
    Formula (nakanoSignature parameters)
      (fragmentationTargetContext (parameters := parameters) n) :=
  .connective
    (Connective.rawSum (fragmentationNormBound parameters h))
    (fun i ↦ normFormula (fragmentationNormTerm parameters h i).2)

/-- The manuscript's raw `Dec` value, with every norm restored from its
normalized predicate. -/
def rawFragmentationDecompositionValue (parameters : LanguageParameters)
    {n N : BallRadius} (h : n + n ≤ N)
    (M : Prestructure (nakanoSignature parameters))
    (assignment : M.Assignment
      (fragmentationTargetContext (parameters := parameters) n)) : ℝ :=
  ∑ i, rawNormValue parameters M (fragmentationNormTerm parameters h i).1
    ((fragmentationNormTerm parameters h i).2.realize M assignment)

theorem fragmentationNormBound_nonneg (parameters : LanguageParameters)
    {n N : BallRadius} (h : n + n ≤ N) (i : Fin 10) :
    0 ≤ fragmentationNormBound parameters h i := by
  unfold fragmentationNormBound
  positivity

theorem fragmentationDecompositionBound_pos
    (parameters : LanguageParameters) {n N : BallRadius} (h : n + n ≤ N) :
    0 < Connective.rawSumBound (fragmentationNormBound parameters h) := by
  unfold Connective.rawSumBound
  have hterm : 0 < fragmentationNormBound parameters h (0 : Fin 10) := by
    unfold fragmentationNormBound
    positivity
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum
      (fun i _ ↦ fragmentationNormBound_nonneg parameters h i)
      (Finset.mem_univ (0 : Fin 10)))

theorem fragmentationDecompositionFormula_scaledValue
    (parameters : LanguageParameters) {n N : BallRadius} (h : n + n ≤ N)
    (M : Prestructure (nakanoSignature parameters))
    (assignment : M.Assignment
      (fragmentationTargetContext (parameters := parameters) n)) :
    Connective.rawSumBound (fragmentationNormBound parameters h) *
        ((fragmentationDecompositionFormula parameters h).realize
          M assignment : ℝ) =
      rawFragmentationDecompositionValue parameters h M assignment := by
  change Connective.rawSumBound (fragmentationNormBound parameters h) *
      (Connective.rawSum (fragmentationNormBound parameters h)
        (fun i ↦ (normFormula (fragmentationNormTerm parameters h i).2).realize
          M assignment) : ℝ) = _
  rw [Connective.rawSum_scaledValue]
  · unfold rawFragmentationDecompositionValue
    apply Finset.sum_congr rfl
    intro i _
    exact normFormula_scaledValue
      (fragmentationNormTerm parameters h i).2 M assignment
  · exact fragmentationNormBound_nonneg parameters h
  · exact fragmentationDecompositionBound_pos parameters h

/-- A safe raw bound for the two modular balance errors. -/
def rawBalanceDefectBound (modularBound : ℝ) : ℝ :=
  4 * modularBound

/-- The normalized literal balance defect
`|Theta(y)-tau Theta(x)| + |Theta(z)-(1-tau) Theta(x)|`. -/
def rawBalanceDefectConnective (modularBound tau : ℝ) : Connective 3 :=
  Connective.ofContinuous
    (fun values ↦ clampTruthValue
      ((|modularBound * (values 1 : ℝ) -
          tau * (modularBound * (values 0 : ℝ))| +
        |modularBound * (values 2 : ℝ) -
          (1 - tau) * (modularBound * (values 0 : ℝ))|) /
        rawBalanceDefectBound modularBound))
    (continuous_clampTruthValue.comp <| by
      have hx : Continuous (fun values : Fin 3 → TruthValue ↦
          modularBound * (values 0 : ℝ)) :=
        continuous_const.mul
          (continuous_subtype_val.comp (continuous_apply 0))
      have hy : Continuous (fun values : Fin 3 → TruthValue ↦
          modularBound * (values 1 : ℝ)) :=
        continuous_const.mul
          (continuous_subtype_val.comp (continuous_apply 1))
      have hz : Continuous (fun values : Fin 3 → TruthValue ↦
          modularBound * (values 2 : ℝ)) :=
        continuous_const.mul
          (continuous_subtype_val.comp (continuous_apply 2))
      exact ((hy.sub (continuous_const.mul hx)).abs.add
        (hz.sub (continuous_const.mul hx)).abs).div_const _)

@[simp]
theorem rawBalanceDefectConnective_apply (modularBound tau : ℝ)
    (values : Fin 3 → TruthValue) :
    rawBalanceDefectConnective modularBound tau values =
      clampTruthValue
        ((|modularBound * (values 1 : ℝ) -
            tau * (modularBound * (values 0 : ℝ))| +
          |modularBound * (values 2 : ℝ) -
            (1 - tau) * (modularBound * (values 0 : ℝ))|) /
          rawBalanceDefectBound modularBound) :=
  rfl

theorem rawBalanceDefectConnective_scaledValue
    (modularBound tau : ℝ) (hbound : 0 < modularBound)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1)
    (values : Fin 3 → TruthValue) :
    rawBalanceDefectBound modularBound *
        (rawBalanceDefectConnective modularBound tau values : ℝ) =
      |modularBound * (values 1 : ℝ) -
          tau * (modularBound * (values 0 : ℝ))| +
        |modularBound * (values 2 : ℝ) -
          (1 - tau) * (modularBound * (values 0 : ℝ))| := by
  let x := modularBound * (values 0 : ℝ)
  let y := modularBound * (values 1 : ℝ)
  let z := modularBound * (values 2 : ℝ)
  let tx := tau * x
  let ux := (1 - tau) * x
  let raw := |y - tx| + |z - ux|
  let bound := rawBalanceDefectBound modularBound
  have hx0 : 0 ≤ x := mul_nonneg hbound.le (values 0).property.1
  have hxb : x ≤ modularBound :=
    mul_le_of_le_one_right hbound.le (values 0).property.2
  have hy0 : 0 ≤ y := mul_nonneg hbound.le (values 1).property.1
  have hyb : y ≤ modularBound :=
    mul_le_of_le_one_right hbound.le (values 1).property.2
  have hz0 : 0 ≤ z := mul_nonneg hbound.le (values 2).property.1
  have hzb : z ≤ modularBound :=
    mul_le_of_le_one_right hbound.le (values 2).property.2
  have htx0 : 0 ≤ tx := mul_nonneg htau0 hx0
  have htxb : tx ≤ modularBound := by
    unfold tx
    nlinarith
  have hux0 : 0 ≤ ux := mul_nonneg (sub_nonneg.mpr htau1) hx0
  have huxb : ux ≤ modularBound := by
    unfold ux
    nlinarith
  have hfirst : |y - tx| ≤ 2 * modularBound := by
    rw [abs_le]
    constructor <;> linarith
  have hsecond : |z - ux| ≤ 2 * modularBound := by
    rw [abs_le]
    constructor <;> linarith
  have hraw0 : 0 ≤ raw := by
    unfold raw
    positivity
  have hrawBound : raw ≤ bound := by
    unfold raw bound rawBalanceDefectBound
    linarith
  have hboundPos : 0 < bound := by
    unfold bound rawBalanceDefectBound
    positivity
  have hratio0 : 0 ≤ raw / bound := div_nonneg hraw0 hboundPos.le
  have hratio1 : raw / bound ≤ 1 := (div_le_one hboundPos).2 hrawBound
  rw [rawBalanceDefectConnective_apply]
  change bound * (clampTruthValue (raw / bound) : ℝ) = raw
  rw [clampTruthValue_coe, min_eq_right hratio1,
    max_eq_right hratio0]
  exact mul_div_cancel₀ _ hboundPos.ne'

/-- The normalized balance formula on the target context `y,z,x`. -/
def fragmentationBalanceFormula (parameters : LanguageParameters)
    (weight : InteriorDyadicWeight) (n : BallRadius) :
    Formula (nakanoSignature parameters)
      (fragmentationTargetContext (parameters := parameters) n) :=
  let y : Term (nakanoSignature parameters)
      (fragmentationTargetContext (parameters := parameters) n) n :=
    .variable (.ofIndex 0)
  let z : Term (nakanoSignature parameters)
      (fragmentationTargetContext (parameters := parameters) n) n :=
    .variable (.ofIndex 1)
  let x : Term (nakanoSignature parameters)
      (fragmentationTargetContext (parameters := parameters) n) n :=
    .variable (.ofIndex 2)
  .connective
    (rawBalanceDefectConnective (modularBound parameters n) weight.1.value)
    ![modularFormula x, modularFormula y, modularFormula z]

/-- The raw balance value denoted by `fragmentationBalanceFormula`. -/
def rawFragmentationBalanceValue (parameters : LanguageParameters)
    (weight : InteriorDyadicWeight) {n : BallRadius}
    (M : Prestructure (nakanoSignature parameters))
    (assignment : M.Assignment
      (fragmentationTargetContext (parameters := parameters) n)) : ℝ :=
  |rawModularValue parameters M n (assignment 0) -
      (weight.1.value : ℝ) * rawModularValue parameters M n (assignment 2)| +
    |rawModularValue parameters M n (assignment 1) -
      (1 - (weight.1.value : ℝ)) *
        rawModularValue parameters M n (assignment 2)|

theorem fragmentationBalanceFormula_scaledValue
    (parameters : LanguageParameters) (weight : InteriorDyadicWeight)
    (n : BallRadius) (M : Prestructure (nakanoSignature parameters))
    (assignment : M.Assignment
      (fragmentationTargetContext (parameters := parameters) n)) :
    rawBalanceDefectBound (modularBound parameters n) *
        ((fragmentationBalanceFormula parameters weight n).realize
          M assignment : ℝ) =
      rawFragmentationBalanceValue parameters weight M assignment := by
  rw [fragmentationBalanceFormula]
  change rawBalanceDefectBound _ *
    (rawBalanceDefectConnective _ _ ![
      M.predicateInterpretation (.modular n) (fun _ ↦ assignment 2),
      M.predicateInterpretation (.modular n) (fun _ ↦ assignment 0),
      M.predicateInterpretation (.modular n) (fun _ ↦ assignment 1)] : ℝ) = _
  rw [rawBalanceDefectConnective_scaledValue]
  · change |rawModularValue parameters M n (assignment 0) -
        (weight.1.value : ℝ) * rawModularValue parameters M n (assignment 2)| +
      |rawModularValue parameters M n (assignment 1) -
        (1 - (weight.1.value : ℝ)) *
          rawModularValue parameters M n (assignment 2)| = _
    rfl
  · exact_mod_cast modularBound_pos parameters n
  · exact_mod_cast DyadicWeight.value_nonneg weight.1
  · exact_mod_cast DyadicWeight.value_le_one weight.1

/-- Bounds of the decomposition and balance summands. -/
def fragmentationTargetBounds (parameters : LanguageParameters)
    {n N : BallRadius} (h : n + n ≤ N) : Fin 2 → ℝ :=
  ![Connective.rawSumBound (fragmentationNormBound parameters h),
    rawBalanceDefectBound (modularBound parameters n)]

/-- The normalized literal target `Dec + Bal`. -/
def fragmentationTargetFormula (parameters : LanguageParameters)
    (weight : InteriorDyadicWeight) {n N : BallRadius} (h : n + n ≤ N) :
    Formula (nakanoSignature parameters)
      (fragmentationTargetContext (parameters := parameters) n) :=
  .connective (Connective.rawSum (fragmentationTargetBounds parameters h))
    ![fragmentationDecompositionFormula parameters h,
      fragmentationBalanceFormula parameters weight n]

theorem fragmentationTargetBounds_nonneg (parameters : LanguageParameters)
    {n N : BallRadius} (h : n + n ≤ N) (i : Fin 2) :
    0 ≤ fragmentationTargetBounds parameters h i := by
  fin_cases i
  · exact (fragmentationDecompositionBound_pos parameters h).le
  · unfold fragmentationTargetBounds rawBalanceDefectBound
    change 0 ≤ 4 * (modularBound parameters n : ℝ)
    exact mul_nonneg (by norm_num) (by
      exact_mod_cast (modularBound_pos parameters n).le)

theorem fragmentationTargetBound_pos (parameters : LanguageParameters)
    {n N : BallRadius} (h : n + n ≤ N) :
    0 < Connective.rawSumBound (fragmentationTargetBounds parameters h) := by
  unfold Connective.rawSumBound
  have hfirst : 0 < fragmentationTargetBounds parameters h (0 : Fin 2) := by
    exact fragmentationDecompositionBound_pos parameters h
  exact lt_of_lt_of_le hfirst
    (Finset.single_le_sum
      (fun i _ ↦ fragmentationTargetBounds_nonneg parameters h i)
      (Finset.mem_univ (0 : Fin 2)))

theorem fragmentationTargetFormula_scaledValue
    (parameters : LanguageParameters) (weight : InteriorDyadicWeight)
    {n N : BallRadius} (h : n + n ≤ N)
    (M : Prestructure (nakanoSignature parameters))
    (assignment : M.Assignment
      (fragmentationTargetContext (parameters := parameters) n)) :
    Connective.rawSumBound (fragmentationTargetBounds parameters h) *
        ((fragmentationTargetFormula parameters weight h).realize
          M assignment : ℝ) =
      rawFragmentationDecompositionValue parameters h M assignment +
        rawFragmentationBalanceValue parameters weight M assignment := by
  change Connective.rawSumBound (fragmentationTargetBounds parameters h) *
      (Connective.rawSum (fragmentationTargetBounds parameters h) ![
        (fragmentationDecompositionFormula parameters h).realize M assignment,
        (fragmentationBalanceFormula parameters weight n).realize
          M assignment] : ℝ) = _
  rw [Connective.rawSum_scaledValue]
  · simp [Fin.sum_univ_succ, fragmentationTargetBounds]
    rw [fragmentationDecompositionFormula_scaledValue,
      fragmentationBalanceFormula_scaledValue]
  · exact fragmentationTargetBounds_nonneg parameters h
  · exact fragmentationTargetBound_pos parameters h

/-- The outer variable `x`. -/
def fragmentationOuterWholeTerm (parameters : LanguageParameters)
    (n : BallRadius) :
    Term (nakanoSignature parameters)
      (fragmentationOuterContext (parameters := parameters) n) n :=
  .variable (.ofIndex 0)

/-- The literal positivity guard term `|x|-x`. -/
def fragmentationPositivityGuardTerm (parameters : LanguageParameters)
    (n : BallRadius) :
    Term (nakanoSignature parameters)
      (fragmentationOuterContext (parameters := parameters) n) (n + n) :=
  BanachLatticeTerm.toNakano parameters
    (BanachLatticeTerm.positivityDifference
      (.variable (.ofIndex 0) : Term banachLatticeSignature
        (fragmentationOuterContext (parameters := parameters) n) n))

/-- The normalized raw positivity guard. -/
def fragmentationPositivityGuardFormula (parameters : LanguageParameters)
    (n : BallRadius) :
    Formula (nakanoSignature parameters)
      (fragmentationOuterContext (parameters := parameters) n) :=
  normFormula (fragmentationPositivityGuardTerm parameters n)

theorem fragmentationPositivityGuardFormula_scaledValue
    (parameters : LanguageParameters) (n : BallRadius)
    (M : Prestructure (nakanoSignature parameters))
    (assignment : M.Assignment
      (fragmentationOuterContext (parameters := parameters) n)) :
    (((n + n : BallRadius) : ℕ) : ℝ) *
        ((fragmentationPositivityGuardFormula parameters n).realize
          M assignment : ℝ) =
      rawNormValue parameters M (n + n)
        ((fragmentationPositivityGuardTerm parameters n).realize M assignment) :=
  normFormula_scaledValue _ M assignment

/-- A positive normalizer for the lower-threshold defect
`(threshold - bound * value)_+`. -/
def rawLowerThresholdDefectBound (bound threshold : ℝ) : ℝ :=
  bound + |threshold| + 1

/-- A normalized lower-threshold defect. -/
def rawLowerThresholdDefectConnective (bound threshold : ℝ) : Connective 1 :=
  Connective.ofContinuous
    (fun values ↦ clampTruthValue
      (max (threshold - bound * (values 0 : ℝ)) 0 /
        rawLowerThresholdDefectBound bound threshold))
    (continuous_clampTruthValue.comp <| by
      exact ((continuous_const.sub
        (continuous_const.mul
          (continuous_subtype_val.comp (continuous_apply 0)))).max
            continuous_const).div_const _)

@[simp]
theorem rawLowerThresholdDefectConnective_apply (bound threshold : ℝ)
    (values : Fin 1 → TruthValue) :
    rawLowerThresholdDefectConnective bound threshold values =
      clampTruthValue
        (max (threshold - bound * (values 0 : ℝ)) 0 /
          rawLowerThresholdDefectBound bound threshold) :=
  rfl

theorem rawLowerThresholdDefectBound_pos {bound threshold : ℝ}
    (hbound : 0 ≤ bound) :
    0 < rawLowerThresholdDefectBound bound threshold := by
  unfold rawLowerThresholdDefectBound
  positivity

theorem rawLowerThresholdDefectConnective_scaledValue
    (bound threshold : ℝ) (hbound : 0 ≤ bound)
    (values : Fin 1 → TruthValue) :
    rawLowerThresholdDefectBound bound threshold *
        (rawLowerThresholdDefectConnective bound threshold values : ℝ) =
      max (threshold - bound * (values 0 : ℝ)) 0 := by
  let defect := max (threshold - bound * (values 0 : ℝ)) 0
  let normalizer := rawLowerThresholdDefectBound bound threshold
  have hnormalizer : 0 < normalizer :=
    rawLowerThresholdDefectBound_pos hbound
  have hmul0 : 0 ≤ bound * (values 0 : ℝ) :=
    mul_nonneg hbound (values 0).property.1
  have hdefect0 : 0 ≤ defect := le_max_right _ _
  have hdefect : defect ≤ normalizer := by
    apply max_le
    · unfold normalizer rawLowerThresholdDefectBound
      linarith [le_abs_self threshold]
    · exact hnormalizer.le
  have hratio0 : 0 ≤ defect / normalizer :=
    div_nonneg hdefect0 hnormalizer.le
  have hratio1 : defect / normalizer ≤ 1 :=
    (div_le_one hnormalizer).2 hdefect
  rw [rawLowerThresholdDefectConnective_apply]
  change normalizer * (clampTruthValue (defect / normalizer) : ℝ) = defect
  rw [clampTruthValue_coe, min_eq_right hratio1,
    max_eq_right hratio0]
  exact mul_div_cancel₀ _ hnormalizer.ne'

/-- The normalized threshold guard `(epsilon - Theta(x))_+`. -/
def fragmentationThresholdGuardFormula (parameters : LanguageParameters)
    (epsilon : PositiveRational) (n : BallRadius) :
    Formula (nakanoSignature parameters)
      (fragmentationOuterContext (parameters := parameters) n) :=
  .connective
    (rawLowerThresholdDefectConnective
      (modularBound parameters n) epsilon.value)
    ![modularFormula (fragmentationOuterWholeTerm parameters n)]

theorem fragmentationThresholdGuardFormula_scaledValue
    (parameters : LanguageParameters) (epsilon : PositiveRational)
    (n : BallRadius) (M : Prestructure (nakanoSignature parameters))
    (assignment : M.Assignment
      (fragmentationOuterContext (parameters := parameters) n)) :
    rawLowerThresholdDefectBound (modularBound parameters n) epsilon.value *
        ((fragmentationThresholdGuardFormula parameters epsilon n).realize
          M assignment : ℝ) =
      max ((epsilon.value : ℝ) -
        rawModularValue parameters M n (assignment 0)) 0 := by
  rw [fragmentationThresholdGuardFormula]
  change rawLowerThresholdDefectBound _ _ *
      (rawLowerThresholdDefectConnective _ _ ![
        M.predicateInterpretation (.modular n) (fun _ ↦ assignment 0)] : ℝ) = _
  rw [rawLowerThresholdDefectConnective_scaledValue]
  · rfl
  · positivity

/-- The quantified target residual for one requested raw tolerance. -/
def fragmentationResidualFormula (parameters : LanguageParameters)
    (weight : InteriorDyadicWeight) {n N : BallRadius} (h : n + n ≤ N)
    (rho : PositiveRational) :
    Formula (nakanoSignature parameters)
      (fragmentationOuterContext (parameters := parameters) n) :=
  (Formula.rawExcess
      (Connective.rawSumBound (fragmentationTargetBounds parameters h))
      rho.value (fragmentationTargetFormula parameters weight h)).iInfList
    (fragmentationWitnessSorts (parameters := parameters) n)
    (fragmentationOuterContext (parameters := parameters) n)

/-- One scheduled `Sigma_atm` clause. -/
def fragmentationFormula (parameters : LanguageParameters)
    (weight : InteriorDyadicWeight) (epsilon : PositiveRational)
    {n N : BallRadius} (h : n + n ≤ N)
    (rho sigma : PositiveRational) :
    Formula (nakanoSignature parameters)
      (fragmentationOuterContext (parameters := parameters) n) :=
  Formula.scheduledMultiGuard
    (fragmentationOuterContext (parameters := parameters) n)
    (fragmentationWitnessSorts (parameters := parameters) n)
    ![(((n + n : BallRadius) : ℕ) : ℝ),
      rawLowerThresholdDefectBound
        (modularBound parameters n) epsilon.value]
    sigma.value
    ![fragmentationPositivityGuardFormula parameters n,
      fragmentationThresholdGuardFormula parameters epsilon n]
    (Connective.rawSumBound (fragmentationTargetBounds parameters h))
    rho.value (fragmentationTargetFormula parameters weight h)

theorem fragmentationFormula_realize_eq_trueValue_iff
    (parameters : LanguageParameters)
    (weight : InteriorDyadicWeight) (epsilon : PositiveRational)
    {n N : BallRadius} (h : n + n ≤ N)
    (rho sigma : PositiveRational)
    (M : Prestructure (nakanoSignature parameters))
    (assignment : M.Assignment
      (fragmentationOuterContext (parameters := parameters) n)) :
    (fragmentationFormula parameters weight epsilon h rho sigma).realize
        M assignment = trueValue ↔
      (rawNormValue parameters M (n + n)
            ((fragmentationPositivityGuardTerm parameters n).realize
              M assignment) < (sigma.value : ℝ) ∧
        max ((epsilon.value : ℝ) -
            rawModularValue parameters M n (assignment 0)) 0 <
          (sigma.value : ℝ)) →
        (fragmentationResidualFormula parameters weight h rho).realize
          M assignment = trueValue := by
  rw [fragmentationFormula,
    Formula.scheduledMultiGuard_realize_eq_trueValue_iff_implication]
  simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← fragmentationPositivityGuardFormula_scaledValue,
    ← fragmentationThresholdGuardFormula_scaledValue]
  rfl

/-- A zero quantified residual yields witnesses whose literal raw
`Dec + Bal` target is within every positive error above `rho`. -/
theorem exists_fragmentationTarget_lt_add_of_residual
    (parameters : LanguageParameters)
    (weight : InteriorDyadicWeight) {n N : BallRadius} (h : n + n ≤ N)
    (rho : PositiveRational)
    (M : Prestructure (nakanoSignature parameters))
    (assignment : M.Assignment
      (fragmentationOuterContext (parameters := parameters) n))
    (hresidual :
      (fragmentationResidualFormula parameters weight h rho).realize
        M assignment = trueValue)
    (eta : ℝ) (heta : 0 < eta) :
    ∃ targetAssignment : M.Assignment
        (fragmentationTargetContext (parameters := parameters) n),
      Context.dropPrepend M
          (fragmentationWitnessSorts (parameters := parameters) n)
          targetAssignment = assignment ∧
        rawFragmentationDecompositionValue parameters h M targetAssignment +
          rawFragmentationBalanceValue parameters weight M targetAssignment <
            (rho.value : ℝ) + eta := by
  let error : ℝ := min eta 1 / 2
  have herror : 0 < error := by
    unfold error
    positivity
  have herrorEta : error ≤ eta := by
    unfold error
    have hmin : min eta 1 ≤ eta := min_le_left _ _
    nlinarith
  have herrorOne : error ≤ 1 := by
    unfold error
    have hmin : min eta 1 ≤ 1 := min_le_right _ _
    nlinarith
  let excess : Formula (nakanoSignature parameters)
      (fragmentationTargetContext (parameters := parameters) n) :=
    Formula.rawExcess
      (Connective.rawSumBound (fragmentationTargetBounds parameters h))
      rho.value (fragmentationTargetFormula parameters weight h)
  have hinf :
      ((excess.iInfList
        (fragmentationWitnessSorts (parameters := parameters) n)
        (fragmentationOuterContext (parameters := parameters) n)).realize
          M assignment : ℝ) = 0 := by
    have hcoe := congrArg (fun value : TruthValue ↦ (value : ℝ)) hresidual
    change ((excess.iInfList
      (fragmentationWitnessSorts (parameters := parameters) n)
      (fragmentationOuterContext (parameters := parameters) n)).realize
        M assignment : ℝ) = 0 at hcoe
    exact hcoe
  obtain ⟨targetAssignment, hdrop, htarget⟩ :=
    Formula.exists_realize_lt_iInfList_add
      (fragmentationWitnessSorts (parameters := parameters) n)
      (fragmentationOuterContext (parameters := parameters) n)
      excess M assignment error herror
  rw [hinf, zero_add] at htarget
  change (clampTruthValue
      (max (Connective.rawSumBound
          (fragmentationTargetBounds parameters h) *
            ((fragmentationTargetFormula parameters weight h).realize
              M targetAssignment : ℝ) - (rho.value : ℝ)) 0) : ℝ) <
        error at htarget
  rw [fragmentationTargetFormula_scaledValue] at htarget
  rw [Connective.coe_clampTruthValue_lt_iff
    (le_max_right _ _) herrorOne] at htarget
  refine ⟨targetAssignment, hdrop, ?_⟩
  have hraw := (le_max_left
    (rawFragmentationDecompositionValue parameters h M targetAssignment +
      rawFragmentationBalanceValue parameters weight M targetAssignment -
        (rho.value : ℝ)) 0).trans_lt htarget
  linarith

/-- Explicit syntax-level schedules for atomless fragmentation. -/
abbrev FragmentationGuardSchedule :=
  InteriorDyadicWeight → BallRadius → BallRadius → PositiveRational →
    PositiveRational → PositiveRational

/-- Countable codes for all scheduled atomless-fragmentation clauses. -/
inductive FragmentationAxiom : Type
  | atTolerance (weight : InteriorDyadicWeight) (n N : BallRadius)
      (h : n + n ≤ N) (epsilon rho : PositiveRational)
  deriving Countable

def FragmentationAxiom.condition (parameters : LanguageParameters)
    (schedule : FragmentationGuardSchedule) :
    FragmentationAxiom → ClosedCondition (nakanoSignature parameters)
  | .atTolerance weight n N h epsilon rho =>
      universalExactCondition
        (fragmentationOuterContext (parameters := parameters) n)
        (fragmentationFormula parameters weight epsilon h rho
          (schedule weight n N epsilon rho))

def fragmentationTheory (parameters : LanguageParameters)
    (schedule : FragmentationGuardSchedule) :
    Theory (nakanoSignature parameters) :=
  Set.range (FragmentationAxiom.condition parameters schedule)

theorem fragmentationTheory_countable (parameters : LanguageParameters)
    (schedule : FragmentationGuardSchedule) :
    Set.Countable (fragmentationTheory parameters schedule) :=
  Set.countable_range _

theorem FragmentationAxiom.condition_satisfiedBy_iff
    (parameters : LanguageParameters) (schedule : FragmentationGuardSchedule)
    (weight : InteriorDyadicWeight) (n N : BallRadius) (h : n + n ≤ N)
    (epsilon rho : PositiveRational)
    (M : Prestructure (nakanoSignature parameters)) :
    (FragmentationAxiom.condition parameters schedule
      (.atTolerance weight n N h epsilon rho)).SatisfiedBy M ↔
      ∀ assignment : M.Assignment
          (fragmentationOuterContext (parameters := parameters) n),
        (rawNormValue parameters M (n + n)
              ((fragmentationPositivityGuardTerm parameters n).realize
                M assignment) <
              ((schedule weight n N epsilon rho).value : ℝ) ∧
          max ((epsilon.value : ℝ) -
              rawModularValue parameters M n (assignment 0)) 0 <
            ((schedule weight n N epsilon rho).value : ℝ)) →
          (fragmentationResidualFormula parameters weight h rho).realize
            M assignment = trueValue := by
  rw [FragmentationAxiom.condition,
    universalExactCondition_satisfiedBy_iff]
  exact forall_congr' fun assignment ↦
    fragmentationFormula_realize_eq_trueValue_iff parameters weight epsilon h
      rho (schedule weight n N epsilon rho) M assignment

/-- The proper scheduled core obtained after adjoining atomless
fragmentation to the compiled Orlicz clauses. -/
def sigmaNakanoScheduledFragmentationCore (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval)
    (monotonicitySchedule : MonotonicityGuardSchedule)
    (additivitySchedule : DisjointAdditivityGuardSchedule)
    (luxemburgSchedule : LuxemburgGuardSchedule)
    (fragmentationSchedule : FragmentationGuardSchedule) :
    Theory (nakanoSignature parameters) :=
  sigmaNakanoScheduledOrliczCore parameters interval monotonicitySchedule
      additivitySchedule luxemburgSchedule ∪
    fragmentationTheory parameters fragmentationSchedule

theorem sigmaNakanoScheduledFragmentationCore_countable
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval)
    (monotonicitySchedule : MonotonicityGuardSchedule)
    (additivitySchedule : DisjointAdditivityGuardSchedule)
    (luxemburgSchedule : LuxemburgGuardSchedule)
    (fragmentationSchedule : FragmentationGuardSchedule) :
    Set.Countable (sigmaNakanoScheduledFragmentationCore parameters interval
      monotonicitySchedule additivitySchedule luxemburgSchedule
      fragmentationSchedule) :=
  (sigmaNakanoScheduledOrliczCore_countable parameters interval
    monotonicitySchedule additivitySchedule luxemburgSchedule).union
      (fragmentationTheory_countable parameters fragmentationSchedule)

theorem models_sigmaNakanoScheduledFragmentationCore_iff
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval)
    (monotonicitySchedule : MonotonicityGuardSchedule)
    (additivitySchedule : DisjointAdditivityGuardSchedule)
    (luxemburgSchedule : LuxemburgGuardSchedule)
    (fragmentationSchedule : FragmentationGuardSchedule)
    (M : Prestructure (nakanoSignature parameters)) :
    Theory.Models (sigmaNakanoScheduledFragmentationCore parameters interval
        monotonicitySchedule additivitySchedule luxemburgSchedule
        fragmentationSchedule) M ↔
      Theory.Models (sigmaNakanoScheduledOrliczCore parameters interval
        monotonicitySchedule additivitySchedule luxemburgSchedule) M ∧
      Theory.Models (fragmentationTheory parameters fragmentationSchedule) M := by
  simp only [sigmaNakanoScheduledFragmentationCore, Theory.Models]
  aesop

end NakanoTheory

end

end Nakano.ContinuousLogic
