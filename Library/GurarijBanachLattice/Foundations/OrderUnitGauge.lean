import GurarijBanachLattice.Foundations.BanachLattice
import GurarijBanachLattice.Foundations.LatticeIdeal
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# The order-unit gauge

This module develops the part of the manuscript's order-unit construction
available from Mathlib's Minkowski-functional API.  A strong order unit gives
a balanced, convex, absorbent order interval.  Its gauge is a seminorm, and
solidity of the ambient norm makes that interval bounded, so the gauge is
positive definite and hence defines a genuine solid lattice norm.  The
resulting normed space and its metric completion are then constructed on a
copied carrier.  Absolute value, supremum, and infimum extend continuously;
the completion is installed as a real Banach lattice and inherits the
AM-space identity.  The absent Kakutani representation theorem is isolated
as a final explicit interface.  Generic Hahn--Banach norming for a seminorm,
with a continuous form under a supplied norm bound, is recorded for the
subsequent positive-measure construction.
-/

namespace GurarijBanachLattice

noncomputable section

open Set
open scoped Pointwise

/-- Hahn--Banach norming for an arbitrary real seminorm, stated directly in
the seminorm rather than in an auxiliary quotient norm: every point has a
linear functional attaining the seminorm and dominated by it in absolute
value. -/
theorem exists_linearMap_norming_seminorm
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (seminorm : Seminorm ℝ V) (point : V) :
    ∃ functional : V →ₗ[ℝ] ℝ,
      functional point = seminorm point ∧
        ∀ test, |functional test| ≤ seminorm test := by
  by_cases pointZero : point = 0
  · subst point
    refine ⟨0, by simp, ?_⟩
    intro test
    simp only [LinearMap.zero_apply, abs_zero]
    exact apply_nonneg seminorm test
  let initial : V →ₗ.[ℝ] ℝ :=
    LinearPMap.mkSpanSingleton point (seminorm point) pointZero
  have initialLe : ∀ test : initial.domain,
      initial test ≤ seminorm test := by
    intro test
    obtain ⟨scalar, scalarRepresents⟩ :=
      (Submodule.mem_span_singleton.mp test.property)
    have testEq : test =
        ⟨scalar • point, by
          exact Submodule.smul_mem _ _
            (Submodule.mem_span_singleton_self point)⟩ := by
      apply Subtype.ext
      exact scalarRepresents.symm
    subst test
    rw [LinearPMap.mkSpanSingleton'_apply]
    simp only [smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (le_abs_self scalar)
      (apply_nonneg seminorm point)
  obtain ⟨functional, extendsInitial, dominated⟩ :=
    exists_extension_of_le_sublinear initial seminorm
      (fun scalar scalarPositive test => by
        simp only [map_smul_eq_mul, Real.norm_eq_abs,
          abs_of_pos scalarPositive])
      (fun left right => map_add_le_add seminorm left right) initialLe
  refine ⟨functional, ?_, ?_⟩
  · have atPoint := extendsInitial
      (⟨point, Submodule.mem_span_singleton_self point⟩ : initial.domain)
    simpa only [initial, LinearPMap.mkSpanSingleton_apply ℝ pointZero]
      using atPoint
  intro test
  apply abs_le.mpr
  constructor
  · have negativeDominated := dominated (-test)
    have negated := neg_le_neg negativeDominated
    simpa only [functional.map_neg, map_neg_eq_map, neg_neg] using negated
  · exact dominated test

/-- A seminorm-norming Hahn--Banach functional is continuous whenever the
seminorm has a specified norm bound; its operator norm obeys the same bound. -/
theorem exists_continuousLinearMap_norming_seminorm
    {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (seminorm : Seminorm ℝ V) (bound : ℝ) (boundNonnegative : 0 ≤ bound)
    (seminormLe : ∀ test, seminorm test ≤ bound * ‖test‖)
    (point : V) :
    ∃ functional : StrongDual ℝ V,
      functional point = seminorm point ∧
        (∀ test, |functional test| ≤ seminorm test) ∧
          ‖functional‖ ≤ bound := by
  obtain ⟨linearFunctional, atPoint, dominated⟩ :=
    exists_linearMap_norming_seminorm seminorm point
  have linearBound (test : V) :
      ‖linearFunctional test‖ ≤ bound * ‖test‖ := by
    rw [Real.norm_eq_abs]
    exact (dominated test).trans (seminormLe test)
  let functional := linearFunctional.mkContinuous bound linearBound
  refine ⟨functional, ?_, ?_, ?_⟩
  · exact atPoint
  · exact dominated
  · exact linearFunctional.mkContinuous_norm_le boundNonnegative linearBound

/-- A uniformly bounded seminorm on `C(K, ℝ)` that is invariant under
lattice absolute value is solid.  This supplies the order monotonicity needed
by the Riesz--Kantorovich construction without assuming it as extra data. -/
theorem seminorm_solid_on_continuousMap
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (seminorm : Seminorm ℝ C(K, ℝ))
    (bound : ℝ) (boundNonnegative : 0 ≤ bound)
    (seminormLe : ∀ function, seminorm function ≤ bound * ‖function‖)
    (seminormAbs : ∀ function, seminorm |function| = seminorm function)
    {function majorant : C(K, ℝ)} (dominated : |function| ≤ majorant) :
    seminorm function ≤ seminorm majorant := by
  have majorantNonnegative : 0 ≤ majorant := by
    intro point
    exact (abs_nonneg (function point)).trans (dominated point)
  let dominatedValues : Set ℝ :=
    { value | ∃ test : C(K, ℝ), |test| ≤ majorant ∧ value = seminorm test }
  have dominatedNorm {test : C(K, ℝ)} (testDominated : |test| ≤ majorant) :
      ‖test‖ ≤ ‖majorant‖ := by
    apply (ContinuousMap.norm_le test (norm_nonneg majorant)).mpr
    intro point
    calc
      ‖test point‖ = |test point| := Real.norm_eq_abs _
      _ ≤ majorant point := testDominated point
      _ ≤ |majorant point| := le_abs_self _
      _ = ‖majorant point‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖majorant‖ := majorant.norm_coe_le_norm point
  have valuesBounded : BddAbove dominatedValues := by
    refine ⟨bound * ‖majorant‖, ?_⟩
    rintro value ⟨test, testDominated, rfl⟩
    exact (seminormLe test).trans
      (mul_le_mul_of_nonneg_left (dominatedNorm testDominated)
        boundNonnegative)
  have valuesNonempty : dominatedValues.Nonempty := by
    exact ⟨seminorm function, function, dominated, rfl⟩
  have reflectedDominated
      {test : C(K, ℝ)} (testDominated : |test| ≤ majorant) :
      |(2 : ℝ) • |test| - majorant| ≤ majorant := by
    intro point
    change |2 * |test point| - majorant point| ≤ majorant point
    apply (abs_le).mpr
    constructor
    · have testAtPointDominated := testDominated point
      change |test point| ≤ majorant point at testAtPointDominated
      have testNonnegative := abs_nonneg (test point)
      have majorantAtPointNonnegative := majorantNonnegative point
      change (0 : ℝ) ≤ majorant point at majorantAtPointNonnegative
      linarith
    · have testAtPointDominated := testDominated point
      change |test point| ≤ majorant point at testAtPointDominated
      have testNonnegative := abs_nonneg (test point)
      have majorantAtPointNonnegative := majorantNonnegative point
      change (0 : ℝ) ≤ majorant point at majorantAtPointNonnegative
      linarith
  have valueUpperBound {test : C(K, ℝ)}
      (testDominated : |test| ≤ majorant) :
      seminorm test ≤
        (seminorm majorant + sSup dominatedValues) / 2 := by
    let reflected := (2 : ℝ) • |test| - majorant
    have reflectedMem : seminorm reflected ∈ dominatedValues :=
      ⟨reflected, reflectedDominated testDominated, rfl⟩
    have reflectedLe : seminorm reflected ≤ sSup dominatedValues :=
      le_csSup valuesBounded reflectedMem
    have averageEquality : |test| =
        (2 : ℝ)⁻¹ • (majorant + reflected) := by
      ext point
      change |test point| = (2 : ℝ)⁻¹ *
        (majorant point + (2 * |test point| - majorant point))
      ring
    calc
      seminorm test = seminorm |test| := (seminormAbs test).symm
      _ = seminorm ((2 : ℝ)⁻¹ • (majorant + reflected)) :=
        congrArg seminorm averageEquality
      _ = (2 : ℝ)⁻¹ * seminorm (majorant + reflected) := by
        rw [map_smul_eq_mul]
        norm_num
      _ ≤ (2 : ℝ)⁻¹ *
          (seminorm majorant + seminorm reflected) := by
        gcongr
        exact map_add_le_add seminorm majorant reflected
      _ ≤ (2 : ℝ)⁻¹ *
          (seminorm majorant + sSup dominatedValues) := by gcongr
      _ = (seminorm majorant + sSup dominatedValues) / 2 := by ring
  have supremumBound :
      sSup dominatedValues ≤
        (seminorm majorant + sSup dominatedValues) / 2 := by
    apply csSup_le valuesNonempty
    rintro value ⟨test, testDominated, rfl⟩
    exact valueUpperBound testDominated
  have supremumLe : sSup dominatedValues ≤ seminorm majorant := by
    linarith
  have functionMem : seminorm function ∈ dominatedValues :=
    ⟨function, dominated, rfl⟩
  exact (le_csSup valuesBounded functionMem).trans supremumLe

/-- A continuous function dominated in modulus by a sum of two nonnegative
majorants splits into summands dominated by the respective majorants. -/
theorem exists_continuousMap_abs_decomposition
    {K : Type*} [TopologicalSpace K]
    (function firstMajorant secondMajorant : C(K, ℝ))
    (firstNonnegative : 0 ≤ firstMajorant)
    (secondNonnegative : 0 ≤ secondMajorant)
    (dominated : |function| ≤ firstMajorant + secondMajorant) :
    ∃ first second : C(K, ℝ),
      function = first + second ∧
        |first| ≤ firstMajorant ∧ |second| ≤ secondMajorant := by
  let first := (function ⊓ firstMajorant) ⊔ -firstMajorant
  let second := function - first
  refine ⟨first, second, ?_, ?_, ?_⟩
  · dsimp only [second]
    abel
  · intro point
    change |max (min (function point) (firstMajorant point))
      (-firstMajorant point)| ≤ firstMajorant point
    apply abs_le.mpr
    constructor
    · exact le_max_right _ _
    · apply max_le
      · exact min_le_right _ _
      · exact neg_le_self (firstNonnegative point)
  · intro point
    have firstAtPointNonnegative := firstNonnegative point
    have secondAtPointNonnegative := secondNonnegative point
    have dominatedAtPoint := dominated point
    change (0 : ℝ) ≤ firstMajorant point at firstAtPointNonnegative
    change (0 : ℝ) ≤ secondMajorant point at secondAtPointNonnegative
    change |function point| ≤
      firstMajorant point + secondMajorant point at dominatedAtPoint
    change |function point -
      max (min (function point) (firstMajorant point))
        (-firstMajorant point)| ≤ secondMajorant point
    by_cases left : function point ≤ -firstMajorant point
    · have leftLeRight : function point ≤ firstMajorant point := by linarith
      rw [min_eq_left leftLeRight, max_eq_right left]
      rw [abs_of_nonpos (by linarith)]
      linarith [neg_abs_le (function point)]
    · have leftLt : -firstMajorant point < function point := lt_of_not_ge left
      by_cases right : firstMajorant point ≤ function point
      · rw [min_eq_right right, max_eq_left (by linarith)]
        rw [abs_of_nonneg (by linarith)]
        linarith [le_abs_self (function point)]
      · have rightLt : function point < firstMajorant point :=
          lt_of_not_ge right
        rw [min_eq_left rightLt.le, max_eq_left leftLt.le]
        simpa using secondAtPointNonnegative

/-- Values whose supremum defines the Riesz--Kantorovich modulus of a
continuous functional at a nonnegative continuous function. -/
def continuousLinearMapModulusCandidateValues
    {K : Type*} [TopologicalSpace K]
    (functional : C(K, ℝ) →L[ℝ] ℝ) (majorant : C(K, ℝ)) : Set ℝ :=
  { value | ∃ test : C(K, ℝ), |test| ≤ majorant ∧
      value = |functional test| }

/-- The Riesz--Kantorovich modulus formula, initially defined only for
nonnegative arguments (the definition is total, while its useful properties
assume nonnegativity). -/
noncomputable def continuousLinearMapModulusOnPositive
    {K : Type*} [TopologicalSpace K]
    (functional : C(K, ℝ) →L[ℝ] ℝ) (majorant : C(K, ℝ)) : ℝ :=
  sSup (continuousLinearMapModulusCandidateValues functional majorant)

theorem continuousLinearMapModulusCandidateValues_nonempty
    {K : Type*} [TopologicalSpace K]
    (functional : C(K, ℝ) →L[ℝ] ℝ) {majorant : C(K, ℝ)}
    (majorantNonnegative : 0 ≤ majorant) :
    (continuousLinearMapModulusCandidateValues functional majorant).Nonempty := by
  have majorantAbs : |majorant| = majorant := by
    ext point
    change max (majorant point) (-majorant point) = majorant point
    rw [max_eq_left]
    exact neg_le_self (majorantNonnegative point)
  exact ⟨|functional majorant|, majorant, majorantAbs.le, rfl⟩

theorem continuousLinearMapModulusCandidateValues_bddAbove
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (seminorm : Seminorm ℝ C(K, ℝ))
    (bound : ℝ) (boundNonnegative : 0 ≤ bound)
    (seminormLe : ∀ function, seminorm function ≤ bound * ‖function‖)
    (seminormAbs : ∀ function, seminorm |function| = seminorm function)
    (functional : C(K, ℝ) →L[ℝ] ℝ)
    (functionalDominated : ∀ test, |functional test| ≤ seminorm test)
    (majorant : C(K, ℝ)) :
    BddAbove (continuousLinearMapModulusCandidateValues functional
      majorant) := by
  refine ⟨seminorm majorant, ?_⟩
  rintro value ⟨test, testDominated, rfl⟩
  exact (functionalDominated test).trans
    (seminorm_solid_on_continuousMap seminorm bound boundNonnegative
      seminormLe seminormAbs testDominated)

theorem continuousLinearMapModulusOnPositive_le
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (seminorm : Seminorm ℝ C(K, ℝ))
    (bound : ℝ) (boundNonnegative : 0 ≤ bound)
    (seminormLe : ∀ function, seminorm function ≤ bound * ‖function‖)
    (seminormAbs : ∀ function, seminorm |function| = seminorm function)
    (functional : C(K, ℝ) →L[ℝ] ℝ)
    (functionalDominated : ∀ test, |functional test| ≤ seminorm test)
    {majorant : C(K, ℝ)} (majorantNonnegative : 0 ≤ majorant) :
    continuousLinearMapModulusOnPositive functional majorant ≤
      seminorm majorant := by
  apply csSup_le
    (continuousLinearMapModulusCandidateValues_nonempty functional
      majorantNonnegative)
  rintro value ⟨test, testDominated, rfl⟩
  exact (functionalDominated test).trans
    (seminorm_solid_on_continuousMap seminorm bound boundNonnegative
      seminormLe seminormAbs testDominated)

theorem abs_continuousLinearMap_le_modulusOnPositive
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (seminorm : Seminorm ℝ C(K, ℝ))
    (bound : ℝ) (boundNonnegative : 0 ≤ bound)
    (seminormLe : ∀ function, seminorm function ≤ bound * ‖function‖)
    (seminormAbs : ∀ function, seminorm |function| = seminorm function)
    (functional : C(K, ℝ) →L[ℝ] ℝ)
    (functionalDominated : ∀ test, |functional test| ≤ seminorm test)
    {test majorant : C(K, ℝ)} (testDominated : |test| ≤ majorant) :
    |functional test| ≤
      continuousLinearMapModulusOnPositive functional majorant := by
  apply le_csSup
    (continuousLinearMapModulusCandidateValues_bddAbove seminorm bound
      boundNonnegative seminormLe seminormAbs functional functionalDominated
      majorant)
  exact ⟨test, testDominated, rfl⟩

theorem continuousLinearMapModulusOnPositive_nonnegative
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (seminorm : Seminorm ℝ C(K, ℝ))
    (bound : ℝ) (boundNonnegative : 0 ≤ bound)
    (seminormLe : ∀ function, seminorm function ≤ bound * ‖function‖)
    (seminormAbs : ∀ function, seminorm |function| = seminorm function)
    (functional : C(K, ℝ) →L[ℝ] ℝ)
    (functionalDominated : ∀ test, |functional test| ≤ seminorm test)
    {majorant : C(K, ℝ)} (majorantNonnegative : 0 ≤ majorant) :
    0 ≤ continuousLinearMapModulusOnPositive functional majorant := by
  have majorantAbs : |majorant| ≤ majorant := by
    intro point
    change max (majorant point) (-majorant point) ≤ majorant point
    rw [max_le_iff]
    exact ⟨le_rfl, neg_le_self (majorantNonnegative point)⟩
  exact (abs_nonneg (functional majorant)).trans
    (abs_continuousLinearMap_le_modulusOnPositive seminorm bound
      boundNonnegative seminormLe seminormAbs functional functionalDominated
      majorantAbs)

/-- The modulus formula is additive on the positive cone.  The reverse
inequality uses sign-adjusted near-maximizers, while the forward inequality
uses the pointwise Riesz decomposition lemma above. -/
theorem continuousLinearMapModulusOnPositive_add
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (seminorm : Seminorm ℝ C(K, ℝ))
    (bound : ℝ) (boundNonnegative : 0 ≤ bound)
    (seminormLe : ∀ function, seminorm function ≤ bound * ‖function‖)
    (seminormAbs : ∀ function, seminorm |function| = seminorm function)
    (functional : C(K, ℝ) →L[ℝ] ℝ)
    (functionalDominated : ∀ test, |functional test| ≤ seminorm test)
    (firstMajorant secondMajorant : C(K, ℝ))
    (firstNonnegative : 0 ≤ firstMajorant)
    (secondNonnegative : 0 ≤ secondMajorant) :
    continuousLinearMapModulusOnPositive functional
        (firstMajorant + secondMajorant) =
      continuousLinearMapModulusOnPositive functional firstMajorant +
        continuousLinearMapModulusOnPositive functional secondMajorant := by
  have sumNonnegative : 0 ≤ firstMajorant + secondMajorant := by
    intro point
    exact add_nonneg (firstNonnegative point) (secondNonnegative point)
  have valuesBoundedFirst :=
    continuousLinearMapModulusCandidateValues_bddAbove seminorm bound
      boundNonnegative seminormLe seminormAbs functional functionalDominated
      firstMajorant
  have valuesBoundedSecond :=
    continuousLinearMapModulusCandidateValues_bddAbove seminorm bound
      boundNonnegative seminormLe seminormAbs functional functionalDominated
      secondMajorant
  have valuesBoundedSum :=
    continuousLinearMapModulusCandidateValues_bddAbove seminorm bound
      boundNonnegative seminormLe seminormAbs functional functionalDominated
      (firstMajorant + secondMajorant)
  have valuesNonemptyFirst :=
    continuousLinearMapModulusCandidateValues_nonempty functional
      firstNonnegative
  have valuesNonemptySecond :=
    continuousLinearMapModulusCandidateValues_nonempty functional
      secondNonnegative
  apply le_antisymm
  · apply csSup_le
      (continuousLinearMapModulusCandidateValues_nonempty functional
        sumNonnegative)
    rintro value ⟨test, testDominated, rfl⟩
    obtain ⟨first, second, rfl, firstDominated, secondDominated⟩ :=
      exists_continuousMap_abs_decomposition test firstMajorant
        secondMajorant firstNonnegative secondNonnegative testDominated
    calc
      |functional (first + second)| ≤
          |functional first| + |functional second| := by
        rw [map_add]
        exact abs_add_le _ _
      _ ≤ continuousLinearMapModulusOnPositive functional firstMajorant +
          continuousLinearMapModulusOnPositive functional secondMajorant :=
        add_le_add
          (le_csSup valuesBoundedFirst ⟨first, firstDominated, rfl⟩)
          (le_csSup valuesBoundedSecond ⟨second, secondDominated, rfl⟩)
  · have sumCandidateLe
        {firstValue secondValue : ℝ}
        (firstMem : firstValue ∈
          continuousLinearMapModulusCandidateValues functional firstMajorant)
        (secondMem : secondValue ∈
          continuousLinearMapModulusCandidateValues functional secondMajorant) :
        firstValue + secondValue ≤
          continuousLinearMapModulusOnPositive functional
            (firstMajorant + secondMajorant) := by
      obtain ⟨first, firstDominated, rfl⟩ := firstMem
      obtain ⟨second, secondDominated, rfl⟩ := secondMem
      let signedFirst :=
        if 0 ≤ functional first then first else -first
      let signedSecond :=
        if 0 ≤ functional second then second else -second
      have signedFirstAbs : |signedFirst| = |first| := by
        dsimp only [signedFirst]
        split <;> simp
      have signedSecondAbs : |signedSecond| = |second| := by
        dsimp only [signedSecond]
        split <;> simp
      have signedFirstValue : functional signedFirst = |functional first| := by
        dsimp only [signedFirst]
        split_ifs with h
        · exact (abs_of_nonneg h).symm
        · rw [map_neg, abs_of_neg (lt_of_not_ge h)]
      have signedSecondValue :
          functional signedSecond = |functional second| := by
        dsimp only [signedSecond]
        split_ifs with h
        · exact (abs_of_nonneg h).symm
        · rw [map_neg, abs_of_neg (lt_of_not_ge h)]
      apply le_csSup valuesBoundedSum
      refine ⟨signedFirst + signedSecond, ?_, ?_⟩
      · intro point
        calc
          |(signedFirst + signedSecond) point| =
              |signedFirst point + signedSecond point| := rfl
          _ ≤ |signedFirst point| + |signedSecond point| :=
            abs_add_le _ _
          _ = |first point| + |second point| := by
            rw [show |signedFirst point| = |first point| by
                exact DFunLike.congr_fun signedFirstAbs point,
              show |signedSecond point| = |second point| by
                exact DFunLike.congr_fun signedSecondAbs point]
          _ ≤ firstMajorant point + secondMajorant point :=
            add_le_add (firstDominated point) (secondDominated point)
          _ = (firstMajorant + secondMajorant) point := rfl
      · symm
        rw [map_add, signedFirstValue, signedSecondValue,
          abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
    have firstValueLe (firstValue : ℝ)
        (firstMem : firstValue ∈
          continuousLinearMapModulusCandidateValues functional firstMajorant) :
        firstValue +
            continuousLinearMapModulusOnPositive functional secondMajorant ≤
          continuousLinearMapModulusOnPositive functional
            (firstMajorant + secondMajorant) := by
      have secondSupLe :
          continuousLinearMapModulusOnPositive functional secondMajorant ≤
            continuousLinearMapModulusOnPositive functional
                (firstMajorant + secondMajorant) - firstValue := by
        apply csSup_le valuesNonemptySecond
        intro secondValue secondMem
        linarith [sumCandidateLe firstMem secondMem]
      linarith
    have firstSupLe :
        continuousLinearMapModulusOnPositive functional firstMajorant ≤
          continuousLinearMapModulusOnPositive functional
              (firstMajorant + secondMajorant) -
            continuousLinearMapModulusOnPositive functional secondMajorant := by
      apply csSup_le valuesNonemptyFirst
      intro firstValue firstMem
      linarith [firstValueLe firstValue firstMem]
    linarith

variable {E : Type*}
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  [Lattice E]
  [IsOrderedAddMonoid E]
  [IsOrderedModule ℝ E]
  [HasSolidNorm E]

/-- The symmetric order interval generated by a proposed order unit. -/
def orderUnitBall (unit : E) : Set E :=
  {point | |point| ≤ unit}

omit [NormedSpace ℝ E] [IsOrderedModule ℝ E] [HasSolidNorm E] in
/-- The order-unit ball is the interval from `-unit` to `unit`. -/
theorem orderUnitBall_eq_Icc (unit : E) :
    orderUnitBall unit = Set.Icc (-unit) unit := by
  ext point
  simp only [orderUnitBall, Set.mem_setOf_eq, Set.mem_Icc, abs_le']
  constructor
  · rintro ⟨pointLe, negPointLe⟩
    exact ⟨by simpa using neg_le_neg negPointLe, pointLe⟩
  · rintro ⟨negUnitLe, pointLe⟩
    exact ⟨pointLe, by simpa using neg_le_neg negUnitLe⟩

omit [HasSolidNorm E] in
/-- Every order-unit ball is convex. -/
theorem convex_orderUnitBall (unit : E) : Convex ℝ (orderUnitBall unit) := by
  rw [orderUnitBall_eq_Icc]
  exact convex_Icc (-unit) unit

omit [HasSolidNorm E] in
/-- Every order-unit ball is balanced. -/
theorem balanced_orderUnitBall (unit : E) : Balanced ℝ (orderUnitBall unit) := by
  apply (balanced_iff_neg_mem (convex_orderUnitBall unit)).2
  intro point pointMem
  change |-point| ≤ unit
  simpa only [abs_neg] using pointMem

omit [NormedSpace ℝ E] [IsOrderedModule ℝ E] [HasSolidNorm E] in
/-- A coarse lattice bound used to propagate domination through supremum. -/
theorem latticeAbs_sup_le_add (left right : E) :
    |left ⊔ right| ≤ |left| + |right| := by
  apply abs_le'.2
  constructor
  · apply sup_le
    · exact (le_abs_self left).trans
        (le_add_of_nonneg_right (abs_nonneg right))
    · exact (le_abs_self right).trans
        (le_add_of_nonneg_left (abs_nonneg left))
  · rw [neg_sup]
    exact inf_le_left.trans <| (neg_le_abs left).trans
      (le_add_of_nonneg_right (abs_nonneg right))

omit [NormedSpace ℝ E] [IsOrderedModule ℝ E] [HasSolidNorm E] in
/-- A coarse lattice bound used to propagate domination through infimum. -/
theorem latticeAbs_inf_le_add (left right : E) :
    |left ⊓ right| ≤ |left| + |right| := by
  apply abs_le'.2
  constructor
  · exact inf_le_left.trans <| (le_abs_self left).trans
      (le_add_of_nonneg_right (abs_nonneg right))
  · rw [neg_inf]
    apply sup_le
    · exact (neg_le_abs left).trans
        (le_add_of_nonneg_right (abs_nonneg right))
    · exact (neg_le_abs right).trans
        (le_add_of_nonneg_left (abs_nonneg left))

/-- A positive element is a strong order unit when every vector is dominated
in lattice absolute value by a positive scalar multiple of it. -/
def IsStrongOrderUnit (unit : E) : Prop :=
  0 ≤ unit ∧ ∀ point : E, ∃ radius : ℝ,
    0 < radius ∧ |point| ≤ radius • unit

namespace IsStrongOrderUnit

variable {unit : E}

omit [HasSolidNorm E] in
/-- The order interval of a strong order unit absorbs the whole vector
space. -/
theorem absorbent (strong : IsStrongOrderUnit unit) :
    Absorbent ℝ (orderUnitBall unit) := by
  intro point
  apply Absorbs.of_norm
  obtain ⟨radius, radiusPositive, pointLe⟩ := strong.2 point
  refine ⟨radius, ?_⟩
  intro scalar radiusLe candidate candidateMem
  simp only [Set.mem_singleton_iff] at candidateMem
  subst candidate
  have scalarNormPositive : 0 < ‖scalar‖ := radiusPositive.trans_le radiusLe
  have scalarNonzero : scalar ≠ 0 := norm_pos_iff.mp scalarNormPositive
  rw [Set.mem_smul_set]
  refine ⟨scalar⁻¹ • point, ?_, smul_inv_smul₀ scalarNonzero point⟩
  change |scalar⁻¹ • point| ≤ unit
  rw [latticeAbs_smul_real]
  calc
    |scalar⁻¹| • |point| ≤ |scalar⁻¹| • (radius • unit) :=
      smul_le_smul_of_nonneg_left pointLe (abs_nonneg _)
    _ = (radius / |scalar|) • unit := by
      rw [smul_smul, abs_inv]
      congr 1
      ring
    _ ≤ (1 : ℝ) • unit := by
      apply smul_le_smul_of_nonneg_right _ strong.1
      rw [div_le_one (by
        simpa only [Real.norm_eq_abs] using scalarNormPositive)]
      simpa only [Real.norm_eq_abs] using radiusLe
    _ = unit := one_smul ℝ unit

end IsStrongOrderUnit

omit [IsOrderedModule ℝ E] in
/-- Solidity of the ambient norm makes every order-unit ball norm bounded. -/
theorem isVonNBounded_orderUnitBall (unit : E) :
    Bornology.IsVonNBounded ℝ (orderUnitBall unit) := by
  apply (NormedSpace.isVonNBounded_iff' ℝ).2
  refine ⟨‖unit‖, ?_⟩
  intro point pointMem
  apply HasSolidNorm.solid
  simpa only [abs_of_nonneg (show 0 ≤ unit from
    (abs_nonneg point).trans pointMem)] using pointMem

/-- The manuscript's order-unit gauge, bundled as a real seminorm via
Mathlib's Minkowski-functional construction. -/
def orderUnitSeminorm (unit : E) (strong : IsStrongOrderUnit unit) :
    Seminorm ℝ E :=
  gaugeSeminorm (balanced_orderUnitBall unit)
    (convex_orderUnitBall unit) strong.absorbent

omit [HasSolidNorm E] in
@[simp]
theorem orderUnitSeminorm_apply (unit : E)
    (strong : IsStrongOrderUnit unit) (point : E) :
    orderUnitSeminorm unit strong point = gauge (orderUnitBall unit) point :=
  rfl

/-- The order-unit gauge vanishes only at zero.  This is where solidity of
the original Banach-lattice norm is used. -/
theorem orderUnitSeminorm_eq_zero (unit : E)
    (strong : IsStrongOrderUnit unit) (point : E) :
    orderUnitSeminorm unit strong point = 0 ↔ point = 0 := by
  exact gauge_eq_zero strong.absorbent (isVonNBounded_orderUnitBall unit)

/-- The positive-definite order-unit gauge as a genuine norm on the additive
group.  This bundled norm can be installed on a copied carrier before taking
the completion, without competing with the original Banach-lattice norm. -/
def orderUnitAddGroupNorm (unit : E) (strong : IsStrongOrderUnit unit) :
    AddGroupNorm E where
  toAddGroupSeminorm := (orderUnitSeminorm unit strong).toAddGroupSeminorm
  eq_zero_of_map_eq_zero' point pointGaugeZero :=
    (orderUnitSeminorm_eq_zero unit strong point).mp pointGaugeZero

omit [HasSolidNorm E] in
/-- The order-unit gauge is solid: lattice domination implies domination of
gauges.  Thus the positive-definite gauge is a genuine lattice norm, not
merely an additive-group norm. -/
theorem orderUnitSeminorm_solid (unit : E)
    (strong : IsStrongOrderUnit unit) {left right : E}
    (domination : |left| ≤ |right|) :
    orderUnitSeminorm unit strong left ≤
      orderUnitSeminorm unit strong right := by
  refine le_of_forall_pos_lt_add fun epsilon epsilonPositive => ?_
  obtain ⟨radius, radiusPositive, radiusLt, rightMem⟩ :=
    exists_lt_of_gauge_lt strong.absorbent
      (lt_add_of_pos_right
        (orderUnitSeminorm unit strong right) epsilonPositive)
  obtain ⟨candidate, candidateMem, rightEq⟩ := rightMem
  have leftLe : |left| ≤ radius • unit := by
    calc
      |left| ≤ |right| := domination
      _ = radius • |candidate| := by
        change radius • candidate = right at rightEq
        rw [← rightEq, latticeAbs_smul_real, abs_of_pos radiusPositive]
      _ ≤ radius • unit :=
        smul_le_smul_of_nonneg_left candidateMem radiusPositive.le
  have scaledLeftMem : radius⁻¹ • left ∈ orderUnitBall unit := by
    change |radius⁻¹ • left| ≤ unit
    rw [latticeAbs_smul_real, abs_inv, abs_of_pos radiusPositive]
    calc
      radius⁻¹ • |left| ≤ radius⁻¹ • (radius • unit) :=
        smul_le_smul_of_nonneg_left leftLe (inv_nonneg.2 radiusPositive.le)
      _ = unit := by rw [inv_smul_smul₀ radiusPositive.ne']
  have leftMem : left ∈ radius • orderUnitBall unit := by
    refine ⟨radius⁻¹ • left, scaledLeftMem, ?_⟩
    exact smul_inv_smul₀ radiusPositive.ne' left
  exact (gauge_le_of_mem radiusPositive.le leftMem).trans_lt radiusLt

omit [HasSolidNorm E] in
/-- A strict upper bound for the order-unit gauge gives the corresponding
strict-radius order domination. -/
theorem latticeAbs_le_smul_unit_of_orderUnitSeminorm_lt (unit : E)
    (strong : IsStrongOrderUnit unit) {point : E} {radius : ℝ}
    (pointGaugeLt : orderUnitSeminorm unit strong point < radius) :
    |point| ≤ radius • unit := by
  obtain ⟨innerRadius, innerRadiusPositive, innerRadiusLt, pointMem⟩ :=
    exists_lt_of_gauge_lt strong.absorbent pointGaugeLt
  obtain ⟨candidate, candidateMem, pointEq⟩ := pointMem
  change innerRadius • candidate = point at pointEq
  calc
    |point| = innerRadius • |candidate| := by
      rw [← pointEq, latticeAbs_smul_real,
        abs_of_pos innerRadiusPositive]
    _ ≤ innerRadius • unit :=
      smul_le_smul_of_nonneg_left candidateMem innerRadiusPositive.le
    _ ≤ radius • unit :=
      smul_le_smul_of_nonneg_right innerRadiusLt.le strong.1

/-- The order-unit gauge gives the sharp order domination by the unit. -/
theorem latticeAbs_le_smul_unit_of_orderUnitSeminorm (unit : E)
    (strong : IsStrongOrderUnit unit) (point : E) :
    |point| ≤ orderUnitSeminorm unit strong point • unit := by
  suffices ∀ᶠ radius in nhdsWithin (orderUnitSeminorm unit strong point)
      (Set.Ioi (orderUnitSeminorm unit strong point)),
      |point| ≤ radius • unit by
    have scalarTendsto : Filter.Tendsto (fun radius : ℝ ↦ radius)
        (nhdsWithin (orderUnitSeminorm unit strong point)
          (Set.Ioi (orderUnitSeminorm unit strong point)))
        (nhds (orderUnitSeminorm unit strong point)) :=
      (Filter.tendsto_id : Filter.Tendsto (fun radius : ℝ ↦ radius)
        (nhds (orderUnitSeminorm unit strong point))
        (nhds (orderUnitSeminorm unit strong point))).mono_left
          nhdsWithin_le_nhds
    exact le_of_tendsto_of_tendsto tendsto_const_nhds
      (scalarTendsto.smul_const unit) this
  filter_upwards [self_mem_nhdsWithin] with radius radiusMem
  exact latticeAbs_le_smul_unit_of_orderUnitSeminorm_lt unit strong
    radiusMem.out

omit [HasSolidNorm E] in
/-- Order domination by a nonnegative multiple of the unit bounds the
order-unit gauge by the same coefficient. -/
theorem orderUnitSeminorm_le_of_latticeAbs_le_smul_unit (unit : E)
    (strong : IsStrongOrderUnit unit) {point : E} {radius : ℝ}
    (radiusNonnegative : 0 ≤ radius)
    (domination : |point| ≤ radius • unit) :
    orderUnitSeminorm unit strong point ≤ radius := by
  rcases radiusNonnegative.eq_or_lt with radiusZero | radiusPositive
  · subst radius
    simp only [zero_smul] at domination
    have pointZero : point = 0 := by
      apply le_antisymm
      · exact (le_abs_self point).trans domination
      · exact neg_nonpos.mp ((neg_le_abs point).trans domination)
    subst point
    exact le_of_eq (map_zero (orderUnitSeminorm unit strong))
  · rw [orderUnitSeminorm_apply]
    apply gauge_le_of_mem radiusPositive.le
    refine ⟨radius⁻¹ • point, ?_, ?_⟩
    · change |radius⁻¹ • point| ≤ unit
      rw [latticeAbs_smul_real, abs_inv,
        abs_of_pos radiusPositive]
      calc
        radius⁻¹ • |point| ≤ radius⁻¹ • (radius • unit) :=
          smul_le_smul_of_nonneg_left domination
            (inv_nonneg.2 radiusPositive.le)
        _ = unit := by rw [inv_smul_smul₀ radiusPositive.ne']
    · exact smul_inv_smul₀ radiusPositive.ne' point

/-- The original solid norm is bounded by the order-unit gauge, with the
sharp coefficient given by the original norm of the order unit. -/
theorem norm_le_norm_unit_mul_orderUnitSeminorm (unit : E)
    (strong : IsStrongOrderUnit unit) (point : E) :
    ‖point‖ ≤ ‖unit‖ * orderUnitSeminorm unit strong point := by
  refine le_of_forall_pos_lt_add fun epsilon epsilonPositive => ?_
  let delta := epsilon / (‖unit‖ + 1)
  have denominatorPositive : 0 < ‖unit‖ + 1 := by positivity
  have deltaPositive : 0 < delta :=
    div_pos epsilonPositive denominatorPositive
  let radius := orderUnitSeminorm unit strong point + delta
  have gaugeNonnegative :
      0 ≤ orderUnitSeminorm unit strong point := by
    rw [orderUnitSeminorm_apply]
    exact gauge_nonneg point
  have radiusPositive : 0 < radius := by
    exact gaugeNonnegative.trans_lt <| by
      simpa only [radius] using lt_add_of_pos_right _ deltaPositive
  have orderBound : |point| ≤ radius • unit :=
    latticeAbs_le_smul_unit_of_orderUnitSeminorm_lt unit strong <| by
      dsimp only [radius]
      exact lt_add_of_pos_right _ deltaPositive
  have normBound : ‖point‖ ≤ radius * ‖unit‖ := by
    calc
      ‖point‖ ≤ ‖radius • unit‖ := by
        apply HasSolidNorm.solid
        simpa only [latticeAbs_smul_real, abs_of_pos radiusPositive,
          abs_of_nonneg strong.1] using orderBound
      _ = radius * ‖unit‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos radiusPositive]
  have deltaMulLt : delta * ‖unit‖ < epsilon := by
    calc
      delta * ‖unit‖ < delta * (‖unit‖ + 1) :=
        mul_lt_mul_of_pos_left (by linarith) deltaPositive
      _ = epsilon := by
        dsimp only [delta]
        exact div_mul_cancel₀ epsilon denominatorPositive.ne'
  calc
    ‖point‖ ≤ radius * ‖unit‖ := normBound
    _ = ‖unit‖ * orderUnitSeminorm unit strong point +
        delta * ‖unit‖ := by
      dsimp only [radius]
      ring
    _ < ‖unit‖ * orderUnitSeminorm unit strong point + epsilon := by
      simpa only [add_comm] using
        add_lt_add_left deltaMulLt
          (‖unit‖ * orderUnitSeminorm unit strong point)

omit [HasSolidNorm E] in
/-- The order-unit gauge has the defining AM-space identity on lattice
absolute values. -/
theorem orderUnitSeminorm_sup_abs (unit : E)
    (strong : IsStrongOrderUnit unit) (left right : E) :
    orderUnitSeminorm unit strong (|left| ⊔ |right|) =
      max (orderUnitSeminorm unit strong left)
        (orderUnitSeminorm unit strong right) := by
  apply le_antisymm
  · refine le_of_forall_pos_lt_add fun epsilon epsilonPositive => ?_
    let bound := max (orderUnitSeminorm unit strong left)
      (orderUnitSeminorm unit strong right)
    let radius := bound + epsilon / 2
    have leftLeBound : orderUnitSeminorm unit strong left ≤ bound := by
      dsimp only [bound]
      exact le_max_left _ _
    have rightLeBound : orderUnitSeminorm unit strong right ≤ bound := by
      dsimp only [bound]
      exact le_max_right _ _
    have boundLtRadius : bound < radius := by
      dsimp only [radius]
      linarith
    have leftGaugeLt : orderUnitSeminorm unit strong left < radius := by
      exact leftLeBound.trans_lt boundLtRadius
    have rightGaugeLt : orderUnitSeminorm unit strong right < radius := by
      exact rightLeBound.trans_lt boundLtRadius
    have supLe : |left| ⊔ |right| ≤ radius • unit :=
      sup_le
        (latticeAbs_le_smul_unit_of_orderUnitSeminorm_lt
          unit strong leftGaugeLt)
        (latticeAbs_le_smul_unit_of_orderUnitSeminorm_lt
          unit strong rightGaugeLt)
    have radiusPositive : 0 < radius := by
      have leftGaugeNonnegative :
          0 ≤ orderUnitSeminorm unit strong left := by
        rw [orderUnitSeminorm_apply]
        exact gauge_nonneg left
      exact leftGaugeNonnegative.trans_lt leftGaugeLt
    have supNonnegative : 0 ≤ |left| ⊔ |right| :=
      (abs_nonneg left).trans le_sup_left
    have scaledSupMem :
        radius⁻¹ • (|left| ⊔ |right|) ∈ orderUnitBall unit := by
      change |radius⁻¹ • (|left| ⊔ |right|)| ≤ unit
      rw [latticeAbs_smul_real, abs_inv, abs_of_pos radiusPositive,
        abs_of_nonneg supNonnegative]
      calc
        radius⁻¹ • (|left| ⊔ |right|) ≤
            radius⁻¹ • (radius • unit) :=
          smul_le_smul_of_nonneg_left supLe
            (inv_nonneg.2 radiusPositive.le)
        _ = unit := by rw [inv_smul_smul₀ radiusPositive.ne']
    have supMem :
        |left| ⊔ |right| ∈ radius • orderUnitBall unit := by
      refine ⟨radius⁻¹ • (|left| ⊔ |right|), scaledSupMem, ?_⟩
      exact smul_inv_smul₀ radiusPositive.ne' _
    exact (gauge_le_of_mem radiusPositive.le supMem).trans_lt <| by
      dsimp only [radius]
      linarith
  · apply max_le
    · apply orderUnitSeminorm_solid unit strong
      simpa only [abs_of_nonneg
        ((abs_nonneg left).trans le_sup_left)] using
        (le_sup_left : |left| ≤ |left| ⊔ |right|)
    · apply orderUnitSeminorm_solid unit strong
      simpa only [abs_of_nonneg
        ((abs_nonneg left).trans le_sup_left)] using
        (le_sup_right : |right| ≤ |left| ⊔ |right|)

/-- A copy of the ambient vector lattice carrying the order-unit gauge in
place of its original norm.  The proof parameter prevents this structure
from claiming a norm when the proposed unit has not been proved strong. -/
@[ext]
structure OrderUnitNormed (unit : E) (_strong : IsStrongOrderUnit unit) where
  toOriginal : E

namespace OrderUnitNormed

variable (unit : E) (strong : IsStrongOrderUnit unit)

/-- Forget the order-unit norm while retaining the underlying vector. -/
def equiv : OrderUnitNormed unit strong ≃ E where
  toFun := toOriginal
  invFun := fun point => ⟨point⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

instance instAddCommGroup : AddCommGroup (OrderUnitNormed unit strong) :=
  Equiv.addCommGroup (equiv unit strong)

instance instModule : Module ℝ (OrderUnitNormed unit strong) :=
  Equiv.module ℝ (equiv unit strong)

omit [IsOrderedAddMonoid E] [IsOrderedModule ℝ E] [HasSolidNorm E] in
@[simp]
theorem toOriginal_zero :
    (0 : OrderUnitNormed unit strong).toOriginal = 0 :=
  rfl

omit [IsOrderedAddMonoid E] [IsOrderedModule ℝ E] [HasSolidNorm E] in
@[simp]
theorem toOriginal_add (left right : OrderUnitNormed unit strong) :
    (left + right).toOriginal = left.toOriginal + right.toOriginal :=
  rfl

omit [IsOrderedAddMonoid E] [IsOrderedModule ℝ E] [HasSolidNorm E] in
@[simp]
theorem toOriginal_neg (point : OrderUnitNormed unit strong) :
    (-point).toOriginal = -point.toOriginal :=
  rfl

omit [IsOrderedAddMonoid E] [IsOrderedModule ℝ E] [HasSolidNorm E] in
@[simp]
theorem toOriginal_smul (scalar : ℝ)
    (point : OrderUnitNormed unit strong) :
    (scalar • point).toOriginal = scalar • point.toOriginal :=
  rfl

instance instLE : LE (OrderUnitNormed unit strong) :=
  ⟨fun left right => left.toOriginal ≤ right.toOriginal⟩

instance instLT : LT (OrderUnitNormed unit strong) :=
  ⟨fun left right => left.toOriginal < right.toOriginal⟩

instance instMax : Max (OrderUnitNormed unit strong) :=
  ⟨fun left right => ⟨left.toOriginal ⊔ right.toOriginal⟩⟩

instance instMin : Min (OrderUnitNormed unit strong) :=
  ⟨fun left right => ⟨left.toOriginal ⊓ right.toOriginal⟩⟩

instance instLattice : Lattice (OrderUnitNormed unit strong) :=
  (equiv unit strong).injective.lattice (equiv unit strong) Iff.rfl Iff.rfl
    (fun _ _ => rfl) (fun _ _ => rfl)

omit [IsOrderedAddMonoid E] [IsOrderedModule ℝ E] [HasSolidNorm E] in
@[simp]
theorem toOriginal_sup (left right : OrderUnitNormed unit strong) :
    (left ⊔ right).toOriginal = left.toOriginal ⊔ right.toOriginal :=
  rfl

omit [IsOrderedAddMonoid E] [IsOrderedModule ℝ E] [HasSolidNorm E] in
@[simp]
theorem toOriginal_inf (left right : OrderUnitNormed unit strong) :
    (left ⊓ right).toOriginal = left.toOriginal ⊓ right.toOriginal :=
  rfl

omit [IsOrderedAddMonoid E] [IsOrderedModule ℝ E] [HasSolidNorm E] in
@[simp]
theorem toOriginal_abs (point : OrderUnitNormed unit strong) :
    |point|.toOriginal = |point.toOriginal| :=
  rfl

instance instIsOrderedAddMonoid :
    IsOrderedAddMonoid (OrderUnitNormed unit strong) :=
  { add_le_add_left := by
      intro left right leftLeRight translate
      change (left + translate).toOriginal ≤
        (right + translate).toOriginal
      have ambientLe : left.toOriginal ≤ right.toOriginal := leftLeRight
      simpa only [toOriginal_add, add_comm] using
        add_le_add_right (α := E) ambientLe translate.toOriginal }

instance instIsOrderedModule : IsOrderedModule ℝ (OrderUnitNormed unit strong) :=
  { toPosSMulMono :=
      { smul_le_smul_of_nonneg_left := by
          intro scalar scalarNonnegative left right leftLeRight
          change (scalar • left).toOriginal ≤ (scalar • right).toOriginal
          have ambientLe : left.toOriginal ≤ right.toOriginal := leftLeRight
          simpa only [toOriginal_smul] using
            smul_le_smul_of_nonneg_left (α := ℝ) (β := E)
              ambientLe scalarNonnegative }
    toSMulPosMono :=
      { smul_le_smul_of_nonneg_right := by
          intro point pointNonnegative left right leftLeRight
          change (left • point).toOriginal ≤ (right • point).toOriginal
          have ambientNonnegative : 0 ≤ point.toOriginal := pointNonnegative
          simpa only [toOriginal_smul] using
            smul_le_smul_of_nonneg_right (α := ℝ) (β := E) leftLeRight
              ambientNonnegative } }

/-- Forgetting the order-unit norm is an algebraic real-linear
equivalence. -/
def linearEquiv : OrderUnitNormed unit strong ≃ₗ[ℝ] E :=
  Equiv.linearEquiv ℝ (equiv unit strong)

omit [IsOrderedAddMonoid E] [IsOrderedModule ℝ E] [HasSolidNorm E] in
@[simp]
theorem linearEquiv_apply (point : OrderUnitNormed unit strong) :
    linearEquiv unit strong point = point.toOriginal :=
  rfl

/-- The order-unit seminorm transported to the copied carrier. -/
def seminorm : Seminorm ℝ (OrderUnitNormed unit strong) :=
  (orderUnitSeminorm unit strong).comp (linearEquiv unit strong).toLinearMap

omit [HasSolidNorm E] in
@[simp]
theorem seminorm_apply (point : OrderUnitNormed unit strong) :
    seminorm unit strong point =
      orderUnitSeminorm unit strong point.toOriginal :=
  by
    simp only [seminorm, Seminorm.comp_apply, LinearEquiv.coe_toLinearMap,
      linearEquiv_apply]

/-- Positive definiteness of the transported gauge. -/
@[simp]
theorem seminorm_eq_zero (point : OrderUnitNormed unit strong) :
    seminorm unit strong point = 0 ↔ point = 0 := by
  constructor
  · intro pointGaugeZero
    have pointZero : point.toOriginal = 0 :=
      (orderUnitSeminorm_eq_zero unit strong point.toOriginal).mp <| by
        simpa only [seminorm_apply] using pointGaugeZero
    apply (equiv unit strong).injective
    simpa only [equiv, Equiv.coe_fn_mk, toOriginal_zero] using pointZero
  · rintro rfl
    exact map_zero (seminorm unit strong)

/-- The positive-definite transported order-unit gauge. -/
def addGroupNorm : AddGroupNorm (OrderUnitNormed unit strong) where
  toAddGroupSeminorm := (seminorm unit strong).toAddGroupSeminorm
  eq_zero_of_map_eq_zero' point pointGaugeZero :=
    (seminorm_eq_zero unit strong point).mp pointGaugeZero

instance instNormedAddCommGroup :
    NormedAddCommGroup (OrderUnitNormed unit strong) :=
  (addGroupNorm unit strong).toNormedAddCommGroup

instance instNormedSpace : NormedSpace ℝ (OrderUnitNormed unit strong) where
  __ := instModule unit strong
  norm_smul_le scalar point := by
    change seminorm unit strong (scalar • point) ≤
      ‖scalar‖ * seminorm unit strong point
    exact le_of_eq (map_smul_eq_mul (seminorm unit strong) scalar point)

instance instHasSolidNorm : HasSolidNorm (OrderUnitNormed unit strong) where
  solid {left right} domination := by
    change seminorm unit strong left ≤ seminorm unit strong right
    rw [seminorm_apply, seminorm_apply]
    change |left|.toOriginal ≤ |right|.toOriginal at domination
    apply orderUnitSeminorm_solid unit strong
    simpa only [toOriginal_abs] using domination

@[simp]
theorem norm_eq (point : OrderUnitNormed unit strong) :
    ‖point‖ = orderUnitSeminorm unit strong point.toOriginal :=
  by
    change seminorm unit strong point =
      orderUnitSeminorm unit strong point.toOriginal
    exact seminorm_apply unit strong point

/-- The distinguished unit sharply dominates lattice absolute value in the
transported order-unit norm. -/
theorem abs_le_norm_smul_unit (point : OrderUnitNormed unit strong) :
    |point| ≤ ‖point‖ •
      (⟨unit⟩ : OrderUnitNormed unit strong) := by
  change |point|.toOriginal ≤
    (‖point‖ • (⟨unit⟩ : OrderUnitNormed unit strong)).toOriginal
  simpa only [toOriginal_abs, toOriginal_smul, norm_eq] using
    latticeAbs_le_smul_unit_of_orderUnitSeminorm unit strong
      point.toOriginal

/-- Conversely, any nonnegative order-unit coefficient dominating absolute
value bounds the transported order-unit norm. -/
theorem norm_le_of_abs_le_smul_unit
    (point : OrderUnitNormed unit strong) {radius : ℝ}
    (radiusNonnegative : 0 ≤ radius)
    (domination : |point| ≤ radius •
      (⟨unit⟩ : OrderUnitNormed unit strong)) :
    ‖point‖ ≤ radius := by
  rw [norm_eq]
  apply orderUnitSeminorm_le_of_latticeAbs_le_smul_unit unit strong
    radiusNonnegative
  change |point|.toOriginal ≤
    (radius • (⟨unit⟩ : OrderUnitNormed unit strong)).toOriginal
  simpa only [toOriginal_abs, toOriginal_smul] using domination

/-- The positive residual between the sharp order-unit bound and lattice
absolute value. -/
def normResidual (point : OrderUnitNormed unit strong) :
    OrderUnitNormed unit strong :=
  ‖point‖ • (⟨unit⟩ : OrderUnitNormed unit strong) - |point|

/-- The sharp order-unit residual is nonnegative. -/
theorem normResidual_nonnegative (point : OrderUnitNormed unit strong) :
    0 ≤ normResidual unit strong point := by
  exact sub_nonneg.mpr (abs_le_norm_smul_unit unit strong point)

/-- If an ideal contains the sharp norm residual, the prescribed vector has
exactly scalar-unit absolute value in the induced vector-lattice quotient. -/
theorem quotient_abs_eq_norm_smul_unit_of_normResidual_mem
    (ideal : LatticeIdeal (OrderUnitNormed unit strong))
    (point : OrderUnitNormed unit strong)
    (residualMem : normResidual unit strong point ∈ ideal) :
    |(Submodule.Quotient.mk point :
        OrderUnitNormed unit strong ⧸ ideal.toSubmodule)| =
      ‖point‖ •
        (Submodule.Quotient.mk
          (⟨unit⟩ : OrderUnitNormed unit strong)) := by
  rw [LatticeIdeal.quotient_mk_abs,
    ← Submodule.Quotient.mk_smul]
  apply (Submodule.Quotient.eq ideal.toSubmodule).2
  simpa only [normResidual, neg_sub] using ideal.neg_mem residualMem

/-- A lattice ideal containing the distinguished order unit is the whole
order-unit normed lattice. -/
theorem latticeIdeal_eq_top_of_unit_mem
    (ideal : LatticeIdeal (OrderUnitNormed unit strong))
    (unitMem : (⟨unit⟩ : OrderUnitNormed unit strong) ∈ ideal) :
    ideal = ⊤ := by
  apply top_unique
  intro point _
  apply ideal.solid (y := ‖point‖ •
    (⟨unit⟩ : OrderUnitNormed unit strong))
  · have unitNonnegative :
        0 ≤ (⟨unit⟩ : OrderUnitNormed unit strong) := strong.1
    simpa only [abs_of_nonneg
      (smul_nonneg (norm_nonneg point) unitNonnegative)] using
        abs_le_norm_smul_unit unit strong point
  · exact ideal.smul_mem ‖point‖ unitMem

/-- Proper lattice ideals are exactly those avoiding the distinguished
order unit. -/
theorem latticeIdeal_ne_top_iff_unit_not_mem
    (ideal : LatticeIdeal (OrderUnitNormed unit strong)) :
    ideal ≠ ⊤ ↔
      (⟨unit⟩ : OrderUnitNormed unit strong) ∉ ideal := by
  constructor
  · intro idealProper unitMem
    exact idealProper (latticeIdeal_eq_top_of_unit_mem unit strong ideal unitMem)
  · intro unitNotMem idealTop
    apply unitNotMem
    rw [idealTop]
    exact LatticeIdeal.mem_top _

/-- The distinguished unit survives in the quotient exactly when the
lattice ideal is proper. -/
theorem quotient_mk_unit_ne_zero_iff_ideal_ne_top
    (ideal : LatticeIdeal (OrderUnitNormed unit strong)) :
    (Submodule.Quotient.mk
        (⟨unit⟩ : OrderUnitNormed unit strong) :
      OrderUnitNormed unit strong ⧸ ideal.toSubmodule) ≠ 0 ↔
        ideal ≠ ⊤ := by
  calc
    (Submodule.Quotient.mk
        (⟨unit⟩ : OrderUnitNormed unit strong) :
      OrderUnitNormed unit strong ⧸ ideal.toSubmodule) ≠ 0 ↔
        (⟨unit⟩ : OrderUnitNormed unit strong) ∉ ideal :=
      not_congr
        (Submodule.Quotient.mk_eq_zero (p := ideal.toSubmodule))
    _ ↔ ideal ≠ ⊤ :=
      (latticeIdeal_ne_top_iff_unit_not_mem unit strong ideal).symm

/-- The distinguished unit is strictly positive in every proper quotient. -/
theorem quotient_mk_unit_pos_of_ideal_ne_top
    (ideal : LatticeIdeal (OrderUnitNormed unit strong))
    (idealProper : ideal ≠ ⊤) :
    0 < (Submodule.Quotient.mk
      (⟨unit⟩ : OrderUnitNormed unit strong) :
        OrderUnitNormed unit strong ⧸ ideal.toSubmodule) := by
  have unitNonnegative :
      0 ≤ (⟨unit⟩ : OrderUnitNormed unit strong) := strong.1
  have quotientUnitNonnegative :
      (0 : OrderUnitNormed unit strong ⧸ ideal.toSubmodule) ≤
        Submodule.Quotient.mk
          (⟨unit⟩ : OrderUnitNormed unit strong) := by
    simpa only [Submodule.Quotient.mk_zero] using
      LatticeIdeal.quotient_mk_mono ideal unitNonnegative
  exact lt_of_le_of_ne quotientUnitNonnegative <|
    (quotient_mk_unit_ne_zero_iff_ideal_ne_top
      unit strong ideal).mpr idealProper |>.symm

/-- Scalar multiples of the surviving quotient unit reflect the real order. -/
theorem quotient_smul_unit_le_smul_unit_iff_of_ideal_ne_top
    (ideal : LatticeIdeal (OrderUnitNormed unit strong))
    (idealProper : ideal ≠ ⊤) (left right : ℝ) :
    left • (Submodule.Quotient.mk
      (⟨unit⟩ : OrderUnitNormed unit strong) :
        OrderUnitNormed unit strong ⧸ ideal.toSubmodule) ≤
      right • Submodule.Quotient.mk
        (⟨unit⟩ : OrderUnitNormed unit strong) ↔
        left ≤ right := by
  let quotientUnit :=
    (Submodule.Quotient.mk
      (⟨unit⟩ : OrderUnitNormed unit strong) :
        OrderUnitNormed unit strong ⧸ ideal.toSubmodule)
  have quotientUnitPositive : 0 < quotientUnit :=
    quotient_mk_unit_pos_of_ideal_ne_top unit strong ideal idealProper
  constructor
  · intro scaledLe
    by_contra leftNotLeRight
    have rightLtLeft : right < left := lt_of_not_ge leftNotLeRight
    have differencePositive : 0 < left - right := sub_pos.mpr rightLtLeft
    have scaledDifferenceNonnegative :
        0 ≤ (left - right) • quotientUnit :=
      smul_nonneg differencePositive.le quotientUnitPositive.le
    have scaledDifferenceNonzero :
        (left - right) • quotientUnit ≠ 0 := by
      intro scaledDifferenceZero
      have inverseScaled := congrArg
        (fun point => (left - right)⁻¹ • point) scaledDifferenceZero
      exact quotientUnitPositive.ne' <| by
        simpa only [smul_smul,
          inv_mul_cancel₀ differencePositive.ne', one_smul,
          smul_zero] using inverseScaled
    have scaledDifferencePositive :
        0 < (left - right) • quotientUnit :=
      lt_of_le_of_ne scaledDifferenceNonnegative
        scaledDifferenceNonzero.symm
    have scaledLt : right • quotientUnit < left • quotientUnit :=
      sub_pos.mp <| by
        simpa only [sub_smul] using scaledDifferencePositive
    exact (not_lt_of_ge scaledLe) scaledLt
  · intro leftLeRight
    exact smul_le_smul_of_nonneg_right leftLeRight quotientUnitPositive.le

/-- Real coefficients whose multiples of the quotient unit dominate a
quotient vector.  Its infimum is the prospective scalar coordinate. -/
def quotientCoordinateUpperSet
    (ideal : LatticeIdeal (OrderUnitNormed unit strong))
    (point : OrderUnitNormed unit strong ⧸ ideal.toSubmodule) : Set ℝ :=
  { scalar |
    point ≤ scalar • (Submodule.Quotient.mk
      (⟨unit⟩ : OrderUnitNormed unit strong) :
        OrderUnitNormed unit strong ⧸ ideal.toSubmodule) }

/-- The order-unit cut coordinate of a quotient vector. -/
noncomputable def quotientCoordinate
    (ideal : LatticeIdeal (OrderUnitNormed unit strong))
    (point : OrderUnitNormed unit strong ⧸ ideal.toSubmodule) : ℝ :=
  sInf (quotientCoordinateUpperSet unit strong ideal point)

/-- Every quotient vector has an upper scalar-unit bound. -/
theorem quotientCoordinateUpperSet_nonempty
    (ideal : LatticeIdeal (OrderUnitNormed unit strong))
    (point : OrderUnitNormed unit strong ⧸ ideal.toSubmodule) :
    (quotientCoordinateUpperSet unit strong ideal point).Nonempty := by
  induction point using Submodule.Quotient.induction_on with
  | _ representative =>
    refine ⟨‖representative‖, ?_⟩
    change (Submodule.Quotient.mk representative :
        OrderUnitNormed unit strong ⧸ ideal.toSubmodule) ≤
      ‖representative‖ • Submodule.Quotient.mk
        (⟨unit⟩ : OrderUnitNormed unit strong)
    calc
      (Submodule.Quotient.mk representative :
          OrderUnitNormed unit strong ⧸ ideal.toSubmodule) ≤
          Submodule.Quotient.mk |representative| :=
        LatticeIdeal.quotient_mk_mono ideal (le_abs_self representative)
      _ ≤ ‖representative‖ • Submodule.Quotient.mk
          (⟨unit⟩ : OrderUnitNormed unit strong) := by
        simpa only [Submodule.Quotient.mk_smul] using
          LatticeIdeal.quotient_mk_mono ideal
            (abs_le_norm_smul_unit unit strong representative)

/-- In a proper quotient, the scalar upper-bound cut of every vector is
bounded below. -/
theorem bddBelow_quotientCoordinateUpperSet
    (ideal : LatticeIdeal (OrderUnitNormed unit strong))
    (idealProper : ideal ≠ ⊤)
    (point : OrderUnitNormed unit strong ⧸ ideal.toSubmodule) :
    BddBelow (quotientCoordinateUpperSet unit strong ideal point) := by
  induction point using Submodule.Quotient.induction_on with
  | _ representative =>
    refine ⟨-‖representative‖, ?_⟩
    intro scalar scalarMem
    apply (quotient_smul_unit_le_smul_unit_iff_of_ideal_ne_top
      unit strong ideal idealProper (-‖representative‖) scalar).mp
    calc
      (-‖representative‖) •
          (Submodule.Quotient.mk
            (⟨unit⟩ : OrderUnitNormed unit strong) :
              OrderUnitNormed unit strong ⧸ ideal.toSubmodule) ≤
          Submodule.Quotient.mk representative := by
        simpa only [Submodule.Quotient.mk_smul] using
          LatticeIdeal.quotient_mk_mono ideal <| by
            calc
              (-‖representative‖) •
                  (⟨unit⟩ : OrderUnitNormed unit strong) =
                  -(‖representative‖ •
                    (⟨unit⟩ : OrderUnitNormed unit strong)) :=
                neg_smul _ _
              _ ≤ -|representative| :=
                neg_le_neg (abs_le_norm_smul_unit
                  unit strong representative)
              _ ≤ representative := by
                simpa only [neg_neg] using
                  neg_le_neg (neg_le_abs representative)
      _ ≤ scalar • Submodule.Quotient.mk
          (⟨unit⟩ : OrderUnitNormed unit strong) := scalarMem

/-- The cut coordinate recovers the coefficient of a scalar multiple of the
surviving unit. -/
theorem quotientCoordinate_smul_unit
    (ideal : LatticeIdeal (OrderUnitNormed unit strong))
    (idealProper : ideal ≠ ⊤) (scalar : ℝ) :
    quotientCoordinate unit strong ideal
      (scalar • (Submodule.Quotient.mk
        (⟨unit⟩ : OrderUnitNormed unit strong) :
          OrderUnitNormed unit strong ⧸ ideal.toSubmodule)) = scalar := by
  rw [quotientCoordinate]
  have upperSetEq :
      quotientCoordinateUpperSet unit strong ideal
          (scalar • (Submodule.Quotient.mk
            (⟨unit⟩ : OrderUnitNormed unit strong) :
              OrderUnitNormed unit strong ⧸ ideal.toSubmodule)) =
        Set.Ici scalar := by
    ext bound
    exact quotient_smul_unit_le_smul_unit_iff_of_ideal_ne_top
      unit strong ideal idealProper scalar bound
  rw [upperSetEq, csInf_Ici]

/-- In a maximal proper quotient, every nonzero nonnegative vector dominates
the surviving order unit up to a nonnegative real scalar.  This is the
cofinality consequence of simplicity used in the Archimedean
one-dimensionality argument. -/
theorem quotient_unit_le_smul_of_nonnegative_of_ne_zero_of_maximal
    (ideal : LatticeIdeal (OrderUnitNormed unit strong))
    (idealMaximal : ∀ extension :
      LatticeIdeal (OrderUnitNormed unit strong),
      ideal ≤ extension → extension ≠ ⊤ → extension = ideal)
    {point : OrderUnitNormed unit strong ⧸ ideal.toSubmodule}
    (pointNonnegative : 0 ≤ point) (pointNonzero : point ≠ 0) :
    ∃ bound : ℝ, 0 ≤ bound ∧
      (Submodule.Quotient.mk
        (⟨unit⟩ : OrderUnitNormed unit strong) :
          OrderUnitNormed unit strong ⧸ ideal.toSubmodule) ≤
        bound • point := by
  induction point using Submodule.Quotient.induction_on with
  | _ representative =>
    let positiveRepresentative : OrderUnitNormed unit strong :=
      0 ⊔ representative
    have positiveRepresentativeNonnegative :
        0 ≤ positiveRepresentative := by
      exact le_sup_left
    have pointEq :
        (Submodule.Quotient.mk positiveRepresentative :
          OrderUnitNormed unit strong ⧸ ideal.toSubmodule) =
            Submodule.Quotient.mk representative := by
      change Submodule.Quotient.mk (0 ⊔ representative) =
        Submodule.Quotient.mk representative
      rw [LatticeIdeal.quotient_mk_sup,
        Submodule.Quotient.mk_zero,
        sup_eq_right.mpr pointNonnegative]
    have positiveRepresentativeNotMem :
        positiveRepresentative ∉ ideal := by
      intro positiveRepresentativeMem
      apply pointNonzero
      rw [← pointEq]
      exact (Submodule.Quotient.mk_eq_zero
        (p := ideal.toSubmodule)).2 positiveRepresentativeMem
    have adjoinTop :
        ideal.adjoin positiveRepresentative = ⊤ :=
      LatticeIdeal.adjoin_eq_top_of_not_mem_of_maximal ideal
        idealMaximal positiveRepresentativeNotMem
    have unitMemAdjoin :
        (⟨unit⟩ : OrderUnitNormed unit strong) ∈
          ideal.adjoin positiveRepresentative := by
      rw [adjoinTop]
      exact LatticeIdeal.mem_top _
    obtain ⟨base, bound, baseMem, baseNonnegative,
        boundNonnegative, domination⟩ := unitMemAdjoin
    have unitNonnegative :
        0 ≤ (⟨unit⟩ : OrderUnitNormed unit strong) := strong.1
    rw [abs_of_nonneg unitNonnegative,
      abs_of_nonneg positiveRepresentativeNonnegative] at domination
    refine ⟨bound, boundNonnegative, ?_⟩
    calc
      (Submodule.Quotient.mk
          (⟨unit⟩ : OrderUnitNormed unit strong) :
            OrderUnitNormed unit strong ⧸ ideal.toSubmodule) ≤
          Submodule.Quotient.mk
            (base + bound • positiveRepresentative) :=
        LatticeIdeal.quotient_mk_mono ideal domination
      _ = Submodule.Quotient.mk base +
          bound • Submodule.Quotient.mk positiveRepresentative := by
        rw [Submodule.Quotient.mk_add,
          Submodule.Quotient.mk_smul]
      _ = bound • Submodule.Quotient.mk representative := by
        rw [(Submodule.Quotient.mk_eq_zero
          (p := ideal.toSubmodule)).2 baseMem, zero_add, pointEq]

/-- Every strictly positive vector in a maximal proper quotient dominates a
strictly positive scalar multiple of the surviving unit. -/
theorem exists_pos_smul_quotient_unit_le_of_pos_of_maximal
    (ideal : LatticeIdeal (OrderUnitNormed unit strong))
    (idealMaximal : ∀ extension :
      LatticeIdeal (OrderUnitNormed unit strong),
      ideal ≤ extension → extension ≠ ⊤ → extension = ideal)
    {positive : OrderUnitNormed unit strong ⧸ ideal.toSubmodule}
    (positivePositive : 0 < positive) :
    ∃ epsilon : ℝ, 0 < epsilon ∧
      epsilon • (Submodule.Quotient.mk
        (⟨unit⟩ : OrderUnitNormed unit strong) :
          OrderUnitNormed unit strong ⧸ ideal.toSubmodule) ≤ positive := by
  obtain ⟨bound, boundNonnegative, unitLe⟩ :=
    quotient_unit_le_smul_of_nonnegative_of_ne_zero_of_maximal
      unit strong ideal idealMaximal positivePositive.le positivePositive.ne'
  let epsilon := (bound + 1)⁻¹
  have denominatorPositive : 0 < bound + 1 := by linarith
  have epsilonPositive : 0 < epsilon :=
    inv_pos.mpr denominatorPositive
  have inverseIdentity : (bound + 1) * epsilon = 1 := by
    dsimp only [epsilon]
    exact mul_inv_cancel₀ denominatorPositive.ne'
  have epsilonBoundLe : epsilon * bound ≤ 1 := by
    have epsilonBoundLt : epsilon * bound < 1 := by
      nlinarith
    exact epsilonBoundLt.le
  refine ⟨epsilon, epsilonPositive, ?_⟩
  calc
    epsilon • (Submodule.Quotient.mk
        (⟨unit⟩ : OrderUnitNormed unit strong) :
          OrderUnitNormed unit strong ⧸ ideal.toSubmodule) ≤
        epsilon • (bound • positive) :=
      smul_le_smul_of_nonneg_left unitLe epsilonPositive.le
    _ = (epsilon * bound) • positive := by rw [smul_smul]
    _ ≤ (1 : ℝ) • positive :=
      smul_le_smul_of_nonneg_right epsilonBoundLe positivePositive.le
    _ = positive := by rw [one_smul]

/-- The additive order on a maximal proper quotient is Archimedean.  We keep
this as an explicit theorem rather than a global instance because the proof
depends on the supplied maximality witness for the ideal. -/
theorem quotient_exists_le_nsmul_of_maximal
    (ideal : LatticeIdeal (OrderUnitNormed unit strong))
    (idealMaximal : ∀ extension :
      LatticeIdeal (OrderUnitNormed unit strong),
      ideal ≤ extension → extension ≠ ⊤ → extension = ideal)
    (point : OrderUnitNormed unit strong ⧸ ideal.toSubmodule)
    {positive : OrderUnitNormed unit strong ⧸ ideal.toSubmodule}
    (positivePositive : 0 < positive) :
    ∃ count : ℕ, point ≤ count • positive := by
  obtain ⟨bound, boundNonnegative, unitLe⟩ :=
    quotient_unit_le_smul_of_nonnegative_of_ne_zero_of_maximal
      unit strong ideal idealMaximal positivePositive.le positivePositive.ne'
  induction point using Submodule.Quotient.induction_on with
  | _ representative =>
    obtain ⟨count, coefficientLe⟩ :=
      exists_nat_ge (‖representative‖ * bound)
    refine ⟨count, ?_⟩
    calc
      (Submodule.Quotient.mk representative :
          OrderUnitNormed unit strong ⧸ ideal.toSubmodule) ≤
          Submodule.Quotient.mk |representative| :=
        LatticeIdeal.quotient_mk_mono ideal (le_abs_self representative)
      _ ≤ ‖representative‖ •
          (Submodule.Quotient.mk
            (⟨unit⟩ : OrderUnitNormed unit strong) :
              OrderUnitNormed unit strong ⧸ ideal.toSubmodule) := by
        simpa only [Submodule.Quotient.mk_smul] using
          LatticeIdeal.quotient_mk_mono ideal
            (abs_le_norm_smul_unit unit strong representative)
      _ ≤ ‖representative‖ • (bound • positive) :=
        smul_le_smul_of_nonneg_left unitLe (norm_nonneg representative)
      _ = (‖representative‖ * bound) • positive := by
        rw [smul_smul]
      _ ≤ (count : ℝ) • positive :=
        smul_le_smul_of_nonneg_right coefficientLe positivePositive.le
      _ = count • positive :=
        Nat.cast_smul_eq_nsmul ℝ count positive

/-- In a maximal proper quotient, every vector is exactly its cut coordinate
times the surviving order unit. -/
theorem quotient_eq_coordinate_smul_unit_of_maximal
    (ideal : LatticeIdeal (OrderUnitNormed unit strong))
    (idealProper : ideal ≠ ⊤)
    (idealMaximal : ∀ extension :
      LatticeIdeal (OrderUnitNormed unit strong),
      ideal ≤ extension → extension ≠ ⊤ → extension = ideal)
    (point : OrderUnitNormed unit strong ⧸ ideal.toSubmodule) :
    point = quotientCoordinate unit strong ideal point •
      (Submodule.Quotient.mk
        (⟨unit⟩ : OrderUnitNormed unit strong) :
          OrderUnitNormed unit strong ⧸ ideal.toSubmodule) := by
  let quotientUnit :=
    (Submodule.Quotient.mk
      (⟨unit⟩ : OrderUnitNormed unit strong) :
        OrderUnitNormed unit strong ⧸ ideal.toSubmodule)
  let coordinate := quotientCoordinate unit strong ideal point
  by_contra pointNeCoordinate
  rcases LatticeIdeal.quotient_le_total_of_maximal
      ideal idealProper idealMaximal point (coordinate • quotientUnit) with
    pointLeCoordinate | coordinateLePoint
  · have pointLtCoordinate : point < coordinate • quotientUnit :=
      lt_of_le_of_ne pointLeCoordinate pointNeCoordinate
    have gapPositive : 0 < coordinate • quotientUnit - point :=
      sub_pos.mpr pointLtCoordinate
    obtain ⟨epsilon, epsilonPositive, epsilonUnitLe⟩ :=
      exists_pos_smul_quotient_unit_le_of_pos_of_maximal
        unit strong ideal idealMaximal gapPositive
    have pointLeReduced : point ≤ (coordinate - epsilon) • quotientUnit := by
      rw [sub_smul]
      apply (le_sub_iff_add_le).2
      have rearranged := (le_sub_iff_add_le).1 epsilonUnitLe
      simpa only [add_comm] using rearranged
    have reducedMem : coordinate - epsilon ∈
        quotientCoordinateUpperSet unit strong ideal point :=
      pointLeReduced
    have coordinateLeReduced : coordinate ≤ coordinate - epsilon := by
      dsimp only [coordinate]
      rw [quotientCoordinate]
      exact csInf_le
        (bddBelow_quotientCoordinateUpperSet
          unit strong ideal idealProper point) reducedMem
    linarith
  · have coordinateLtPoint : coordinate • quotientUnit < point :=
      lt_of_le_of_ne coordinateLePoint (Ne.symm pointNeCoordinate)
    have gapPositive : 0 < point - coordinate • quotientUnit :=
      sub_pos.mpr coordinateLtPoint
    obtain ⟨epsilon, epsilonPositive, epsilonUnitLe⟩ :=
      exists_pos_smul_quotient_unit_le_of_pos_of_maximal
        unit strong ideal idealMaximal gapPositive
    have raisedLePoint : (coordinate + epsilon) • quotientUnit ≤ point := by
      rw [add_smul]
      have rearranged := (le_sub_iff_add_le).1 epsilonUnitLe
      simpa only [add_comm] using rearranged
    have raisedLeCoordinate : coordinate + epsilon ≤ coordinate := by
      dsimp only [coordinate]
      rw [quotientCoordinate]
      apply le_csInf
        (quotientCoordinateUpperSet_nonempty unit strong ideal point)
      intro scalar scalarMem
      apply (quotient_smul_unit_le_smul_unit_iff_of_ideal_ne_top
        unit strong ideal idealProper _ _).mp
      exact raisedLePoint.trans scalarMem
    linarith

/-- The cut coordinate is real-linear on a maximal proper quotient. -/
noncomputable def maximalQuotientCoordinateLinearMap
    (ideal : LatticeIdeal (OrderUnitNormed unit strong))
    (idealProper : ideal ≠ ⊤)
    (idealMaximal : ∀ extension :
      LatticeIdeal (OrderUnitNormed unit strong),
      ideal ≤ extension → extension ≠ ⊤ → extension = ideal) :
    (OrderUnitNormed unit strong ⧸ ideal.toSubmodule) →ₗ[ℝ] ℝ where
  toFun := quotientCoordinate unit strong ideal
  map_add' := by
    intro left right
    let quotientUnit :=
      (Submodule.Quotient.mk
        (⟨unit⟩ : OrderUnitNormed unit strong) :
          OrderUnitNormed unit strong ⧸ ideal.toSubmodule)
    have leftEq := quotient_eq_coordinate_smul_unit_of_maximal
      unit strong ideal idealProper idealMaximal left
    have rightEq := quotient_eq_coordinate_smul_unit_of_maximal
      unit strong ideal idealProper idealMaximal right
    calc
      quotientCoordinate unit strong ideal (left + right) =
          quotientCoordinate unit strong ideal
            (quotientCoordinate unit strong ideal left • quotientUnit +
              quotientCoordinate unit strong ideal right • quotientUnit) :=
        congrArg (quotientCoordinate unit strong ideal)
          (congrArg₂ (· + ·) leftEq rightEq)
      _ = quotientCoordinate unit strong ideal
          ((quotientCoordinate unit strong ideal left +
            quotientCoordinate unit strong ideal right) • quotientUnit) := by
        rw [add_smul]
      _ = quotientCoordinate unit strong ideal left +
          quotientCoordinate unit strong ideal right :=
        quotientCoordinate_smul_unit unit strong ideal idealProper _
  map_smul' := by
    intro scalar point
    let quotientUnit :=
      (Submodule.Quotient.mk
        (⟨unit⟩ : OrderUnitNormed unit strong) :
          OrderUnitNormed unit strong ⧸ ideal.toSubmodule)
    have pointEq := quotient_eq_coordinate_smul_unit_of_maximal
      unit strong ideal idealProper idealMaximal point
    calc
      quotientCoordinate unit strong ideal (scalar • point) =
          quotientCoordinate unit strong ideal
            (scalar •
              (quotientCoordinate unit strong ideal point • quotientUnit)) :=
        congrArg (quotientCoordinate unit strong ideal)
          (congrArg (fun value => scalar • value) pointEq)
      _ = quotientCoordinate unit strong ideal
          ((scalar * quotientCoordinate unit strong ideal point) •
            quotientUnit) := by rw [smul_smul]
      _ = scalar * quotientCoordinate unit strong ideal point :=
        quotientCoordinate_smul_unit unit strong ideal idealProper _
      _ = scalar • quotientCoordinate unit strong ideal point := by
        rw [smul_eq_mul]

/-- The maximal-quotient cut coordinate preserves lattice absolute value. -/
theorem maximalQuotientCoordinateLinearMap_map_latticeAbs
    (ideal : LatticeIdeal (OrderUnitNormed unit strong))
    (idealProper : ideal ≠ ⊤)
    (idealMaximal : ∀ extension :
      LatticeIdeal (OrderUnitNormed unit strong),
      ideal ≤ extension → extension ≠ ⊤ → extension = ideal)
    (point : OrderUnitNormed unit strong ⧸ ideal.toSubmodule) :
    maximalQuotientCoordinateLinearMap unit strong ideal idealProper
        idealMaximal |point| =
      |maximalQuotientCoordinateLinearMap unit strong ideal idealProper
        idealMaximal point| := by
  let quotientUnit :=
    (Submodule.Quotient.mk
      (⟨unit⟩ : OrderUnitNormed unit strong) :
        OrderUnitNormed unit strong ⧸ ideal.toSubmodule)
  have quotientUnitPositive : 0 < quotientUnit :=
    quotient_mk_unit_pos_of_ideal_ne_top unit strong ideal idealProper
  have pointEq := quotient_eq_coordinate_smul_unit_of_maximal
    unit strong ideal idealProper idealMaximal point
  have scalarAbs :
      |quotientCoordinate unit strong ideal point • quotientUnit| =
        |quotientCoordinate unit strong ideal point| • quotientUnit := by
    by_cases coordinateNonnegative :
        0 ≤ quotientCoordinate unit strong ideal point
    · rw [abs_of_nonneg
          (smul_nonneg coordinateNonnegative quotientUnitPositive.le),
        abs_of_nonneg coordinateNonnegative]
    · have coordinateNonpositive :
          quotientCoordinate unit strong ideal point ≤ 0 :=
        le_of_not_ge coordinateNonnegative
      rw [abs_of_nonpos
          (smul_nonpos_of_nonpos_of_nonneg coordinateNonpositive
            quotientUnitPositive.le),
        abs_of_nonpos coordinateNonpositive, neg_smul]
  change quotientCoordinate unit strong ideal |point| =
    |quotientCoordinate unit strong ideal point|
  calc
    quotientCoordinate unit strong ideal |point| =
        quotientCoordinate unit strong ideal
          |quotientCoordinate unit strong ideal point • quotientUnit| :=
      congrArg (quotientCoordinate unit strong ideal)
        (congrArg abs pointEq)
    _ = quotientCoordinate unit strong ideal
        (|quotientCoordinate unit strong ideal point| • quotientUnit) :=
      congrArg (quotientCoordinate unit strong ideal) scalarAbs
    _ = |quotientCoordinate unit strong ideal point| :=
      quotientCoordinate_smul_unit unit strong ideal idealProper _

/-- For a nonzero vector, its sharp norm residual generates a proper lattice
ideal.  This is the Archimedean separation step that seeds the maximal-ideal
argument. -/
theorem principal_normResidual_ne_top
    (point : OrderUnitNormed unit strong) (pointNonzero : point ≠ 0) :
    LatticeIdeal.principal (normResidual unit strong point) ≠ ⊤ := by
  apply (latticeIdeal_ne_top_iff_unit_not_mem unit strong _).mpr
  intro unitMem
  obtain ⟨bound, boundNonnegative, domination⟩ := unitMem
  have unitNonnegative :
      0 ≤ (⟨unit⟩ : OrderUnitNormed unit strong) := strong.1
  have unitNonzero :
      (⟨unit⟩ : OrderUnitNormed unit strong) ≠ 0 := by
    intro unitZero
    have pointAbsLeZero := abs_le_norm_smul_unit unit strong point
    rw [unitZero, smul_zero] at pointAbsLeZero
    apply pointNonzero
    apply le_antisymm
    · exact (le_abs_self point).trans pointAbsLeZero
    · exact neg_nonpos.mp ((neg_le_abs point).trans pointAbsLeZero)
  have residualNonnegative : 0 ≤ normResidual unit strong point :=
    normResidual_nonnegative unit strong point
  rw [abs_of_nonneg unitNonnegative,
    abs_of_nonneg residualNonnegative] at domination
  rcases boundNonnegative.eq_or_lt with boundZero | boundPositive
  · subst bound
    rw [zero_smul] at domination
    exact unitNonzero (le_antisymm domination unitNonnegative)
  · have inverseUnitLeResidual :
        bound⁻¹ • (⟨unit⟩ : OrderUnitNormed unit strong) ≤
          normResidual unit strong point := by
      calc
        bound⁻¹ • (⟨unit⟩ : OrderUnitNormed unit strong) ≤
            bound⁻¹ • (bound • normResidual unit strong point) :=
          smul_le_smul_of_nonneg_left domination
            (inv_nonneg.2 boundPositive.le)
        _ = normResidual unit strong point := by
          rw [smul_smul, inv_mul_cancel₀ boundPositive.ne', one_smul]
    have improvedDomination :
        |point| ≤ (‖point‖ - bound⁻¹) •
          (⟨unit⟩ : OrderUnitNormed unit strong) := by
      rw [sub_smul]
      apply (le_sub_iff_add_le).2
      have rearranged := (le_sub_iff_add_le).1 inverseUnitLeResidual
      simpa only [normResidual, add_comm] using rearranged
    have improvedRadiusNonnegative : 0 ≤ ‖point‖ - bound⁻¹ := by
      have scaledNonnegative :
          0 ≤ (‖point‖ - bound⁻¹) •
            (⟨unit⟩ : OrderUnitNormed unit strong) :=
        (abs_nonneg point).trans improvedDomination
      by_contra radiusNotNonnegative
      have radiusNegative : ‖point‖ - bound⁻¹ < 0 :=
        lt_of_not_ge radiusNotNonnegative
      have scaledNonpositive :
          (‖point‖ - bound⁻¹) •
              (⟨unit⟩ : OrderUnitNormed unit strong) ≤ 0 :=
        smul_nonpos_of_nonpos_of_nonneg radiusNegative.le unitNonnegative
      have scaledZero :
          (‖point‖ - bound⁻¹) •
              (⟨unit⟩ : OrderUnitNormed unit strong) = 0 :=
        le_antisymm scaledNonpositive scaledNonnegative
      rcases smul_eq_zero.mp scaledZero with radiusZero | unitZero
      · exact radiusNegative.ne radiusZero
      · exact unitNonzero unitZero
    have impossible := norm_le_of_abs_le_smul_unit unit strong point
      improvedRadiusNonnegative improvedDomination
    linarith [inv_pos.mpr boundPositive]

/-- Every proper lattice ideal in an order-unit normed lattice extends to a
maximal proper lattice ideal. -/
theorem exists_maximal_proper_latticeIdeal_extension
    (seed : LatticeIdeal (OrderUnitNormed unit strong))
    (seedProper : seed ≠ ⊤) :
    ∃ maximal : LatticeIdeal (OrderUnitNormed unit strong),
      seed ≤ maximal ∧ maximal ≠ ⊤ ∧
        ∀ extension : LatticeIdeal (OrderUnitNormed unit strong),
          maximal ≤ extension → extension ≠ ⊤ →
            extension = maximal := by
  have unitNotMem :
      (⟨unit⟩ : OrderUnitNormed unit strong) ∉ seed :=
    (latticeIdeal_ne_top_iff_unit_not_mem unit strong seed).mp seedProper
  obtain ⟨maximal, seedLe, maximalAvoidsUnit, maximality⟩ :=
    LatticeIdeal.exists_maximal_not_mem seed unitNotMem
  refine ⟨maximal, seedLe,
    (latticeIdeal_ne_top_iff_unit_not_mem unit strong maximal).mpr
      maximalAvoidsUnit, ?_⟩
  intro extension maximalLe extensionProper
  exact maximality extension maximalLe
    ((latticeIdeal_ne_top_iff_unit_not_mem unit strong extension).mp
      extensionProper)

/-- Every nonzero vector has a maximal proper lattice ideal containing its
sharp norm residual. -/
theorem exists_maximal_proper_latticeIdeal_containing_normResidual
    (point : OrderUnitNormed unit strong) (pointNonzero : point ≠ 0) :
    ∃ maximal : LatticeIdeal (OrderUnitNormed unit strong),
      normResidual unit strong point ∈ maximal ∧ maximal ≠ ⊤ ∧
        ∀ extension : LatticeIdeal (OrderUnitNormed unit strong),
          maximal ≤ extension → extension ≠ ⊤ →
            extension = maximal := by
  obtain ⟨maximal, seedLe, maximalProper, maximality⟩ :=
    exists_maximal_proper_latticeIdeal_extension unit strong
      (LatticeIdeal.principal (normResidual unit strong point))
      (principal_normResidual_ne_top unit strong point pointNonzero)
  exact ⟨maximal,
    seedLe (LatticeIdeal.generator_mem_principal
      (normResidual unit strong point)),
    maximalProper, maximality⟩

/-- The copied order-unit norm satisfies the AM-space identity on lattice
absolute values. -/
theorem norm_sup_abs_eq_max (left right : OrderUnitNormed unit strong) :
    ‖|left| ⊔ |right|‖ = max ‖left‖ ‖right‖ := by
  simp only [norm_eq, toOriginal_sup, toOriginal_abs]
  exact orderUnitSeminorm_sup_abs unit strong
    left.toOriginal right.toOriginal

/-- Forgetting the order-unit norm is Lipschitz into the original normed
space, with constant `‖unit‖`. -/
theorem lipschitzWith_toOriginal :
    LipschitzWith ‖unit‖₊
      (fun point : OrderUnitNormed unit strong => point.toOriginal) := by
  apply LipschitzWith.of_dist_le_mul
  intro left right
  rw [dist_eq_norm, dist_eq_norm]
  change ‖left.toOriginal - right.toOriginal‖ ≤
    ‖unit‖ * ‖left - right‖
  rw [norm_eq]
  simpa only [toOriginal_add, toOriginal_neg, sub_eq_add_neg] using
    norm_le_norm_unit_mul_orderUnitSeminorm unit strong
      (left.toOriginal - right.toOriginal)

end OrderUnitNormed

/-- The metric completion of the generated order-unit normed lattice.  At
this stage Mathlib supplies its complete normed real-vector-space structure;
extending the lattice structure and proving the AM identity are the remaining
inputs before a Kakutani representation theorem can be applied. -/
abbrev OrderUnitCompletion (unit : E) (strong : IsStrongOrderUnit unit) :=
  UniformSpace.Completion (OrderUnitNormed unit strong)

/-- The canonical linear isometry into the order-unit completion. -/
def toOrderUnitCompletion (unit : E) (strong : IsStrongOrderUnit unit) :
    OrderUnitNormed unit strong →ₗᵢ[ℝ] OrderUnitCompletion unit strong :=
  UniformSpace.Completion.toComplₗᵢ

/-- The canonical copy of the algebraic order-unit space is dense in its
completion. -/
theorem denseRange_toOrderUnitCompletion (unit : E)
    (strong : IsStrongOrderUnit unit) :
    DenseRange (toOrderUnitCompletion unit strong) :=
  by
    simpa only [toOrderUnitCompletion,
      UniformSpace.Completion.coe_toComplₗᵢ] using
      (UniformSpace.Completion.denseRange_coe :
        DenseRange ((↑) : OrderUnitNormed unit strong →
          OrderUnitCompletion unit strong))

/-- Lattice absolute value extended continuously to the order-unit
completion. -/
def completionLatticeAbs (unit : E) (strong : IsStrongOrderUnit unit) :
    OrderUnitCompletion unit strong → OrderUnitCompletion unit strong :=
  UniformSpace.Completion.map
    (fun point : OrderUnitNormed unit strong => |point|)

@[simp]
theorem completionLatticeAbs_coe (unit : E)
    (strong : IsStrongOrderUnit unit)
    (point : OrderUnitNormed unit strong) :
    completionLatticeAbs unit strong point =
      (|point| : OrderUnitNormed unit strong) := by
  apply UniformSpace.Completion.map_coe
  exact (lipschitzWith_latticeAbs :
    LipschitzWith 1
      (fun point : OrderUnitNormed unit strong => |point|)).uniformContinuous

/-- The extended lattice absolute value remains nonexpansive. -/
theorem lipschitzWith_completionLatticeAbs (unit : E)
    (strong : IsStrongOrderUnit unit) :
    LipschitzWith 1 (completionLatticeAbs unit strong) :=
  (lipschitzWith_latticeAbs :
    LipschitzWith 1
      (fun point : OrderUnitNormed unit strong => |point|)).completion_map

/-- Supremum on the dense algebraic lattice, extended to the completion by
the standard vector-lattice formula in terms of absolute value. -/
def completionLatticeSup (unit : E) (strong : IsStrongOrderUnit unit)
    (left right : OrderUnitCompletion unit strong) :
    OrderUnitCompletion unit strong :=
  (2⁻¹ : ℝ) •
    (left + right + completionLatticeAbs unit strong (right - left))

/-- Infimum on the dense algebraic lattice, extended to the completion by
the standard vector-lattice formula in terms of absolute value. -/
def completionLatticeInf (unit : E) (strong : IsStrongOrderUnit unit)
    (left right : OrderUnitCompletion unit strong) :
    OrderUnitCompletion unit strong :=
  (2⁻¹ : ℝ) •
    (left + right - completionLatticeAbs unit strong (right - left))

@[simp]
theorem completionLatticeSup_coe (unit : E)
    (strong : IsStrongOrderUnit unit)
    (left right : OrderUnitNormed unit strong) :
    completionLatticeSup unit strong left right =
      ((left ⊔ right : OrderUnitNormed unit strong) :
        OrderUnitCompletion unit strong) := by
  rw [completionLatticeSup, ← UniformSpace.Completion.coe_sub,
    completionLatticeAbs_coe, ← UniformSpace.Completion.coe_add,
    ← UniformSpace.Completion.coe_add,
    ← UniformSpace.Completion.coe_smul,
    ← sup_eq_half_smul_add_add_abs_sub]

@[simp]
theorem completionLatticeInf_coe (unit : E)
    (strong : IsStrongOrderUnit unit)
    (left right : OrderUnitNormed unit strong) :
    completionLatticeInf unit strong left right =
      ((left ⊓ right : OrderUnitNormed unit strong) :
        OrderUnitCompletion unit strong) := by
  rw [completionLatticeInf, ← UniformSpace.Completion.coe_sub,
    completionLatticeAbs_coe, ← UniformSpace.Completion.coe_add,
    ← UniformSpace.Completion.coe_sub,
    ← UniformSpace.Completion.coe_smul,
    ← inf_eq_half_smul_add_sub_abs_sub]

instance instOrderUnitCompletionMax (unit : E)
    (strong : IsStrongOrderUnit unit) :
    Max (OrderUnitCompletion unit strong) :=
  ⟨completionLatticeSup unit strong⟩

instance instOrderUnitCompletionMin (unit : E)
    (strong : IsStrongOrderUnit unit) :
    Min (OrderUnitCompletion unit strong) :=
  ⟨completionLatticeInf unit strong⟩

/-- The extended supremum is jointly continuous. -/
theorem continuous_completionLatticeSup (unit : E)
    (strong : IsStrongOrderUnit unit) :
    Continuous fun pair : OrderUnitCompletion unit strong ×
        OrderUnitCompletion unit strong => pair.1 ⊔ pair.2 := by
  change Continuous (fun pair : OrderUnitCompletion unit strong ×
    OrderUnitCompletion unit strong =>
      completionLatticeSup unit strong pair.1 pair.2)
  unfold completionLatticeSup
  exact ((continuous_fst.add continuous_snd).add
    ((lipschitzWith_completionLatticeAbs unit strong).continuous.comp
      (continuous_snd.sub continuous_fst))).const_smul (2⁻¹ : ℝ)

/-- The extended infimum is jointly continuous. -/
theorem continuous_completionLatticeInf (unit : E)
    (strong : IsStrongOrderUnit unit) :
    Continuous fun pair : OrderUnitCompletion unit strong ×
        OrderUnitCompletion unit strong => pair.1 ⊓ pair.2 := by
  change Continuous (fun pair : OrderUnitCompletion unit strong ×
    OrderUnitCompletion unit strong =>
      completionLatticeInf unit strong pair.1 pair.2)
  unfold completionLatticeInf
  exact ((continuous_fst.add continuous_snd).sub
    ((lipschitzWith_completionLatticeAbs unit strong).continuous.comp
      (continuous_snd.sub continuous_fst))).const_smul (2⁻¹ : ℝ)

theorem completionLatticeSup_comm (unit : E)
    (strong : IsStrongOrderUnit unit)
    (left right : OrderUnitCompletion unit strong) :
    left ⊔ right = right ⊔ left := by
  induction left, right using UniformSpace.Completion.induction_on₂ with
  | hp =>
      apply isClosed_eq (continuous_completionLatticeSup unit strong)
      exact (continuous_completionLatticeSup unit strong).comp
        (continuous_snd.prodMk continuous_fst)
  | ih left right =>
      change completionLatticeSup unit strong (↑left) (↑right) =
        completionLatticeSup unit strong (↑right) (↑left)
      rw [completionLatticeSup_coe, completionLatticeSup_coe,
        sup_comm]

theorem completionLatticeInf_comm (unit : E)
    (strong : IsStrongOrderUnit unit)
    (left right : OrderUnitCompletion unit strong) :
    left ⊓ right = right ⊓ left := by
  induction left, right using UniformSpace.Completion.induction_on₂ with
  | hp =>
      apply isClosed_eq (continuous_completionLatticeInf unit strong)
      exact (continuous_completionLatticeInf unit strong).comp
        (continuous_snd.prodMk continuous_fst)
  | ih left right =>
      change completionLatticeInf unit strong (↑left) (↑right) =
        completionLatticeInf unit strong (↑right) (↑left)
      rw [completionLatticeInf_coe, completionLatticeInf_coe,
        inf_comm]

theorem completionLatticeSup_assoc (unit : E)
    (strong : IsStrongOrderUnit unit)
    (first second third : OrderUnitCompletion unit strong) :
    first ⊔ second ⊔ third = first ⊔ (second ⊔ third) := by
  induction first, second, third using
      UniformSpace.Completion.induction_on₃ with
  | hp =>
      apply isClosed_eq
      · exact (continuous_completionLatticeSup unit strong).comp
          (((continuous_completionLatticeSup unit strong).comp
            (continuous_fst.prodMk continuous_snd.fst)).prodMk
              continuous_snd.snd)
      · exact (continuous_completionLatticeSup unit strong).comp
          (continuous_fst.prodMk
            ((continuous_completionLatticeSup unit strong).comp
              (continuous_snd.fst.prodMk continuous_snd.snd)))
  | ih first second third =>
      change completionLatticeSup unit strong
          (completionLatticeSup unit strong (↑first) (↑second)) (↑third) =
        completionLatticeSup unit strong (↑first)
          (completionLatticeSup unit strong (↑second) (↑third))
      rw [completionLatticeSup_coe, completionLatticeSup_coe,
        completionLatticeSup_coe, completionLatticeSup_coe, sup_assoc]

theorem completionLatticeInf_assoc (unit : E)
    (strong : IsStrongOrderUnit unit)
    (first second third : OrderUnitCompletion unit strong) :
    first ⊓ second ⊓ third = first ⊓ (second ⊓ third) := by
  induction first, second, third using
      UniformSpace.Completion.induction_on₃ with
  | hp =>
      apply isClosed_eq
      · exact (continuous_completionLatticeInf unit strong).comp
          (((continuous_completionLatticeInf unit strong).comp
            (continuous_fst.prodMk continuous_snd.fst)).prodMk
              continuous_snd.snd)
      · exact (continuous_completionLatticeInf unit strong).comp
          (continuous_fst.prodMk
            ((continuous_completionLatticeInf unit strong).comp
              (continuous_snd.fst.prodMk continuous_snd.snd)))
  | ih first second third =>
      change completionLatticeInf unit strong
          (completionLatticeInf unit strong (↑first) (↑second)) (↑third) =
        completionLatticeInf unit strong (↑first)
          (completionLatticeInf unit strong (↑second) (↑third))
      rw [completionLatticeInf_coe, completionLatticeInf_coe,
        completionLatticeInf_coe, completionLatticeInf_coe, inf_assoc]

theorem completionLatticeSup_inf_self (unit : E)
    (strong : IsStrongOrderUnit unit)
    (left right : OrderUnitCompletion unit strong) :
    left ⊔ left ⊓ right = left := by
  induction left, right using UniformSpace.Completion.induction_on₂ with
  | hp =>
      apply isClosed_eq
      · exact (continuous_completionLatticeSup unit strong).comp
          (continuous_fst.prodMk
            ((continuous_completionLatticeInf unit strong).comp
              (continuous_fst.prodMk continuous_snd)))
      · exact continuous_fst
  | ih left right =>
      change completionLatticeSup unit strong (↑left)
          (completionLatticeInf unit strong (↑left) (↑right)) = ↑left
      rw [completionLatticeInf_coe, completionLatticeSup_coe,
        sup_inf_self]

theorem completionLatticeInf_sup_self (unit : E)
    (strong : IsStrongOrderUnit unit)
    (left right : OrderUnitCompletion unit strong) :
    left ⊓ (left ⊔ right) = left := by
  induction left, right using UniformSpace.Completion.induction_on₂ with
  | hp =>
      apply isClosed_eq
      · exact (continuous_completionLatticeInf unit strong).comp
          (continuous_fst.prodMk
            ((continuous_completionLatticeSup unit strong).comp
              (continuous_fst.prodMk continuous_snd)))
      · exact continuous_fst
  | ih left right =>
      change completionLatticeInf unit strong (↑left)
          (completionLatticeSup unit strong (↑left) (↑right)) = ↑left
      rw [completionLatticeSup_coe, completionLatticeInf_coe,
        inf_sup_self]

/-- The extended operations make the metric completion a lattice. -/
instance instOrderUnitCompletionLattice (unit : E)
    (strong : IsStrongOrderUnit unit) :
    Lattice (OrderUnitCompletion unit strong) :=
  Lattice.mk' (completionLatticeSup_comm unit strong)
    (completionLatticeSup_assoc unit strong)
    (completionLatticeInf_comm unit strong)
    (completionLatticeInf_assoc unit strong)
    (completionLatticeSup_inf_self unit strong)
    (completionLatticeInf_sup_self unit strong)

@[norm_cast]
theorem coe_orderUnitCompletion_sup (unit : E)
    (strong : IsStrongOrderUnit unit)
    (left right : OrderUnitNormed unit strong) :
    ((left ⊔ right : OrderUnitNormed unit strong) :
        OrderUnitCompletion unit strong) =
      (left : OrderUnitCompletion unit strong) ⊔ right :=
  (completionLatticeSup_coe unit strong left right).symm

@[norm_cast]
theorem coe_orderUnitCompletion_inf (unit : E)
    (strong : IsStrongOrderUnit unit)
    (left right : OrderUnitNormed unit strong) :
    ((left ⊓ right : OrderUnitNormed unit strong) :
        OrderUnitCompletion unit strong) =
      (left : OrderUnitCompletion unit strong) ⊓ right :=
  (completionLatticeInf_coe unit strong left right).symm

@[norm_cast]
theorem coe_orderUnitCompletion_abs (unit : E)
    (strong : IsStrongOrderUnit unit)
    (point : OrderUnitNormed unit strong) :
    ((|point| : OrderUnitNormed unit strong) :
        OrderUnitCompletion unit strong) =
      |(point : OrderUnitCompletion unit strong)| := by
  rw [abs, abs, ← UniformSpace.Completion.coe_neg,
    coe_orderUnitCompletion_sup]

/-- The continuously extended absolute-value map is exactly lattice absolute
value for the completed lattice structure. -/
theorem completionLatticeAbs_eq_abs (unit : E)
    (strong : IsStrongOrderUnit unit)
    (point : OrderUnitCompletion unit strong) :
    completionLatticeAbs unit strong point = |point| := by
  induction point using UniformSpace.Completion.induction_on with
  | hp =>
      apply isClosed_eq
      · exact (lipschitzWith_completionLatticeAbs unit strong).continuous
      · exact (continuous_completionLatticeSup unit strong).comp
          (continuous_id.prodMk continuous_neg)
  | ih point =>
      rw [completionLatticeAbs_coe,
        ← coe_orderUnitCompletion_abs]

/-- Translation commutes with completed supremum. -/
theorem completionLatticeSup_add_right (unit : E)
    (strong : IsStrongOrderUnit unit)
    (left right translate : OrderUnitCompletion unit strong) :
    (left + translate) ⊔ (right + translate) =
      (left ⊔ right) + translate := by
  change completionLatticeSup unit strong (left + translate)
      (right + translate) =
    completionLatticeSup unit strong left right + translate
  unfold completionLatticeSup
  rw [show right + translate - (left + translate) = right - left by abel]
  module

/-- The completed lattice order is translation invariant. -/
instance instOrderUnitCompletionIsOrderedAddMonoid (unit : E)
    (strong : IsStrongOrderUnit unit) :
    IsOrderedAddMonoid (OrderUnitCompletion unit strong) where
  add_le_add_left := by
    intro left right leftLeRight translate
    change (left + translate) ⊔ (right + translate) = right + translate
    rw [completionLatticeSup_add_right, leftLeRight]

/-- Nonnegative scalar multiplication commutes with the continuously
extended absolute-value map. -/
theorem completionLatticeAbs_smul_of_nonneg (unit : E)
    (strong : IsStrongOrderUnit unit) (scalar : ℝ)
    (scalarNonnegative : 0 ≤ scalar)
    (point : OrderUnitCompletion unit strong) :
    completionLatticeAbs unit strong (scalar • point) =
      scalar • completionLatticeAbs unit strong point := by
  induction point using UniformSpace.Completion.induction_on with
  | hp =>
      apply isClosed_eq
      · exact (lipschitzWith_completionLatticeAbs unit strong).continuous.comp
          (continuous_const_smul scalar)
      · exact (lipschitzWith_completionLatticeAbs unit strong).continuous
          |>.const_smul scalar
  | ih point =>
      rw [← UniformSpace.Completion.coe_smul,
        completionLatticeAbs_coe, completionLatticeAbs_coe,
        ← UniformSpace.Completion.coe_smul,
        latticeAbs_smul_of_nonneg scalar scalarNonnegative]

/-- Nonnegative scalar multiplication preserves completed supremum. -/
theorem smul_completionLatticeSup_of_nonneg (unit : E)
    (strong : IsStrongOrderUnit unit) (scalar : ℝ)
    (scalarNonnegative : 0 ≤ scalar)
    (left right : OrderUnitCompletion unit strong) :
    scalar • (left ⊔ right) = scalar • left ⊔ scalar • right := by
  change scalar • completionLatticeSup unit strong left right =
    completionLatticeSup unit strong (scalar • left) (scalar • right)
  unfold completionLatticeSup
  rw [show scalar • right - scalar • left =
    scalar • (right - left) by module]
  rw [completionLatticeAbs_smul_of_nonneg unit strong scalar
    scalarNonnegative]
  module

instance instOrderUnitCompletionPosSMulMono (unit : E)
    (strong : IsStrongOrderUnit unit) :
    PosSMulMono ℝ (OrderUnitCompletion unit strong) where
  smul_le_smul_of_nonneg_left := by
    intro scalar scalarNonnegative left right leftLeRight
    change scalar • left ⊔ scalar • right = scalar • right
    rw [← smul_completionLatticeSup_of_nonneg unit strong scalar
      scalarNonnegative, leftLeRight]

instance instOrderUnitCompletionSMulPosMono (unit : E)
    (strong : IsStrongOrderUnit unit) :
    SMulPosMono ℝ (OrderUnitCompletion unit strong) where
  smul_le_smul_of_nonneg_right := by
    intro point pointNonnegative left right leftLeRight
    have correctionNonnegative :
        0 ≤ (right - left) • point :=
      smul_nonneg (sub_nonneg.mpr leftLeRight) pointNonnegative
    calc
      left • point ≤ left • point + (right - left) • point :=
        le_add_of_nonneg_right correctionNonnegative
      _ = right • point := by module

/-- The completed lattice order is compatible with real scalar
multiplication. -/
instance instOrderUnitCompletionIsOrderedModule (unit : E)
    (strong : IsStrongOrderUnit unit) :
    IsOrderedModule ℝ (OrderUnitCompletion unit strong) where
  toPosSMulMono := instOrderUnitCompletionPosSMulMono unit strong
  toSMulPosMono := instOrderUnitCompletionSMulPosMono unit strong

/-- Lattice absolute value is continuous on the completed lattice. -/
theorem continuous_orderUnitCompletion_abs (unit : E)
    (strong : IsStrongOrderUnit unit) :
    Continuous fun point : OrderUnitCompletion unit strong => |point| := by
  have extendedContinuous :=
    (lipschitzWith_completionLatticeAbs unit strong).continuous
  convert extendedContinuous using 1
  funext point
  exact (completionLatticeAbs_eq_abs unit strong point).symm

/-- The AM identity passes from the dense algebraic lattice to its
completion. -/
theorem norm_orderUnitCompletion_sup_abs_eq_max (unit : E)
    (strong : IsStrongOrderUnit unit)
    (left right : OrderUnitCompletion unit strong) :
    ‖|left| ⊔ |right|‖ = max ‖left‖ ‖right‖ := by
  induction left, right using UniformSpace.Completion.induction_on₂ with
  | hp =>
      apply isClosed_eq
      · exact continuous_norm.comp <|
          (continuous_completionLatticeSup unit strong).comp
            (((continuous_orderUnitCompletion_abs unit strong).comp
              continuous_fst).prodMk
                ((continuous_orderUnitCompletion_abs unit strong).comp
                  continuous_snd))
      · exact (continuous_norm.comp continuous_fst).max
          (continuous_norm.comp continuous_snd)
  | ih left right =>
      rw [← coe_orderUnitCompletion_abs unit strong left,
        ← coe_orderUnitCompletion_abs unit strong right,
        ← coe_orderUnitCompletion_sup unit strong,
        UniformSpace.Completion.norm_coe,
        UniformSpace.Completion.norm_coe,
        UniformSpace.Completion.norm_coe]
      exact OrderUnitNormed.norm_sup_abs_eq_max unit strong left right

/-- Lattice absolute value preserves the completed order-unit norm. -/
theorem norm_orderUnitCompletion_abs (unit : E)
    (strong : IsStrongOrderUnit unit)
    (point : OrderUnitCompletion unit strong) :
    ‖|point|‖ = ‖point‖ := by
  simpa only [sup_idem, max_self] using
    norm_orderUnitCompletion_sup_abs_eq_max unit strong point point

/-- The completed order-unit norm remains solid. -/
instance instOrderUnitCompletionHasSolidNorm (unit : E)
    (strong : IsStrongOrderUnit unit) :
    HasSolidNorm (OrderUnitCompletion unit strong) where
  solid {left right} domination := by
    calc
      ‖left‖ ≤ max ‖left‖ ‖right‖ := le_max_left _ _
      _ = ‖|left| ⊔ |right|‖ :=
        (norm_orderUnitCompletion_sup_abs_eq_max unit strong left right).symm
      _ = ‖|right|‖ := congr_arg norm (sup_eq_right.mpr domination)
      _ = ‖right‖ := norm_orderUnitCompletion_abs unit strong right

/-- The order-unit completion is a complete real Banach lattice. -/
instance instOrderUnitCompletionRealBanachLattice (unit : E)
    (strong : IsStrongOrderUnit unit) :
    RealBanachLattice (OrderUnitCompletion unit strong) where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid :=
    instOrderUnitCompletionIsOrderedAddMonoid unit strong
  toIsOrderedModule := instOrderUnitCompletionIsOrderedModule unit strong
  toHasSolidNorm := instOrderUnitCompletionHasSolidNorm unit strong

/-- The identity from the copied order-unit space into the original normed
space, extended between their metric completions.  The target completion is
essential: the algebraic generated range need not be complete in its original
norm. -/
def originalNormCompletionMap (unit : E)
    (strong : IsStrongOrderUnit unit) :
    OrderUnitCompletion unit strong → UniformSpace.Completion E :=
  UniformSpace.Completion.map
    (fun point : OrderUnitNormed unit strong => point.toOriginal)

@[simp]
theorem originalNormCompletionMap_coe (unit : E)
    (strong : IsStrongOrderUnit unit)
    (point : OrderUnitNormed unit strong) :
    originalNormCompletionMap unit strong point =
      (point.toOriginal : UniformSpace.Completion E) := by
  apply UniformSpace.Completion.map_coe
  exact (OrderUnitNormed.lipschitzWith_toOriginal unit strong).uniformContinuous

/-- The extension retains the same sharp Lipschitz constant. -/
theorem lipschitzWith_originalNormCompletionMap (unit : E)
    (strong : IsStrongOrderUnit unit) :
    LipschitzWith ‖unit‖₊ (originalNormCompletionMap unit strong) :=
  (OrderUnitNormed.lipschitzWith_toOriginal unit strong).completion_map

@[simp]
theorem originalNormCompletionMap_zero (unit : E)
    (strong : IsStrongOrderUnit unit) :
    originalNormCompletionMap unit strong 0 = 0 := by
  rw [← UniformSpace.Completion.coe_zero,
    originalNormCompletionMap_coe]
  rfl

@[simp]
theorem originalNormCompletionMap_add (unit : E)
    (strong : IsStrongOrderUnit unit)
    (left right : OrderUnitCompletion unit strong) :
    originalNormCompletionMap unit strong (left + right) =
      originalNormCompletionMap unit strong left +
        originalNormCompletionMap unit strong right := by
  induction left, right using UniformSpace.Completion.induction_on₂ with
  | hp =>
      apply isClosed_eq
      · exact (lipschitzWith_originalNormCompletionMap unit strong).continuous.comp
          (continuous_fst.add continuous_snd)
      · exact ((lipschitzWith_originalNormCompletionMap unit strong).continuous.comp
          continuous_fst).add
            ((lipschitzWith_originalNormCompletionMap unit strong).continuous.comp
              continuous_snd)
  | ih left right =>
      rw [← UniformSpace.Completion.coe_add,
        originalNormCompletionMap_coe, originalNormCompletionMap_coe,
        originalNormCompletionMap_coe]
      rw [OrderUnitNormed.toOriginal_add,
        UniformSpace.Completion.coe_add]

@[simp]
theorem originalNormCompletionMap_smul (unit : E)
    (strong : IsStrongOrderUnit unit) (scalar : ℝ)
    (point : OrderUnitCompletion unit strong) :
    originalNormCompletionMap unit strong (scalar • point) =
      scalar • originalNormCompletionMap unit strong point := by
  induction point using UniformSpace.Completion.induction_on with
  | hp =>
      apply isClosed_eq
      · exact (lipschitzWith_originalNormCompletionMap unit strong).continuous.comp
          (continuous_const_smul scalar)
      · exact (lipschitzWith_originalNormCompletionMap unit strong).continuous.const_smul
          scalar
  | ih point =>
      rw [← UniformSpace.Completion.coe_smul,
        originalNormCompletionMap_coe, originalNormCompletionMap_coe]
      rw [OrderUnitNormed.toOriginal_smul,
        UniformSpace.Completion.coe_smul]

/-- The completed forgetting map as a real-linear map. -/
def originalNormCompletionLinearMap (unit : E)
    (strong : IsStrongOrderUnit unit) :
    OrderUnitCompletion unit strong →ₗ[ℝ] UniformSpace.Completion E where
  toFun := originalNormCompletionMap unit strong
  map_add' := originalNormCompletionMap_add unit strong
  map_smul' := originalNormCompletionMap_smul unit strong

/-- The original norm, continuously extended from the algebraic order-unit
space to its order-unit completion.  It can lose positive-definiteness after
completion, so the mathematically honest bundled object is a seminorm. -/
def completionOriginalNormSeminorm (unit : E)
    (strong : IsStrongOrderUnit unit) :
    Seminorm ℝ (OrderUnitCompletion unit strong) :=
  (normSeminorm ℝ (UniformSpace.Completion E)).comp
    (originalNormCompletionLinearMap unit strong)

@[simp]
theorem completionOriginalNormSeminorm_apply (unit : E)
    (strong : IsStrongOrderUnit unit)
    (point : OrderUnitCompletion unit strong) :
    completionOriginalNormSeminorm unit strong point =
      ‖originalNormCompletionMap unit strong point‖ :=
  rfl

/-- On the dense algebraic copy, the extended seminorm is exactly the
original norm. -/
@[simp]
theorem completionOriginalNormSeminorm_coe (unit : E)
    (strong : IsStrongOrderUnit unit)
    (point : OrderUnitNormed unit strong) :
    completionOriginalNormSeminorm unit strong point =
      ‖point.toOriginal‖ := by
  rw [completionOriginalNormSeminorm_apply,
    originalNormCompletionMap_coe,
    UniformSpace.Completion.norm_coe]

/-- The extended original norm is continuous for the order-unit completion
topology. -/
theorem continuous_completionOriginalNormSeminorm (unit : E)
    (strong : IsStrongOrderUnit unit) :
    Continuous (completionOriginalNormSeminorm unit strong) :=
  continuous_norm.comp
    (lipschitzWith_originalNormCompletionMap unit strong).continuous

/-- The extension remains a lattice seminorm: it is invariant under lattice
absolute value. -/
theorem completionOriginalNormSeminorm_abs (unit : E)
    (strong : IsStrongOrderUnit unit)
    (point : OrderUnitCompletion unit strong) :
    completionOriginalNormSeminorm unit strong |point| =
      completionOriginalNormSeminorm unit strong point := by
  induction point using UniformSpace.Completion.induction_on with
  | hp =>
      apply isClosed_eq
      · exact (continuous_completionOriginalNormSeminorm unit strong).comp
          (continuous_orderUnitCompletion_abs unit strong)
      · exact continuous_completionOriginalNormSeminorm unit strong
  | ih point =>
      rw [← coe_orderUnitCompletion_abs unit strong,
        completionOriginalNormSeminorm_coe,
        completionOriginalNormSeminorm_coe]
      apply le_antisymm
      · apply HasSolidNorm.solid
        simp only [OrderUnitNormed.toOriginal_abs, abs_abs]
        exact le_rfl
      · apply HasSolidNorm.solid
        simp only [OrderUnitNormed.toOriginal_abs, abs_abs]
        exact le_rfl

/-- The continuous extension satisfies the same uniform order-unit bound. -/
theorem completionOriginalNormSeminorm_le (unit : E)
    (strong : IsStrongOrderUnit unit)
    (point : OrderUnitCompletion unit strong) :
    completionOriginalNormSeminorm unit strong point ≤
      ‖unit‖ * ‖point‖ := by
  have distanceBound :=
    (lipschitzWith_originalNormCompletionMap unit strong).dist_le_mul point 0
  simpa only [completionOriginalNormSeminorm_apply,
    originalNormCompletionMap_zero, dist_zero_right] using distanceBound

/-- A purely algebraic unital lattice character on the order-unit normed
lattice.  Continuity is deliberately absent from the data and will follow
from the order-unit estimate. -/
structure OrderUnitAlgebraicCharacter (unit : E)
    (strong : IsStrongOrderUnit unit) where
  functional : LatticeLinearMap (OrderUnitNormed unit strong) ℝ
  map_orderUnit :
    functional (⟨unit⟩ : OrderUnitNormed unit strong) = 1

namespace OrderUnitAlgebraicCharacter

/-- An algebraic unital lattice character is monotone. -/
theorem monotone (unit : E) (strong : IsStrongOrderUnit unit)
    (character : OrderUnitAlgebraicCharacter unit strong) :
    Monotone character.functional := by
  intro left right leftLeRight
  have differenceNonnegative : 0 ≤ right - left := sub_nonneg.mpr leftLeRight
  have mappedDifferenceNonnegative :
      0 ≤ character.functional (right - left) := by
    calc
      0 ≤ |character.functional (right - left)| := abs_nonneg _
      _ = character.functional |right - left| :=
        (character.functional.map_latticeAbs (right - left)).symm
      _ = character.functional (right - left) := by
        rw [abs_of_nonneg differenceNonnegative]
  rw [character.functional.map_sub] at mappedDifferenceNonnegative
  exact sub_nonneg.mp mappedDifferenceNonnegative

/-- Algebraic unital lattice characters are contractive for the order-unit
norm. -/
theorem abs_apply_le_norm (unit : E) (strong : IsStrongOrderUnit unit)
    (character : OrderUnitAlgebraicCharacter unit strong)
    (point : OrderUnitNormed unit strong) :
    |character.functional point| ≤ ‖point‖ := by
  apply le_of_forall_pos_le_add
  intro epsilon epsilonPositive
  have domination :
      |point| ≤ (‖point‖ + epsilon) •
        (⟨unit⟩ : OrderUnitNormed unit strong) := by
    change |point|.toOriginal ≤
      ((‖point‖ + epsilon) •
        (⟨unit⟩ : OrderUnitNormed unit strong)).toOriginal
    simp only [OrderUnitNormed.toOriginal_abs,
      OrderUnitNormed.toOriginal_smul]
    apply latticeAbs_le_smul_unit_of_orderUnitSeminorm_lt unit strong
    rw [← OrderUnitNormed.norm_eq unit strong]
    exact lt_add_of_pos_right _ epsilonPositive
  calc
    |character.functional point| = character.functional |point| :=
      (character.functional.map_latticeAbs point).symm
    _ ≤ character.functional
        ((‖point‖ + epsilon) •
          (⟨unit⟩ : OrderUnitNormed unit strong)) :=
      monotone unit strong character domination
    _ = ‖point‖ + epsilon := by
      rw [character.functional.map_smul, character.map_orderUnit,
        smul_eq_mul, mul_one]

/-- The automatic contractivity bundles an algebraic character as a
continuous linear functional. -/
noncomputable def toStrongDual (unit : E)
    (strong : IsStrongOrderUnit unit)
    (character : OrderUnitAlgebraicCharacter unit strong) :
    StrongDual ℝ (OrderUnitNormed unit strong) :=
  character.functional.toLinearMap.mkContinuous 1 fun point ↦ by
    simpa only [one_mul, Real.norm_eq_abs] using
      abs_apply_le_norm unit strong character point

@[simp]
theorem toStrongDual_apply (unit : E) (strong : IsStrongOrderUnit unit)
    (character : OrderUnitAlgebraicCharacter unit strong)
    (point : OrderUnitNormed unit strong) :
    character.toStrongDual unit strong point = character.functional point :=
  by simp [toStrongDual]

end OrderUnitAlgebraicCharacter

/-- A unital real lattice coordinate on the vector-lattice quotient by one
lattice ideal.  No topology or quotient norm is part of this algebraic data. -/
structure LatticeIdealQuotientCharacter (unit : E)
    (strong : IsStrongOrderUnit unit)
    (ideal : LatticeIdeal (OrderUnitNormed unit strong)) where
  functional :
    (OrderUnitNormed unit strong ⧸ ideal.toSubmodule) →ₗ[ℝ] ℝ
  map_latticeAbs' : ∀ point,
    functional |point| = |functional point|
  map_orderUnit :
    functional (Submodule.Quotient.mk
      (⟨unit⟩ : OrderUnitNormed unit strong)) = 1

namespace LatticeIdealQuotientCharacter

@[simp]
theorem map_latticeAbs (unit : E) (strong : IsStrongOrderUnit unit)
    {ideal : LatticeIdeal (OrderUnitNormed unit strong)}
    (character : LatticeIdealQuotientCharacter unit strong ideal)
    (point : OrderUnitNormed unit strong ⧸ ideal.toSubmodule) :
    character.functional |point| = |character.functional point| :=
  character.map_latticeAbs' point

/-- Pull a quotient character back along the canonical quotient map. -/
def toOrderUnitAlgebraicCharacter (unit : E)
    (strong : IsStrongOrderUnit unit)
    {ideal : LatticeIdeal (OrderUnitNormed unit strong)}
    (character : LatticeIdealQuotientCharacter unit strong ideal) :
    OrderUnitAlgebraicCharacter unit strong where
  functional := {
    toLinearMap := character.functional.comp ideal.toSubmodule.mkQ
    map_latticeAbs' := by
      intro point
      change character.functional (Submodule.Quotient.mk |point|) =
        |character.functional (Submodule.Quotient.mk point)|
      rw [← LatticeIdeal.quotient_mk_abs,
        character.map_latticeAbs] }
  map_orderUnit := character.map_orderUnit

@[simp]
theorem toOrderUnitAlgebraicCharacter_apply (unit : E)
    (strong : IsStrongOrderUnit unit)
    {ideal : LatticeIdeal (OrderUnitNormed unit strong)}
    (character : LatticeIdealQuotientCharacter unit strong ideal)
    (point : OrderUnitNormed unit strong) :
    (character.toOrderUnitAlgebraicCharacter unit strong).functional point =
      character.functional (Submodule.Quotient.mk point) :=
  rfl

end LatticeIdealQuotientCharacter

/-- The cut coordinate bundles as a unital lattice character on every
maximal proper lattice-ideal quotient. -/
noncomputable def maximalLatticeIdealQuotientCharacter
    (unit : E) (strong : IsStrongOrderUnit unit)
    (ideal : LatticeIdeal (OrderUnitNormed unit strong))
    (idealProper : ideal ≠ ⊤)
    (idealMaximal : ∀ extension :
      LatticeIdeal (OrderUnitNormed unit strong),
      ideal ≤ extension → extension ≠ ⊤ → extension = ideal) :
    LatticeIdealQuotientCharacter unit strong ideal where
  functional := OrderUnitNormed.maximalQuotientCoordinateLinearMap
    unit strong ideal idealProper idealMaximal
  map_latticeAbs' :=
    OrderUnitNormed.maximalQuotientCoordinateLinearMap_map_latticeAbs
      unit strong ideal idealProper idealMaximal
  map_orderUnit := by
    change OrderUnitNormed.quotientCoordinate unit strong ideal
      (Submodule.Quotient.mk
        (⟨unit⟩ : OrderUnitNormed unit strong)) = 1
    simpa only [one_smul] using
      OrderUnitNormed.quotientCoordinate_smul_unit
        unit strong ideal idealProper 1

/-- The weak-star character spectrum for the order-unit representation.  Its
points are continuous linear functionals which preserve the distinguished
unit and lattice absolute value.  Contractivity follows from those algebraic
laws and the order-unit norm rather than being included in the definition. -/
def orderUnitCharacterSet (unit : E) (strong : IsStrongOrderUnit unit) :
    Set (WeakDual ℝ (OrderUnitNormed unit strong)) :=
  { functional |
      functional (⟨unit⟩ : OrderUnitNormed unit strong) = 1 ∧
      ∀ point : OrderUnitNormed unit strong,
        functional |point| = |functional point| }

/-- The order-unit character set is weak-star closed. -/
theorem isClosed_orderUnitCharacterSet (unit : E)
    (strong : IsStrongOrderUnit unit) :
    IsClosed (orderUnitCharacterSet unit strong) := by
  rw [orderUnitCharacterSet]
  rw [Set.setOf_and, ← Set.iInter_setOf]
  apply IsClosed.inter
  · exact isClosed_eq (WeakBilin.eval_continuous _ _) continuous_const
  · exact isClosed_iInter fun point ↦
      isClosed_eq (WeakBilin.eval_continuous _ _)
        (WeakBilin.eval_continuous _ point).abs

/-- The canonical spectrum of unital lattice characters of an order-unit
normed lattice. -/
abbrev OrderUnitCharacter (unit : E) (strong : IsStrongOrderUnit unit) :=
  orderUnitCharacterSet unit strong

namespace OrderUnitCharacter

/-- An order-unit character sends the distinguished unit to one. -/
@[simp]
theorem map_orderUnit (unit : E) (strong : IsStrongOrderUnit unit)
    (character : OrderUnitCharacter unit strong) :
    character.1 (⟨unit⟩ : OrderUnitNormed unit strong) = 1 :=
  character.property.1

/-- An order-unit character preserves lattice absolute value. -/
@[simp]
theorem map_latticeAbs (unit : E) (strong : IsStrongOrderUnit unit)
    (character : OrderUnitCharacter unit strong)
    (point : OrderUnitNormed unit strong) :
    character.1 |point| = |character.1 point| :=
  character.property.2 point

/-- Forget the automatic continuity of a weak-star character. -/
def toAlgebraicCharacter (unit : E) (strong : IsStrongOrderUnit unit)
    (character : OrderUnitCharacter unit strong) :
    OrderUnitAlgebraicCharacter unit strong where
  functional := {
    toLinearMap := (WeakDual.toStrongDual character.1).toLinearMap
    map_latticeAbs' := by
      intro point
      simpa only [WeakDual.toStrongDual_apply] using
        map_latticeAbs unit strong character point }
  map_orderUnit := by
    simpa only [WeakDual.toStrongDual_apply] using
      map_orderUnit unit strong character

/-- Preservation of lattice absolute value makes an order-unit character
monotone. -/
theorem monotone (unit : E) (strong : IsStrongOrderUnit unit)
    (character : OrderUnitCharacter unit strong) :
    Monotone character.1 :=
  OrderUnitAlgebraicCharacter.monotone unit strong
    (toAlgebraicCharacter unit strong character)

/-- Every unital lattice character is contractive for the order-unit norm. -/
theorem abs_apply_le_norm (unit : E) (strong : IsStrongOrderUnit unit)
    (character : OrderUnitCharacter unit strong)
    (point : OrderUnitNormed unit strong) :
    |character.1 point| ≤ ‖point‖ :=
  OrderUnitAlgebraicCharacter.abs_apply_le_norm unit strong
    (toAlgebraicCharacter unit strong character) point

/-- An order-unit character has operator norm at most one; this is a theorem,
not a field of the character spectrum. -/
theorem norm_le_one (unit : E) (strong : IsStrongOrderUnit unit)
    (character : OrderUnitCharacter unit strong) :
    ‖WeakDual.toStrongDual character.1‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro point
  simpa only [one_mul, Real.norm_eq_abs] using
    abs_apply_le_norm unit strong character point

end OrderUnitCharacter

/-- Bundle an algebraic character into the canonical weak-star spectrum using
its automatic order-unit norm bound. -/
noncomputable def
    OrderUnitAlgebraicCharacter.toOrderUnitCharacter
    (unit : E) (strong : IsStrongOrderUnit unit)
    (character : OrderUnitAlgebraicCharacter unit strong) :
    OrderUnitCharacter unit strong := by
  refine ⟨StrongDual.toWeakDual (character.toStrongDual unit strong), ?_⟩
  constructor
  · simpa only [StrongDual.toWeakDual_apply,
      character.toStrongDual_apply unit strong] using
      character.map_orderUnit
  · intro point
    simpa only [StrongDual.toWeakDual_apply,
      character.toStrongDual_apply unit strong] using
      character.functional.map_latticeAbs point

@[simp]
theorem OrderUnitAlgebraicCharacter.toOrderUnitCharacter_apply
    (unit : E) (strong : IsStrongOrderUnit unit)
    (character : OrderUnitAlgebraicCharacter unit strong)
    (point : OrderUnitNormed unit strong) :
    (character.toOrderUnitCharacter unit strong).1 point =
      character.functional point := by
  simp [OrderUnitAlgebraicCharacter.toOrderUnitCharacter]

/-- Banach--Alaoglu makes the closed, automatically contractive order-unit
character set compact. -/
theorem isCompact_orderUnitCharacterSet (unit : E)
    (strong : IsStrongOrderUnit unit) :
    IsCompact (orderUnitCharacterSet unit strong) := by
  apply (WeakDual.isCompact_closedBall
    (0 : StrongDual ℝ (OrderUnitNormed unit strong)) 1).of_isClosed_subset
      (isClosed_orderUnitCharacterSet unit strong)
  intro functional functionalMem
  apply mem_closedBall_zero_iff.mpr
  exact OrderUnitCharacter.norm_le_one unit strong ⟨functional, functionalMem⟩

noncomputable instance orderUnitCharacterCompactSpace (unit : E)
    (strong : IsStrongOrderUnit unit) :
    CompactSpace (OrderUnitCharacter unit strong) :=
  isCompact_iff_compactSpace.mp
    (isCompact_orderUnitCharacterSet unit strong)

/-- Evaluation of one order-unit vector on the weak-star character
spectrum, as a continuous real function. -/
def orderUnitCharacterEvaluation (unit : E)
    (strong : IsStrongOrderUnit unit)
    (point : OrderUnitNormed unit strong) :
    C(OrderUnitCharacter unit strong, ℝ) where
  toFun character := character.1 point
  continuous_toFun :=
    (WeakBilin.eval_continuous _ point).comp continuous_subtype_val

/-- Character evaluation is real-linear in the represented vector. -/
def orderUnitCharacterEvaluationLinearMap (unit : E)
    (strong : IsStrongOrderUnit unit) :
    OrderUnitNormed unit strong →ₗ[ℝ]
      C(OrderUnitCharacter unit strong, ℝ) where
  toFun := orderUnitCharacterEvaluation unit strong
  map_add' := by
    intro left right
    ext character
    exact character.1.map_add left right
  map_smul' := by
    intro scalar point
    ext character
    exact character.1.map_smul scalar point

/-- Character evaluation preserves lattice absolute value pointwise. -/
theorem orderUnitCharacterEvaluation_map_latticeAbs (unit : E)
    (strong : IsStrongOrderUnit unit)
    (point : OrderUnitNormed unit strong) :
    orderUnitCharacterEvaluation unit strong |point| =
      |orderUnitCharacterEvaluation unit strong point| := by
  ext character
  exact OrderUnitCharacter.map_latticeAbs unit strong character point

/-- Character evaluation sends the order unit to the constant one
function. -/
theorem orderUnitCharacterEvaluation_orderUnit (unit : E)
    (strong : IsStrongOrderUnit unit) :
    orderUnitCharacterEvaluation unit strong
        (⟨unit⟩ : OrderUnitNormed unit strong) = 1 := by
  ext character
  exact OrderUnitCharacter.map_orderUnit unit strong character

/-- The exact remaining separation theorem in the character-spectrum route
to Kakutani representation: every nonzero vector is normed by a unital
lattice character.  The nonzero qualification permits the zero order-unit
space, whose canonical spectrum is empty. -/
def OrderUnitCharactersNorm (unit : E)
    (strong : IsStrongOrderUnit unit) : Prop :=
  ∀ point : OrderUnitNormed unit strong, point ≠ 0 →
    ∃ character : OrderUnitCharacter unit strong,
      |character.1 point| = ‖point‖

/-- The pure algebraic form of the remaining Kakutani/Yosida separation
theorem: every nonzero vector admits a norming unital lattice-linear
functional, with no continuity hypothesis in the input. -/
def OrderUnitAlgebraicCharactersNorm (unit : E)
    (strong : IsStrongOrderUnit unit) : Prop :=
  ∀ point : OrderUnitNormed unit strong, point ≠ 0 →
    ∃ character : OrderUnitAlgebraicCharacter unit strong,
      |character.functional point| = ‖point‖

/-- The quotient-simplicity statement used after constructing maximal proper
ideals: every maximal proper lattice-ideal quotient has a unital real lattice
coordinate. -/
def MaximalLatticeIdealQuotientCharacters (unit : E)
    (strong : IsStrongOrderUnit unit) : Prop :=
  ∀ ideal : LatticeIdeal (OrderUnitNormed unit strong),
    ideal ≠ ⊤ →
      (∀ extension : LatticeIdeal (OrderUnitNormed unit strong),
        ideal ≤ extension → extension ≠ ⊤ → extension = ideal) →
      Nonempty (LatticeIdealQuotientCharacter unit strong ideal)

/-- Every maximal proper quotient has the cut-coordinate character
constructed above. -/
theorem maximalLatticeIdealQuotientCharacters
    (unit : E) (strong : IsStrongOrderUnit unit) :
    MaximalLatticeIdealQuotientCharacters unit strong := by
  intro ideal idealProper idealMaximal
  exact ⟨maximalLatticeIdealQuotientCharacter
    unit strong ideal idealProper idealMaximal⟩

/-- Maximal-quotient characters finish the algebraic Yosida norm-separation
theorem. -/
theorem orderUnitAlgebraicCharactersNorm_of_maximalQuotientCharacters
    (unit : E) (strong : IsStrongOrderUnit unit)
    (quotientCharacters :
      MaximalLatticeIdealQuotientCharacters unit strong) :
    OrderUnitAlgebraicCharactersNorm unit strong := by
  intro point pointNonzero
  obtain ⟨ideal, residualMem, idealProper, idealMaximal⟩ :=
    OrderUnitNormed.exists_maximal_proper_latticeIdeal_containing_normResidual
      unit strong point pointNonzero
  obtain ⟨quotientCharacter⟩ :=
    quotientCharacters ideal idealProper idealMaximal
  refine ⟨quotientCharacter.toOrderUnitAlgebraicCharacter unit strong, ?_⟩
  rw [quotientCharacter.toOrderUnitAlgebraicCharacter_apply]
  calc
    |quotientCharacter.functional (Submodule.Quotient.mk point)| =
        quotientCharacter.functional
          |(Submodule.Quotient.mk point :
            OrderUnitNormed unit strong ⧸ ideal.toSubmodule)| :=
      (quotientCharacter.map_latticeAbs unit strong _).symm
    _ = quotientCharacter.functional
        (‖point‖ • Submodule.Quotient.mk
          (⟨unit⟩ : OrderUnitNormed unit strong)) := by
      rw [OrderUnitNormed.quotient_abs_eq_norm_smul_unit_of_normResidual_mem
        unit strong ideal point residualMem]
    _ = ‖point‖ := by
      rw [quotientCharacter.functional.map_smul,
        quotientCharacter.map_orderUnit, smul_eq_mul, mul_one]

/-- Every nonzero order-unit vector is normed by a purely algebraic unital
lattice character. -/
theorem orderUnitAlgebraicCharactersNorm
    (unit : E) (strong : IsStrongOrderUnit unit) :
    OrderUnitAlgebraicCharactersNorm unit strong :=
  orderUnitAlgebraicCharactersNorm_of_maximalQuotientCharacters
    unit strong (maximalLatticeIdealQuotientCharacters unit strong)

/-- Automatic continuity sends a norming algebraic character family into
the canonical weak-star character spectrum. -/
theorem orderUnitCharactersNorm_of_algebraic (unit : E)
    (strong : IsStrongOrderUnit unit)
    (algebraicCharactersNorm :
      OrderUnitAlgebraicCharactersNorm unit strong) :
    OrderUnitCharactersNorm unit strong := by
  intro point pointNonzero
  obtain ⟨character, normsPoint⟩ :=
    algebraicCharactersNorm point pointNonzero
  exact ⟨character.toOrderUnitCharacter unit strong, by
    simpa only [character.toOrderUnitCharacter_apply unit strong] using
      normsPoint⟩

/-- The canonical weak-star spectrum norms every nonzero order-unit vector. -/
theorem orderUnitCharactersNorm
    (unit : E) (strong : IsStrongOrderUnit unit) :
    OrderUnitCharactersNorm unit strong :=
  orderUnitCharactersNorm_of_algebraic unit strong
    (orderUnitAlgebraicCharactersNorm unit strong)

/-- If characters norm every nonzero vector, the evaluation map preserves
the order-unit norm. -/
theorem orderUnitCharacterEvaluation_norm (unit : E)
    (strong : IsStrongOrderUnit unit)
    (charactersNorm : OrderUnitCharactersNorm unit strong)
    (point : OrderUnitNormed unit strong) :
    ‖orderUnitCharacterEvaluation unit strong point‖ = ‖point‖ := by
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ (norm_nonneg point)).mpr
    intro character
    rw [Real.norm_eq_abs]
    calc
      |character.1 point| = ‖character.1 point‖ :=
        (Real.norm_eq_abs _).symm
      _ ≤ ‖WeakDual.toStrongDual character.1‖ * ‖point‖ :=
        (WeakDual.toStrongDual character.1).le_opNorm point
      _ ≤ 1 * ‖point‖ := by
        gcongr
        exact OrderUnitCharacter.norm_le_one unit strong character
      _ = ‖point‖ := one_mul _
  · by_cases pointZero : point = 0
    · subst point
      simp [orderUnitCharacterEvaluation]
    · obtain ⟨character, normsPoint⟩ := charactersNorm point pointZero
      calc
        ‖point‖ = |character.1 point| := normsPoint.symm
        _ = ‖(orderUnitCharacterEvaluation unit strong point) character‖ := by
          rw [Real.norm_eq_abs]
          rfl
        _ ≤ ‖orderUnitCharacterEvaluation unit strong point‖ :=
          ContinuousMap.norm_coe_le_norm _ _

/-- The smallest algebraic Kakutani representation used here: a unital
lattice-linear isometry of the order-unit normed lattice into continuous
real functions whose image separates points.  Lattice Stone--Weierstrass and
completion will supply density and surjectivity below. -/
structure OrderUnitKakutaniAlgebraicRepresentation (unit : E)
    (strong : IsStrongOrderUnit unit)
    (spectrum : Type*) [TopologicalSpace spectrum]
    [CompactSpace spectrum] [T2Space spectrum] where
  representation :
    LatticeLinearIsometry (OrderUnitNormed unit strong) C(spectrum, ℝ)
  separatesPoints : ∀ {left right : spectrum}, left ≠ right →
    ∃ point : OrderUnitNormed unit strong,
      representation point left ≠ representation point right
  map_orderUnit :
    representation (⟨unit⟩ : OrderUnitNormed unit strong) = 1

/-- A norming family of weak-star unital lattice characters constructs the
algebraic Kakutani representation.  Compactness and continuity of evaluation
are supplied by Banach--Alaoglu and the weak-star topology. -/
noncomputable def orderUnitCharacterAlgebraicRepresentation (unit : E)
    (strong : IsStrongOrderUnit unit)
    (charactersNorm : OrderUnitCharactersNorm unit strong) :
    OrderUnitKakutaniAlgebraicRepresentation unit strong
      (OrderUnitCharacter unit strong) where
  representation := {
    toLinearIsometry := {
      toLinearMap := orderUnitCharacterEvaluationLinearMap unit strong
      norm_map' := orderUnitCharacterEvaluation_norm unit strong
        charactersNorm }
    map_latticeAbs' :=
      orderUnitCharacterEvaluation_map_latticeAbs unit strong }
  separatesPoints := by
    intro left right pointsDifferent
    by_contra noSeparatingPoint
    push Not at noSeparatingPoint
    apply pointsDifferent
    apply Subtype.ext
    apply DFunLike.ext _ _
    intro point
    exact noSeparatingPoint point
  map_orderUnit := orderUnitCharacterEvaluation_orderUnit unit strong

/-- A norming family of purely algebraic unital lattice characters therefore
constructs the algebraic Kakutani representation; continuity, compactness,
and evaluation are all internal consequences. -/
noncomputable def orderUnitAlgebraicCharacterRepresentation (unit : E)
    (strong : IsStrongOrderUnit unit)
    (algebraicCharactersNorm :
      OrderUnitAlgebraicCharactersNorm unit strong) :
    OrderUnitKakutaniAlgebraicRepresentation unit strong
      (OrderUnitCharacter unit strong) :=
  orderUnitCharacterAlgebraicRepresentation unit strong
    (orderUnitCharactersNorm_of_algebraic unit strong
      algebraicCharactersNorm)

/-- The canonical weak-star character spectrum supplies the algebraic
Kakutani representation without any remaining character-existence input. -/
noncomputable def orderUnitCanonicalAlgebraicRepresentation
    (unit : E) (strong : IsStrongOrderUnit unit) :
    OrderUnitKakutaniAlgebraicRepresentation unit strong
      (OrderUnitCharacter unit strong) :=
  orderUnitAlgebraicCharacterRepresentation unit strong
    (orderUnitAlgebraicCharactersNorm unit strong)

/-- Unitality and ordinary point separation upgrade the algebraic represented
range to the strong point-separation property used by lattice
Stone--Weierstrass. -/
theorem OrderUnitKakutaniAlgebraicRepresentation.range_separatesPointsStrongly
    (unit : E) (strong : IsStrongOrderUnit unit)
    {spectrum : Type*} [TopologicalSpace spectrum]
    [CompactSpace spectrum] [T2Space spectrum]
    (input : OrderUnitKakutaniAlgebraicRepresentation unit strong spectrum) :
    (Set.range input.representation).SeparatesPointsStrongly := by
  intro values left right
  by_cases pointsEqual : left = right
  · subst right
    let point : OrderUnitNormed unit strong :=
      values left • (⟨unit⟩ : OrderUnitNormed unit strong)
    refine ⟨input.representation point, ⟨point, rfl⟩, ?_, ?_⟩
    · simp only [point, input.representation.map_smul,
        input.map_orderUnit, ContinuousMap.smul_apply, smul_eq_mul,
        ContinuousMap.one_apply, mul_one]
    · simp only [point, input.representation.map_smul,
        input.map_orderUnit, ContinuousMap.smul_apply, smul_eq_mul,
        ContinuousMap.one_apply, mul_one]
  · obtain ⟨point, separates⟩ := input.separatesPoints pointsEqual
    let function := input.representation point
    have differenceNonzero : function left - function right ≠ 0 :=
      sub_ne_zero_of_ne separates
    let leftValue := values left
    let rightValue := values right
    let adjusted : OrderUnitNormed unit strong :=
      ((rightValue - leftValue) *
          (function left - function right)⁻¹) •
          ((function left) •
            (⟨unit⟩ : OrderUnitNormed unit strong) - point) +
        leftValue • (⟨unit⟩ : OrderUnitNormed unit strong)
    refine ⟨input.representation adjusted, ⟨adjusted, rfl⟩, ?_, ?_⟩
    · simp [adjusted, function, leftValue, rightValue,
        input.map_orderUnit]
    · simp [adjusted, function, leftValue, rightValue,
        input.map_orderUnit, inv_mul_cancel_right₀ differenceNonzero]

/-- The algebraic represented range is uniformly dense by the lattice form
of Stone--Weierstrass. -/
theorem OrderUnitKakutaniAlgebraicRepresentation.denseRange
    (unit : E) (strong : IsStrongOrderUnit unit)
    {spectrum : Type*} [TopologicalSpace spectrum]
    [CompactSpace spectrum] [T2Space spectrum]
    (input : OrderUnitKakutaniAlgebraicRepresentation unit strong spectrum) :
    DenseRange input.representation := by
  rw [DenseRange, dense_iff_closure_eq]
  apply ContinuousMap.sublattice_closure_eq_top
  · exact ⟨input.representation 0, ⟨0, rfl⟩⟩
  · rintro _ ⟨left, rfl⟩ _ ⟨right, rfl⟩
    exact ⟨left ⊓ right, by rw [input.representation.map_inf]⟩
  · rintro _ ⟨left, rfl⟩ _ ⟨right, rfl⟩
    exact ⟨left ⊔ right, by rw [input.representation.map_sup]⟩
  · exact input.range_separatesPointsStrongly unit strong

/-- Extend the algebraic Kakutani map uniquely to the order-unit completion.
Linearity, norm preservation, and preservation of lattice absolute value are
closed identities and hence extend from the dense algebraic copy. -/
noncomputable def
    OrderUnitKakutaniAlgebraicRepresentation.completionRepresentation
    (unit : E) (strong : IsStrongOrderUnit unit)
    {spectrum : Type*} [TopologicalSpace spectrum]
    [CompactSpace spectrum] [T2Space spectrum]
    (input : OrderUnitKakutaniAlgebraicRepresentation unit strong spectrum) :
    LatticeLinearIsometry (OrderUnitCompletion unit strong) C(spectrum, ℝ) := by
  let extension : OrderUnitCompletion unit strong → C(spectrum, ℝ) :=
    UniformSpace.Completion.extension input.representation
  have representationUniformContinuous :
      UniformContinuous input.representation :=
    input.representation.toLinearIsometry.isometry.uniformContinuous
  have extensionIsometry : Isometry extension :=
    input.representation.toLinearIsometry.isometry.completion_extension
  have extensionZero : extension 0 = 0 := by
    change UniformSpace.Completion.extension input.representation
        ((0 : OrderUnitNormed unit strong) :
          OrderUnitCompletion unit strong) = 0
    rw [
      UniformSpace.Completion.extension_coe representationUniformContinuous,
      input.representation.map_zero]
  refine {
    toLinearIsometry := {
      toFun := extension
      map_add' := ?_
      map_smul' := ?_
      norm_map' := extensionIsometry.norm_map_of_map_zero extensionZero }
    map_latticeAbs' := ?_ }
  · intro left right
    induction left, right using UniformSpace.Completion.induction_on₂ with
    | hp =>
        apply isClosed_eq
        · exact UniformSpace.Completion.continuous_extension.comp
            (continuous_fst.add continuous_snd)
        · exact (UniformSpace.Completion.continuous_extension.comp
              continuous_fst).add
            (UniformSpace.Completion.continuous_extension.comp continuous_snd)
    | ih left right =>
        rw [← UniformSpace.Completion.coe_add]
        simp only [extension,
          UniformSpace.Completion.extension_coe
            representationUniformContinuous,
          input.representation.map_add]
  · intro scalar point
    induction point using UniformSpace.Completion.induction_on with
    | hp =>
        apply isClosed_eq
        · exact UniformSpace.Completion.continuous_extension.comp
            (continuous_const_smul scalar)
        · exact UniformSpace.Completion.continuous_extension.const_smul
            scalar
    | ih point =>
        rw [← UniformSpace.Completion.coe_smul]
        simp only [extension,
          UniformSpace.Completion.extension_coe
            representationUniformContinuous,
          input.representation.map_smul, RingHom.id_apply]
  · intro point
    induction point using UniformSpace.Completion.induction_on with
    | hp =>
        apply isClosed_eq
        · exact UniformSpace.Completion.continuous_extension.comp
            (continuous_orderUnitCompletion_abs unit strong)
        · have targetAbsLipschitz : LipschitzWith 1
              (fun function : C(spectrum, ℝ) ↦ |function|) := by
            apply LipschitzWith.of_dist_le_mul
            intro first second
            rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
            apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
            intro spectrumPoint
            calc
              ‖(|first| - |second|) spectrumPoint‖ =
                  abs (abs (first spectrumPoint) -
                    abs (second spectrumPoint)) := by
                    rfl
              _ ≤ |first spectrumPoint - second spectrumPoint| :=
                abs_abs_sub_abs_le_abs_sub _ _
              _ = ‖(first - second) spectrumPoint‖ := by
                rw [Real.norm_eq_abs]
                rfl
              _ ≤ ‖first - second‖ :=
                ContinuousMap.norm_coe_le_norm _ _
          change Continuous fun point : OrderUnitCompletion unit strong ↦
            |extension point|
          exact targetAbsLipschitz.continuous.comp
            UniformSpace.Completion.continuous_extension
    | ih point =>
        change extension
            |(point : OrderUnitCompletion unit strong)| =
          |extension (point : OrderUnitCompletion unit strong)|
        rw [← coe_orderUnitCompletion_abs unit strong]
        dsimp only [extension]
        rw [
          UniformSpace.Completion.extension_coe
            representationUniformContinuous,
          UniformSpace.Completion.extension_coe
            representationUniformContinuous,
          input.representation.map_latticeAbs]

@[simp]
theorem
    OrderUnitKakutaniAlgebraicRepresentation.completionRepresentation_coe
    (unit : E) (strong : IsStrongOrderUnit unit)
    {spectrum : Type*} [TopologicalSpace spectrum]
    [CompactSpace spectrum] [T2Space spectrum]
    (input : OrderUnitKakutaniAlgebraicRepresentation unit strong spectrum)
    (point : OrderUnitNormed unit strong) :
    input.completionRepresentation unit strong point =
      input.representation point := by
  exact UniformSpace.Completion.extension_coe
    input.representation.toLinearIsometry.isometry.uniformContinuous point

/-- The extended map still has dense range because it contains the dense
algebraic represented range. -/
theorem
    OrderUnitKakutaniAlgebraicRepresentation.completionRepresentation_denseRange
    (unit : E) (strong : IsStrongOrderUnit unit)
    {spectrum : Type*} [TopologicalSpace spectrum]
    [CompactSpace spectrum] [T2Space spectrum]
    (input : OrderUnitKakutaniAlgebraicRepresentation unit strong spectrum) :
    DenseRange (input.completionRepresentation unit strong) := by
  apply DenseRange.of_comp (g :=
    ((↑) : OrderUnitNormed unit strong →
      OrderUnitCompletion unit strong))
  have compositionEquality :
      (input.completionRepresentation unit strong :
          OrderUnitCompletion unit strong → C(spectrum, ℝ)) ∘
          ((↑) : OrderUnitNormed unit strong →
            OrderUnitCompletion unit strong) =
        input.representation := by
    funext point
    exact input.completionRepresentation_coe unit strong point
  rw [compositionEquality]
  exact input.denseRange unit strong

/-- Completeness closes the range of the extended isometry, so its density
makes it surjective. -/
theorem
    OrderUnitKakutaniAlgebraicRepresentation.completionRepresentation_surjective
    (unit : E) (strong : IsStrongOrderUnit unit)
    {spectrum : Type*} [TopologicalSpace spectrum]
    [CompactSpace spectrum] [T2Space spectrum]
    (input : OrderUnitKakutaniAlgebraicRepresentation unit strong spectrum) :
    Function.Surjective (input.completionRepresentation unit strong) := by
  have rangeClosed : IsClosed
      (Set.range (input.completionRepresentation unit strong)) :=
    (input.completionRepresentation unit strong).toLinearIsometry.isometry
      |>.isClosedEmbedding.isClosed_range
  have rangeDense : Dense
      (Set.range (input.completionRepresentation unit strong)) :=
    input.completionRepresentation_denseRange unit strong
  apply Set.range_eq_univ.mp
  rw [← rangeClosed.closure_eq]
  exact rangeDense.closure_eq

/-- The extended representation carries the completed order unit to the
constant one function. -/
theorem
    OrderUnitKakutaniAlgebraicRepresentation.completionRepresentation_orderUnit
    (unit : E) (strong : IsStrongOrderUnit unit)
    {spectrum : Type*} [TopologicalSpace spectrum]
    [CompactSpace spectrum] [T2Space spectrum]
    (input : OrderUnitKakutaniAlgebraicRepresentation unit strong spectrum) :
    input.completionRepresentation unit strong
        ((⟨unit⟩ : OrderUnitNormed unit strong) :
          OrderUnitCompletion unit strong) = 1 := by
  rw [input.completionRepresentation_coe unit strong,
    input.map_orderUnit]

/-- The exact output required from Kakutani's representation theorem: a
surjective lattice-linear isometry from the completed AM-space onto the real
continuous functions on a compact Hausdorff space, carrying the distinguished
order unit to the constant function `1`. -/
structure OrderUnitKakutaniRepresentation (unit : E)
    (strong : IsStrongOrderUnit unit)
    (spectrum : Type*) [TopologicalSpace spectrum]
    [CompactSpace spectrum] [T2Space spectrum] where
  representation :
    LatticeLinearIsometry (OrderUnitCompletion unit strong) C(spectrum, ℝ)
  surjective : Function.Surjective representation
  map_orderUnit :
    representation
      ((⟨unit⟩ : OrderUnitNormed unit strong) :
        OrderUnitCompletion unit strong) = 1

/-- A point-separating unital algebraic Kakutani representation constructs
the completed surjective representation used downstream. -/
noncomputable def
    OrderUnitKakutaniAlgebraicRepresentation.toKakutaniRepresentation
    (unit : E) (strong : IsStrongOrderUnit unit)
    {spectrum : Type*} [TopologicalSpace spectrum]
    [CompactSpace spectrum] [T2Space spectrum]
    (input : OrderUnitKakutaniAlgebraicRepresentation unit strong spectrum) :
    OrderUnitKakutaniRepresentation unit strong spectrum where
  representation := input.completionRepresentation unit strong
  surjective := input.completionRepresentation_surjective unit strong
  map_orderUnit := input.completionRepresentation_orderUnit unit strong

/-- The canonical weak-star spectrum gives the completed surjective
Kakutani representation of every order-unit norm completion. -/
noncomputable def orderUnitKakutaniRepresentation
    (unit : E) (strong : IsStrongOrderUnit unit) :
    OrderUnitKakutaniRepresentation unit strong
      (OrderUnitCharacter unit strong) :=
  (orderUnitCanonicalAlgebraicRepresentation unit strong)
    |>.toKakutaniRepresentation unit strong

end

end GurarijBanachLattice
