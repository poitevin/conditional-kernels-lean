import ContinuousLogic.UniversalTheory
import ContinuousLogic.Syntax.Countable
import Mathlib.Tactic.FinCases

/-!
# Scheduled guarded formulas

This module compiles the standard approximate guarded clause

`sup_x min(min_i (sigma - A_i(x))_+, inf_y (B(x,y) - rho)_+) = 0`

when the nonnegative raw quantities `A_i` and `B` are represented by
truth-valued formulas together with explicit range-rescaling factors.  The
compiler is purely logical: it takes `rho` and `sigma` as data and makes no
claim that a particular schedule of guard radii is valid in an analytic
class of structures.
-/

namespace ContinuousLogic

noncomputable section

universe u v w x

namespace Connective

/-- Below a threshold at most one, clamping a nonnegative real value does not
change a strict comparison. -/
theorem coe_clampTruthValue_lt_iff {value threshold : ℝ}
    (hvalue : 0 ≤ value) (hthreshold : threshold ≤ 1) :
    (clampTruthValue value : ℝ) < threshold ↔ value < threshold := by
  rw [clampTruthValue_coe,
    max_eq_right (le_min zero_le_one hvalue), min_lt_iff]
  exact or_iff_right (not_lt_of_ge hthreshold)

/-- The raw range bound for a finite family of normalized nonnegative
quantities with the indicated individual bounds. -/
def rawSumBound {count : ℕ} (bounds : Fin count → ℝ) : ℝ :=
  ∑ i, bounds i

/-- Normalize the raw finite sum `sum_i bounds_i * values_i` back into the
truth-value interval.  Exact recovery is proved below when the bounds are
nonnegative and have positive sum. -/
def rawSum {count : ℕ} (bounds : Fin count → ℝ) : Connective count :=
  ofContinuous
    (fun values ↦ clampTruthValue
      ((∑ i, bounds i * (values i : ℝ)) / rawSumBound bounds))
    (continuous_clampTruthValue.comp <| by
      exact (continuous_finset_sum Finset.univ fun i _ ↦
        continuous_const.mul
          (continuous_subtype_val.comp (continuous_apply i))).div_const _)

@[simp]
theorem rawSum_apply {count : ℕ} (bounds : Fin count → ℝ)
    (values : Fin count → TruthValue) :
    rawSum bounds values = clampTruthValue
      ((∑ i, bounds i * (values i : ℝ)) / rawSumBound bounds) :=
  rfl

/-- Multiplying the normalized finite sum by its declared bound recovers the
raw sum exactly. -/
theorem rawSum_scaledValue {count : ℕ} (bounds : Fin count → ℝ)
    (hbounds : ∀ i, 0 ≤ bounds i) (hsum : 0 < rawSumBound bounds)
    (values : Fin count → TruthValue) :
    rawSumBound bounds * (rawSum bounds values : ℝ) =
      ∑ i, bounds i * (values i : ℝ) := by
  let raw := ∑ i, bounds i * (values i : ℝ)
  let bound := rawSumBound bounds
  have hraw0 : 0 ≤ raw :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hbounds i) (values i).property.1
  have hrawBound : raw ≤ bound := by
    unfold raw bound rawSumBound
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_of_le_one_right (hbounds i) (values i).property.2
  have hratio0 : 0 ≤ raw / bound := div_nonneg hraw0 hsum.le
  have hratio1 : raw / bound ≤ 1 := (div_le_one hsum).2 hrawBound
  rw [rawSum_apply]
  change bound * (clampTruthValue (raw / bound) : ℝ) = raw
  rw [clampTruthValue_coe, min_eq_right hratio1,
    max_eq_right hratio0]
  exact mul_div_cancel₀ _ hsum.ne'

/-- Normalize the raw maximum `max_i bounds_i * values_i` by the sum of the
declared nonnegative bounds.  The nonempty arity is explicit because a raw
maximum has no intended empty-family value. -/
def rawSup {count : ℕ} [Nonempty (Fin count)]
    (bounds : Fin count → ℝ) : Connective count :=
  ofContinuous
    (fun values ↦ clampTruthValue
      ((Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ bounds i * (values i : ℝ))) / rawSumBound bounds))
    (continuous_clampTruthValue.comp <| by
      exact (Continuous.finset_sup'_apply Finset.univ_nonempty
        (fun i _ ↦ continuous_const.mul
          (continuous_subtype_val.comp (continuous_apply i)))).div_const _)

@[simp]
theorem rawSup_apply {count : ℕ} [Nonempty (Fin count)]
    (bounds : Fin count → ℝ) (values : Fin count → TruthValue) :
    rawSup bounds values = clampTruthValue
      ((Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ bounds i * (values i : ℝ))) / rawSumBound bounds) :=
  rfl

/-- Multiplying the normalized finite maximum by the sum of its declared
bounds recovers the literal raw maximum exactly. -/
theorem rawSup_scaledValue {count : ℕ} [Nonempty (Fin count)]
    (bounds : Fin count → ℝ) (hbounds : ∀ i, 0 ≤ bounds i)
    (hsum : 0 < rawSumBound bounds) (values : Fin count → TruthValue) :
    rawSumBound bounds * (rawSup bounds values : ℝ) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ bounds i * (values i : ℝ)) := by
  let raw := Finset.univ.sup' Finset.univ_nonempty
    (fun i ↦ bounds i * (values i : ℝ))
  let bound := rawSumBound bounds
  let i : Fin count := Classical.choice inferInstance
  have hraw0 : 0 ≤ raw :=
    (mul_nonneg (hbounds i) (values i).property.1).trans
      (Finset.le_sup' (fun j ↦ bounds j * (values j : ℝ))
        (Finset.mem_univ i))
  have hrawBound : raw ≤ bound := by
    unfold raw bound rawSumBound
    apply Finset.sup'_le
    intro i _
    exact Finset.single_le_sum
      (fun j _ ↦ mul_nonneg (hbounds j) (values j).property.1)
      (Finset.mem_univ i) |>.trans
        (Finset.sum_le_sum fun j _ ↦
          mul_le_of_le_one_right (hbounds j) (values j).property.2)
  have hratio0 : 0 ≤ raw / bound := div_nonneg hraw0 hsum.le
  have hratio1 : raw / bound ≤ 1 := (div_le_one hsum).2 hrawBound
  rw [rawSup_apply]
  change bound * (clampTruthValue (raw / bound) : ℝ) = raw
  rw [clampTruthValue_coe, min_eq_right hratio1,
    max_eq_right hratio0]
  exact mul_div_cancel₀ _ hsum.ne'

/-- The positive part of `radius - bound * value`, clamped to the truth-value
interval.  It is the activator for a raw nonnegative guard represented by a
normalized truth value. -/
def rawBelowActivator (bound radius : ℝ) : Connective 1 :=
  ofContinuous
    (fun values ↦ clampTruthValue
      (max (radius - bound * (values 0 : ℝ)) 0))
    (continuous_clampTruthValue.comp <| by
      exact ((continuous_const.sub
        (continuous_const.mul
          (continuous_subtype_val.comp (continuous_apply 0)))).max
            continuous_const))

@[simp]
theorem rawBelowActivator_apply (bound radius : ℝ)
    (values : Fin 1 → TruthValue) :
    rawBelowActivator bound radius values =
      clampTruthValue (max (radius - bound * (values 0 : ℝ)) 0) :=
  rfl

/-- The positive part of `bound * value - tolerance`, clamped to the
truth-value interval. -/
def rawExcess (bound tolerance : ℝ) : Connective 1 :=
  ofContinuous
    (fun values ↦ clampTruthValue
      (max (bound * (values 0 : ℝ) - tolerance) 0))
    (continuous_clampTruthValue.comp <| by
      exact (((continuous_const.mul
        (continuous_subtype_val.comp (continuous_apply 0))).sub
          continuous_const).max continuous_const))

@[simp]
theorem rawExcess_apply (bound tolerance : ℝ)
    (values : Fin 1 → TruthValue) :
    rawExcess bound tolerance values =
      clampTruthValue (max (bound * (values 0 : ℝ) - tolerance) 0) :=
  rfl

theorem rawBelowActivator_eq_trueValue_iff (bound radius : ℝ)
    (values : Fin 1 → TruthValue) :
    rawBelowActivator bound radius values = trueValue ↔
      radius ≤ bound * (values 0 : ℝ) := by
  rw [rawBelowActivator_apply, clampTruthValue_eq_trueValue_iff]
  simp

theorem rawBelowActivator_pos_iff (bound radius : ℝ)
    (values : Fin 1 → TruthValue) :
    0 < (rawBelowActivator bound radius values : ℝ) ↔
      bound * (values 0 : ℝ) < radius := by
  rw [rawBelowActivator_apply, coe_clampTruthValue_pos_iff]
  simp

theorem rawExcess_eq_trueValue_iff (bound tolerance : ℝ)
    (values : Fin 1 → TruthValue) :
    rawExcess bound tolerance values = trueValue ↔
      bound * (values 0 : ℝ) ≤ tolerance := by
  rw [rawExcess_apply, clampTruthValue_eq_trueValue_iff]
  simp

end Connective

namespace Formula

/-- Activate a guard when the represented raw value is below `radius`. -/
def rawBelowActivator {L : Signature.{u, v, w}} {arity : ℕ}
    {domain : Context L arity} (bound radius : ℝ)
    (guard : Formula L domain) : Formula L domain :=
  .connective (Connective.rawBelowActivator bound radius) ![guard]

/-- Measure the excess of a represented raw value above `tolerance`. -/
def rawExcess {L : Signature.{u, v, w}} {arity : ℕ}
    {domain : Context L arity} (bound tolerance : ℝ)
    (target : Formula L domain) : Formula L domain :=
  .connective (Connective.rawExcess bound tolerance) ![target]

/-- Compile a scheduled multi-guard clause.  `witnessSorts` are prepended to
the outer context in the target formula, so the compiler binds exactly those
coordinates by infima before taking the guarded minimum. -/
def scheduledMultiGuard {L : Signature.{u, v, w}} {arity guardCount : ℕ}
    (domain : Context L arity) (witnessSorts : List L.SortType)
    (guardBounds : Fin guardCount → ℝ) (guardRadius : ℝ)
    (guards : Fin guardCount → Formula L domain)
    (targetBound targetTolerance : ℝ)
    (target : Formula L (Context.prepend witnessSorts domain)) :
    Formula L domain :=
  let activators : Formula L domain :=
    .connective (Connective.finiteInf guardCount)
      (fun i ↦ rawBelowActivator (guardBounds i) guardRadius (guards i))
  let residual : Formula L domain :=
    (rawExcess targetBound targetTolerance target).iInfList witnessSorts domain
  .connective (Connective.finiteInf 2) ![activators, residual]

@[simp]
theorem realize_rawBelowActivator {L : Signature.{u, v, w}}
    {arity : ℕ} {domain : Context L arity} (bound radius : ℝ)
    (guard : Formula L domain) (M : Prestructure.{u, v, w, x} L)
    (assignment : M.Assignment domain) :
    (guard.rawBelowActivator bound radius).realize M assignment =
      Connective.rawBelowActivator bound radius
        ![guard.realize M assignment] :=
  rfl

@[simp]
theorem realize_rawExcess {L : Signature.{u, v, w}}
    {arity : ℕ} {domain : Context L arity} (bound tolerance : ℝ)
    (target : Formula L domain) (M : Prestructure.{u, v, w, x} L)
    (assignment : M.Assignment domain) :
    (target.rawExcess bound tolerance).realize M assignment =
      Connective.rawExcess bound tolerance
        ![target.realize M assignment] :=
  rfl

/-- Exact semantics of the literal scheduled clause: it is true at one outer
assignment precisely when some guard is inactive, or the infimum of the
target excess is zero. -/
theorem scheduledMultiGuard_realize_eq_trueValue_iff
    {L : Signature.{u, v, w}} {arity guardCount : ℕ}
    (domain : Context L arity) (witnessSorts : List L.SortType)
    (guardBounds : Fin guardCount → ℝ) (guardRadius : ℝ)
    (guards : Fin guardCount → Formula L domain)
    (targetBound targetTolerance : ℝ)
    (target : Formula L (Context.prepend witnessSorts domain))
    (M : Prestructure.{u, v, w, x} L)
    (assignment : M.Assignment domain) :
    (scheduledMultiGuard domain witnessSorts guardBounds guardRadius guards
        targetBound targetTolerance target).realize M assignment = trueValue ↔
      (∃ i, guardRadius ≤
          guardBounds i * ((guards i).realize M assignment : ℝ)) ∨
        ((rawExcess targetBound targetTolerance target).iInfList
          witnessSorts domain).realize M assignment = trueValue := by
  rw [scheduledMultiGuard]
  change Connective.finiteInf 2 ![
      Connective.finiteInf guardCount (fun i ↦
        Connective.rawBelowActivator (guardBounds i) guardRadius
          ![(guards i).realize M assignment]),
      ((rawExcess targetBound targetTolerance target).iInfList
        witnessSorts domain).realize M assignment] = trueValue ↔ _
  rw [Connective.finiteInf_eq_trueValue_iff]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · left
      have hi' : Connective.finiteInf guardCount (fun i ↦
          Connective.rawBelowActivator (guardBounds i) guardRadius
            ![(guards i).realize M assignment]) = trueValue := by
        simpa using hi
      rw [Connective.finiteInf_eq_trueValue_iff] at hi'
      obtain ⟨j, hj⟩ := hi'
      exact ⟨j,
        (Connective.rawBelowActivator_eq_trueValue_iff
          (guardBounds j) guardRadius
          ![(guards j).realize M assignment]).mp hj⟩
    · right
      simpa only [Matrix.cons_val_one, Matrix.cons_val_zero] using hi
  · rintro (hguard | htarget)
    · obtain ⟨i, hi⟩ := hguard
      refine ⟨0, ?_⟩
      simp only [Matrix.cons_val_zero]
      rw [Connective.finiteInf_eq_trueValue_iff]
      exact ⟨i,
        (Connective.rawBelowActivator_eq_trueValue_iff
          (guardBounds i) guardRadius
          ![(guards i).realize M assignment]).mpr hi⟩
    · refine ⟨1, ?_⟩
      simpa only [Matrix.cons_val_one, Matrix.cons_val_zero] using htarget

/-- Implication form of the same semantics: whenever every raw guard value is
strictly below the scheduled radius, the quantified target excess must have
infimum zero. -/
theorem scheduledMultiGuard_realize_eq_trueValue_iff_implication
    {L : Signature.{u, v, w}} {arity guardCount : ℕ}
    (domain : Context L arity) (witnessSorts : List L.SortType)
    (guardBounds : Fin guardCount → ℝ) (guardRadius : ℝ)
    (guards : Fin guardCount → Formula L domain)
    (targetBound targetTolerance : ℝ)
    (target : Formula L (Context.prepend witnessSorts domain))
    (M : Prestructure.{u, v, w, x} L)
    (assignment : M.Assignment domain) :
    (scheduledMultiGuard domain witnessSorts guardBounds guardRadius guards
        targetBound targetTolerance target).realize M assignment = trueValue ↔
      (∀ i, guardBounds i * ((guards i).realize M assignment : ℝ) <
          guardRadius) →
        ((rawExcess targetBound targetTolerance target).iInfList
          witnessSorts domain).realize M assignment = trueValue := by
  rw [scheduledMultiGuard_realize_eq_trueValue_iff]
  constructor
  · rintro (⟨i, hi⟩ | htarget) hall
    · exact (not_le_of_gt (hall i) hi).elim
    · exact htarget
  · intro himp
    by_cases hall : ∀ i,
        guardBounds i * ((guards i).realize M assignment : ℝ) < guardRadius
    · exact Or.inr (himp hall)
    · push Not at hall
      exact Or.inl hall

/-- The closed universal scheduled clause and its exact pointwise
interpretation. -/
def scheduledMultiGuardCondition
    {L : Signature.{u, v, w}} {arity guardCount : ℕ}
    (domain : Context L arity) (witnessSorts : List L.SortType)
    (guardBounds : Fin guardCount → ℝ) (guardRadius : ℝ)
    (guards : Fin guardCount → Formula L domain)
    (targetBound targetTolerance : ℝ)
    (target : Formula L (Context.prepend witnessSorts domain)) :
    ClosedCondition L :=
  universalExactCondition domain
    (scheduledMultiGuard domain witnessSorts guardBounds guardRadius guards
      targetBound targetTolerance target)

theorem scheduledMultiGuardCondition_satisfiedBy_iff
    {L : Signature.{u, v, w}} {arity guardCount : ℕ}
    (domain : Context L arity) (witnessSorts : List L.SortType)
    (guardBounds : Fin guardCount → ℝ) (guardRadius : ℝ)
    (guards : Fin guardCount → Formula L domain)
    (targetBound targetTolerance : ℝ)
    (target : Formula L (Context.prepend witnessSorts domain))
    (M : Prestructure.{u, v, w, x} L) :
    (scheduledMultiGuardCondition domain witnessSorts guardBounds guardRadius
      guards targetBound targetTolerance target).SatisfiedBy M ↔
      ∀ assignment : M.Assignment domain,
        (∀ i, guardBounds i * ((guards i).realize M assignment : ℝ) <
            guardRadius) →
          ((rawExcess targetBound targetTolerance target).iInfList
            witnessSorts domain).realize M assignment = trueValue := by
  rw [scheduledMultiGuardCondition,
    universalExactCondition_satisfiedBy_iff]
  exact forall_congr' fun assignment ↦
    scheduledMultiGuard_realize_eq_trueValue_iff_implication
      domain witnessSorts guardBounds guardRadius guards targetBound
        targetTolerance target M assignment

/-- Decreasing the guard radius weakens a scheduled clause, exactly as in
the manuscript convention. -/
theorem scheduledMultiGuardCondition_satisfiedBy_of_le_guardRadius
    {L : Signature.{u, v, w}} {arity guardCount : ℕ}
    (domain : Context L arity) (witnessSorts : List L.SortType)
    (guardBounds : Fin guardCount → ℝ) {smallRadius largeRadius : ℝ}
    (hradius : smallRadius ≤ largeRadius)
    (guards : Fin guardCount → Formula L domain)
    (targetBound targetTolerance : ℝ)
    (target : Formula L (Context.prepend witnessSorts domain))
    (M : Prestructure.{u, v, w, x} L)
    (hsatisfied :
      (scheduledMultiGuardCondition domain witnessSorts guardBounds largeRadius
        guards targetBound targetTolerance target).SatisfiedBy M) :
    (scheduledMultiGuardCondition domain witnessSorts guardBounds smallRadius
      guards targetBound targetTolerance target).SatisfiedBy M := by
  rw [scheduledMultiGuardCondition_satisfiedBy_iff] at hsatisfied ⊢
  intro assignment hall
  exact hsatisfied assignment fun i ↦ (hall i).trans_le hradius

end Formula

end

end ContinuousLogic
