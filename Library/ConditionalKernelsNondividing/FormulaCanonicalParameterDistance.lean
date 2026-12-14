import ConditionalKernelsNondividing.DefinablePredicateCanonicalParameters
import ContinuousLogic.Types.DefinablePredicates

/-! Real formulas defining the distances between formula-instance canonical parameters. -/

namespace ContinuousLogic
namespace ParameterizedFormula

noncomputable section

universe u v w x z

variable {L : Signature.{u, v, w}} {Names : L.SortType → Type z}

private def splitHead {n : ℕ} (Γ : Context L (n + 1)) :
    Context.Renaming Γ (Context.cons (Γ 0) (fun i => Γ i.succ))
  | _, .ofIndex i => by
    cases i using Fin.cases with
    | zero => exact .ofIndex 0
    | succ j => exact .ofIndex j.succ

private theorem pullAssignment_splitHead {n : ℕ} {Γ : Context L (n + 1)}
    (M : Prestructure.{u, v, w, x} L) (a : M.Carrier (Γ 0))
    (b : M.Assignment (fun i => Γ i.succ)) :
    (fun i => Context.Variable.lookup (Γ := Context.cons (Γ 0) (fun j => Γ j.succ))
      (Fin.cons a b) (splitHead Γ (.ofIndex i))) =
      (Fin.cons a b : M.Assignment Γ) := by
  funext i
  cases i using Fin.cases <;> rfl

/-- Quantify all object coordinates by suprema, leaving the named
parameters of the formula available. -/
def iSupObjects : {n : ℕ} → {Γ : Context L n} → ParameterizedFormula L Names Γ →
    ParameterizedFormula L Names (Context.empty L)
  | 0, _, φ => φ.reindexVariables (fun var => by
    cases var with
    | ofIndex i => exact Fin.elim0 i)
  | _ + 1, Γ, φ => iSupObjects ((φ.reindexVariables (splitHead Γ)).iSupHead)

theorem value_iSupObjects {n : ℕ} {Γ : Context L n} (φ : ParameterizedFormula L Names Γ)
    (M : Prestructure.{u, v, w, x} L) (parameter : ∀ s, Names s → M.Carrier s)
    (empty : M.Assignment (Context.empty L)) :
    φ.iSupObjects.value M parameter empty = ⨆ a : M.Assignment Γ, φ.value M parameter a := by
  induction n with
  | zero =>
    rw [iSupObjects, value_reindexVariables]
    apply le_antisymm (le_iSup _ _)
    exact iSup_le fun a => le_of_eq (congrArg (φ.value M parameter) (Subsingleton.elim a _))
  | succ n ih =>
    rw [iSupObjects, ih]
    simp only [value_iSupHead, value_reindexVariables, pullAssignment_splitHead]
    apply le_antisymm
    · exact iSup_le fun b => iSup_le fun a => le_iSup _ (Fin.cons a b : M.Assignment Γ)
    · apply iSup_le
      intro a
      let b : M.Assignment (fun i => Γ i.succ) := fun i => a i.succ
      have he : (Fin.cons (a 0) b : M.Assignment Γ) = a := by
        funext i
        cases i using Fin.cases <;> rfl
      rw [← he]
      exact le_iSup_of_le b
        (le_iSup (fun value : M.Carrier (Γ 0) => φ.value M parameter (Fin.cons value b)) (a 0))

variable {n : ℕ} {Γ : Context L n}

/-- The distance formula for two instances of a fixed schema. The two
copies of the original names are the two tuples of code parameters. -/
def canonicalParameterDistanceFormula (φ : ParameterizedFormula L Names Γ) :
    ParameterizedFormula L (fun s => Names s ⊕ Names s) (Context.empty L) :=
  (applyConnective Connective.truthValueDistance
    (Fin.cases (φ.reindexParameters fun _ => Sum.inl) fun _ =>
      φ.reindexParameters fun _ => Sum.inr)).iSupObjects

/-- The real distance formula computes the uniform metric on the two
canonical parameters of formula instances in every model. -/
theorem value_canonicalParameterDistanceFormula (φ : ParameterizedFormula L Names Γ)
    (M : Prestructure.{u, v, w, x} L) (c d : ∀ s, Names s → M.Carrier s)
    (empty : M.Assignment (Context.empty L)) :
    (φ.canonicalParameterDistanceFormula.value M (fun s => Sum.elim (c s) (d s)) empty : ℝ) =
      dist (φ.canonicalParameter M c) (φ.canonicalParameter M d) := by
  rw [canonicalParameterDistanceFormula, value_iSupObjects, dist_canonicalParameter,
    Set.Icc.coe_iSup zero_le_one]
  apply iSup_congr
  intro a
  rw [value_applyConnective, Connective.truthValueDistance_apply, TruthValue.metricDistance_coe]
  simp only [Fin.cases_zero, show (1 : Fin 2) = Fin.succ (0 : Fin 1) from rfl,
    Fin.cases_succ, value_reindexParameters, Sum.elim_inl, Sum.elim_inr]

end

end ParameterizedFormula

namespace PredicateCanonicalParameterSpace

universe u v w x z

variable {L : Signature.{u, v, w}} {Names : L.SortType → Type z}
  {n : ℕ} {Γ : Context L n} {M : Prestructure.{u, v, w, x} L}

/-- If two formula instances approximate their respective predicate
parameters at stage `k`, their real distance formula approximates the
distance between the predicate parameters with twice the stage error. -/
theorem abs_value_distanceFormula_sub_dist_le
    {formulas : ℕ → ParameterizedFormula L Names Γ} (p q : PredicateCanonicalParameterSpace formulas M)
    (k : ℕ) (c d : ∀ s, Names s → M.Carrier s)
    (hc : dist ((formulas k).uniformValue M c) p.1 ≤ predicateApproximationError k)
    (hd : dist ((formulas k).uniformValue M d) q.1 ≤ predicateApproximationError k)
    (empty : M.Assignment (Context.empty L)) :
    |((formulas k).canonicalParameterDistanceFormula.value M (fun s => Sum.elim (c s) (d s)) empty : ℝ)
      - dist p q| ≤ 2 * predicateApproximationError k := by
  rw [ParameterizedFormula.value_canonicalParameterDistanceFormula]
  let a := (formulas k).uniformValue M c
  let b := (formulas k).uniformValue M d
  change |dist a b - dist p.1 q.1| ≤ 2 * predicateApproximationError k
  have hab := dist_triangle4 a p.1 q.1 b
  have hpq := dist_triangle4 p.1 a b q.1
  rw [dist_comm q.1 b] at hab
  rw [dist_comm p.1 a] at hpq
  change dist a p.1 ≤ _ at hc
  change dist b q.1 ≤ _ at hd
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end PredicateCanonicalParameterSpace

end ContinuousLogic
