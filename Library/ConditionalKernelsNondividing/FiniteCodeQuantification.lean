import ContinuousLogic.Syntax.FiniteQuantification
import ContinuousLogic.FormulaContinuity

/-! Realizing finite quantifier blocks and evaluating quantifiers on dense codes. -/

namespace ContinuousLogic.Formula

noncomputable section

universe u v w x z

variable {L : Signature.{u, v, w}} {m : ℕ} {Δ : Context L m}
  (M : Prestructure.{u, v, w, x} L) (a : M.Assignment Δ)

/-- Bind a list of prepended variables by supremum quantifiers. -/
def iSupList :
    (sorts : List L.SortType) → {p : ℕ} → (tail : Context L p) →
    Formula L (Context.prepend sorts tail) → Formula L tail
  | [], _, _, body => body
  | head :: sorts, _, tail, body => iSupList sorts tail (.iSup head body)

/-- Evaluate a block of suprema over assignments to its real context. -/
theorem realize_iSupList :
    {p : ℕ} → (head : Context L p) →
    (body : Formula L (Context.prepend (Context.sorts head) Δ)) →
    (iSupList (Context.sorts head) Δ body).realize M a =
      ⨆ c : M.Assignment head, body.realize M (Context.prependSortsAssignment M head c Δ a)
  | 0, head, body => by
    exact le_antisymm (le_iSup (fun _ : M.Assignment head => body.realize M a) (fun i => Fin.elim0 i))
      (iSup_le fun _ => le_rfl)
  | p + 1, head, body => by
    let tail : Context L p := fun i => head i.succ
    change (iSupList (Context.sorts tail) Δ (.iSup (head 0) body)).realize M a = _
    rw [realize_iSupList tail (.iSup (head 0) body)]
    simp only [Formula.realize]
    apply le_antisymm
    · refine iSup_le fun c => iSup_le fun x => ?_
      exact le_iSup (fun c : M.Assignment head =>
        body.realize M (Context.prependSortsAssignment M head c Δ a))
        (Fin.cons (α := fun i => M.Carrier (head i)) x c)
    · refine iSup_le fun c => ?_
      apply le_iSup_of_le (fun i : Fin p => c i.succ)
      exact le_iSup (fun x : M.Carrier (head 0) =>
        body.realize M (Fin.cons x
          (Context.prependSortsAssignment M tail (fun i => c i.succ) Δ a))) (c 0)

/-- Evaluate a block of infima over assignments to its real context. -/
theorem realize_iInfList :
    {p : ℕ} → (head : Context L p) →
    (body : Formula L (Context.prepend (Context.sorts head) Δ)) →
    (body.iInfList (Context.sorts head) Δ).realize M a =
      ⨅ c : M.Assignment head, body.realize M (Context.prependSortsAssignment M head c Δ a)
  | 0, head, body => by
    exact le_antisymm (le_iInf fun _ => le_rfl)
      (iInf_le (fun _ : M.Assignment head => body.realize M a) (fun i => Fin.elim0 i))
  | p + 1, head, body => by
    let tail : Context L p := fun i => head i.succ
    change ((.iInf (head 0) body : Formula L (Context.prepend (Context.sorts tail) Δ)).iInfList
      (Context.sorts tail) Δ).realize M a = _
    rw [realize_iInfList tail (.iInf (head 0) body)]
    simp only [Formula.realize]
    apply le_antisymm
    · refine le_iInf fun c => ?_
      exact iInf_le_of_le (fun i => c i.succ) (iInf_le _ (c 0))
    · refine le_iInf fun c => le_iInf fun x => ?_
      exact iInf_le (fun c : M.Assignment head =>
        body.realize M (Context.prependSortsAssignment M head c Δ a))
        (Fin.cons (α := fun i => M.Carrier (head i)) x c)

variable {sort : L.SortType}

/-- Fixing a suffix assignment gives a continuous function of the first coordinate. -/
theorem continuous_realize_cons (body : Formula L (Context.cons sort Δ)) :
    Continuous (fun x : M.Carrier sort => body.realize M
      (Fin.cons (α := fun i => M.Carrier (Context.cons sort Δ i)) x a)) := by
  apply (body.realize_uniformContinuous M).continuous.comp
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => exact continuous_id
  | succ i => exact continuous_const

/-- A supremum over a sort is unchanged when restricted to a dense range. -/
theorem realize_iSup_of_denseRange {C : Type z} (code : C → M.Carrier sort) (h : DenseRange code)
    (body : Formula L (Context.cons sort Δ)) :
    (Formula.iSup sort body).realize M a =
      ⨆ c : C, body.realize M
        (Fin.cons (α := fun i => M.Carrier (Context.cons sort Δ i)) (code c) a) := by
  let f := fun x : M.Carrier sort => body.realize M
    (Fin.cons (α := fun i => M.Carrier (Context.cons sort Δ i)) x a)
  have hf : Continuous f := continuous_realize_cons M a body
  change (⨆ x, f x) = ⨆ c, f (code c)
  refine le_antisymm (iSup_le fun x => ?_) (iSup_le fun c => le_iSup f (code c))
  exact h.induction_on x (isClosed_le hf continuous_const) (fun c => le_iSup (f ∘ code) c)

/-- An infimum over a sort is unchanged when restricted to a dense range. -/
theorem realize_iInf_of_denseRange {C : Type z} (code : C → M.Carrier sort) (h : DenseRange code)
    (body : Formula L (Context.cons sort Δ)) :
    (Formula.iInf sort body).realize M a =
      ⨅ c : C, body.realize M
        (Fin.cons (α := fun i => M.Carrier (Context.cons sort Δ i)) (code c) a) := by
  let f := fun x : M.Carrier sort => body.realize M
    (Fin.cons (α := fun i => M.Carrier (Context.cons sort Δ i)) x a)
  have hf : Continuous f := continuous_realize_cons M a body
  change (⨅ x, f x) = ⨅ c, f (code c)
  refine le_antisymm (le_iInf fun c => iInf_le f (code c)) (le_iInf fun x => ?_)
  exact h.induction_on x (isClosed_le continuous_const hf) (fun c => iInf_le (f ∘ code) c)

end

end ContinuousLogic.Formula
