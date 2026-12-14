import ContinuousLogic.ModelCompletion
import ContinuousLogic.Types.QuantifierFree

/-! Passing from quantifier-free profiles to complete profiles when the
theory has uniform quantifier elimination. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic

universe u v w x z

/-- Uniform quantifier elimination determines complete parameterized types
from quantifier-free profiles. It applies over arbitrary named parameters,
since each formula and its approximation use the same finite assignment. -/
theorem completeProfile_eq_of_quantifierFreeRestriction_eq
    {L : Signature.{u, v, w}} {T : Theory L}
    (hqe : Theory.HasUniformQuantifierElimination.{u, v, w, x} T)
    {M N : Prestructure.{u, v, w, x} L}
    (hM : T.Models M) (hN : T.Models N)
    {Names : L.SortType → Type z} {n : ℕ} {Γ : Context L n}
    {source : ∀ r, Names r → M.Carrier r} {target : ∀ r, Names r → N.Carrier r}
    {a : M.Assignment Γ} {b : N.Assignment Γ}
    (h : (realizedCompleteTypeProfile M source a).quantifierFreeRestriction =
      (realizedCompleteTypeProfile N target b).quantifierFreeRestriction) :
    realizedCompleteTypeProfile M source a = realizedCompleteTypeProfile N target b := by
  funext φ
  apply Subtype.ext
  let a' := φ.assignment M source a
  let b' := φ.assignment N target b
  change (φ.formula.realize M a' : ℝ) = φ.formula.realize N b'
  by_contra hne
  have hd := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨ψ, hψ, hclose⟩ := hqe φ.formula (half_pos hd)
  have heq : ψ.realize M a' = ψ.realize N b' :=
    congrFun h ⟨{ φ with formula := ψ }, hψ⟩
  have hleft := hclose M hM a'
  have hright := hclose N hN b'
  rw [← heq] at hright
  rw [abs_sub_comm] at hleft
  linarith only [abs_sub_le (φ.formula.realize M a' : ℝ)
    (ψ.realize M a' : ℝ) (φ.formula.realize N b' : ℝ), hleft, hright]

end ConditionalKernelsNondividing
