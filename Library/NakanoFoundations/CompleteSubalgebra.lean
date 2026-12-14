import NakanoFoundations.PrincipalIdeal
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Order.CompleteSublattice

/-! Complete Boolean structures on principal ideals and complement-closed sublattices. -/

namespace NakanoLattices

noncomputable section

variable {B : Type*} [CompleteBooleanAlgebra B]

/-- Use the same relative complement and the original complete lattice operations. -/
abbrev principalIdealCompleteBooleanAlgebra (s : B) : CompleteBooleanAlgebra (Set.Iic s) where
  __ := (inferInstance : CompleteLattice (Set.Iic s))
  __ := principalIdealBooleanAlgebra s

/-- A complete sublattice closed under complements inherits its Boolean operations. -/
abbrev completeSublatticeCompleteBooleanAlgebra (C : CompleteSublattice B)
    (hcompl : ∀ e ∈ C, eᶜ ∈ C) : CompleteBooleanAlgebra C where
  __ := (inferInstance : CompleteLattice C)
  le_sup_inf x y z := by
    change (x.1 ⊔ y.1) ⊓ (x.1 ⊔ z.1) ≤ x.1 ⊔ y.1 ⊓ z.1
    exact le_sup_inf
  compl e := ⟨e.1ᶜ, hcompl e.1 e.2⟩
  inf_compl_le_bot e := by
    change e.1 ⊓ e.1ᶜ ≤ ⊥
    exact inf_compl_eq_bot.le
  top_le_sup_compl e := by
    change ⊤ ≤ e.1 ⊔ e.1ᶜ
    rw [sup_compl_eq_top]

end

end NakanoLattices
