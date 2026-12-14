import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Countably additive mass on an abstract Boolean algebra. -/

namespace NakanoLattices

open scoped ENNReal

/-- Exactly the intrinsic measure-algebra mass axioms, for the actual
countable-join operation. No measure-space representation is included. -/
structure BooleanSigmaMeasureData (C : Type*) [BooleanAlgebra C] (cSup : (ℕ → C) → C) where
  mass : C → ℝ≥0∞
  mass_eq_zero_iff : ∀ a, mass a = 0 ↔ a = ⊥
  mass_disjointSup : ∀ (a : ℕ → C), Pairwise (fun i j => Disjoint (a i) (a j)) →
    mass (cSup a) = ∑' i, mass (a i)

variable {C : Type*} [CompleteBooleanAlgebra C]
  {cSup : (ℕ → C) → C} (m : BooleanSigmaMeasureData C cSup)

/-- The manuscript's intrinsic semifiniteness: each nonzero event
contains a nonzero event of finite mass. -/
def BooleanSigmaMeasureData.IsSemifinite : Prop :=
  ∀ a : C, a ≠ ⊥ → ∃ b : C, b ≤ a ∧ b ≠ ⊥ ∧ m.mass b < ∞

end NakanoLattices
