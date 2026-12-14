import ContinuousLogic.TruthValue

/-! The finite stability condition used by the model-theoretic arguments in Chapter 5. -/

namespace ContinuousLogic

variable {X Y : Type*} (f : X → Y → TruthValue)

/-- A relation is stable if separated upper and lower triangles cannot occur at arbitrarily
large finite sizes. The diagonal belongs to the upper triangle. -/
def IsStableRelation : Prop :=
  ∀ l r : ℝ, l < r → ∃ n : ℕ,
    ¬ ∃ (a : Fin n → X) (b : Fin n → Y),
      (∀ i j, i ≤ j → (f (a i) (b j) : ℝ) ≤ l) ∧
      (∀ i j, j < i → r ≤ (f (a i) (b j) : ℝ))

end ContinuousLogic
