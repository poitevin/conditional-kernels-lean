import NakanoFoundations.StableRelation
import Mathlib.Tactic.Linarith

/-! The two changes to a relation used in Chapter 5. Pullback keeps the
same finite bound. Uniform approximation uses the quarter-gap estimate
of §5.1 on the same rows and columns. -/

namespace ContinuousLogic

variable {X Y X' Y' : Type*} {f : X → Y → TruthValue}

/-- Pulling back the two variables preserves the finite stability bounds. -/
theorem IsStableRelation.precompose (hf : IsStableRelation f)
    (left : X' → X) (right : Y' → Y) :
    IsStableRelation (fun x y => f (left x) (right y)) := by
  intro l r hlr
  obtain ⟨n, hn⟩ := hf l r hlr
  refine ⟨n, ?_⟩
  rintro ⟨a, b, hu, hl⟩
  exact hn ⟨left ∘ a, right ∘ b, hu, hl⟩

/-- Move both thresholds inward by a quarter of their gap. A separated
triangle for the original relation then gives one with half the gap for
the approximant, including the diagonal on the upper side. -/
theorem IsStableRelation.of_uniform_approximations
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ g : X → Y → TruthValue,
      IsStableRelation g ∧ ∀ x y, dist (f x y) (g x y) < ε) :
    IsStableRelation f := by
  intro l r hlr
  let ε := (r - l) / 4
  have hε : 0 < ε := div_pos (sub_pos.mpr hlr) (by norm_num)
  obtain ⟨g, hg, hclose⟩ := happrox ε hε
  have hgap : l + ε < r - ε := by dsimp [ε]; linarith
  obtain ⟨n, hn⟩ := hg (l + ε) (r - ε) hgap
  refine ⟨n, ?_⟩
  rintro ⟨a, b, hu, hl⟩
  have close (i j : Fin n) : |(f (a i) (b j) : ℝ) - (g (a i) (b j) : ℝ)| < ε :=
    hclose (a i) (b j)
  refine hn ⟨a, b, ?_, ?_⟩
  · intro i j hij
    linarith only [hu i j hij, (abs_lt.mp (close i j)).1]
  · intro i j hji
    linarith only [hl i j hji, (abs_lt.mp (close i j)).2]

end ContinuousLogic
