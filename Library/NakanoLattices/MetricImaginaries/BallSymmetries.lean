import ContinuousLogic.Elementary.StrongHomogeneity
import NakanoLattices.Signatures.OriginalBallEmbeddings

/-! The passage from a symmetry of the measure algebra to a monster
automorphism used in Examples 11.6 and 11.8 and Proposition 11.9. -/

namespace NakanoLattices.MetricImaginaries

open ContinuousLogic GurarijBanachLattice Nakano.ContinuousLogic
open scoped ENNReal

noncomputable section
set_option autoImplicit false

variable {L : LanguageParameters}

/-- A surjective modular lattice isometry restricts to an automorphism
on the original balls. -/
def ballAutomorphism {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [RealBanachLattice E]
    (Θ : E → ℝ≥0∞)
    (bound : ∀ n (x : ClosedBall E n), (Θ x.1).toReal ≤ modularBound L n)
    (diff : ∀ n (x y : ClosedBall E n), |(Θ x.1).toReal - (Θ y.1).toReal| ≤
      ((modularBound L (n + n) : ℝ) / (n : ℕ)) * ‖x.1 - y.1‖)
    (J : LatticeLinearIsometry E E) (onto : Function.Surjective J) (hmod : ∀ x, Θ (J x) = Θ x) :
    Isomorphism (modularLatticeStructure L Θ bound diff).toPrestructure
      (modularLatticeStructure L Θ bound diff).toPrestructure := by
  let emb := modularBallEmbedding Θ Θ bound bound diff diff J hmod
  refine ⟨emb, fun (r : BallRadius) => ⟨?_, ?_⟩⟩
  · intro x y he
    exact Subtype.ext (J.toLinearIsometry.injective (congrArg Subtype.val he))
  · intro y
    obtain ⟨x, hx⟩ := onto y.1
    have hn : ‖x‖ ≤ (r : ℕ) := by
      rw [← J.toLinearIsometry.norm_map x, hx]
      exact y.2
    exact ⟨⟨x, hn⟩, Subtype.ext hx⟩

/-- Extend the partial elementary map on a countable dense set, then
use continuity to recover the action on the entire elementary copy. -/
theorem extend_ballAutomorphism {M N : Structure.{0,0,0,0} (nakanoSignature L)} {κ : Cardinal.{0}}
    (hhom : IsStronglyHomogeneous N κ) (hκ : Cardinal.aleph0 < κ)
    (e : ElementaryEmbedding M.toPrestructure N.toPrestructure)
    (s : Isomorphism M.toPrestructure M.toPrestructure)
    (dense : ∀ r, ℕ → M.Carrier r) (hdense : ∀ r, DenseRange (dense r)) :
    ∃ g : Isomorphism N.toPrestructure N.toPrestructure,
      ∀ r x, g r (e r x) = e r (s r x) := by
  have hsmall : Cardinal.mk (Σ _ : BallRadius, ℕ) < κ :=
    (Cardinal.mk_le_aleph0_iff.mpr inferInstance).trans_lt hκ
  have hsame : ParameterInterpretationsHaveSameType N.toPrestructure N.toPrestructure
      (fun r n => e r (dense r n)) (fun r n => e r (s r (dense r n))) := by
    intro n Γ φ a
    exact (e.map_formula φ (fun i => dense (Γ i) (a i))).symm.trans
      ((Formula.realize_isomorphism s φ _).trans (e.map_formula φ _))
  obtain ⟨g, hg⟩ := hhom (fun _ => ℕ) hsmall
    (fun r n => e r (dense r n)) (fun r n => e r (s r (dense r n))) hsame
  letI (r : (nakanoSignature L).SortType) : T0Space (N.Carrier r) :=
    ⟨fun {_ _} h => N.eq_of_nndist_eq_zero <| NNReal.coe_eq_zero.mp <| by
      rw [← dist_nndist]
      exact Metric.inseparable_iff.mp h⟩
  refine ⟨g, fun r x => ?_⟩
  have heq := (hdense r).equalizer
    ((g.toEmbedding.isometry r).continuous.comp (e.toEmbedding.isometry r).continuous)
    ((e.toEmbedding.isometry r).continuous.comp (s.toEmbedding.isometry r).continuous)
    (by funext n; exact hg r n)
  exact congrFun heq x

end
end NakanoLattices.MetricImaginaries
