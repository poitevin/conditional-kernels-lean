import ConditionalKernelsNondividing.StandardNakanoMorphism
import GurarijBanachLattice.Foundations.LatticeBand
import ContinuousLogic.Elementary.ParameterExtension

/-! An actual mixed-ball formula detects signed lattice disjointness.
Formula-value partial elementary maps therefore preserve disjointness of
named vectors, without requiring a map on the whole ambient space. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic GurarijBanachLattice MeasureTheory Nakano.Analysis Nakano.ContinuousLogic

noncomputable section

abbrev disjointnessContext (r s : BallRadius) : Fin 2 → BallRadius :=
  Fin.cons r (fun _ : Fin 1 => s)

/-- Both absolute values are included in the common ball before taking
their infimum. The final predicate retains its actual output radius. -/
def latticeDisjointnessFormula (parameters : LanguageParameters) (r s : BallRadius) :
    Formula (nakanoSignature parameters) (disjointnessContext r s) :=
  let left : Term (nakanoSignature parameters) (disjointnessContext r s) r :=
    .variable (.ofIndex 0)
  let right : Term (nakanoSignature parameters) (disjointnessContext r s) s :=
    .variable (.ofIndex 1)
  let left' : Term (nakanoSignature parameters) (disjointnessContext r s) (r + s) :=
    .func (.inclusion (show r ≤ r + s from Nat.le_add_right r.val s.val))
      (fun _ => .func (.abs r) (fun _ => left))
  let right' : Term (nakanoSignature parameters) (disjointnessContext r s) (r + s) :=
    .func (.inclusion (show s ≤ r + s from Nat.le_add_left s.val r.val))
      (fun _ => .func (.abs s) (fun _ => right))
  .predicate (.norm ((r + s) + (r + s))) (fun _ =>
    .func (.inf (r + s)) (Fin.cons left' (Fin.cons right' (fun i => Fin.elim0 i))))

theorem latticeDisjointnessFormula_isQuantifierFree
    (parameters : LanguageParameters) (r s : BallRadius) :
    (latticeDisjointnessFormula parameters r s).IsQuantifierFree := .predicate _ _

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}
  {parameters : LanguageParameters}

theorem latticeDisjointnessFormula_value (hp : parameters.Compatible p)
    {r s : BallRadius}
    (x : (standardNakanoStructure parameters p μ hp).toPrestructure.Assignment
      (disjointnessContext r s)) :
    ((latticeDisjointnessFormula parameters r s).realize
      (standardNakanoStructure parameters p μ hp).toPrestructure x : ℝ) =
      ‖|(x 0).1| ⊓ |(x 1).1|‖ / ((((r + s) + (r + s) : BallRadius) : ℕ) : ℝ) := rfl

/-- Equality of all formula values on typed names preserves signed
disjointness even when the two names have different ball radii. -/
theorem latticeDisjoint_iff_of_parameterSameType
    (hp : parameters.Compatible p) (hq : parameters.Compatible q)
    {Names : BallRadius → Type*}
    (source : ∀ r, Names r → ClosedBall (p.Space μ) r)
    (target : ∀ r, Names r → ClosedBall (q.Space ν) r)
    (hsame : ParameterInterpretationsHaveSameType
      (standardNakanoStructure parameters p μ hp).toPrestructure
      (standardNakanoStructure parameters q ν hq).toPrestructure source target)
    {r s : BallRadius} (x : Names r) (y : Names s) :
    LatticeDisjoint (source r x).1 (source s y).1 ↔
      LatticeDisjoint (target r x).1 (target s y).1 := by
  let names : Assignment (L := nakanoSignature parameters) Names (disjointnessContext r s) :=
    Fin.cons x (Fin.cons y (fun i => Fin.elim0 i))
  have heq := congrArg (fun t : TruthValue => (t : ℝ))
    (hsame (latticeDisjointnessFormula parameters r s) names)
  dsimp only at heq
  rw [latticeDisjointnessFormula_value hp, latticeDisjointnessFormula_value hq] at heq
  have hden : ((((r + s) + (r + s) : BallRadius) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast ((r + s) + (r + s)).pos.ne'
  have hnorm := (div_left_inj' hden).mp heq
  change ‖|(source r x).1| ⊓ |(source s y).1|‖ =
    ‖|(target r x).1| ⊓ |(target s y).1|‖ at hnorm
  unfold LatticeDisjoint
  exact ⟨fun h => norm_eq_zero.mp (hnorm.symm.trans (by rw [h, norm_zero])),
    fun h => norm_eq_zero.mp (hnorm.trans (by rw [h, norm_zero]))⟩

end
end ConditionalKernelsNondividing
