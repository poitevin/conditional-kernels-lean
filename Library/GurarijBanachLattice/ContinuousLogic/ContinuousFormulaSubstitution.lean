import GurarijBanachLattice.ContinuousLogic.ContinuousFormula
import GurarijBanachLattice.ContinuousLogic.Substitution

/-!
# Substitution in unrestricted quantifier-free formulas

Simultaneous substitution of bounded-language terms extends recursively from
norm atoms through arbitrary finitary continuous connectives.  The embedding
of rational quantifier-free syntax commutes with this substitution.
-/

namespace GurarijBanachLattice

noncomputable section

namespace BoundedUnitBall.ContinuousQFFormula

/-- Replace every free variable by a bounded-language term. -/
@[simp]
def substitute {n m : ℕ} (replacement : Fin n → UnitBallTerm m) :
    ContinuousQFFormula n → ContinuousQFFormula m
  | .norm term => .norm (term.substitute replacement)
  | .connective gate arguments =>
      .connective gate (fun coordinate =>
        (arguments coordinate).substitute replacement)

end BoundedUnitBall.ContinuousQFFormula

namespace RationalQFFormula

/-- Embedding rational syntax into unrestricted syntax commutes with term
substitution. -/
theorem toContinuous_substitute {n m : ℕ} (formula : RationalQFFormula n)
    (replacement : Fin n → UnitBallTerm m) :
    (formula.substitute replacement).toContinuous =
      formula.toContinuous.substitute replacement := by
  induction formula with
  | norm term => rfl
  | constant value =>
      simp only [substitute, toContinuous,
        BoundedUnitBall.ContinuousQFFormula.substitute]
      congr
      funext coordinate
      exact Fin.elim0 coordinate
  | affine₂ bias first second left right leftInduction rightInduction =>
      simp only [substitute, toContinuous,
        BoundedUnitBall.ContinuousQFFormula.substitute]
      congr
      funext coordinate
      fin_cases coordinate <;> simp [leftInduction, rightInduction]
  | min left right leftInduction rightInduction =>
      simp only [substitute, toContinuous,
        BoundedUnitBall.ContinuousQFFormula.substitute]
      congr
      funext coordinate
      fin_cases coordinate <;> simp [leftInduction, rightInduction]
  | max left right leftInduction rightInduction =>
      simp only [substitute, toContinuous,
        BoundedUnitBall.ContinuousQFFormula.substitute]
      congr
      funext coordinate
      fin_cases coordinate <;> simp [leftInduction, rightInduction]

end RationalQFFormula

end

end GurarijBanachLattice
