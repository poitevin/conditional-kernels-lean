import GurarijBanachLattice.ContinuousLogic.Formula
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Formulas with arbitrary continuous connectives

This file extends the countable rational fragment to the usual finitary
continuous-logic syntax.  A connective is an arbitrary continuous map between
finite truth-value cubes.  Quantifier-free formulas apply such connectives to
atomic norm formulas, while full formulas also include supremum and infimum
quantifiers over the single bounded sort.

The connective packaging and the rational clipped-affine, minimum, and
maximum gates are adapted from
`norm_formula/lean/NormFormula/ContinuousLogic/Basic.lean` and
`CountableSyntax.lean`.
-/

namespace GurarijBanachLattice

noncomputable section

open scoped Topology

/-- A finitary continuous connective on bounded truth values. -/
structure ContinuousConnective (arity : ℕ) where
  toFun : (Fin arity → TruthValue) → TruthValue
  continuous_toFun : Continuous toFun

namespace ContinuousConnective

instance {arity : ℕ} : CoeFun (ContinuousConnective arity)
    (fun _ => (Fin arity → TruthValue) → TruthValue) where
  coe := toFun

/-- Every finitary continuous connective is uniformly continuous because
its finite truth-value cube is compact. -/
theorem uniformContinuous {arity : ℕ}
    (connective : ContinuousConnective arity) :
    UniformContinuous connective :=
  CompactSpace.uniformContinuous_of_continuous connective.continuous_toFun

/-- Clamping a real value into the truth interval is continuous. -/
theorem continuous_clampTruthValue : Continuous clampTruthValue := by
  apply Continuous.subtype_mk
  exact continuous_const.max (continuous_const.min continuous_id)

/-- A rational truth constant as a nullary continuous connective. -/
def rationalConstant (value : ℚ) : ContinuousConnective 0 where
  toFun := fun _ => clampTruthValue value
  continuous_toFun := continuous_const

/-- A rational affine binary gate, clipped back into the truth interval. -/
def rationalClippedAffine₂ (bias first second : ℚ) :
    ContinuousConnective 2 where
  toFun := fun values => clampTruthValue
    ((bias : ℝ) + (first : ℝ) * (values 0 : ℝ) +
      (second : ℝ) * (values 1 : ℝ))
  continuous_toFun := by
    have hzero : Continuous fun values : Fin 2 → TruthValue =>
        (values 0 : ℝ) :=
      continuous_subtype_val.comp (continuous_apply 0)
    have hone : Continuous fun values : Fin 2 → TruthValue =>
        (values 1 : ℝ) :=
      continuous_subtype_val.comp (continuous_apply 1)
    exact continuous_clampTruthValue.comp
      ((continuous_const.add (continuous_const.mul hzero)).add
        (continuous_const.mul hone))

/-- Binary minimum as a continuous connective. -/
def min : ContinuousConnective 2 where
  toFun := fun values => minTruthValue (values 0) (values 1)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact
      (continuous_subtype_val.comp (continuous_apply 0)).min
        (continuous_subtype_val.comp (continuous_apply 1))

/-- Binary maximum as a continuous connective. -/
def max : ContinuousConnective 2 where
  toFun := fun values => maxTruthValue (values 0) (values 1)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact
      (continuous_subtype_val.comp (continuous_apply 0)).max
        (continuous_subtype_val.comp (continuous_apply 1))

end ContinuousConnective

namespace BoundedUnitBall

/-- Quantifier-free formulas with arbitrary finitary continuous connectives
over the bounded Banach-lattice language. -/
inductive ContinuousQFFormula (n : ℕ) where
  | norm (term : UnitBallTerm n)
  | connective {arity : ℕ} (gate : ContinuousConnective arity)
      (arguments : Fin arity → ContinuousQFFormula n)

/-- Full one-sorted formulas with arbitrary finitary continuous connectives
and supremum and infimum quantifiers. -/
inductive ContinuousFormula : ℕ → Type
  | qf {n : ℕ} : ContinuousQFFormula n → ContinuousFormula n
  | connective {n arity : ℕ} (gate : ContinuousConnective arity)
      (arguments : Fin arity → ContinuousFormula n) : ContinuousFormula n
  | iSup {n : ℕ} : ContinuousFormula (n + 1) → ContinuousFormula n
  | iInf {n : ℕ} : ContinuousFormula (n + 1) → ContinuousFormula n

namespace ContinuousFormula

/-- A closed formula in the unrestricted continuous fragment. -/
abbrev Sentence := ContinuousFormula 0

end ContinuousFormula

/-- A continuous theory is a set of closed unrestricted formulas, with zero
as the distinguished truth value in its semantics. -/
abbrev ContinuousTheory := Set ContinuousFormula.Sentence

end BoundedUnitBall

namespace RationalQFFormula

/-- Embed the countable rational quantifier-free syntax into the unrestricted
continuous quantifier-free syntax. -/
def toContinuous {n : ℕ} :
    RationalQFFormula n → BoundedUnitBall.ContinuousQFFormula n
  | .norm term => .norm term
  | .constant value =>
      .connective (ContinuousConnective.rationalConstant value) Fin.elim0
  | .affine₂ bias first second left right =>
      .connective (ContinuousConnective.rationalClippedAffine₂
        bias first second) ![left.toContinuous, right.toContinuous]
  | .min left right =>
      .connective ContinuousConnective.min
        ![left.toContinuous, right.toContinuous]
  | .max left right =>
      .connective ContinuousConnective.max
        ![left.toContinuous, right.toContinuous]

end RationalQFFormula

namespace BoundedUnitBall.RationalFormula

/-- Embed quantified rational formulas into the unrestricted continuous
formula syntax. -/
def toContinuous {n : ℕ} :
    RationalFormula n → ContinuousFormula n
  | .qf formula => .qf formula.toContinuous
  | .affine₂ bias first second left right =>
      .connective (ContinuousConnective.rationalClippedAffine₂
        bias first second) ![left.toContinuous, right.toContinuous]
  | .min left right =>
      .connective ContinuousConnective.min
        ![left.toContinuous, right.toContinuous]
  | .max left right =>
      .connective ContinuousConnective.max
        ![left.toContinuous, right.toContinuous]
  | .iSup body => .iSup body.toContinuous
  | .iInf body => .iInf body.toContinuous

end BoundedUnitBall.RationalFormula

namespace BoundedUnitBall

/-- Embed a rational theory into the unrestricted continuous syntax by
taking the direct image of its sentences. -/
def rationalTheoryToContinuous (theory : Theory) : ContinuousTheory :=
  {continuousSentence | ∃ rationalSentence ∈ theory,
    rationalSentence.toContinuous = continuousSentence}

end BoundedUnitBall

end

end GurarijBanachLattice
