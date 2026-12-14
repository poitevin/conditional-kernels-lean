import GurarijBanachLattice.ContinuousLogic.BoundedUnitBallStructure

/-!
# Quantified rational formulas on the bounded unit-ball sort

This file extends the project's countable quantifier-free fragment by
supremum and infimum quantifiers over the single scaled closed-unit-ball sort.
It is the minimal sentence-and-model layer needed to state directed-union
closure without replacing continuous-logic semantics by an opaque
proposition.

The recursive quantifier pattern is adapted from
`norm_formula/lean/NormFormula/ContinuousLogic/BanachBallFormula.lean`; this
version is specialized to the existing one-sorted Banach-lattice language
and its rational connective fragment.
-/

namespace GurarijBanachLattice

noncomputable section

universe u v

namespace BoundedUnitBall

attribute [local instance] Structure.normedAddCommGroup Structure.normedSpace
  Structure.lattice Structure.realBanachLattice

/-- Rational continuous-logic formulas with `n` free unit-ball variables.
The `qf` constructor embeds the already-developed rational quantifier-free
fragment; the remaining constructors allow rational connectives to occur
outside quantifiers. -/
inductive RationalFormula : ℕ → Type
  | qf {n : ℕ} : RationalQFFormula n → RationalFormula n
  | affine₂ {n : ℕ} (bias first second : ℚ) :
      RationalFormula n → RationalFormula n → RationalFormula n
  | min {n : ℕ} : RationalFormula n → RationalFormula n →
      RationalFormula n
  | max {n : ℕ} : RationalFormula n → RationalFormula n →
      RationalFormula n
  | iSup {n : ℕ} : RationalFormula (n + 1) → RationalFormula n
  | iInf {n : ℕ} : RationalFormula (n + 1) → RationalFormula n
  deriving DecidableEq

namespace RationalFormula

/-- Evaluation of a rational formula in a concrete bounded unit-ball
structure.  A newly quantified variable is placed at the head of the finite
assignment by `Fin.cons`. -/
@[simp]
def eval {n : ℕ} (formula : RationalFormula n)
    (model : Structure.{u}) (assignment : Fin n → model.Ball) :
    TruthValue :=
  match formula with
  | .qf quantifierFree => model.evalFormula quantifierFree assignment
  | .affine₂ bias first second left right =>
      clampTruthValue
        ((bias : ℝ) + (first : ℝ) * (left.eval model assignment : ℝ) +
          (second : ℝ) * (right.eval model assignment : ℝ))
  | .min left right =>
      minTruthValue (left.eval model assignment) (right.eval model assignment)
  | .max left right =>
      maxTruthValue (left.eval model assignment) (right.eval model assignment)
  | .iSup body =>
      ⨆ point : model.Ball, body.eval model (Fin.cons point assignment)
  | .iInf body =>
      ⨅ point : model.Ball, body.eval model (Fin.cons point assignment)

/-- A surjective bounded-language embedding preserves every quantified
rational formula.  Surjectivity is used exactly in the supremum and infimum
steps to reindex the quantified unit-ball sort. -/
theorem eval_map_of_surjective
    {source : Structure.{u}} {target : Structure.{v}}
    (embedding : Embedding source target)
    (surjective : embedding.IsSurjective) {n : ℕ}
    (formula : RationalFormula n) (assignment : Fin n → source.Ball) :
    formula.eval target (fun i => embedding (assignment i)) =
      formula.eval source assignment := by
  induction formula with
  | qf quantifierFree =>
      exact embedding.evalFormula_map quantifierFree assignment
  | affine₂ bias first second left right leftInduction rightInduction =>
      simp only [eval, leftInduction, rightInduction]
  | min left right leftInduction rightInduction =>
      simp only [eval, leftInduction, rightInduction]
  | max left right leftInduction rightInduction =>
      simp only [eval, leftInduction, rightInduction]
  | @iSup n body induction =>
      simp only [eval]
      rw [← (embedding.sortMap_surjective surjective).iSup_comp
        (fun point : target.Ball =>
          body.eval target
            (Fin.cons point (fun i => embedding (assignment i))))]
      apply iSup_congr
      intro point
      rw [← embedding.map_finCons point assignment]
      exact induction
        (Fin.cons (α := fun _ => source.Ball) point assignment)
  | @iInf n body induction =>
      simp only [eval]
      rw [← (embedding.sortMap_surjective surjective).iInf_comp
        (fun point : target.Ball =>
          body.eval target
            (Fin.cons point (fun i => embedding (assignment i))))]
      apply iInf_congr
      intro point
      rw [← embedding.map_finCons point assignment]
      exact induction
        (Fin.cons (α := fun _ => source.Ball) point assignment)

/-- A sentence has no free unit-ball variables. -/
abbrev Sentence := RationalFormula 0

/-- The truth value of a sentence in a concrete structure. -/
def sentenceValue (sentence : Sentence) (model : Structure.{u}) :
    TruthValue :=
  sentence.eval model Fin.elim0

/-- Sentence values are invariant under a surjective bounded-language
embedding. -/
theorem sentenceValue_map_of_surjective
    {source : Structure.{u}} {target : Structure.{v}}
    (embedding : Embedding source target)
    (surjective : embedding.IsSurjective) (sentence : Sentence) :
    sentence.sentenceValue target = sentence.sentenceValue source := by
  unfold sentenceValue
  convert sentence.eval_map_of_surjective embedding surjective Fin.elim0

end RationalFormula

/-- A rational theory is a set of closed formulas, with zero as the
distinguished truth value. -/
abbrev Theory := Set RationalFormula.Sentence

namespace Structure

/-- Concrete model membership for a rational theory. -/
def IsModel (model : Structure.{u}) (theory : Theory) : Prop :=
  ∀ sentence ∈ theory,
    sentence.sentenceValue model = clampTruthValue 0

end Structure

namespace Embedding

/-- Model membership in every rational theory is invariant under a
surjective bounded-language embedding. -/
theorem isModel_iff_of_surjective
    {source : Structure.{u}} {target : Structure.{v}}
    (embedding : Embedding source target)
    (surjective : embedding.IsSurjective) (theory : Theory) :
    target.IsModel theory ↔ source.IsModel theory := by
  constructor
  · intro targetModel sentence sentenceMem
    rw [← sentence.sentenceValue_map_of_surjective embedding surjective]
    exact targetModel sentence sentenceMem
  · intro sourceModel sentence sentenceMem
    rw [sentence.sentenceValue_map_of_surjective embedding surjective]
    exact sourceModel sentence sentenceMem

end Embedding

/-- The universe-bounded rational theory common to all concrete real
Banach-lattice unit-ball structures. -/
def realBanachLatticeTheory : Theory :=
  {sentence | ∀ model : Structure.{u},
    sentence.sentenceValue model = clampTruthValue 0}

/-- Every concrete real Banach-lattice unit-ball structure is a model of the
common rational theory, by its semantic definition. -/
theorem Structure.isModel_realBanachLatticeTheory (model : Structure.{u}) :
    model.IsModel realBanachLatticeTheory.{u} := by
  intro sentence sentenceMem
  exact sentenceMem model

end BoundedUnitBall

end

end GurarijBanachLattice
