import GurarijBanachLattice.ContinuousLogic.ContinuousFormulaSubstitution
import GurarijBanachLattice.ContinuousLogic.ContinuousFormula
import GurarijBanachLattice.ModelTheory.ExternalHullEmbedding

/-!
# External semantics for arbitrary continuous formulas

The unrestricted one-sorted syntax is evaluated directly on
`ExternalStructure`, without choosing an ambient Banach lattice.  External
embeddings preserve every quantifier-free value, and external isomorphisms
preserve arbitrary quantified formulas.  The earlier rational syntax embeds
semantics-preservingly into this fragment.
-/

namespace GurarijBanachLattice

noncomputable section

universe u v

namespace BoundedUnitBall.ExternalStructure

attribute [local instance] metricSpace completeSpace

/-- Carrier-independent evaluation of an unrestricted continuous
quantifier-free formula. -/
@[simp]
def evalContinuousQF (model : ExternalStructure.{u}) {n : ℕ}
    (formula : ContinuousQFFormula n)
    (assignment : Fin n → model.Carrier) : TruthValue :=
  match formula with
  | .norm term => model.normPredicate (model.evalTerm term assignment)
  | .connective gate arguments =>
      gate fun coordinate =>
        model.evalContinuousQF (arguments coordinate) assignment

/-- Carrier-independent evaluation of an unrestricted continuous formula.
A newly quantified variable is placed at the head of the assignment. -/
@[simp]
def evalContinuousFormula (model : ExternalStructure.{u}) {n : ℕ}
    (formula : ContinuousFormula n)
    (assignment : Fin n → model.Carrier) : TruthValue :=
  match formula with
  | .qf quantifierFree =>
      model.evalContinuousQF quantifierFree assignment
  | .connective gate arguments =>
      gate fun coordinate =>
        model.evalContinuousFormula (arguments coordinate) assignment
  | .iSup body =>
      ⨆ point : model.Carrier,
        model.evalContinuousFormula body (Fin.cons point assignment)
  | .iInf body =>
      ⨅ point : model.Carrier,
        model.evalContinuousFormula body (Fin.cons point assignment)

/-- The value of an unrestricted continuous sentence. -/
def continuousSentenceValue (model : ExternalStructure.{u})
    (sentence : ContinuousFormula.Sentence) : TruthValue :=
  model.evalContinuousFormula sentence Fin.elim0

/-- Zero-set satisfaction for an unrestricted continuous theory. -/
def IsContinuousModel (model : ExternalStructure.{u})
    (theory : ContinuousTheory) : Prop :=
  ∀ sentence ∈ theory,
    model.continuousSentenceValue sentence = clampTruthValue 0

/-- Translating a rational quantifier-free formula into unrestricted syntax
does not change its external value. -/
theorem evalContinuousQF_toContinuous (model : ExternalStructure.{u})
    {n : ℕ} (formula : RationalQFFormula n)
    (assignment : Fin n → model.Carrier) :
    model.evalContinuousQF formula.toContinuous assignment =
      model.evalQF formula assignment := by
  induction formula with
  | norm term => rfl
  | constant value => rfl
  | affine₂ bias first second left right leftInduction rightInduction =>
      simp only [RationalQFFormula.toContinuous, evalContinuousQF,
        ContinuousConnective.rationalClippedAffine₂,
        Matrix.cons_val_zero, Matrix.cons_val_one, evalQF]
      rw [leftInduction, rightInduction]
  | min left right leftInduction rightInduction =>
      simp only [RationalQFFormula.toContinuous, evalContinuousQF,
        ContinuousConnective.min, Matrix.cons_val_zero,
        Matrix.cons_val_one, evalQF]
      rw [leftInduction, rightInduction]
  | max left right leftInduction rightInduction =>
      simp only [RationalQFFormula.toContinuous, evalContinuousQF,
        ContinuousConnective.max, Matrix.cons_val_zero,
        Matrix.cons_val_one, evalQF]
      rw [leftInduction, rightInduction]

/-- Translating a quantified rational formula into unrestricted syntax does
not change its external value. -/
theorem evalContinuousFormula_toContinuous
    (model : ExternalStructure.{u}) {n : ℕ}
    (formula : RationalFormula n)
    (assignment : Fin n → model.Carrier) :
    model.evalContinuousFormula formula.toContinuous assignment =
      model.evalFormula formula assignment := by
  induction formula with
  | qf quantifierFree =>
      exact model.evalContinuousQF_toContinuous quantifierFree assignment
  | affine₂ bias first second left right leftInduction rightInduction =>
      simp only [RationalFormula.toContinuous, evalContinuousFormula,
        ContinuousConnective.rationalClippedAffine₂,
        Matrix.cons_val_zero, Matrix.cons_val_one, evalFormula]
      rw [leftInduction, rightInduction]
  | min left right leftInduction rightInduction =>
      simp only [RationalFormula.toContinuous, evalContinuousFormula,
        ContinuousConnective.min, Matrix.cons_val_zero,
        Matrix.cons_val_one,
        evalFormula]
      rw [leftInduction, rightInduction]
  | max left right leftInduction rightInduction =>
      simp only [RationalFormula.toContinuous, evalContinuousFormula,
        ContinuousConnective.max, Matrix.cons_val_zero,
        Matrix.cons_val_one,
        evalFormula]
      rw [leftInduction, rightInduction]
  | iSup body induction =>
      simp only [RationalFormula.toContinuous, evalContinuousFormula,
        evalFormula]
      apply iSup_congr
      intro point
      exact induction (Fin.cons point assignment)
  | iInf body induction =>
      simp only [RationalFormula.toContinuous, evalContinuousFormula,
        evalFormula]
      apply iInf_congr
      intro point
      exact induction (Fin.cons point assignment)

/-- An external structure models the translated continuous theory exactly
when it models the original rational theory. -/
theorem isContinuousModel_rationalTheoryToContinuous_iff
    (model : ExternalStructure.{u}) (theory : Theory) :
    model.IsContinuousModel (rationalTheoryToContinuous theory) ↔
      model.IsModel theory := by
  constructor
  · intro continuousModel sentence sentenceMem
    have translated := continuousModel sentence.toContinuous
      ⟨sentence, sentenceMem, rfl⟩
    unfold continuousSentenceValue at translated
    rw [model.evalContinuousFormula_toContinuous] at translated
    exact translated
  · intro rationalModel continuousSentence sentenceMem
    obtain ⟨rationalSentence, rationalSentenceMem, rfl⟩ := sentenceMem
    unfold continuousSentenceValue
    rw [model.evalContinuousFormula_toContinuous]
    exact rationalModel rationalSentence rationalSentenceMem

/-- The unrestricted continuous theory common to all concrete real
Banach-lattice unit-ball structures in the chosen universe. -/
def realBanachLatticeContinuousTheory : ContinuousTheory :=
  {sentence | ∀ model : Structure.{u},
    (ExternalStructure.ofBundled model).continuousSentenceValue sentence =
      clampTruthValue 0}

/-- Every concrete real Banach-lattice unit ball models the common
unrestricted continuous theory by its semantic definition. -/
theorem isContinuousModel_realBanachLatticeContinuousTheory
    (model : Structure.{u}) :
    (ExternalStructure.ofBundled model).IsContinuousModel
      realBanachLatticeContinuousTheory.{u} := by
  intro sentence sentenceMem
  exact sentenceMem model

/-- The translation of every rational sentence true in all concrete real
Banach lattices belongs to their unrestricted continuous theory. -/
theorem rationalTheoryToContinuous_realBanachLatticeTheory_subset :
    rationalTheoryToContinuous
        BoundedUnitBall.realBanachLatticeTheory.{u} ⊆
      realBanachLatticeContinuousTheory.{u} := by
  intro continuousSentence sentenceMem
  obtain ⟨rationalSentence, rationalSentenceMem, rfl⟩ := sentenceMem
  intro model
  unfold continuousSentenceValue
  rw [ExternalStructure.evalContinuousFormula_toContinuous,
    ExternalStructure.evalFormula_ofBundled]
  exact rationalSentenceMem model

namespace Embedding

variable {source : ExternalStructure.{u}} {target : ExternalStructure.{v}}

/-- Every external embedding preserves arbitrary continuous
quantifier-free formula values. -/
theorem evalContinuousQF_map (embedding : Embedding source target) {n : ℕ}
    (formula : ContinuousQFFormula n)
    (assignment : Fin n → source.Carrier) :
    target.evalContinuousQF formula
        (fun coordinate => embedding (assignment coordinate)) =
      source.evalContinuousQF formula assignment := by
  induction formula with
  | norm term =>
      simp only [evalContinuousQF]
      rw [← embedding.evalTerm_map, embedding.map_normPredicate]
  | @connective arity gate arguments induction =>
      simp only [evalContinuousQF]
      apply congrArg gate
      funext coordinate
      exact induction coordinate

end Embedding

namespace Isomorphism

variable {source : ExternalStructure.{u}} {target : ExternalStructure.{v}}

/-- External isomorphisms preserve arbitrary continuous quantifier-free
formula values. -/
theorem evalContinuousQF_map (isomorphism : Isomorphism source target)
    {n : ℕ} (formula : ContinuousQFFormula n)
    (assignment : Fin n → source.Carrier) :
    target.evalContinuousQF formula
        (fun coordinate => isomorphism.toEquiv (assignment coordinate)) =
      source.evalContinuousQF formula assignment := by
  exact (Embedding.ofIsomorphism isomorphism).evalContinuousQF_map
    formula assignment

/-- External isomorphisms preserve every unrestricted quantified continuous
formula. -/
theorem evalContinuousFormula_map
    (isomorphism : Isomorphism source target) {n : ℕ}
    (formula : ContinuousFormula n)
    (assignment : Fin n → source.Carrier) :
    target.evalContinuousFormula formula
        (fun coordinate => isomorphism.toEquiv (assignment coordinate)) =
      source.evalContinuousFormula formula assignment := by
  induction formula with
  | qf quantifierFree =>
      exact isomorphism.evalContinuousQF_map quantifierFree assignment
  | @connective n arity gate arguments induction =>
      simp only [evalContinuousFormula]
      apply congrArg gate
      funext coordinate
      exact induction coordinate assignment
  | iSup body induction =>
      simp only [evalContinuousFormula]
      rw [← isomorphism.toEquiv.surjective.iSup_comp
        (fun point : target.Carrier => target.evalContinuousFormula body
          (Fin.cons point
            (fun coordinate => isomorphism.toEquiv
              (assignment coordinate))))]
      apply iSup_congr
      intro point
      change target.evalContinuousFormula body _ =
        source.evalContinuousFormula body _
      have map_cons :
          (Fin.cons (α := fun _ => target.Carrier)
            (isomorphism.toEquiv point)
              (fun coordinate => isomorphism.toEquiv
                (assignment coordinate))) =
            (fun coordinate : Fin (_ + 1) => isomorphism.toEquiv
              (Fin.cons (α := fun _ => source.Carrier) point assignment
                coordinate)) := by
        funext coordinate
        exact Fin.cases rfl (fun _ => rfl) coordinate
      rw [map_cons]
      exact induction (Fin.cons point assignment)
  | iInf body induction =>
      simp only [evalContinuousFormula]
      rw [← isomorphism.toEquiv.surjective.iInf_comp
        (fun point : target.Carrier => target.evalContinuousFormula body
          (Fin.cons point
            (fun coordinate => isomorphism.toEquiv
              (assignment coordinate))))]
      apply iInf_congr
      intro point
      change target.evalContinuousFormula body _ =
        source.evalContinuousFormula body _
      have map_cons :
          (Fin.cons (α := fun _ => target.Carrier)
            (isomorphism.toEquiv point)
              (fun coordinate => isomorphism.toEquiv
                (assignment coordinate))) =
            (fun coordinate : Fin (_ + 1) => isomorphism.toEquiv
              (Fin.cons (α := fun _ => source.Carrier) point assignment
                coordinate)) := by
        funext coordinate
        exact Fin.cases rfl (fun _ => rfl) coordinate
      rw [map_cons]
      exact induction (Fin.cons point assignment)

/-- Unrestricted continuous sentence values are invariant under external
structure isomorphism. -/
theorem continuousSentenceValue_eq
    (isomorphism : Isomorphism source target)
    (sentence : ContinuousFormula.Sentence) :
    target.continuousSentenceValue sentence =
      source.continuousSentenceValue sentence := by
  unfold continuousSentenceValue
  convert isomorphism.evalContinuousFormula_map sentence Fin.elim0

/-- Model membership in every unrestricted continuous theory is invariant
under external structure isomorphism. -/
theorem isContinuousModel_iff
    (isomorphism : Isomorphism source target)
    (theory : ContinuousTheory) :
    target.IsContinuousModel theory ↔ source.IsContinuousModel theory := by
  constructor
  · intro targetModel sentence sentenceMem
    rw [← isomorphism.continuousSentenceValue_eq sentence]
    exact targetModel sentence sentenceMem
  · intro sourceModel sentence sentenceMem
    rw [isomorphism.continuousSentenceValue_eq sentence]
    exact sourceModel sentence sentenceMem

end Isomorphism

end BoundedUnitBall.ExternalStructure

end

end GurarijBanachLattice
