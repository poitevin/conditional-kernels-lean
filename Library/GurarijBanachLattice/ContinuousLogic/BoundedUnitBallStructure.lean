import GurarijBanachLattice.ContinuousLogic.QuantifierFreeContinuity

/-!
# Concrete structures for the bounded Banach-lattice language

This file bundles the interpretation of the existing one-sorted rational
language on the scaled closed unit ball of a real Banach lattice.  Its
embeddings are exactly lattice-linear isometries, restricted to the bounded
sort.  Term and quantifier-free formula evaluation are natural under every
such embedding.

This is a structure-and-embedding layer, not yet a full continuous-logic
model theory: quantified formulas, theories, and elementary embeddings are
not defined here.
-/

namespace GurarijBanachLattice

noncomputable section

universe u v w

namespace BoundedUnitBall

/-- A concrete interpretation of the bounded Banach-lattice language.  Its
single sort is the scaled closed unit ball of `Carrier`; all function and
predicate interpretations are the ones already used by `UnitBallTerm` and
`RationalQFFormula`. -/
structure Structure where
  Carrier : Type u
  [normedAddCommGroup : NormedAddCommGroup Carrier]
  [normedSpace : NormedSpace ℝ Carrier]
  [lattice : Lattice Carrier]
  [realBanachLattice : RealBanachLattice Carrier]

namespace Structure

attribute [local instance] normedAddCommGroup normedSpace lattice
  realBanachLattice

/-- The unique bounded sort of a concrete structure. -/
abbrev Ball (model : Structure.{u}) := ClosedUnitBall model.Carrier

/-- Bundle a specified real Banach lattice as a bounded-language structure. -/
def ofRealBanachLattice (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [RealBanachLattice E] : Structure.{u} where
  Carrier := E
  normedAddCommGroup := inferInstance
  normedSpace := inferInstance
  lattice := inferInstance
  realBanachLattice := inferInstance

/-- Interpret a genuine bounded-language term in a concrete structure. -/
def evalTerm (model : Structure.{u}) {n : ℕ}
    (term : UnitBallTerm n) (assignment : Fin n → model.Ball) :
    model.Ball :=
  term.eval assignment

/-- Interpret a rational quantifier-free formula in a concrete structure. -/
def evalFormula (model : Structure.{u}) {n : ℕ}
    (formula : RationalQFFormula n) (assignment : Fin n → model.Ball) :
    TruthValue :=
  formula.eval assignment

/-- The complete rational quantifier-free evaluation profile of an
assignment. -/
def qfProfile (model : Structure.{u}) {n : ℕ}
    (assignment : Fin n → model.Ball) :
    RationalQFFormula n → TruthValue :=
  fun formula => model.evalFormula formula assignment

/-- Zero-set satisfaction for the rational quantifier-free fragment.  The
explicit name records that this is not yet satisfaction for quantified
continuous-logic sentences. -/
def SatisfiesQFZero (model : Structure.{u}) {n : ℕ}
    (assignment : Fin n → model.Ball) (formula : RationalQFFormula n) :
    Prop :=
  model.evalFormula formula assignment = clampTruthValue 0

end Structure

attribute [local instance] Structure.normedAddCommGroup Structure.normedSpace
  Structure.lattice Structure.realBanachLattice

/-- An embedding of concrete bounded-language structures.  On ambient
Banach lattices it is exactly a lattice-linear isometry; its map on the
bounded sort is obtained by restriction. -/
structure Embedding (source : Structure.{u}) (target : Structure.{v}) where
  toLatticeLinearIsometry :
    LatticeLinearIsometry source.Carrier target.Carrier

namespace Embedding

variable {source : Structure.{u}} {middle : Structure.{v}}
  {target : Structure.{w}}

/-- The induced map on the unique bounded sort. -/
def sortMap (embedding : Embedding source target) :
    source.Ball → target.Ball :=
  embedding.toLatticeLinearIsometry.unitBallMap

/-- Surjectivity of a structure embedding on its ambient Banach-lattice
carriers. -/
def IsSurjective (embedding : Embedding source target) : Prop :=
  Function.Surjective embedding.toLatticeLinearIsometry

instance : CoeFun (Embedding source target)
    (fun _ => source.Ball → target.Ball) where
  coe := sortMap

/-- Identity bounded-language embedding. -/
def id (model : Structure.{u}) : Embedding model model where
  toLatticeLinearIsometry := LatticeLinearIsometry.id

/-- Composition of bounded-language embeddings. -/
def comp (second : Embedding middle target)
    (first : Embedding source middle) : Embedding source target where
  toLatticeLinearIsometry :=
    LatticeLinearIsometry.comp second.toLatticeLinearIsometry
      first.toLatticeLinearIsometry

@[simp]
theorem id_apply (model : Structure.{u}) (point : model.Ball) :
    id model point = point := by
  apply Subtype.ext
  rfl

@[simp]
theorem comp_apply (second : Embedding middle target)
    (first : Embedding source middle) (point : source.Ball) :
    comp second first point = second (first point) := by
  apply Subtype.ext
  rfl

/-- An ambiently surjective structure embedding is also surjective on the
scaled closed unit-ball sort. -/
theorem sortMap_surjective (embedding : Embedding source target)
    (surjective : embedding.IsSurjective) :
    Function.Surjective embedding := by
  intro targetPoint
  obtain ⟨sourcePoint, sourcePoint_map⟩ := surjective targetPoint.1
  have sourcePoint_unit : ‖sourcePoint‖ ≤ 1 := by
    rw [← embedding.toLatticeLinearIsometry.norm_map sourcePoint,
      sourcePoint_map]
    exact targetPoint.2
  refine ⟨⟨sourcePoint, sourcePoint_unit⟩, ?_⟩
  apply Subtype.ext
  exact sourcePoint_map

/-- Mapping a finite assignment extended by one head variable is the same as
extending the mapped assignment by the mapped head. -/
theorem map_finCons (embedding : Embedding source target) {n : ℕ}
    (point : source.Ball) (assignment : Fin n → source.Ball) :
    (fun i : Fin (n + 1) => embedding
      (Fin.cons (α := fun _ => source.Ball) point assignment i)) =
      Fin.cons (α := fun _ => target.Ball) (embedding point)
        (fun i => embedding (assignment i)) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

/-- Every structure embedding commutes with every bounded-language term. -/
theorem evalTerm_map (embedding : Embedding source target) {n : ℕ}
    (term : UnitBallTerm n) (assignment : Fin n → source.Ball) :
    embedding (source.evalTerm term assignment) =
      target.evalTerm term (fun i => embedding (assignment i)) :=
  term.eval_map embedding.toLatticeLinearIsometry assignment

/-- Every structure embedding preserves the exact truth value of every
rational quantifier-free formula. -/
theorem evalFormula_map (embedding : Embedding source target) {n : ℕ}
    (formula : RationalQFFormula n)
    (assignment : Fin n → source.Ball) :
    target.evalFormula formula (fun i => embedding (assignment i)) =
      source.evalFormula formula assignment :=
  formula.eval_map embedding.toLatticeLinearIsometry assignment

/-- Every structure embedding preserves the complete rational
quantifier-free profile of a finite assignment. -/
theorem qfProfile_map (embedding : Embedding source target) {n : ℕ}
    (assignment : Fin n → source.Ball) :
    target.qfProfile (fun i => embedding (assignment i)) =
      source.qfProfile assignment := by
  funext formula
  exact embedding.evalFormula_map formula assignment

/-- In particular, quantifier-free zero-set satisfaction is preserved and
reflected by every bounded-language embedding. -/
theorem satisfiesQFZero_map_iff
    (embedding : Embedding source target) {n : ℕ}
    (formula : RationalQFFormula n)
    (assignment : Fin n → source.Ball) :
    target.SatisfiesQFZero (fun i => embedding (assignment i)) formula ↔
      source.SatisfiesQFZero assignment formula := by
  rw [Structure.SatisfiesQFZero, Structure.SatisfiesQFZero,
    embedding.evalFormula_map]

end Embedding

end BoundedUnitBall

end

end GurarijBanachLattice
