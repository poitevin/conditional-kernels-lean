import GurarijBanachLattice.ModelTheory.DirectedCompletion
import GurarijBanachLattice.ModelTheory.ModelCompletionCriterion
import GurarijBanachLattice.ContinuousLogic.Formula

/-!
# Semantic transport from completed unit-ball colimits to inductivity

`DirectedCompletion` constructs an actual real Banach-lattice target,
compatible lattice-linear isometries from every component, and density of
their unit-ball images.  This file interprets that cocone in the bundled
unit-ball language and records closure of rational theories under the
constructed limits.
-/

namespace GurarijBanachLattice

noncomputable section

universe u v

namespace DirectedLatticeLimit.UnitBallDirectedColimit

variable {ι : Type u} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
  (G : ι → Type v)
  [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)]
  [∀ i, Lattice (G i)] [∀ i, RealBanachLattice (G i)]
  (transition : ∀ i j, i ≤ j → LatticeLinearIsometry (G i) (G j))
  [DirectedSystem G (fun i j h => (transition i j h).toLinearIsometry)]

attribute [local instance] normedAddCommGroupCarrier normedSpaceCarrier
  latticeCarrier realBanachLatticeCarrier
attribute [local instance] BoundedUnitBall.Structure.normedAddCommGroup
  BoundedUnitBall.Structure.normedSpace BoundedUnitBall.Structure.lattice
  BoundedUnitBall.Structure.realBanachLattice

/-- The bounded-language structure carried by one stage of a directed
Banach-lattice system. -/
def stageStructure (i : ι) : BoundedUnitBall.Structure :=
  BoundedUnitBall.Structure.ofRealBanachLattice (G i)

/-- A lattice-linear transition map, viewed as an embedding of the concrete
bounded-language structures. -/
def transitionEmbedding {i j : ι} (h : i ≤ j) :
    BoundedUnitBall.Embedding (stageStructure G i) (stageStructure G j) where
  toLatticeLinearIsometry := transition i j h

/-- The target of concrete directed-colimit data, viewed as a
bounded-language structure. -/
def targetStructure (colimit : UnitBallDirectedColimit G transition) :
    BoundedUnitBall.Structure where
  Carrier := colimit.Carrier
  normedAddCommGroup := inferInstance
  normedSpace := inferInstance
  lattice := inferInstance
  realBanachLattice := inferInstance

/-- A colimit component map, viewed as an embedding of concrete
bounded-language structures. -/
def componentEmbedding (colimit : UnitBallDirectedColimit G transition)
    (i : ι) :
    BoundedUnitBall.Embedding (stageStructure G i)
      (targetStructure G transition colimit) where
  toLatticeLinearIsometry := colimit.component i

omit [IsDirectedOrder ι] [Nonempty ι]
  [DirectedSystem G
    (fun i j h => (transition i j h).toLinearIsometry)] in
/-- The bounded-language component embeddings commute with the directed
system transition embeddings. -/
theorem componentEmbedding_transition
    (colimit : UnitBallDirectedColimit G transition) {i j : ι} (h : i ≤ j)
    (point : (stageStructure G i).Ball) :
    componentEmbedding G transition colimit j
        (transitionEmbedding G transition h point) =
      componentEmbedding G transition colimit i point := by
  apply Subtype.ext
  exact colimit.commutes h point.1

omit [IsDirectedOrder ι] [Nonempty ι]
  [DirectedSystem G
    (fun i j h => (transition i j h).toLinearIsometry)] in
/-- Every colimit component embedding preserves all rational
quantifier-free formula values. -/
theorem evalFormula_componentEmbedding
    (colimit : UnitBallDirectedColimit G transition) (i : ι) {n : ℕ}
    (formula : RationalQFFormula n)
    (assignment : Fin n → (stageStructure G i).Ball) :
    (targetStructure G transition colimit).evalFormula formula
        (fun coordinate =>
          componentEmbedding G transition colimit i
            (assignment coordinate)) =
      (stageStructure G i).evalFormula formula assignment :=
  (componentEmbedding G transition colimit i).evalFormula_map formula
    assignment

omit [IsDirectedOrder ι] [Nonempty ι]
  [DirectedSystem G
    (fun i j h => (transition i j h).toLinearIsometry)] in
/-- The structure-level component embeddings retain the concrete fullness
property: their bounded-sort images are jointly dense in the target. -/
theorem dense_componentEmbeddingBalls
    (colimit : UnitBallDirectedColimit G transition)
    (point : (targetStructure G transition colimit).Ball)
    (radius : ℝ) (radiusPositive : 0 < radius) :
    ∃ (i : ι) (componentPoint : (stageStructure G i).Ball),
      dist (componentEmbedding G transition colimit i componentPoint) point <
        radius :=
  colimit.denseUnitBalls point radius radiusPositive

end DirectedLatticeLimit.UnitBallDirectedColimit

namespace BoundedUnitBall

/-- Concrete directed-union closure for a rational theory of unit-ball
structures.  Every stage must model the theory, and every data-bearing
Banach-lattice colimit cocone must model it as well. -/
def IsClosedUnderUnitBallDirectedColimits (theory : Theory) : Prop :=
  ∀ (ι : Type u) [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (G : ι → Type u)
    [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)]
    [∀ i, Lattice (G i)] [∀ i, RealBanachLattice (G i)]
    (transition : ∀ i j, i ≤ j → LatticeLinearIsometry (G i) (G j))
    [DirectedSystem G
      (fun i j h => (transition i j h).toLinearIsometry)]
    (colimit : DirectedLatticeLimit.UnitBallDirectedColimit G transition),
      (∀ i, (DirectedLatticeLimit.UnitBallDirectedColimit.stageStructure
          G i).IsModel theory) →
        (DirectedLatticeLimit.UnitBallDirectedColimit.targetStructure
          G transition colimit).IsModel theory

/-- The rational theory common to all real Banach lattices is closed under
every concrete unit-ball directed colimit.  The analytic content that its
target is again a real Banach lattice is carried by the colimit data. -/
theorem realBanachLatticeTheory_closedUnderUnitBallDirectedColimits :
    IsClosedUnderUnitBallDirectedColimits.{u}
      realBanachLatticeTheory.{u} := by
  intro ι _ _ _ G _ _ _ _ transition _ colimit _ sentence sentenceMem
  exact sentenceMem
    (DirectedLatticeLimit.UnitBallDirectedColimit.targetStructure.{u, u}
      G transition colimit)

end BoundedUnitBall

end

end GurarijBanachLattice
