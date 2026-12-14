import GurarijBanachLattice.Foundations.LatticeEmbedding

/-!
# Exact lattice amalgamation

The concrete construction in `CofinalExactAmalgamation` supplies this input.
-/

namespace GurarijBanachLattice

noncomputable section

universe u v w

namespace ModelCompletionCriterion

/-- An exact amalgam of a span of lattice-linear isometries.  The target is
an honest real Banach lattice, the two comparison maps are lattice-linear
isometries, and the original span commutes pointwise. -/
structure ExactLatticeAmalgam
    {A : Type u} {B : Type v} {C : Type w}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [Lattice A]
    [RealBanachLattice A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [Lattice B]
    [RealBanachLattice B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [Lattice C]
    [RealBanachLattice C]
    (intoLeft : LatticeLinearIsometry A B)
    (intoRight : LatticeLinearIsometry A C) where
  /-- The carrier of the amalgam. -/
  D : Type (max u (max v w))
  [normedAddCommGroupD : NormedAddCommGroup D]
  [normedSpaceD : NormedSpace ℝ D]
  [latticeD : Lattice D]
  [realBanachLatticeD : RealBanachLattice D]
  /-- The exact embedding of the left-hand extension into the amalgam. -/
  fromLeft : LatticeLinearIsometry B D
  /-- The exact embedding of the right-hand extension into the amalgam. -/
  fromRight : LatticeLinearIsometry C D
  /-- The comparison maps agree on the common base. -/
  commutes : ∀ point : A,
    fromLeft (intoLeft point) = fromRight (intoRight point)

/-- Exact amalgamation for every span of real Banach lattices in the stated
universes.  This is the concrete category-level property supplied by Tursi's
theorem, before translating bounded-language substructures to the closed
Banach sublattices that they generate. -/
def HasExactLatticeAmalgamation : Prop :=
  ∀ {A : Type u} {B : Type v} {C : Type w}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [Lattice A]
    [RealBanachLattice A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [Lattice B]
    [RealBanachLattice B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [Lattice C]
    [RealBanachLattice C]
    (intoLeft : LatticeLinearIsometry A B)
    (intoRight : LatticeLinearIsometry A C),
      Nonempty (ExactLatticeAmalgam.{u, v, w} intoLeft intoRight)

/-- The interface for Tursi's arbitrary-density amalgamation theorem. -/
structure TursiExactAmalgamationInput : Prop where
  exactAmalgamation : HasExactLatticeAmalgamation.{u, v, w}

end ModelCompletionCriterion

end

end GurarijBanachLattice
