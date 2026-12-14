import GurarijBanachLattice.ModelTheory.ExternalContinuousFormula
import GurarijBanachLattice.ModelTheory.ExternalSubstructureRange

/-!
# Definable and algebraic closure of unit-ball parameters

The fixed-point and compact-realization observations in Section 8
apply to arbitrary parameter sets. Agreement of ambient
lattice-linear isometries is a closed Banach sublattice condition.
-/

namespace GurarijBanachLattice

noncomputable section

universe u v

namespace LatticeLinearIsometry

variable {E : Type u} {F : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [RealBanachLattice E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]

/-- Two lattice-linear isometries agreeing on a set agree on its
closed generated Banach sublattice. -/
theorem eqOn_generated {points : Set E} {f g : LatticeLinearIsometry E F}
    (agrees : Set.EqOn f g points) :
    Set.EqOn f g (ClosedBanachSublattice.generated points : Set E) := by
  let equalizer : ClosedBanachSublattice E := {
    toClosedSubmodule := {
      toSubmodule := {
        carrier := {x | f x = g x}
        zero_mem' := f.map_zero.trans g.map_zero.symm
        add_mem' := by
          intro x y hx hy
          change f (x + y) = g (x + y)
          rw [f.map_add, g.map_add, show f x = g x from hx, show f y = g y from hy]
        smul_mem' := by
          intro c x hx
          change f (c • x) = g (c • x)
          rw [f.map_smul, g.map_smul, show f x = g x from hx] }
      isClosed' := isClosed_eq f.toLinearIsometry.continuous g.toLinearIsometry.continuous }
    latticeAbs_mem' := by
      intro x hx
      change f |x| = g |x|
      rw [f.map_latticeAbs, g.map_latticeAbs, show f x = g x from hx] }
  intro x hx
  exact ClosedBanachSublattice.generated_minimal equalizer agrees hx

end LatticeLinearIsometry

namespace BoundedUnitBall.ExternalStructure

attribute [local instance] metricSpace Structure.normedAddCommGroup Structure.normedSpace
  Structure.lattice Structure.realBanachLattice

/-- Two elements have the same complete one-type over a parameter set
if all formulas agree on them with every finite tuple of parameters. -/
def SameCompleteTypeOver (model : ExternalStructure.{u}) (A : Set model.Carrier)
    (x y : model.Carrier) : Prop :=
  ∀ {n : ℕ} (a : Fin n → A) (formula : ContinuousFormula (n + 1)),
    model.evalContinuousFormula formula (Fin.snoc (fun i => (a i).1) x) =
      model.evalContinuousFormula formula (Fin.snoc (fun i => (a i).1) y)

/-- The realizations in the ambient model of one complete type over
the given parameter set. -/
def realizationsOver (model : ExternalStructure.{u}) (A : Set model.Carrier)
    (x : model.Carrier) : Set model.Carrier :=
  {y | model.SameCompleteTypeOver A x y}

/-- The pointwise fixed set of the automorphisms fixing the parameters. -/
def definableClosure (model : ExternalStructure.{u}) (A : Set model.Carrier) :
    Set model.Carrier :=
  {x | ∀ e : Isomorphism model model, Set.EqOn e.toEquiv id A → e.toEquiv x = x}

/-- The points whose complete types over the parameters have compact
realization sets in the ambient model. -/
def algebraicClosure (model : ExternalStructure.{u}) (A : Set model.Carrier) :
    Set model.Carrier :=
  {x | IsCompact (model.realizationsOver A x)}

/-- The part of homogeneity over a parameter set needed to compare
definable closure and one-type realization sets. -/
def IsOneTypeHomogeneousOver (model : ExternalStructure.{u}) (A : Set model.Carrier) : Prop :=
  ∀ {x y}, model.SameCompleteTypeOver A x y →
    ∃ e : Isomorphism model model, Set.EqOn e.toEquiv id A ∧ e.toEquiv x = y

/-- Every automorphism fixing the parameters preserves complete types
over them. -/
theorem sameCompleteTypeOver_apply_of_fixes {model : ExternalStructure.{u}}
    {A : Set model.Carrier} {e : Isomorphism model model}
    (fixes : Set.EqOn e.toEquiv id A) (x : model.Carrier) :
    model.SameCompleteTypeOver A x (e.toEquiv x) := by
  intro n a formula
  have mappedAssignment :
      (fun i => e.toEquiv (Fin.snoc (α := fun _ => model.Carrier) (fun j => (a j).1) x i)) =
        Fin.snoc (fun j => (a j).1) (e.toEquiv x) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]
    · simpa only [Fin.snoc_castSucc] using fixes (a j).2
  have same := e.evalContinuousFormula_map formula (Fin.snoc (fun j => (a j).1) x)
  rw [mappedAssignment] at same
  exact same.symm

/-- In the homogeneous setting, being fixed by all parameter-fixing
automorphisms is equivalent to unique realization of the type. -/
theorem mem_definableClosure_iff_realizationsOver_eq_singleton
    {model : ExternalStructure.{u}} {A : Set model.Carrier}
    (homogeneous : model.IsOneTypeHomogeneousOver A) (x : model.Carrier) :
    x ∈ model.definableClosure A ↔ model.realizationsOver A x = {x} := by
  constructor
  · intro fixed
    apply Set.Subset.antisymm
    · intro y same
      obtain ⟨e, fixes, moves⟩ := homogeneous same
      exact Set.mem_singleton_iff.mpr (moves.symm.trans (fixed e fixes))
    · rintro y rfl
      intro n a formula
      rfl
  · intro unique e fixes
    have member : e.toEquiv x ∈ model.realizationsOver A x := sameCompleteTypeOver_apply_of_fixes fixes x
    rwa [unique, Set.mem_singleton_iff] at member

/-- The definable closure is contained in the algebraic closure when
complete one-types are homogeneous over the parameters. -/
theorem definableClosure_subset_algebraicClosure {model : ExternalStructure.{u}}
    {A : Set model.Carrier} (homogeneous : model.IsOneTypeHomogeneousOver A) :
    model.definableClosure A ⊆ model.algebraicClosure A := by
  intro x fixed
  change IsCompact (model.realizationsOver A x)
  rw [(mem_definableClosure_iff_realizationsOver_eq_singleton homogeneous x).mp fixed]
  exact isCompact_singleton

/-- Any unit-ball point of the closed sublattice generated by the
parameters belongs to their definable closure. -/
theorem generatedUnitBall_subset_definableClosure (B : Structure.{u}) (A : Set B.Ball) :
    {x : B.Ball | x.1 ∈ ClosedBanachSublattice.generated (Subtype.val '' A)} ⊆
      (ofBundled B).definableClosure A := by
  intro x generated e fixes
  let embedding := Embedding.ofIsomorphism e
  obtain ⟨extension, extendsEmbedding⟩ :=
    Embedding.exists_latticeLinearIsometry_ofBundled (E := B.Carrier) (F := B.Carrier) embedding
  have agrees : Set.EqOn extension LatticeLinearIsometry.id (Subtype.val '' A) := by
    rintro _ ⟨a, ha, rfl⟩
    exact congrArg Subtype.val ((extendsEmbedding a).trans (fixes ha))
  have fixed := LatticeLinearIsometry.eqOn_generated agrees generated
  exact (extendsEmbedding x).symm.trans (Subtype.ext fixed)

/-- The generated unit ball also lies in algebraic closure in a model
homogeneous over the parameters. -/
theorem generatedUnitBall_subset_algebraicClosure (B : Structure.{u}) (A : Set B.Ball)
    (homogeneous : (ofBundled B).IsOneTypeHomogeneousOver A) :
    {x : B.Ball | x.1 ∈ ClosedBanachSublattice.generated (Subtype.val '' A)} ⊆
      (ofBundled B).algebraicClosure A :=
  (generatedUnitBall_subset_definableClosure B A).trans
    (definableClosure_subset_algebraicClosure homogeneous)

end BoundedUnitBall.ExternalStructure

end

end GurarijBanachLattice
