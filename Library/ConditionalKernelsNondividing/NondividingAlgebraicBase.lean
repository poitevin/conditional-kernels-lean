import ConditionalKernelsNondividing.IndiscernibleAlgebraicBase
import ConditionalKernelsNondividing.NondividingDefinableBase

/-! Ordinary nondividing is unchanged over the actual algebraic base closure.

This uses the original indiscernible-sequence definition in all elementary
extensions. The source sorts are complete; no size, saturation, homogeneity,
stability, weak-code, or invariant-extension hypothesis is required.
-/

namespace ContinuousLogic

open Set

noncomputable section

universe u v w x

variable {L : Signature.{u, v, w}} {U V : Structure.{u, v, w, x} L}
  [∀ sort, CompleteSpace (U.Carrier sort)]
  {Base Extra Names : L.SortType → Type (max u v w x)}

/-- Adding algebraic source parameters containing the old base preserves
all indiscernibility tests, including those in arbitrary elementary extensions. -/
theorem isIndiscernibleOver_iff_of_source_algebraicBase
    (e : ElementaryEmbedding U.toPrestructure V.toPrestructure)
    (base : ∀ sort, Base sort → U.Carrier sort) (extra : ∀ sort, Extra sort → U.Carrier sort)
    (inc : ∀ sort, Base sort → Extra sort)
    (hinc : ∀ sort name, base sort name = extra sort (inc sort name))
    (halg : ∀ sort name, extra sort name ∈ algebraicClosure U (fun r => range (base r)) sort)
    (copies : ℕ → ∀ sort, Names sort → V.Carrier sort) :
    IsIndiscernibleOver (fun sort name => e sort (base sort name)) copies ↔
      IsIndiscernibleOver (fun sort name => e sort (extra sort name)) copies := by
  constructor
  · exact fun hind => hind.of_source_algebraicParameters e base extra halg
  · intro hind
    simpa only [← hinc] using hind.reindex_base inc

namespace CompleteTypeSpace

variable {n : ℕ} {Γ : Context L n} {parameter : ∀ sort, Names sort → U.Carrier sort}

/-- Ordinary nondividing is unchanged by adding algebraic parameters
containing the named base. Both sides use the original extension tests. -/
theorem doesNotDivideOverInExtensions_iff_of_algebraicBase
    (base : ∀ sort, Base sort → U.Carrier sort) (extra : ∀ sort, Extra sort → U.Carrier sort)
    (inc : ∀ sort, Base sort → Extra sort)
    (hinc : ∀ sort name, base sort name = extra sort (inc sort name))
    (halg : ∀ sort name, extra sort name ∈ algebraicClosure U (fun r => range (base r)) sort)
    (p : CompleteTypeSpace U.toPrestructure parameter Γ) :
    DoesNotDivideOverInExtensions base p ↔ DoesNotDivideOverInExtensions extra p := by
  constructor
  · intro hp V e copies hfirst hind
    exact hp V e copies hfirst
      ((isIndiscernibleOver_iff_of_source_algebraicBase e base extra inc hinc halg copies).mpr hind)
  · intro hp V e copies hfirst hind
    exact hp V e copies hfirst
      ((isIndiscernibleOver_iff_of_source_algebraicBase e base extra inc hinc halg copies).mp hind)

/-- The actual algebraic closure can have arbitrary cardinality. This
applies equally to real and mixed imaginary signatures. -/
theorem doesNotDivideOverInExtensions_iff_algebraicClosureBase
    (A : ∀ sort, Set (U.Carrier sort)) (p : CompleteTypeSpace U.toPrestructure parameter Γ) :
    DoesNotDivideOverInExtensions (liftedSubsetParameter U A) p ↔
      DoesNotDivideOverInExtensions (liftedSubsetParameter U (algebraicClosure U A)) p := by
  apply doesNotDivideOverInExtensions_iff_of_algebraicBase
    (liftedSubsetParameter U A) (liftedSubsetParameter U (algebraicClosure U A))
    (subsetNameInclusion (U := U) (subset_algebraicClosure U A)) (fun _ _ => rfl)
  intro sort name
  simpa only [ranges_liftedSubsetParameter A] using name.down.2

end CompleteTypeSpace

/-- Arbitrary named object families also have exactly the same ordinary
nondividing tests over a base and its actual algebraic closure. -/
theorem familyDoesNotDivideOverInExtensions_iff_algebraicClosureBase
    {Left : L.SortType → Type (max u v w x)} (A : ∀ sort, Set (U.Carrier sort))
    (parameter : ∀ sort, Names sort → U.Carrier sort)
    (objects : ∀ sort, Left sort → U.Carrier sort) :
    FamilyDoesNotDivideOverInExtensions (liftedSubsetParameter U A) parameter objects ↔
      FamilyDoesNotDivideOverInExtensions (liftedSubsetParameter U (algebraicClosure U A))
        parameter objects := by
  have halg : ∀ sort (name : LiftedSubsetNames U (algebraicClosure U A) sort),
      liftedSubsetParameter U (algebraicClosure U A) sort name ∈
        algebraicClosure U (fun r => range (liftedSubsetParameter U A r)) sort := by
    intro sort name
    simpa only [ranges_liftedSubsetParameter A] using name.down.2
  let inc := CompleteTypeSpace.subsetNameInclusion (U := U) (subset_algebraicClosure U A)
  constructor
  · intro hp V e copies hfirst hind
    exact hp V e copies hfirst
      ((isIndiscernibleOver_iff_of_source_algebraicBase e (liftedSubsetParameter U A)
        (liftedSubsetParameter U (algebraicClosure U A)) inc (fun _ _ => rfl) halg copies).mpr hind)
  · intro hp V e copies hfirst hind
    exact hp V e copies hfirst
      ((isIndiscernibleOver_iff_of_source_algebraicBase e (liftedSubsetParameter U A)
        (liftedSubsetParameter U (algebraicClosure U A)) inc (fun _ _ => rfl) halg copies).mp hind)

end

end ContinuousLogic
