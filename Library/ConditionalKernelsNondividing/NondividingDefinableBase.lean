import ConditionalKernelsNondividing.IndiscernibleDefinableBase

/-! Ordinary nondividing is unchanged by adjoining the actual definable closure of its base. -/

namespace ContinuousLogic

open Set

noncomputable section

universe u v w x

variable {L : Signature.{u, v, w}} {U V : Structure.{u, v, w, x} L}
    {Base Extra Names : L.SortType → Type (max u v w x)}

/-- Restrict the named base of an indiscernible sequence along any name map. -/
theorem IsIndiscernibleOver.reindex_base
    {extra : ∀ s, Extra s → V.Carrier s}
    {copies : ℕ → ∀ s, Names s → V.Carrier s}
    (hind : IsIndiscernibleOver extra copies) (map : ∀ s, Base s → Extra s) :
    IsIndiscernibleOver (fun s name => extra s (map s name)) copies := by
  intro k first second hfirst hsecond m Δ φ names
  have hvalue (indices : Fin k → ℕ) (s : L.SortType) (name : Base s ⊕ (Fin k × Names s)) :
      Sum.elim (extra s) (fun i => copies (indices i.1) s i.2) (Sum.map (map s) id name) =
        Sum.elim (fun b => extra s (map s b)) (fun i => copies (indices i.1) s i.2) name := by
    cases name <;> rfl
  simpa only [hvalue] using
    hind k first second hfirst hsecond φ (fun j => Sum.map (map (Δ j)) id (names j))

/-- Adjoining definable parameters that contain the old named base leaves all
indiscernibility tests unchanged, including tests in elementary extensions. -/
theorem isIndiscernibleOver_iff_of_source_definableBase
    (e : ElementaryEmbedding U.toPrestructure V.toPrestructure)
    (base : ∀ s, Base s → U.Carrier s) (extra : ∀ s, Extra s → U.Carrier s)
    (inc : ∀ s, Base s → Extra s) (hinc : ∀ s name, base s name = extra s (inc s name))
    (hdef : ∀ s name, extra s name ∈ definableClosure U (fun r => range (base r)) s)
    (copies : ℕ → ∀ s, Names s → V.Carrier s) :
    IsIndiscernibleOver (fun s name => e s (base s name)) copies ↔
      IsIndiscernibleOver (fun s name => e s (extra s name)) copies := by
  constructor
  · exact fun hind => hind.of_source_definableParameters e base extra hdef
  · intro hind
    simpa only [← hinc] using hind.reindex_base inc

theorem ranges_liftedSubsetParameter (A : ∀ s, Set (U.Carrier s)) :
    (fun s => range (liftedSubsetParameter U A s)) = A := by
  funext s
  ext point
  constructor
  · rintro ⟨name, rfl⟩
    exact name.down.2
  · intro hp
    exact ⟨ULift.up ⟨point, hp⟩, rfl⟩

namespace CompleteTypeSpace

variable {n : ℕ} {Γ : Context L n} {parameter : ∀ s, Names s → U.Carrier s}

/-- Ordinary nondividing over a named base is unchanged by adjoining definable
parameters containing that base. Neither base needs to be small. -/
theorem doesNotDivideOverInExtensions_iff_of_definableBase
    (base : ∀ s, Base s → U.Carrier s) (extra : ∀ s, Extra s → U.Carrier s)
    (inc : ∀ s, Base s → Extra s) (hinc : ∀ s name, base s name = extra s (inc s name))
    (hdef : ∀ s name, extra s name ∈ definableClosure U (fun r => range (base r)) s)
    (p : CompleteTypeSpace U.toPrestructure parameter Γ) :
    DoesNotDivideOverInExtensions base p ↔ DoesNotDivideOverInExtensions extra p := by
  constructor
  · intro hp V e copies hfirst hind
    exact hp V e copies hfirst
      ((isIndiscernibleOver_iff_of_source_definableBase e base extra inc hinc hdef copies).mpr hind)
  · intro hp V e copies hfirst hind
    exact hp V e copies hfirst
      ((isIndiscernibleOver_iff_of_source_definableBase e base extra inc hinc hdef copies).mp hind)

/-- The actual definable closure may have arbitrary cardinality. The original
ordinary nondividing predicate is used on both sides of this equivalence. -/
theorem doesNotDivideOverInExtensions_iff_definableClosureBase
    (A : ∀ s, Set (U.Carrier s)) (p : CompleteTypeSpace U.toPrestructure parameter Γ) :
    DoesNotDivideOverInExtensions (liftedSubsetParameter U A) p ↔
      DoesNotDivideOverInExtensions (liftedSubsetParameter U (definableClosure U A)) p := by
  apply doesNotDivideOverInExtensions_iff_of_definableBase
    (liftedSubsetParameter U A) (liftedSubsetParameter U (definableClosure U A))
    (subsetNameInclusion (U := U) (subset_definableClosure U A)) (fun _ _ => rfl)
  intro s name
  simpa only [ranges_liftedSubsetParameter A] using name.down.2

/-- Invariance already gives ordinary nondividing for small restrictions,
without stability or a condition-level extension criterion. -/
theorem IsInvariantOver.restriction_doesNotDivideOverInExtensions
    {κ : Cardinal.{max u v w x}}
    (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
    (hκ : Cardinal.aleph0 < κ)
    (hbase : Cardinal.mk (Σ s, Base s) < κ) (hnames : Cardinal.mk (Σ s, Names s) < κ)
    {base : ∀ s, Base s → U.Carrier s} (parameter : ∀ s, Names s → U.Carrier s)
    {q : CompleteTypeSpace U.toPrestructure (fun _ a => a) Γ} (hq : IsInvariantOver base q) :
    DoesNotDivideOverInExtensions base
      (parameterRestriction parameter U.toPrestructure (fun _ a => a) q) :=
  (doesNotDivideOver_iff_inExtensions hsat hκ.le
    (indiscernibleTestNames_small hκ hbase hnames) base _).mp
      (hq.restriction_doesNotDivideOver hhom hκ.le hbase hnames parameter)

end CompleteTypeSpace

/-- The arbitrary-object-family nondividing predicate also keeps the same
meaning when the base is replaced by its actual definable closure. -/
theorem familyDoesNotDivideOverInExtensions_iff_definableClosureBase
    {Left : L.SortType → Type (max u v w x)} (A : ∀ s, Set (U.Carrier s))
    (parameter : ∀ s, Names s → U.Carrier s) (objects : ∀ s, Left s → U.Carrier s) :
    FamilyDoesNotDivideOverInExtensions (liftedSubsetParameter U A) parameter objects ↔
      FamilyDoesNotDivideOverInExtensions (liftedSubsetParameter U (definableClosure U A)) parameter objects := by
  have hdef : ∀ s (name : LiftedSubsetNames U (definableClosure U A) s),
      liftedSubsetParameter U (definableClosure U A) s name ∈
        definableClosure U (fun r => range (liftedSubsetParameter U A r)) s := by
    intro s name
    simpa only [ranges_liftedSubsetParameter A] using name.down.2
  let inc := CompleteTypeSpace.subsetNameInclusion (U := U) (subset_definableClosure U A)
  constructor
  · intro hp V e copies hfirst hind
    exact hp V e copies hfirst
      ((isIndiscernibleOver_iff_of_source_definableBase e (liftedSubsetParameter U A)
        (liftedSubsetParameter U (definableClosure U A)) inc (fun _ _ => rfl) hdef copies).mpr hind)
  · intro hp V e copies hfirst hind
    exact hp V e copies hfirst
      ((isIndiscernibleOver_iff_of_source_definableBase e (liftedSubsetParameter U A)
        (liftedSubsetParameter U (definableClosure U A)) inc (fun _ _ => rfl) hdef copies).mp hind)

end

end ContinuousLogic
