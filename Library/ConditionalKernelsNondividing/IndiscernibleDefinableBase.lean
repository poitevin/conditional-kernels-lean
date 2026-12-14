import ConditionalKernelsNondividing.NondividingDefinableClosure

/-! Adjoining definable parameters to the base does not change indiscernibility. -/

namespace ContinuousLogic

open ConditionalKernelsNondividing HomogeneousChainConstruction Set

noncomputable section

universe u v w x

variable {L : Signature.{u, v, w}} {U V : Structure.{u, v, w, x} L}
    {Base Extra Names : L.SortType → Type (max u v w x)}

/-- An indiscernible sequence in an elementary extension remains indiscernible
over any parameters definable over the original base. No smallness assumption
on the original base, the added definable family, or the sequence is needed:
each finite comparison is made in a sufficiently large auxiliary domain. -/
theorem IsIndiscernibleOver.of_source_definableParameters
    (e : ElementaryEmbedding U.toPrestructure V.toPrestructure)
    (base : ∀ s, Base s → U.Carrier s) (extra : ∀ s, Extra s → U.Carrier s)
    (hdef : ∀ s name, extra s name ∈ definableClosure U (fun r => range (base r)) s)
    {copies : ℕ → ∀ s, Names s → V.Carrier s}
    (hind : IsIndiscernibleOver (fun s name => e s (base s name)) copies) :
    IsIndiscernibleOver (fun s name => e s (extra s name)) copies := by
  intro k first second hfirst hsecond
  let C (s : L.SortType) := Base s ⊕ (Fin k × Names s)
  let bound := max Cardinal.aleph0 (Cardinal.mk (Σ s, C s))
  let κ := Order.succ bound
  have hinfinite : Cardinal.aleph0 ≤ κ := (le_max_left _ _).trans (Order.le_succ bound)
  have hsmall : Cardinal.mk (Σ s, C s) < κ :=
    (le_max_right _ _).trans_lt (Order.lt_succ bound)
  have hmodels : Theory.Models (∅ : Theory L) V.toPrestructure := by
    intro sentence hmem
    exact False.elim hmem
  let P := universalDomain V ∅ hmodels κ hinfinite
  let g := universalDomainEmbedding V ∅ hmodels κ hinfinite
  let source (s : L.SortType) : C s → V.Carrier s :=
    Sum.elim (fun name => e s (base s name)) (fun i => copies (first i.1) s i.2)
  let target (s : L.SortType) : C s → V.Carrier s :=
    Sum.elim (fun name => e s (base s name)) (fun i => copies (second i.1) s i.2)
  have hsame : ParameterInterpretationsHaveSameType P.model.toPrestructure P.model.toPrestructure
      (fun s name => g s (source s name)) (fun s name => g s (target s name)) := by
    intro m Δ φ names
    exact (g.map_formula φ (fun j => source (Δ j) (names j))).symm.trans
      ((hind k first second hfirst hsecond φ names).trans
        (g.map_formula φ (fun j => target (Δ j) (names j))))
  obtain ⟨σ, hσ⟩ := P.stronglyHomogeneous C hsmall
    (fun s name => g s (source s name)) (fun s name => g s (target s name)) hsame
  let through := g.comp e
  let moved := (ElementaryEmbedding.ofIsomorphism σ).comp through
  have hbase : ∀ s (point : U.Carrier s), point ∈ range (base s) → moved s point = through s point := by
    rintro s point ⟨name, rfl⟩
    exact hσ s (.inl name)
  have hfix (s : L.SortType) (name : Extra s) :
      σ s (g s (e s (extra s name))) = g s (e s (extra s name)) :=
    elementaryEmbeddings_eq_of_mem_definableClosure moved through hbase (hdef s name)
  have hpoint (s : L.SortType) (name : Extra s ⊕ (Fin k × Names s)) :
      σ s (g s (Sum.elim (fun a => e s (extra s a)) (fun i => copies (first i.1) s i.2) name)) =
        g s (Sum.elim (fun a => e s (extra s a)) (fun i => copies (second i.1) s i.2) name) := by
    cases name with
    | inl name => exact hfix s name
    | inr name => exact hσ s (.inr name)
  intro m Δ φ names
  let old (j : Fin m) := Sum.elim (fun a => e (Δ j) (extra (Δ j) a))
    (fun i => copies (first i.1) (Δ j) i.2) (names j)
  let new (j : Fin m) := Sum.elim (fun a => e (Δ j) (extra (Δ j) a))
    (fun i => copies (second i.1) (Δ j) i.2) (names j)
  calc
    φ.realize V.toPrestructure old =
        φ.realize P.model.toPrestructure (fun j => g (Δ j) (old j)) := g.map_formula φ old
    _ = φ.realize P.model.toPrestructure (fun j => σ (Δ j) (g (Δ j) (old j))) :=
      (ElementaryEmbedding.ofIsomorphism σ).map_formula φ _
    _ = φ.realize P.model.toPrestructure (fun j => g (Δ j) (new j)) := by
      congr 1
      funext j
      exact hpoint (Δ j) (names j)
    _ = φ.realize V.toPrestructure new := (g.map_formula φ new).symm

/-- The internal version also holds without saturation or a size bound. -/
theorem IsIndiscernibleOver.of_definableParameters
    (base : ∀ s, Base s → U.Carrier s) (extra : ∀ s, Extra s → U.Carrier s)
    (hdef : ∀ s name, extra s name ∈ definableClosure U (fun r => range (base r)) s)
    {copies : ℕ → ∀ s, Names s → U.Carrier s}
    (hind : IsIndiscernibleOver base copies) : IsIndiscernibleOver extra copies :=
  hind.of_source_definableParameters (ElementaryEmbedding.id U.toPrestructure) base extra hdef

end

end ContinuousLogic
