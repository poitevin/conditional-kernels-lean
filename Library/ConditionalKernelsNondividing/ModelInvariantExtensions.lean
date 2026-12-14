import ConditionalKernelsNondividing.StableStationaryExtensions

/-! Global extensions finitely satisfiable in an elementary submodel. -/

namespace ContinuousLogic.CompleteTypeSpace

open Set

noncomputable section

universe u v w x y z

variable {L : Signature.{u, v, w}} {n : ℕ} {Γ : Context L n}
  {M : Prestructure.{u, v, w, x} L} {N : Prestructure.{u, v, w, y} L}
  {Names : L.SortType → Type z}

/-- A type is finitely satisfiable in a named family when it lies in the closure
of the types of tuples taking their coordinates from that family. -/
def FinitelySatisfiableIn (base : ∀ s, Names s → M.Carrier s) (q : OverModel M Γ) : Prop :=
  q ∈ closure (range fun a : ∀ i, Names (Γ i) =>
    realizedType M (fun _ p => p) (fun i => base (Γ i) (a i)))

/-- Finite satisfiability in a named family makes a global type invariant over that family. -/
theorem FinitelySatisfiableIn.isInvariantOver {base : ∀ s, Names s → M.Carrier s}
    {q : OverModel M Γ} (hq : FinitelySatisfiableIn base q) : IsInvariantOver base q := by
  apply closure_minimal _ (isClosed_setOf_isInvariantOver base) hq
  rintro p ⟨a, rfl⟩ σ hσ φ
  change (φ.reindexParameters (fun s b => σ s b)).value M (fun _ p => p) (fun i => base (Γ i) (a i)) =
    φ.value M (fun _ p => p) (fun i => base (Γ i) (a i))
  rw [ParameterizedFormula.value_reindexParameters]
  have htuple : σ.toEmbedding.mapAssignment (fun i => base (Γ i) (a i)) = fun i => base (Γ i) (a i) :=
    funext fun i => hσ (Γ i) (a i)
  have hv := φ.value_isomorphism σ (fun _ p => p) (fun s p => σ s p) (fun _ _ => rfl)
    (fun i => base (Γ i) (a i))
  rw [htuple] at hv
  exact hv.symm

/-- If tuples from a named family are dense in its type space, every type over that family
has a global extension finitely satisfiable in the family. -/
theorem exists_finitelySatisfiableExtension_of_dense
    (base : ∀ s, Names s → M.Carrier s)
    (hdense : DenseRange (fun a : ∀ i, Names (Γ i) =>
      realizedType M base (fun i => base (Γ i) (a i))))
    (p : CompleteTypeSpace M base Γ) :
    ∃ q : OverModel M Γ, FinitelySatisfiableIn base q ∧
      parameterRestriction base M (fun _ p => p) q = p := by
  let C : Set (OverModel M Γ) := {q | FinitelySatisfiableIn base q}
  let restriction := parameterRestriction (domain := Γ) base M (fun _ p => p)
  have hC : IsCompact C := isClosed_closure.isCompact
  have hclosed : IsClosed (restriction '' C) :=
    (hC.image (continuous_parameterRestriction base M (fun _ p => p))).isClosed
  have hsubset : range (fun a : ∀ i, Names (Γ i) =>
      realizedType M base (fun i => base (Γ i) (a i))) ⊆ restriction '' C := by
    rintro _ ⟨a, rfl⟩
    refine ⟨realizedType M (fun _ p => p) (fun i => base (Γ i) (a i)), subset_closure ⟨a, rfl⟩, ?_⟩
    exact parameterRestriction_realizedType base M (fun _ p => p) _
  have hp : p ∈ restriction '' C := closure_minimal hsubset hclosed (hdense p)
  obtain ⟨q, hq, heq⟩ := hp
  exact ⟨q, hq, heq⟩

/-- Every type over an elementary submodel extends globally to a type finitely satisfiable
in that submodel and invariant under automorphisms fixing it pointwise. -/
theorem exists_invariantExtension_of_elementaryEmbedding (e : ElementaryEmbedding N M) (p : OverModel N Γ) :
    ∃ q : OverModel M Γ, FinitelySatisfiableIn (fun s a => e s a) q ∧
      IsInvariantOver (fun s a => e s a) q ∧ pullbackAlong e q = p := by
  let base := fun s a => e s a
  let embedTypes := elementaryEmbeddingMap (domain := Γ) (parameter := fun _ p => p) e
  have hdense : DenseRange (fun a : N.Assignment Γ => realizedType M base (e.toEmbedding.mapAssignment a)) := by
    have hclosed : closure (range (fun a : N.Assignment Γ =>
        realizedType M base (e.toEmbedding.mapAssignment a))) = univ := by
      apply Set.eq_univ_of_forall
      intro t
      obtain ⟨s, rfl⟩ := elementaryEmbeddingMap_surjective (domain := Γ) (parameter := fun _ p => p) e t
      have hs := image_closure_subset_closure_image (continuous_elementaryEmbeddingMap
        (domain := Γ) (parameter := fun _ p => p) e) ⟨s, denseRange_realizedType N (fun _ p => p) s, rfl⟩
      apply closure_mono _ hs
      rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨a, (elementaryEmbeddingMap_realizedType e a).symm⟩
    exact denseRange_iff_closure_range.mpr hclosed
  obtain ⟨q, hq, hrestrict⟩ := exists_finitelySatisfiableExtension_of_dense base hdense (embedTypes p)
  refine ⟨q, hq, hq.isInvariantOver, ?_⟩
  apply CompleteTypeSpace.ext
  intro φ
  rw [pullbackAlong_val]
  exact congrFun (congrArg Subtype.val hrestrict) φ

/-- Every finite collection of formula values of a finitely satisfiable type can be
approximated simultaneously by one tuple from the named family. -/
theorem FinitelySatisfiableIn.exists_tuple_approximate_formulaValues
    {base : ∀ s, Names s → M.Carrier s} {q : OverModel M Γ} (hq : FinitelySatisfiableIn base q)
    {I : Type*} [Finite I] (φ : I → ParameterizedFormula L M.Carrier Γ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ∀ i, Names (Γ i), ∀ j,
      dist ((φ j).value M (fun _ p => p) (fun i => base (Γ i) (a i))) (q.1 (φ j)) < ε := by
  let V (j : I) : Set (OverModel M Γ) := {p | dist (p.1 (φ j)) (q.1 (φ j)) < ε}
  have hopen (j : I) : IsOpen (V j) :=
    isOpen_lt ((continuous_evaluation (M := M) (parameter := fun _ p => p) (φ j)).dist continuous_const)
      continuous_const
  have hmem : q ∈ ⋂ j, V j := Set.mem_iInter.mpr fun j => by
    change dist (q.1 (φ j)) (q.1 (φ j)) < ε
    rwa [dist_self]
  obtain ⟨_, hv, ⟨a, rfl⟩⟩ := mem_closure_iff.mp hq _ (isOpen_iInter_of_finite hopen) hmem
  exact ⟨a, fun j => Set.mem_iInter.mp hv j⟩

end

end ContinuousLogic.CompleteTypeSpace
