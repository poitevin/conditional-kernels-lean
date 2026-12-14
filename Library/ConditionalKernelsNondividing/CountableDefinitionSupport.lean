import ConditionalKernelsNondividing.StabilizerDefinableBases
import ContinuousLogic.Types.CountableSupport
import ContinuousLogic.Types.AlgebraicTransitivity

/-! A countable family of definitions has a common countable support and algebraic descent. -/

namespace ContinuousLogic

noncomputable section

universe u v w x z

variable {L : Signature.{u, v, w}} {U : Structure.{u, v, w, x} L}

/-- Countably many definable predicates, with varying finite contexts, share
one countable parameter support. The ambient sort and parameter families may
have arbitrary cardinality. -/
theorem exists_countable_common_definableSupport
    {I : Type z} [Countable I] (arity : I → ℕ) (domains : ∀ i, Context L (arity i))
    (predicates : ∀ i, U.toPrestructure.Assignment (domains i) → TruthValue)
    (D : ∀ s, Set (U.Carrier s))
    (hdefs : ∀ i, IsDefinablePredicateOver U.toPrestructure D (domains i) (predicates i)) :
    ∃ B : ∀ s, Set (U.Carrier s), (∀ s, B s ⊆ D s) ∧ Countable (Σ s, B s) ∧
      ∀ i, IsDefinablePredicateOver U.toPrestructure B (domains i) (predicates i) := by
  choose supports hsub hcount hpred using fun i => (hdefs i).exists_countable_subset
  let B (s : L.SortType) : Set (U.Carrier s) := ⋃ i, supports i s
  letI : ∀ i, Countable (Σ s, supports i s) := hcount
  let Source := Σ i, Σ s, supports i s
  let send : Source → Σ s, B s := fun ⟨i, s, point⟩ =>
    ⟨s, ⟨point.1, Set.mem_iUnion.mpr ⟨i, point.2⟩⟩⟩
  have hsurj : Function.Surjective send := by
    rintro ⟨s, point, hp⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
    exact ⟨⟨i, s, point, hi⟩, rfl⟩
  refine ⟨B, ?_, hsurj.countable, ?_⟩
  · intro s point hp
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
    exact hsub i s hi
  · intro i
    exact IsDefinablePredicateOver.mono
      (fun s => Set.subset_iUnion (fun j => supports j s) i) (hpred i)

/-- A family detected by countably many definitions over actual acl(E) is
itself algebraic over E. There is no size assumption on E, acl(E), or S.
Countable support supplies the small base used for the fixed-point argument. -/
theorem stabilizerFamily_subset_algebraicClosure_of_countable_definitions
    {κ : Cardinal.{max u v w x}} (hsat : IsSaturated U.toPrestructure κ)
    (hhom : IsStronglyHomogeneous U κ) (hκ : Cardinal.aleph0 < κ)
    {I : Type z} [Countable I] (arity : I → ℕ) (domains : ∀ i, Context L (arity i))
    (predicates : ∀ i, U.toPrestructure.Assignment (domains i) → TruthValue)
    (E S : ∀ s, Set (U.Carrier s))
    (hdefs : ∀ i, IsDefinablePredicateOver U.toPrestructure (algebraicClosure U E)
      (domains i) (predicates i))
    (hS : ∀ σ : Isomorphism U.toPrestructure U.toPrestructure,
      (∀ i tuple, predicates i (σ.toEmbedding.mapAssignment tuple) = predicates i tuple) → σ.Fixes S) :
    ∀ s, S s ⊆ algebraicClosure U E s := by
  obtain ⟨B, hBE, hcount, hBdefs⟩ := exists_countable_common_definableSupport
    arity domains predicates (algebraicClosure U E) hdefs
  letI : Countable (Σ s, B s) := hcount
  let namesEquiv : (Σ s, LiftedSubsetNames U B s) ≃ (Σ s, B s) :=
    Equiv.sigmaCongrRight fun _ => Equiv.ulift
  have hnames : Countable (Σ s, LiftedSubsetNames U B s) :=
    namesEquiv.countable_iff.mpr inferInstance
  have hsmall : Cardinal.mk (Σ s, LiftedSubsetNames U B s) < κ :=
    (Cardinal.mk_le_aleph0_iff.mpr hnames).trans_lt hκ
  have hfix : ∀ σ : Isomorphism U.toPrestructure U.toPrestructure, σ.Fixes B → σ.Fixes S := by
    intro σ hσ
    apply hS σ
    intro i tuple
    exact (hBdefs i).apply_mapAssignment_eq_of_fixes σ hσ tuple
  have hSD := (CompleteTypeSpace.fixesFamily_iff_subset_definableClosure
    hsat hhom hκ.le B S hsmall).mp hfix
  letI : ∀ s, CompleteSpace (U.Carrier s) :=
    hsat.completeSpace_carrier (Cardinal.aleph0_lt_iff_aleph_one_le.mp hκ)
  intro s point hp
  exact algebraicClosure_mono_of_subset_algebraicClosure U E B hBE s
    (definableClosure_subset_algebraicClosure U B s (hSD s hp))

end

end ContinuousLogic
