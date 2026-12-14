import ConditionalKernelsNondividing.FiniteIndiscernibles
import ContinuousLogic.Types.CompactTypeRealizations

/-! The indiscernible sequence argument of Lemma 11.2. -/

namespace ContinuousLogic

open CompleteTypeSpace Set

set_option autoImplicit false

universe u

variable {L : Signature.{0, 0, 0}} {U : Structure.{0, 0, 0, u} L}

/-- A compact set cannot contain an infinite sequence with a common positive
distance between distinct indices. Use the finite cover by balls of radius δ/3. -/
private theorem constant_of_compact_equidistant {X : Type*} [PseudoMetricSpace X]
    {D : Set X} (hD : IsCompact D) (x : ℕ → X) (hx : ∀ i, x i ∈ D)
    (he : ∀ i j, i < j → dist (x i) (x j) = dist (x 0) (x 1)) (n : ℕ) :
    dist (x 0) (x n) = 0 := by
  by_cases hn : n = 0
  · simp [hn]
  rw [he 0 n (Nat.pos_of_ne_zero hn)]
  by_contra hne
  have hpos := lt_of_le_of_ne dist_nonneg (Ne.symm hne)
  obtain ⟨T, _, hT, hcover⟩ :=
    hD.finite_cover_balls (div_pos hpos (by norm_num : (0 : ℝ) < 3))
  have hc (i : ℕ) : ∃ t : T, dist (x i) t.val < dist (x 0) (x 1) / 3 := by
    obtain ⟨t, ht, hi⟩ := mem_iUnion₂.mp (hcover (hx i))
    exact ⟨⟨t, ht⟩, hi⟩
  choose center hcenter using hc
  letI := hT.fintype
  obtain ⟨i, j, heq, hij⟩ := Function.not_injective_iff.mp (not_injective_infinite_finite center)
  have hd : dist (x i) (x j) = dist (x 0) (x 1) := by
    rcases hij.lt_or_gt with h | h
    · exact he i j h
    · rw [dist_comm, he j i h]
  have hi := hcenter i
  rw [heq] at hi
  linarith [dist_triangle_right (x i) (x j) (center j).val, hcenter j]

/-- Adjoin the particular ball name of the point to the base. -/
def adjoinRealName (A : ∀ s, Set (U.Carrier s)) {s : L.SortType} (u : U.Carrier s)
    (r : L.SortType) : Set (U.Carrier r) :=
  {v | v ∈ A r ∨ (⟨r, v⟩ : Σ t, U.Carrier t) = ⟨s, u⟩}

variable {κ : Cardinal.{u}} {A : ∀ r, Set (U.Carrier r)} {s : L.SortType} {u : U.Carrier s}

theorem adjoinRealName_small (hκ : Cardinal.aleph0 < κ)
    (hA : Cardinal.mk (Σ r, LiftedSubsetNames U A r) < κ) (u : U.Carrier s) :
    Cardinal.mk (Σ r, LiftedSubsetNames U (adjoinRealName A u) r) < κ := by
  let send : Option (Σ r, LiftedSubsetNames U A r) →
      (Σ r, LiftedSubsetNames U (adjoinRealName A u) r)
    | none => ⟨s, ULift.up ⟨u, Or.inr rfl⟩⟩
    | some ⟨r, x⟩ => ⟨r, ULift.up ⟨x.down.1, Or.inl x.down.2⟩⟩
  have hs : Function.Surjective send := by
    rintro ⟨r, ⟨⟨x, hx | hx⟩⟩⟩
    · exact ⟨some ⟨r, ULift.up ⟨x, hx⟩⟩, rfl⟩
    · cases hx
      exact ⟨none, rfl⟩
  apply (Cardinal.mk_le_of_surjective hs).trans_lt
  rw [Cardinal.mk_option]
  exact Cardinal.add_lt_of_lt hκ.le hA (Cardinal.one_lt_aleph0.trans hκ)

/-- The copies of the enumeration of A ∪ {u} are constant. Over A the old
names are fixed, and each copy of u lies in the compact realization set. -/
theorem self_nondividing_of_compact_realizations
    (hsat : IsSaturated U.toPrestructure κ) (hκ : Cardinal.aleph0 < κ)
    (hhom : IsStronglyHomogeneous U κ) (hA : Cardinal.mk (Σ r, LiftedSubsetNames U A r) < κ)
    (hc : IsCompact (pointTypeRealizations U A s u)) :
    DoesNotDivideOverInExtensions (liftedSubsetParameter U A)
      (realizedType U.toPrestructure (liftedSubsetParameter U (adjoinRealName A u))
        (U.toPrestructure.singletonAssignment s u)) := by
  let B := adjoinRealName A u
  have hB := adjoinRealName_small hκ hA u
  apply (doesNotDivideOver_iff_inExtensions hsat hκ.le
    (indiscernibleTestNames_small hκ hA hB) _ _).mp
  intro copies hfirst hind
  have hsmall : Cardinal.mk (Σ r, LiftedSubsetNames U A r ⊕ LiftedSubsetNames U B r) < κ := by
    rw [Cardinal.mk_congr (Equiv.sigmaSumDistrib _ _), Cardinal.mk_sum]
    simpa only [Cardinal.lift_id] using Cardinal.add_lt_of_lt hκ.le hA hB
  have himage (i : ℕ) : ∃ g : Isomorphism U.toPrestructure U.toPrestructure,
      g.Fixes A ∧ ∀ r b, g r (liftedSubsetParameter U B r b) = copies i r b := by
    have ht : ParameterInterpretationsHaveSameType
        (Parameters := fun r => LiftedSubsetNames U A r ⊕ LiftedSubsetNames U B r)
        U.toPrestructure U.toPrestructure
        (fun r => Sum.elim (liftedSubsetParameter U A r) (copies 0 r))
        (fun r => Sum.elim (liftedSubsetParameter U A r) (copies i r)) :=
      hind.sameTypeAt 0 i
    rw [hfirst] at ht
    obtain ⟨g, hg⟩ := hhom _ hsmall
      (fun r => Sum.elim (liftedSubsetParameter U A r) (liftedSubsetParameter U B r))
      (fun r => Sum.elim (liftedSubsetParameter U A r) (copies i r)) ht
    exact ⟨g, fun r x hx => hg r (.inl (ULift.up ⟨x, hx⟩)), fun r b => hg r (.inr b)⟩
  let b : LiftedSubsetNames U B s := ULift.up ⟨u, Or.inr rfl⟩
  have hmem (i : ℕ) : copies i s b ∈ pointTypeRealizations U A s u := by
    rw [← automorphismOrbit_eq_pointTypeRealizations hhom hκ.le A s u hA]
    obtain ⟨g, hfix, hg⟩ := himage i
    exact ⟨g, hfix, hg s b⟩
  have hu (i : ℕ) : copies i s b = u := by
    have hd := constant_of_compact_equidistant hc (fun j => copies j s b) hmem
      (fun j k hjk => congrArg (fun d : NNReal => (d : ℝ))
        ((normalizedDistance_eq_iff_nndist_eq U.toPrestructure U.toPrestructure s _ _ _ _).mp
          (hind.normalizedDistance_pair_eq s b hjk Nat.zero_lt_one))) i
    have he := U.eq_of_nndist_eq_zero (x := copies 0 s b) (y := copies i s b) (NNReal.eq hd)
    rw [← he, hfirst]
    rfl
  have hconstant (i : ℕ) : copies i = liftedSubsetParameter U B := by
    funext r name
    rcases name with ⟨⟨x, hx | hx⟩⟩
    · obtain ⟨g, hfix, hg⟩ := himage i
      exact (hg r _).symm.trans (hfix r x hx)
    · cases hx
      exact hu i
  refine ⟨U.toPrestructure, ElementaryEmbedding.id _, U.toPrestructure.singletonAssignment s u, ?_⟩
  intro i
  rw [hconstant i]
  rfl

end ContinuousLogic
