import ConditionalKernelsNondividing.MorleySequences

/-! Constructing Morley sequences by repeated saturation over finite histories. -/

namespace ContinuousLogic.CompleteTypeSpace

noncomputable section

universe u v w x

variable {L : Signature.{u, v, w}} {U : Structure.{u, v, w, x} L}
  {B : L.SortType → Type (max u v w x)} {n : ℕ} {Γ : Context L n}
  {κ : Cardinal.{max u v w x}}

/-- Adjoining finitely many finite tuples keeps a small named base small at every infinite cardinal. -/
theorem morleyNames_small (hκ : Cardinal.aleph0 ≤ κ) (hB : Cardinal.mk (Σ s, B s) < κ) (k : ℕ) :
    Cardinal.mk (Σ s, MorleyNames B Γ k s) < κ := by
  let position : (Σ s, Fin k × Context.Variable Γ s) → Fin k × Fin n
    | ⟨_, j, .ofIndex i⟩ => (j, i)
  have hinj : Function.Injective position := by
    rintro ⟨s, j, v⟩ ⟨t, j', v'⟩ h
    cases v with
    | ofIndex i =>
      cases v' with
      | ofIndex i' =>
        change (j, i) = (j', i') at h
        obtain ⟨hj, hi⟩ := Prod.mk.inj h
        subst j'
        subst i'
        rfl
  letI : Finite (Σ s, Fin k × Context.Variable Γ s) := Finite.of_injective position hinj
  change Cardinal.mk (Σ s, B s ⊕ (Fin k × Context.Variable Γ s)) < κ
  have hrest : Cardinal.lift.{max u v w x} (Cardinal.mk (Σ s, Fin k × Context.Variable Γ s)) < κ := by
    simpa only [Cardinal.mk_uLift] using
      (Cardinal.mk_lt_aleph0 (α := ULift.{max u v w x} (Σ s, Fin k × Context.Variable Γ s))).trans_le hκ
  rw [Cardinal.mk_congr (Equiv.sigmaSumDistrib B (fun s => Fin k × Context.Variable Γ s)), Cardinal.mk_sum]
  rw [Cardinal.lift_id'.{u, max v w x} (Cardinal.mk (Σ s, B s))]
  exact Cardinal.add_lt_of_lt hκ hB hrest

/-- Any realization of the base restriction can be the first member of a Morley sequence.
Saturation over the finite earlier histories is sufficient. -/
theorem exists_isMorleySequenceOver_startingWith (hsat : IsSaturated U.toPrestructure κ) (hκ : Cardinal.aleph0 ≤ κ)
    (base : ∀ s, B s → U.Carrier s) (hB : Cardinal.mk (Σ s, B s) < κ)
    (q : OverModel U.toPrestructure Γ) (first : U.toPrestructure.Assignment Γ)
    (hfirst : realizedType U.toPrestructure base first =
      parameterRestriction base U.toPrestructure (fun _ a => a) q) :
    ∃ a : ℕ → U.toPrestructure.Assignment Γ, a 0 = first ∧ IsMorleySequenceOver base q a := by
  let chooseTuple (k : ℕ) (history : Fin k → U.toPrestructure.Assignment Γ) :=
    if k = 0 then first else Classical.choose (realizedType_surjective_of_isSaturated hsat (morleyParameters base history)
      (morleyNames_small (Γ := Γ) hκ hB k)
      (parameterRestriction (morleyParameters base history) U.toPrestructure (fun _ a => a) q))
  have hchoose (k : ℕ) (history : Fin k → U.toPrestructure.Assignment Γ)
      (φ : ParameterizedFormula L (MorleyNames B Γ k) Γ) :
      φ.value U.toPrestructure (morleyParameters base history) (chooseTuple k history) =
        q.1 (φ.reindexParameters (morleyParameters base history)) := by
    dsimp only [chooseTuple]
    split_ifs with hk
    · subst k
      let collapse (s : L.SortType) : MorleyNames B Γ 0 s → B s
        | .inl b => b
        | .inr j => Fin.elim0 j.1
      have hparameters : (fun s b => base s (collapse s b)) = morleyParameters base history := by
        funext s b
        cases b with
        | inl b => rfl
        | inr j => exact Fin.elim0 j.1
      have hv := congrFun (congrArg Subtype.val hfirst) (φ.reindexParameters collapse)
      change (φ.reindexParameters collapse).value U.toPrestructure base first =
        q.1 ((φ.reindexParameters collapse).reindexParameters base) at hv
      rw [ParameterizedFormula.value_reindexParameters, reindexParameters_reindexParameters, hparameters] at hv
      exact hv
    · exact congrFun (congrArg Subtype.val (Classical.choose_spec
        (realizedType_surjective_of_isSaturated hsat (morleyParameters base history)
          (morleyNames_small (Γ := Γ) hκ hB k)
          (parameterRestriction (morleyParameters base history) U.toPrestructure (fun _ a => a) q)))) φ
  let history : (k : ℕ) → Fin k → U.toPrestructure.Assignment Γ :=
    Nat.rec (fun j => Fin.elim0 j) (fun k previous => Fin.snoc (α := fun _ => U.toPrestructure.Assignment Γ) previous (chooseTuple k previous))
  let a (i : ℕ) := chooseTuple i (history i)
  have hhistory : ∀ k (j : Fin k), history k j = a j := by
    intro k
    induction k with
    | zero => intro j; exact Fin.elim0 j
    | succ k ih =>
      intro j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · change Fin.snoc (α := fun _ => U.toPrestructure.Assignment Γ) (history k) (chooseTuple k (history k)) (Fin.last k) = a k
        rw [Fin.snoc_last]
      · change Fin.snoc (α := fun _ => U.toPrestructure.Assignment Γ) (history k) (chooseTuple k (history k)) j.castSucc = a j
        rw [Fin.snoc_castSucc]
        exact ih j
  refine ⟨a, ?_, ?_⟩
  · simp only [a, chooseTuple, if_pos rfl]
  intro k previous i hbefore φ
  let names (s : L.SortType) : MorleyNames B Γ k s → MorleyNames B Γ i s
    | .inl b => .inl b
    | .inr (j, v) => .inr (⟨previous j, hbefore j⟩, v)
  have hparameters : (fun s b => morleyParameters base (history i) s (names s b)) =
      morleyParameters base (a ∘ previous) := by
    funext s b
    cases b with
    | inl b => rfl
    | inr j =>
      rcases j with ⟨j, v⟩
      exact congrArg (fun b => v.lookup b) (hhistory i ⟨previous j, hbefore j⟩)
  have hv := hchoose i (history i) (φ.reindexParameters names)
  simp only [ParameterizedFormula.value_reindexParameters, reindexParameters_reindexParameters] at hv
  rw [hparameters] at hv
  exact hv

/-- Every global type admits a sequence realizing it successively over a small base
and every finite earlier history. Saturation at an infinite cardinal suffices. -/
theorem exists_isMorleySequenceOver (hsat : IsSaturated U.toPrestructure κ) (hκ : Cardinal.aleph0 ≤ κ)
    (base : ∀ s, B s → U.Carrier s) (hB : Cardinal.mk (Σ s, B s) < κ)
    (q : OverModel U.toPrestructure Γ) :
    ∃ a : ℕ → U.toPrestructure.Assignment Γ, IsMorleySequenceOver base q a := by
  obtain ⟨first, hfirst⟩ := realizedType_surjective_of_isSaturated hsat base hB
    (parameterRestriction base U.toPrestructure (fun _ a => a) q)
  obtain ⟨a, _, ha⟩ := exists_isMorleySequenceOver_startingWith hsat hκ base hB q first hfirst
  exact ⟨a, ha⟩

/-- A global type invariant under parameter types has an indiscernible Morley sequence
over every small base in an infinitely saturated model. -/
theorem IsTypeInvariantOver.exists_indiscernible_isMorleySequenceOver
    (hsat : IsSaturated U.toPrestructure κ) (hκ : Cardinal.aleph0 ≤ κ)
    {base : ∀ s, B s → U.Carrier s} (hB : Cardinal.mk (Σ s, B s) < κ)
    {q : OverModel U.toPrestructure Γ} (hq : IsTypeInvariantOver base q) :
    ∃ a : ℕ → U.toPrestructure.Assignment Γ, IsMorleySequenceOver base q a ∧
      IsIndiscernibleOver base (fun i s (v : Context.Variable Γ s) => v.lookup (a i)) := by
  obtain ⟨a, ha⟩ := exists_isMorleySequenceOver hsat hκ base hB q
  exact ⟨a, ha, hq.isIndiscernibleOver_of_isMorleySequence ha⟩

/-- Over a small base in a strongly homogeneous model, ordinary automorphism invariance
already respects all equal parameter types. Only the finitely many names of each formula are needed. -/
theorem IsInvariantOver.isTypeInvariantOver_of_stronglyHomogeneous
    (hhom : IsStronglyHomogeneous U κ) (hκ : Cardinal.aleph0 ≤ κ)
    {base : ∀ s, B s → U.Carrier s} (hB : Cardinal.mk (Σ s, B s) < κ)
    {q : OverModel U.toPrestructure Γ} (hq : IsInvariantOver base q) :
    IsTypeInvariantOver base q := by
  intro A first second htype φ
  obtain ⟨Family, inc, ψ, hfinite, hψ⟩ := φ.exists_finite_parameterization
  letI := hfinite
  let left (s : L.SortType) (a : Family s) := first s (inc s a)
  let right (s : L.SortType) (a : Family s) := second s (inc s a)
  have hsmall : Cardinal.mk (Σ s, B s ⊕ Family s) < κ := by
    rw [Cardinal.mk_congr (Equiv.sigmaSumDistrib B Family), Cardinal.mk_sum,
      Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hκ hB (Cardinal.mk_lt_aleph0.trans_le hκ)
  have hsame : ParameterInterpretationsHaveSameType U.toPrestructure U.toPrestructure
      (fun s => Sum.elim (base s) (left s)) (fun s => Sum.elim (base s) (right s)) := by
    intro m Δ χ names
    have heval (c : ∀ s, A s → U.Carrier s) (s : L.SortType) (b : B s ⊕ Family s) :
        Sum.elim (base s) (c s) (Sum.map id (inc s) b) =
          Sum.elim (base s) (fun a => c s (inc s a)) b := by
      cases b <;> rfl
    simpa only [heval] using htype χ (fun i => Sum.map id (inc (Δ i)) (names i))
  obtain ⟨σ, hσ⟩ := hhom (fun s => B s ⊕ Family s) hsmall
    (fun s => Sum.elim (base s) (left s)) (fun s => Sum.elim (base s) (right s)) hsame
  have hfix (s : L.SortType) (b : B s) : σ s (base s b) = base s b := hσ s (.inl b)
  have hmap : (ψ.reindexParameters left).reindexParameters (fun s a => σ s a) = ψ.reindexParameters right := by
    rw [reindexParameters_reindexParameters]
    apply congrArg ψ.reindexParameters
    funext s b
    exact hσ s (.inr b)
  have hinv := hq σ hfix (ψ.reindexParameters left)
  rw [hmap] at hinv
  rw [← hψ, reindexParameters_reindexParameters, reindexParameters_reindexParameters]
  exact hinv.symm

/-- An invariant global type has an indiscernible Morley sequence over a small base
in any saturated strongly homogeneous model, without a stability assumption. -/
theorem IsInvariantOver.exists_indiscernible_isMorleySequenceOver
    (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
    (hκ : Cardinal.aleph0 ≤ κ) {base : ∀ s, B s → U.Carrier s}
    (hB : Cardinal.mk (Σ s, B s) < κ) {q : OverModel U.toPrestructure Γ}
    (hq : IsInvariantOver base q) :
    ∃ a : ℕ → U.toPrestructure.Assignment Γ, IsMorleySequenceOver base q a ∧
      IsIndiscernibleOver base (fun i s (v : Context.Variable Γ s) => v.lookup (a i)) :=
  (hq.isTypeInvariantOver_of_stronglyHomogeneous hhom hκ hB).exists_indiscernible_isMorleySequenceOver
    hsat hκ hB

/-- Type invariance gives an indiscernible Morley sequence with any compatible first tuple. -/
theorem IsTypeInvariantOver.exists_indiscernible_isMorleySequenceOver_startingWith
    (hsat : IsSaturated U.toPrestructure κ) (hκ : Cardinal.aleph0 ≤ κ)
    {base : ∀ s, B s → U.Carrier s} (hB : Cardinal.mk (Σ s, B s) < κ)
    {q : OverModel U.toPrestructure Γ} (hq : IsTypeInvariantOver base q)
    (first : U.toPrestructure.Assignment Γ)
    (hfirst : realizedType U.toPrestructure base first =
      parameterRestriction base U.toPrestructure (fun _ a => a) q) :
    ∃ a : ℕ → U.toPrestructure.Assignment Γ, a 0 = first ∧ IsMorleySequenceOver base q a ∧
      IsIndiscernibleOver base (fun i s (v : Context.Variable Γ s) => v.lookup (a i)) := by
  obtain ⟨a, hzero, ha⟩ := exists_isMorleySequenceOver_startingWith hsat hκ base hB q first hfirst
  exact ⟨a, hzero, ha, hq.isIndiscernibleOver_of_isMorleySequence ha⟩

/-- An invariant global type gives an indiscernible Morley sequence starting at a prescribed
realization of its base restriction in a saturated strongly homogeneous model. -/
theorem IsInvariantOver.exists_indiscernible_isMorleySequenceOver_startingWith
    (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
    (hκ : Cardinal.aleph0 ≤ κ) {base : ∀ s, B s → U.Carrier s}
    (hB : Cardinal.mk (Σ s, B s) < κ) {q : OverModel U.toPrestructure Γ}
    (hq : IsInvariantOver base q) (first : U.toPrestructure.Assignment Γ)
    (hfirst : realizedType U.toPrestructure base first =
      parameterRestriction base U.toPrestructure (fun _ a => a) q) :
    ∃ a : ℕ → U.toPrestructure.Assignment Γ, a 0 = first ∧ IsMorleySequenceOver base q a ∧
      IsIndiscernibleOver base (fun i s (v : Context.Variable Γ s) => v.lookup (a i)) :=
  (hq.isTypeInvariantOver_of_stronglyHomogeneous hhom hκ hB).exists_indiscernible_isMorleySequenceOver_startingWith
    hsat hκ hB first hfirst

/-- Strong homogeneity matches any two finite Morley arrays of the same parameter-type-invariant type
by an automorphism fixing the named base. -/
theorem IsTypeInvariantOver.exists_automorphism_morleyArrays
    (hhom : IsStronglyHomogeneous U κ) (hκ : Cardinal.aleph0 ≤ κ)
    {base : ∀ s, B s → U.Carrier s} (hB : Cardinal.mk (Σ s, B s) < κ)
    {q : OverModel U.toPrestructure Γ} (hq : IsTypeInvariantOver base q)
    {k : ℕ} {a b : Fin k → U.toPrestructure.Assignment Γ}
    (ha : IsMorleyArrayOver base q a) (hb : IsMorleyArrayOver base q b) :
    ∃ σ : Isomorphism U.toPrestructure U.toPrestructure,
      (∀ s c, σ s (base s c) = base s c) ∧ ∀ i, σ.toEmbedding.mapAssignment (a i) = b i := by
  obtain ⟨σ, hσ⟩ := hhom (MorleyNames B Γ k) (morleyNames_small (Γ := Γ) hκ hB k)
    (morleyParameters base a) (morleyParameters base b) (hq.morleyArrays_sameType ha hb)
  refine ⟨σ, fun s c => hσ s (.inl c), fun i => ?_⟩
  funext j
  exact hσ (Γ j) (.inr (i, Context.Variable.ofIndex (Γ := Γ) j))

end

end ContinuousLogic.CompleteTypeSpace
