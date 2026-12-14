import ConditionalKernelsNondividing.DefinableNondividing

/-! Morley sequences from invariance under equality of parameter types. -/

namespace ContinuousLogic.CompleteTypeSpace

open Set

noncomputable section

universe u v w x

variable {L : Signature.{u, v, w}} {M : Prestructure.{u, v, w, x} L}
  {B : L.SortType → Type (max u v w x)} {n : ℕ} {Γ : Context L n}

/-- A global type respects equality of joint parameter types over a named base.
This formulation does not ask that a parameter correspondence extend to an automorphism. -/
def IsTypeInvariantOver (base : ∀ s, B s → M.Carrier s) (q : OverModel M Γ) : Prop :=
  ∀ (A : L.SortType → Type (max u v w x)) (first second : ∀ s, A s → M.Carrier s),
    ParameterInterpretationsHaveSameType M M
      (fun s => Sum.elim (base s) (first s)) (fun s => Sum.elim (base s) (second s)) →
    ∀ φ : ParameterizedFormula L A Γ,
      q.1 (φ.reindexParameters first) = q.1 (φ.reindexParameters second)

theorem HasDefinableFormulaSections.isTypeInvariantOver
    {base : ∀ s, B s → M.Carrier s} {q : OverModel M Γ}
    (hq : HasDefinableFormulaSections base q) : IsTypeInvariantOver base q :=
  fun _ first second htype φ => hq.value_eq_of_parameterSameType first second htype φ

theorem FinitelySatisfiableIn.isTypeInvariantOver
    {base : ∀ s, B s → M.Carrier s} {q : OverModel M Γ}
    (hq : FinitelySatisfiableIn base q) : IsTypeInvariantOver base q :=
  fun _ first second htype φ => hq.value_eq_of_parameterSameType first second htype φ

/-- Names for the base and a finite list of tuples. -/
abbrev MorleyNames (B : L.SortType → Type (max u v w x)) (Γ : Context L n) (k : ℕ) :=
  fun s => B s ⊕ (Fin k × Context.Variable Γ s)

/-- Interpret the base and the coordinates of a finite tuple list. -/
def morleyParameters (base : ∀ s, B s → M.Carrier s) {k : ℕ} (a : Fin k → M.Assignment Γ) :
    ∀ s, MorleyNames B Γ k s → M.Carrier s :=
  fun s => Sum.elim (base s) (fun j => j.2.lookup (a j.1))

/-- Every member realizes the given global type over the base and every finite list of earlier members. -/
def IsMorleySequenceOver (base : ∀ s, B s → M.Carrier s) (q : OverModel M Γ)
    (a : ℕ → M.Assignment Γ) : Prop :=
  ∀ (k : ℕ) (previous : Fin k → ℕ) (i : ℕ), (∀ j, previous j < i) →
    ∀ φ : ParameterizedFormula L (MorleyNames B Γ k) Γ,
      φ.value M (morleyParameters base (a ∘ previous)) (a i) =
        q.1 (φ.reindexParameters (morleyParameters base (a ∘ previous)))

/-- Each member of a Morley sequence realizes the original type over the base. -/
theorem IsMorleySequenceOver.realizedType_eq
    {base : ∀ s, B s → M.Carrier s} {q : OverModel M Γ} {a : ℕ → M.Assignment Γ}
    (ha : IsMorleySequenceOver base q a) (i : ℕ) :
    realizedType M base (a i) = parameterRestriction base M (fun _ a => a) q := by
  apply CompleteTypeSpace.ext
  intro φ
  have hv := ha 0 (fun j => Fin.elim0 j) i (fun j => Fin.elim0 j)
    (φ.reindexParameters (fun _ b => Sum.inl b))
  simpa only [ParameterizedFormula.value_reindexParameters, reindexParameters_reindexParameters,
    morleyParameters, Sum.elim_inl] using hv

/-- Every increasing subsequence of a Morley sequence follows the same global type. -/
theorem IsMorleySequenceOver.comp_strictMono
    {base : ∀ s, B s → M.Carrier s} {q : OverModel M Γ} {a : ℕ → M.Assignment Γ}
    (ha : IsMorleySequenceOver base q a) {f : ℕ → ℕ} (hf : StrictMono f) :
    IsMorleySequenceOver base q (a ∘ f) := by
  intro k previous i hbefore φ
  exact ha k (f ∘ previous) (f i) (fun j => hf (hbefore j)) φ

/-- A finite Morley array realizes the type successively over each entire earlier prefix. -/
def IsMorleyArrayOver (base : ∀ s, B s → M.Carrier s) (q : OverModel M Γ) :
    {k : ℕ} → (Fin k → M.Assignment Γ) → Prop
  | 0, _ => True
  | k + 1, a => IsMorleyArrayOver base q (fun j => a j.castSucc) ∧
    ∀ φ : ParameterizedFormula L (MorleyNames B Γ k) Γ,
      φ.value M (morleyParameters base (fun j => a j.castSucc)) (a (Fin.last k)) =
        q.1 (φ.reindexParameters (morleyParameters base (fun j => a j.castSucc)))

/-- Append one realization over the base and the old prefix to a finite Morley array. -/
theorem IsMorleyArrayOver.snoc
    {base : ∀ s, B s → M.Carrier s} {q : OverModel M Γ} {k : ℕ} {a : Fin k → M.Assignment Γ}
    (ha : IsMorleyArrayOver base q a) (b : M.Assignment Γ)
    (hb : ∀ φ : ParameterizedFormula L (MorleyNames B Γ k) Γ,
      φ.value M (morleyParameters base a) b = q.1 (φ.reindexParameters (morleyParameters base a))) :
    IsMorleyArrayOver base q (Fin.snoc (α := fun _ => M.Assignment Γ) a b) := by
  constructor
  · simpa only [Fin.snoc_castSucc] using ha
  · intro φ
    simpa only [Fin.snoc_castSucc, Fin.snoc_last] using hb φ

/-- Every increasing finite selection of a Morley sequence is a finite Morley array. -/
theorem IsMorleySequenceOver.isMorleyArrayOver
    {base : ∀ s, B s → M.Carrier s} {q : OverModel M Γ} {a : ℕ → M.Assignment Γ}
    (ha : IsMorleySequenceOver base q a) {k : ℕ} (indices : Fin k → ℕ) (hindices : StrictMono indices) :
    IsMorleyArrayOver base q (a ∘ indices) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    constructor
    · exact ih (fun j => indices j.castSucc) (fun i j hij => hindices (Fin.castSucc_lt_castSucc_iff.mpr hij))
    · intro φ
      exact ha k (fun j => indices j.castSucc) (indices (Fin.last k))
        (fun j => hindices (Fin.castSucc_lt_last j)) φ

private def lastSource {k : ℕ} {s : L.SortType} :
    MorleyNames B Γ (k + 1) s → TupleVariableSource Γ (MorleyNames B Γ k) s
  | .inl b => .parameter (.inl b)
  | .inr (j, v) => Fin.lastCases (.variable v) (fun i => .parameter (.inr (i, v))) j

private theorem lastSource_value (base : ∀ s, B s → M.Carrier s) {k : ℕ}
    (a : Fin (k + 1) → M.Assignment Γ) {s : L.SortType} (name : MorleyNames B Γ (k + 1) s) :
    (lastSource name).value M (morleyParameters base (fun j => a j.castSucc)) (a (Fin.last k)) =
      morleyParameters base a s name := by
  cases name with
  | inl b => rfl
  | inr j =>
    rcases j with ⟨j, v⟩
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [lastSource, Fin.lastCases_last, TupleVariableSource.value, morleyParameters, Sum.elim_inr]
    · simp only [lastSource, Fin.lastCases_castSucc, TupleVariableSource.value, morleyParameters, Sum.elim_inr]

/-- The finite Morley array type is determined by the base and the global parameter-type-invariant type.
No saturation, homogeneity, or stability is needed for this uniqueness. -/
theorem IsTypeInvariantOver.morleyArrays_sameType
    {base : ∀ s, B s → M.Carrier s} {q : OverModel M Γ} (hq : IsTypeInvariantOver base q)
    {k : ℕ} {a b : Fin k → M.Assignment Γ}
    (ha : IsMorleyArrayOver base q a) (hb : IsMorleyArrayOver base q b) :
    ParameterInterpretationsHaveSameType M M (morleyParameters base a) (morleyParameters base b) := by
  induction k with
  | zero =>
    intro m Δ φ names
    apply congrArg (φ.realize M)
    funext i
    cases names i with
    | inl c => rfl
    | inr j => exact Fin.elim0 j.1
  | succ k ih =>
    have hprefix : ParameterInterpretationsHaveSameType M M
        (morleyParameters base (fun j => a j.castSucc)) (morleyParameters base (fun j => b j.castSucc)) :=
      ih ha.1 hb.1
    intro m Δ φ names
    let ψ : ParameterizedFormula L (MorleyNames B Γ k) Γ :=
      ⟨m, Δ, (fun i => lastSource (names i)), φ⟩
    have hvalue (tuple : Fin (k + 1) → M.Assignment Γ) :
        φ.realize M (fun i => morleyParameters base tuple (Δ i) (names i)) =
          ψ.value M (morleyParameters base (fun j => tuple j.castSucc)) (tuple (Fin.last k)) := by
      apply congrArg (φ.realize M)
      funext i
      exact (lastSource_value base tuple (names i)).symm
    have hdoubled : ParameterInterpretationsHaveSameType M M
        (fun s => Sum.elim (base s) (morleyParameters base (fun j => a j.castSucc) s))
        (fun s => Sum.elim (base s) (morleyParameters base (fun j => b j.castSucc) s)) := by
      intro d Ξ χ ns
      let collapse (s : L.SortType) : B s ⊕ MorleyNames B Γ k s → MorleyNames B Γ k s :=
        Sum.elim Sum.inl id
      have hc (tuple : Fin k → M.Assignment Γ) (s : L.SortType)
          (c : B s ⊕ MorleyNames B Γ k s) :
          Sum.elim (base s) (morleyParameters base tuple s) c =
            morleyParameters base tuple s (collapse s c) := by
        cases c <;> rfl
      simpa only [hc] using hprefix χ (fun i => collapse (Ξ i) (ns i))
    have htype := hq (MorleyNames B Γ k) (morleyParameters base (fun j => a j.castSucc))
      (morleyParameters base (fun j => b j.castSucc)) hdoubled ψ
    exact (hvalue a).trans ((ha.2 ψ).trans (htype.trans ((hb.2 ψ).symm.trans (hvalue b).symm)))

/-- The recursive realization property of a type invariant under parameter types forces
indiscernibility. This proof requires no saturation, homogeneity, or stability. -/
theorem IsTypeInvariantOver.isIndiscernibleOver_of_isMorleySequence
    {base : ∀ s, B s → M.Carrier s} {q : OverModel M Γ} (hq : IsTypeInvariantOver base q)
    {a : ℕ → M.Assignment Γ} (ha : IsMorleySequenceOver base q a) :
    IsIndiscernibleOver base (fun i s (v : Context.Variable Γ s) => v.lookup (a i)) := by
  intro k first second hfirst hsecond
  exact hq.morleyArrays_sameType (ha.isMorleyArrayOver first hfirst) (ha.isMorleyArrayOver second hsecond)

end

end ContinuousLogic.CompleteTypeSpace
