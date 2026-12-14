import ContinuousLogic.Types.DefinableAutomorphism

/-! Extending a small partial elementary parameter map by a countable tuple of real elements. -/

namespace ContinuousLogic

noncomputable section

universe u v w x y z

variable {L : Signature.{u, v, w}}

/-- The original names together with the first `n` successively adjoined real coordinates. -/
def CountableStageNames (B : L.SortType → Type (max u z)) (Γ : ℕ → L.SortType) :
    ℕ → L.SortType → Type (max u z)
  | 0 => B
  | n + 1 => ExtendedParameters (CountableStageNames B Γ n) (Context.singleton (Γ n))

/-- Interpret the finite stages of a countable real tuple as parameter names. -/
def countableStageParameters {M : Prestructure.{u, v, w, x} L}
    {B : L.SortType → Type (max u z)} {Γ : ℕ → L.SortType}
    (base : ∀ s, B s → M.Carrier s) (a : ∀ i, M.Carrier (Γ i)) :
    (n : ℕ) → ∀ s, CountableStageNames B Γ n s → M.Carrier s
  | 0 => base
  | n + 1 => extendParameterInterpretation (countableStageParameters base a n)
      (M.singletonAssignment (Γ n) (a n))

/-- Agreement on every finite stage is equality of the full countable tuple diagram over the base. -/
def CountableTuplesHaveSameType
    {M : Prestructure.{u, v, w, x} L} {N : Prestructure.{u, v, w, y} L}
    {B : L.SortType → Type (max u z)} {Γ : ℕ → L.SortType}
    (source : ∀ s, B s → M.Carrier s) (target : ∀ s, B s → N.Carrier s)
    (a : ∀ i, M.Carrier (Γ i)) (b : ∀ i, N.Carrier (Γ i)) : Prop :=
  ∀ n, ParameterInterpretationsHaveSameType M N
    (countableStageParameters source a n) (countableStageParameters target b n)

/-- Every finite stage stays below any infinite cardinal controlling the original base. -/
theorem countableStageNames_small
    {κ : Cardinal.{max u v w y}} (hκ : Cardinal.aleph0 ≤ κ)
    {B : L.SortType → Type (max u v w y)}
    (hB : Cardinal.mk (Σ s, B s) < κ) (Γ : ℕ → L.SortType) (n : ℕ) :
    Cardinal.mk (Σ s, CountableStageNames.{u, v, w, max v w y} B Γ n s) < κ := by
  induction n with
  | zero => exact hB
  | succ n ih =>
    exact extendedParameters_small (Context.singleton (Γ n)) hκ ih

/-- Saturation extends any small partial elementary parameter map to a prescribed countable
real tuple. Each step uses only the original base and finitely many earlier coordinates;
no stability or homogeneity assumption is needed. -/
theorem IsSaturated.exists_countable_parameterExtension
    {M : Prestructure.{u, v, w, x} L} {N : Prestructure.{u, v, w, y} L}
    {κ : Cardinal.{max u v w y}} (hsat : IsSaturated N κ)
    (hκ : Cardinal.aleph0 ≤ κ)
    {B : L.SortType → Type (max u v w y)}
    (source : ∀ s, B s → M.Carrier s) (target : ∀ s, B s → N.Carrier s)
    (hB : Cardinal.mk (Σ s, B s) < κ)
    (hsame : ParameterInterpretationsHaveSameType M N source target)
    {Γ : ℕ → L.SortType} (a : ∀ i, M.Carrier (Γ i)) :
    ∃ b : ∀ i, N.Carrier (Γ i), CountableTuplesHaveSameType.{u, v, w, x, y, max v w y} source target a b := by
  let stage : (n : ℕ) →
      {f : ∀ s, CountableStageNames.{u, v, w, max v w y} B Γ n s → N.Carrier s //
        ParameterInterpretationsHaveSameType M N (countableStageParameters.{u, v, w, x, max v w y} source a n) f} :=
    Nat.rec ⟨target, hsame⟩ (fun n previous =>
      let hnext := hsat.exists_parameterExtension (countableStageParameters.{u, v, w, x, max v w y} source a n) previous.val
        (countableStageNames_small hκ hB Γ n) previous.property (M.singletonAssignment (Γ n) (a n))
      ⟨extendParameterInterpretation previous.val (Classical.choose hnext), Classical.choose_spec hnext⟩)
  let b (i : ℕ) : N.Carrier (Γ i) :=
    (stage (i + 1)).val (Γ i) (.inr (.ofIndex 0))
  have htarget : ∀ n, (stage n).val = countableStageParameters.{u, v, w, y, max v w y} target b n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      funext s name
      cases name with
      | inl name =>
        change (stage n).val s name = countableStageParameters.{u, v, w, y, max v w y} target b n s name
        exact congrFun (congrFun ih s) name
      | inr v =>
        cases v with
        | ofIndex i =>
          rw [Fin.fin_one_eq_zero i]
          rfl
  refine ⟨b, ?_⟩
  intro n
  rw [← htarget n]
  exact (stage n).property

/-- A countable real tuple in an elementary extension has a tuple of the same complete
countable diagram over every small named base in the saturated source. -/
theorem IsSaturated.exists_countableTuple_sameType_of_elementaryEmbedding
    {M : Prestructure.{u, v, w, x} L} {N : Prestructure.{u, v, w, y} L}
    {κ : Cardinal.{max u v w x}} (hsat : IsSaturated M κ)
    (hκ : Cardinal.aleph0 ≤ κ) (e : ElementaryEmbedding M N)
    {B : L.SortType → Type (max u v w x)} (base : ∀ s, B s → M.Carrier s)
    (hB : Cardinal.mk (Σ s, B s) < κ)
    {Γ : ℕ → L.SortType} (a : ∀ i, N.Carrier (Γ i)) :
    ∃ b : ∀ i, M.Carrier (Γ i),
      CountableTuplesHaveSameType.{u, v, w, y, x, max v w x} (fun s p => e s (base s p)) base a b := by
  apply hsat.exists_countable_parameterExtension hκ (fun s p => e s (base s p)) base hB ?_ a
  intro n Δ φ names
  exact (e.map_formula φ (fun i => base (Δ i) (names i))).symm

end

end ContinuousLogic
