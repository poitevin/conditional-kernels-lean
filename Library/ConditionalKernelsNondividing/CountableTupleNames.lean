import ConditionalKernelsNondividing.CountableTupleFormulas

/-! All coordinates of a countable real tuple as a single family of typed names. -/

namespace ContinuousLogic

noncomputable section

universe u v w x y z

variable {L : Signature.{u, v, w}}

/-- Original parameters together with a typed name for every countable-tuple coordinate. -/
def CountableTupleNames (B : L.SortType → Type (max u z)) (Γ : ℕ → L.SortType)
    (s : L.SortType) : Type (max u z) :=
  B s ⊕ {i : ℕ // Γ i = s}

/-- Each tuple index contributes exactly one typed coordinate name. -/
def countableCoordinateNamesEquiv (Γ : ℕ → L.SortType) :
    (Σ s, {i : ℕ // Γ i = s}) ≃ ℕ where
  toFun p := p.2.val
  invFun i := ⟨Γ i, ⟨i, rfl⟩⟩
  left_inv := by rintro ⟨s, i, rfl⟩; rfl
  right_inv := by intro i; rfl

/-- The full typed-name family consists of the base names and one countable set. -/
def countableTupleNamesEquiv (B : L.SortType → Type (max u z)) (Γ : ℕ → L.SortType) :
    (Σ s, CountableTupleNames.{u, v, w, z} B Γ s) ≃ (Σ s, B s) ⊕ ℕ :=
  (Equiv.sigmaSumDistrib B (fun s => {i : ℕ // Γ i = s})).trans
    (Equiv.sumCongr (Equiv.refl _) (countableCoordinateNamesEquiv Γ))

/-- Adjoining all coordinate names adds exactly countably many typed names. -/
theorem mk_countableTupleNames (B : L.SortType → Type (max u z)) (Γ : ℕ → L.SortType) :
    Cardinal.mk (Σ s, CountableTupleNames.{u, v, w, z} B Γ s) =
      Cardinal.mk (Σ s, B s) + Cardinal.aleph0 := by
  simpa only [Cardinal.mk_sum, Cardinal.lift_id'.{0, max u z}, Cardinal.mk_nat, Cardinal.lift_aleph0] using
    Cardinal.mk_congr (countableTupleNamesEquiv B Γ)

/-- A small base stays small after adjoining a countable tuple at an uncountable cardinal. -/
theorem countableTupleNames_small {κ : Cardinal.{max u z}}
    (hκ : Cardinal.aleph0 < κ) {B : L.SortType → Type (max u z)}
    (hB : Cardinal.mk (Σ s, B s) < κ) (Γ : ℕ → L.SortType) :
    Cardinal.mk (Σ s, CountableTupleNames.{u, v, w, z} B Γ s) < κ := by
  rw [mk_countableTupleNames]
  exact Cardinal.add_lt_of_lt hκ.le hB hκ

/-- Interpret the full coordinate-name family, transporting each coordinate to its named sort. -/
def countableNamedParameters {M : Prestructure.{u, v, w, x} L}
    {B : L.SortType → Type (max u z)} {Γ : ℕ → L.SortType}
    (base : ∀ s, B s → M.Carrier s) (a : ∀ i, M.Carrier (Γ i)) :
    ∀ s, CountableTupleNames.{u, v, w, z} B Γ s → M.Carrier s
  | _, .inl b => base _ b
  | _, .inr ⟨i, h⟩ => h ▸ a i

/-- The coordinate index of a name, with zero assigned to original base names. -/
def countableNameIndex {B : L.SortType → Type (max u z)} {Γ : ℕ → L.SortType}
    {s : L.SortType} : CountableTupleNames.{u, v, w, z} B Γ s → ℕ
  | .inl _ => 0
  | .inr p => p.val

/-- Put any bounded full coordinate name into a finite stage. -/
def countableNameAtStage (B : L.SortType → Type (max u z)) (Γ : ℕ → L.SortType)
    (n : ℕ) {s : L.SortType} (name : CountableTupleNames.{u, v, w, z} B Γ s)
    (hbound : countableNameIndex name < n) : CountableStageNames.{u, v, w, z} B Γ n s :=
  match name with
  | .inl b => countableBaseName B Γ n s b
  | .inr ⟨i, h⟩ => h ▸ countablePointName B Γ n ⟨i, hbound⟩

/-- View each finite-stage name as a name in the full countable family. -/
def countableStageName (B : L.SortType → Type (max u z)) (Γ : ℕ → L.SortType) :
    (n : ℕ) → ∀ s, CountableStageNames.{u, v, w, z} B Γ n s → CountableTupleNames.{u, v, w, z} B Γ s
  | 0, _, b => .inl b
  | n + 1, _, .inl b => countableStageName B Γ n _ b
  | n + 1, _, .inr (.ofIndex _) => .inr ⟨n, rfl⟩

variable {M : Prestructure.{u, v, w, x} L}
  {B : L.SortType → Type (max u z)} {Γ : ℕ → L.SortType}

/-- Evaluation does not depend on which sufficiently large finite stage holds the name. -/
theorem countableStageParameters_nameAtStage
    (base : ∀ s, B s → M.Carrier s) (a : ∀ i, M.Carrier (Γ i))
    (n : ℕ) {s : L.SortType} (name : CountableTupleNames.{u, v, w, z} B Γ s)
    (hbound : countableNameIndex name < n) :
    countableStageParameters.{u, v, w, x, z} base a n s (countableNameAtStage B Γ n name hbound) =
      countableNamedParameters.{u, v, w, x, z} base a s name := by
  rcases name with b | ⟨i, rfl⟩
  · exact countableStageParameters_baseName base a n s b
  · exact countableStageParameters_pointName base a n ⟨i, hbound⟩

/-- Interpreting a finite-stage name in the full family preserves its value. -/
theorem countableNamedParameters_stageName
    (base : ∀ s, B s → M.Carrier s) (a : ∀ i, M.Carrier (Γ i)) :
    ∀ (n : ℕ) (s : L.SortType) (name : CountableStageNames.{u, v, w, z} B Γ n s),
      countableNamedParameters.{u, v, w, x, z} base a s (countableStageName B Γ n s name) =
        countableStageParameters.{u, v, w, x, z} base a n s name := by
  intro n
  induction n with
  | zero => intro s name; rfl
  | succ n ih =>
    intro s name
    cases name with
    | inl name => exact ih s name
    | inr v =>
      cases v with
      | ofIndex i =>
        rw [Fin.fin_one_eq_zero i]
        rfl

variable {N : Prestructure.{u, v, w, y} L}
  {source : ∀ s, B s → M.Carrier s} {target : ∀ s, B s → N.Carrier s}
  {a : ∀ i, M.Carrier (Γ i)} {b : ∀ i, N.Carrier (Γ i)}

/-- Agreement of all finite stages preserves formulas naming any finite selection of the
countably many coordinates, with repetition and arbitrary coordinate order allowed. -/
theorem CountableTuplesHaveSameType.namedParameters
    (h : CountableTuplesHaveSameType.{u, v, w, x, y, z} source target a b) :
    ParameterInterpretationsHaveSameType M N
      (countableNamedParameters.{u, v, w, x, z} source a)
      (countableNamedParameters.{u, v, w, y, z} target b) := by
  intro m Δ φ names
  let n := (Finset.univ.sup fun j => countableNameIndex (names j)) + 1
  have hbound (j : Fin m) : countableNameIndex (names j) < n :=
    Nat.lt_succ_of_le (Finset.le_sup (f := fun j => countableNameIndex (names j)) (Finset.mem_univ j))
  let stageNames := fun j => countableNameAtStage B Γ n (names j) (hbound j)
  have hv := h n φ stageNames
  simpa only [stageNames, countableStageParameters_nameAtStage] using hv

/-- Full coordinate-name agreement is exactly agreement at every finite stage. -/
theorem countableTuplesHaveSameType_iff_namedParameters :
    CountableTuplesHaveSameType.{u, v, w, x, y, z} source target a b ↔
      ParameterInterpretationsHaveSameType M N
        (countableNamedParameters.{u, v, w, x, z} source a)
        (countableNamedParameters.{u, v, w, y, z} target b) := by
  refine ⟨fun h => h.namedParameters, ?_⟩
  intro h n m Δ φ names
  have hv := h φ (fun j => countableStageName B Γ n _ (names j))
  simpa only [countableNamedParameters_stageName] using hv

/-- Saturation returns a countable tuple from an elementary extension while preserving the
complete diagram of all its coordinate names over a small base. No homogeneity is needed. -/
theorem IsSaturated.exists_countableTuple_namedParameters_of_elementaryEmbedding
    {κ : Cardinal.{max u v w x}} (hsat : IsSaturated M κ) (hκ : Cardinal.aleph0 ≤ κ)
    (e : ElementaryEmbedding M N)
    {Names : L.SortType → Type (max u v w x)} (parameter : ∀ s, Names s → M.Carrier s)
    (hNames : Cardinal.mk (Σ s, Names s) < κ)
    {Δ : ℕ → L.SortType} (c : ∀ i, N.Carrier (Δ i)) :
    ∃ d : ∀ i, M.Carrier (Δ i),
      ParameterInterpretationsHaveSameType N M
        (countableNamedParameters.{u, v, w, y, max v w x} (fun s p => e s (parameter s p)) c)
        (countableNamedParameters.{u, v, w, x, max v w x} parameter d) := by
  obtain ⟨d, hd⟩ := hsat.exists_countableTuple_sameType_of_elementaryEmbedding hκ e parameter hNames c
  exact ⟨d, hd.namedParameters⟩

end

end ContinuousLogic
