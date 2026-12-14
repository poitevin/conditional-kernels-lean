import ConditionalKernelsNondividing.CountableParameterExtensions
import ConditionalKernelsNondividing.CountableDefinableMetricQuotient

/-! Formula values of finite prefixes of countable real tuples. -/

namespace ContinuousLogic

open CountableDefinableMetricQuotient (prefixContext truncate)

noncomputable section

universe u v w x y z

variable {L : Signature.{u, v, w}}

/-- Regard an original parameter name as a name at any finite countable-tuple stage. -/
def countableBaseName (B : L.SortType → Type (max u z)) (Γ : ℕ → L.SortType) :
    (n : ℕ) → ∀ s, B s → CountableStageNames.{u, v, w, z} B Γ n s
  | 0, _, b => b
  | n + 1, s, b => .inl (countableBaseName B Γ n s b)

/-- The name of one of the first `n` coordinates in the finite stage. -/
def countablePointName (B : L.SortType → Type (max u z)) (Γ : ℕ → L.SortType) :
    (n : ℕ) → (i : Fin n) → CountableStageNames.{u, v, w, z} B Γ n (Γ i.val)
  | 0, i => Fin.elim0 i
  | n + 1, i => Fin.lastCases
      (motive := fun j => CountableStageNames.{u, v, w, z} B Γ (n + 1) (Γ j.val))
      (.inr (.ofIndex 0)) (fun j => .inl (countablePointName B Γ n j)) i

/-- Convert a finite-prefix formula source into its finite-stage name. -/
def countableSourceName (B : L.SortType → Type (max u z)) (Γ : ℕ → L.SortType) (n : ℕ) :
    {s : L.SortType} → TupleVariableSource (prefixContext Γ n) B s →
      CountableStageNames.{u, v, w, z} B Γ n s
  | _, .parameter b => countableBaseName B Γ n _ b
  | _, .variable (.ofIndex i) => countablePointName B Γ n i

variable {M : Prestructure.{u, v, w, x} L}
  {B : L.SortType → Type (max u z)} {Γ : ℕ → L.SortType}
  (base : ∀ s, B s → M.Carrier s) (a : ∀ i, M.Carrier (Γ i))

@[simp]
theorem countableStageParameters_baseName (n : ℕ) (s : L.SortType) (b : B s) :
    countableStageParameters.{u, v, w, x, z} base a n s (countableBaseName B Γ n s b) = base s b := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

@[simp]
theorem countableStageParameters_pointName : ∀ (n : ℕ) (i : Fin n),
    countableStageParameters.{u, v, w, x, z} base a n (Γ i.val) (countablePointName B Γ n i) = a i.val := by
  intro n
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [countablePointName, Fin.lastCases_last, Fin.val_last, countableStageParameters,
        extendParameterInterpretation, Context.Variable.lookup, Prestructure.singletonAssignment]
    · simpa only [countablePointName, Fin.lastCases_castSucc, countableStageParameters,
        extendParameterInterpretation] using ih j

@[simp]
theorem countableStageParameters_sourceName (n : ℕ) {s : L.SortType}
    (source : TupleVariableSource (prefixContext Γ n) B s) :
    countableStageParameters.{u, v, w, x, z} base a n s (countableSourceName B Γ n source) =
      source.value M base (truncate n a) := by
  cases source with
  | parameter b => exact countableStageParameters_baseName base a n s b
  | «variable» v =>
    cases v with
    | ofIndex i => exact countableStageParameters_pointName base a n i

/-- Countable-diagram agreement preserves every parameterized formula on any finite prefix. -/
theorem CountableTuplesHaveSameType.formulaValue_eq_prefix
    {N : Prestructure.{u, v, w, y} L}
    {source : ∀ s, B s → M.Carrier s} {target : ∀ s, B s → N.Carrier s}
    {a : ∀ i, M.Carrier (Γ i)} {b : ∀ i, N.Carrier (Γ i)}
    (h : CountableTuplesHaveSameType.{u, v, w, x, y, z} source target a b)
    (n : ℕ) (φ : ParameterizedFormula L B (prefixContext Γ n)) :
    φ.value M source (truncate n a) = φ.value N target (truncate n b) := by
  have hv := h n φ.formula (fun i => countableSourceName B Γ n (φ.source i))
  simpa only [countableStageParameters_sourceName, ParameterizedFormula.value,
    ParameterizedFormula.assignment] using hv

/-- The countable-tuple transfer from an elementary extension preserves all finite-prefix
formula values over the named base inside the saturated source. -/
theorem IsSaturated.exists_countableTuple_formulaValues_of_elementaryEmbedding
    {N : Prestructure.{u, v, w, y} L}
    {κ : Cardinal.{max u v w x}} (hsat : IsSaturated M κ)
    (hκ : Cardinal.aleph0 ≤ κ) (e : ElementaryEmbedding M N)
    {Names : L.SortType → Type (max u v w x)} (parameter : ∀ s, Names s → M.Carrier s)
    (hNames : Cardinal.mk (Σ s, Names s) < κ)
    {Δ : ℕ → L.SortType} (c : ∀ i, N.Carrier (Δ i)) :
    ∃ d : ∀ i, M.Carrier (Δ i), ∀ (n : ℕ) (φ : ParameterizedFormula L Names (prefixContext Δ n)),
      φ.value N (fun s p => e s (parameter s p)) (truncate n c) =
        φ.value M parameter (truncate n d) := by
  obtain ⟨d, hd⟩ := hsat.exists_countableTuple_sameType_of_elementaryEmbedding hκ e parameter hNames c
  exact ⟨d, fun n φ => hd.formulaValue_eq_prefix n φ⟩

end

end ContinuousLogic
