import ConditionalKernelsNondividing.CountableTupleNames
import ConditionalKernelsNondividing.IndexedTypeRealization

/-! Choosing a realization of Q restricted to the small model in Theorem 11.14.
All finite selections of the array are realized by the same tuple. -/

namespace NakanoLattices.MetricImaginaries

open ContinuousLogic ContinuousLogic.CompleteTypeSpace

noncomputable section
set_option autoImplicit false
universe v

variable {L : Signature.{0,0,0}} {P : Prestructure.{0,0,0,v} L}
  {B : L.SortType → Type v} {I : Type} {sorts : I → L.SortType}

/-- A formula on a selection uses either a base name or one of the
selected coordinate names, with repetitions allowed. -/
private def sourceName {n : ℕ} {Γ : Context L n} {Δ : ℕ → L.SortType}
    (names : ∀ j, CountableTupleNames B Δ (Γ j)) :
    {r : L.SortType} → TupleVariableSource Γ B r → CountableTupleNames B Δ r
  | _, .parameter p => .inl p
  | _, .variable (.ofIndex j) => names j

private theorem sourceName_value {n : ℕ} {Γ : Context L n} {Δ : ℕ → L.SortType}
    (base : ∀ r, B r → P.Carrier r) (d : ∀ i, P.Carrier (Δ i))
    (names : ∀ j, CountableTupleNames B Δ (Γ j)) {r : L.SortType} (a : TupleVariableSource Γ B r) :
    countableNamedParameters base d r (sourceName names a) =
      a.value P base (fun j => countableNamedParameters base d (Γ j) (names j)) := by
  cases a with
  | parameter => rfl
  | «variable» x => cases x; rfl

private theorem coordinate_value (base : ∀ r, B r → P.Carrier r)
    (x : ∀ i, P.Carrier (sorts i)) (f : ℕ → I) (n : ℕ) (i : I) (h : f n = i) :
    countableNamedParameters base (Γ := sorts ∘ f) (fun k => x (f k)) (sorts i)
      (.inr ⟨n, congrArg sorts h⟩) = x i := by
  subst i
  rfl

/-- Realize the restriction over a small family by saturation, using
an enumeration only to name the coordinates of a simultaneous realization. -/
theorem realize_small_restriction [Countable I] [Nonempty I]
    (q : IndexedGlobalType P sorts) {κ : Cardinal.{v}} (hsat : IsSaturated P κ)
    (hκ : Cardinal.aleph0 < κ) (base : ∀ r, B r → P.Carrier r)
    (hB : Cardinal.mk (Σ r, B r) < κ) :
    ∃ v : ∀ i, P.Carrier (sorts i), ∀ n indices,
      parameterRestriction base P (fun _ x => x) (q.finiteType n indices) =
        realizedType P base (fun k => v (indices k)) := by
  obtain ⟨f, hf⟩ := exists_surjective_nat I
  choose b hb using hf
  let N := q.realizationModel.toPrestructure
  let j := q.realizationEmbedding
  let x := q.realizationTuple
  let names : ∀ i, CountableTupleNames B (sorts ∘ f) (sorts i) :=
    fun i => .inr ⟨b i, congrArg sorts (hb i)⟩
  let src : ∀ r, B r → N.Carrier r := fun r a => j r (base r a)
  obtain ⟨d, hd⟩ := hsat.exists_countableTuple_namedParameters_of_elementaryEmbedding
    hκ.le j base hB (Δ := sorts ∘ f) (fun k => x (f k))
  let v := fun i => countableNamedParameters base d (sorts i) (names i)
  have hx (i : I) : countableNamedParameters src (Γ := sorts ∘ f) (fun k => x (f k))
      (sorts i) (names i) = x i := coordinate_value src x f (b i) i (hb i)
  refine ⟨v, ?_⟩
  intro n indices
  rw [← q.realization_type]
  apply CompleteTypeSpace.ext
  intro φ
  have hv := hd φ.formula (fun k => sourceName (Γ := sorts ∘ indices)
    (fun a => names (indices a)) (φ.source k))
  refine (φ.value_reindexParameters base N (fun r p => j r p) (fun k => x (indices k))).trans ?_
  simp only [sourceName_value] at hv
  have he := funext fun k => hx (indices k)
  exact (congrArg (φ.value N src) he.symm).trans hv

end
end NakanoLattices.MetricImaginaries
