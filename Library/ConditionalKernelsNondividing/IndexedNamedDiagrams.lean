import ConditionalKernelsNondividing.IndexedTypeRealization
import ConditionalKernelsNondividing.CountableTupleNames

/-! Named countable diagrams of realizations of coherent indexed types. -/

namespace ContinuousLogic

noncomputable section

open CountableDefinableMetricQuotient (prefixContext truncate)

universe u v w x y z

variable {L : Signature.{u, v, w}} {B : L.SortType → Type (max u z)}
    {Γ : ℕ → L.SortType}

/-- Express a bounded coordinate name as an object-variable source in a finite prefix. -/
def countableNameSourceAtPrefix (n : ℕ) {s : L.SortType}
    (name : CountableTupleNames.{u, v, w, z} B Γ s) (hbound : countableNameIndex name < n) :
    TupleVariableSource (prefixContext Γ n) B s :=
  match name with
  | .inl b => .parameter b
  | .inr ⟨i, hsort⟩ => hsort ▸ .variable (.ofIndex ⟨i, hbound⟩)

theorem countableNameSourceAtPrefix_value
    (M : Prestructure.{u, v, w, x} L) (parameter : ∀ s, B s → M.Carrier s)
    (tuple : ∀ i, M.Carrier (Γ i)) (n : ℕ) {s : L.SortType}
    (name : CountableTupleNames.{u, v, w, z} B Γ s) (hbound : countableNameIndex name < n) :
    (countableNameSourceAtPrefix n name hbound).value M parameter (truncate n tuple) =
      countableNamedParameters parameter tuple s name := by
  rcases name with b | ⟨i, rfl⟩ <;> rfl

/-- Equality of all parameterized finite-prefix formulas is equality of the full
countable named diagram, including repetitions and arbitrary orders of coordinates. -/
theorem namedParameters_sameType_of_prefix_formulaValues
    {M : Prestructure.{u, v, w, x} L} {N : Prestructure.{u, v, w, y} L}
    {source : ∀ s, B s → M.Carrier s} {target : ∀ s, B s → N.Carrier s}
    {a : ∀ i, M.Carrier (Γ i)} {b : ∀ i, N.Carrier (Γ i)}
    (h : ∀ n (φ : ParameterizedFormula L B (prefixContext Γ n)),
      φ.value M source (truncate n a) = φ.value N target (truncate n b)) :
    ParameterInterpretationsHaveSameType M N (countableNamedParameters source a)
      (countableNamedParameters target b) := by
  intro m Δ φ names
  let n := (Finset.univ.sup fun j => countableNameIndex (names j)) + 1
  have hbound (j : Fin m) : countableNameIndex (names j) < n :=
    Nat.lt_succ_of_le (Finset.le_sup (f := fun j => countableNameIndex (names j)) (Finset.mem_univ j))
  let ψ : ParameterizedFormula L B (prefixContext Γ n) :=
    ⟨m, Δ, fun j => countableNameSourceAtPrefix n (names j) (hbound j), φ⟩
  have hM : ψ.value M source (truncate n a) =
      φ.realize M (fun j => countableNamedParameters source a _ (names j)) := by
    apply congrArg (φ.realize M)
    funext j
    exact countableNameSourceAtPrefix_value M source a n (names j) (hbound j)
  have hN : ψ.value N target (truncate n b) =
      φ.realize N (fun j => countableNamedParameters target b _ (names j)) := by
    apply congrArg (φ.realize N)
    funext j
    exact countableNameSourceAtPrefix_value N target b n (names j) (hbound j)
  exact hM.symm.trans ((h n ψ).trans hN)

namespace CompleteTypeSpace.IndexedGlobalType

variable {M : Prestructure.{u, v, w, x} L} {N : Prestructure.{u, v, w, y} L}
    (q : IndexedGlobalType M Γ) (e : ElementaryEmbedding M N)
    (tuple : ∀ i, N.Carrier (Γ i))
    (hreal : ∀ n indices, typeOfElementaryExtension (parameter := fun _ a => a) e
      (fun j => tuple (indices j)) = q.finiteType n indices)
    (parameter : ∀ s, B s → M.Carrier s)

include hreal in
/-- An indexed realization preserves the whole countable diagram over its named
base whenever all finite restrictions extend the prescribed base tuple type. -/
theorem namedParameters_sameType_of_restriction
    (original : ∀ i, M.Carrier (Γ i))
    (hbase : ∀ n indices, parameterRestriction parameter M (fun _ a => a) (q.finiteType n indices) =
      realizedType M parameter (fun j => original (indices j))) :
    ParameterInterpretationsHaveSameType M N (countableNamedParameters parameter original)
      (countableNamedParameters (fun s p => e s (parameter s p)) tuple) := by
  apply namedParameters_sameType_of_prefix_formulaValues
  intro n φ
  let indices : Fin n → ℕ := fun j => j.val
  have hleft := congrFun (congrArg Subtype.val (hbase n indices)) φ
  have hright := congrFun (congrArg Subtype.val (hreal n indices)) (φ.reindexParameters parameter)
  change (q.finiteType n indices).1 (φ.reindexParameters parameter) =
    φ.value M parameter (truncate n original) at hleft
  change (φ.reindexParameters parameter).value N (fun s p => e s p) (truncate n tuple) = _ at hright
  exact hleft.symm.trans (hright.symm.trans
    (φ.value_reindexParameters parameter N (fun s p => e s p) (truncate n tuple)))

include hreal in
/-- Fixing every finite global restriction implies invariance of the entire
countable named diagram of a realizing tuple, even over arbitrary source names. -/
theorem namedParameters_sameType_of_invariant
    (σ : Isomorphism M M)
    (hσ : ∀ n indices, pullbackAlong (ElementaryEmbedding.ofIsomorphism σ)
      (q.finiteType n indices) = q.finiteType n indices) :
    ParameterInterpretationsHaveSameType N N
      (countableNamedParameters (fun s p => e s (parameter s p)) tuple)
      (countableNamedParameters (fun s p => e s (σ s (parameter s p))) tuple) := by
  apply namedParameters_sameType_of_prefix_formulaValues
  intro n φ
  let indices : Fin n → ℕ := fun j => j.val
  let ψ := φ.reindexParameters parameter
  have hleft := congrFun (congrArg Subtype.val (hreal n indices)) ψ
  have hright := congrFun (congrArg Subtype.val (hreal n indices))
    (ψ.reindexParameters (fun s p => σ s p))
  have hfixed := congrFun (congrArg Subtype.val (hσ n indices)) ψ
  rw [pullbackAlong_val] at hfixed
  change ψ.value N (fun s p => e s p) (truncate n tuple) = _ at hleft
  change (ψ.reindexParameters (fun s p => σ s p)).value N (fun s p => e s p)
    (truncate n tuple) = _ at hright
  exact (φ.value_reindexParameters parameter N (fun s p => e s p) (truncate n tuple)).symm.trans
    ((hleft.trans (hfixed.symm.trans hright.symm)).trans
      ((ψ.value_reindexParameters (fun s p => σ s p) N (fun s p => e s p) (truncate n tuple)).trans
        (φ.value_reindexParameters parameter N (fun s p => e s (σ s p)) (truncate n tuple))))

end CompleteTypeSpace.IndexedGlobalType

end

end ContinuousLogic
