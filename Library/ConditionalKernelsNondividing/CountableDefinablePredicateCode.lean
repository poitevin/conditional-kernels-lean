import ConditionalKernelsNondividing.CountablePredicateNormalization
import ConditionalKernelsNondividing.FiniteFormulaParameterCodes
import Mathlib.Data.Nat.Pairing

/-! Representation of definable predicates in countable real-tuple quotient sorts. -/

namespace ContinuousLogic.CountablePredicateQuotient

open CountableDefinableMetricQuotient (RealContext Tuple prefixContext truncate)

noncomputable section

universe u v w x z

variable {L : Signature.{u, v, w}} {n : ℕ} {Ω : Context L n}
  {M : Prestructure.{u, v, w, x} L}

section

variable {m : ℕ → ℕ} (D : (k : ℕ) → Context L (m k)) (filler : L.SortType)

private def packedSort (ij : ℕ × ℕ) : L.SortType :=
  if hj : ij.2 < m ij.1 then D ij.1 ⟨ij.2, hj⟩ else filler

private def packedContext : RealContext L := fun i => packedSort D filler (Nat.unpair i)

private def packedEntry (a : ∀ k, M.Assignment (D k)) (ij : ℕ × ℕ) :
    M.Carrier (packedSort D filler ij) :=
  if hj : ij.2 < m ij.1 then
    (show D ij.1 ⟨ij.2, hj⟩ = packedSort D filler ij by simp [packedSort, hj]) ▸ a ij.1 ⟨ij.2, hj⟩
  else
    (show filler = packedSort D filler ij by simp [packedSort, hj]) ▸
      Classical.choice (M.carrierNonempty filler)

private def packedTuple (a : ∀ k, M.Assignment (D k)) : Tuple (packedContext D filler) M :=
  fun i => packedEntry D filler a (Nat.unpair i)

private theorem packedSort_eq {ij : ℕ × ℕ} {k : ℕ} (j : Fin (m k)) (h : ij = (k, j.val)) :
    packedSort D filler ij = D k j := by
  subst ij
  exact dif_pos j.isLt

private theorem packedEntry_eq (a : ∀ k, M.Assignment (D k)) {ij : ℕ × ℕ} {k : ℕ}
    (j : Fin (m k)) (h : ij = (k, j.val)) :
    (packedSort_eq D filler j h ▸ packedEntry D filler a ij : M.Carrier (D k j)) = a k j := by
  subst ij
  simp only [packedEntry, dif_pos j.isLt]
  exact eq_of_heq ((eqRec_heq (φ := M.Carrier) _ _).trans (eqRec_heq (φ := M.Carrier) _ _))

private def packedArity (k : ℕ) : ℕ :=
  (Finset.univ.sup fun j : Fin (m k) => Nat.pair k j.val) + 1

private def packedIndex (k : ℕ) (j : Fin (m k)) : Fin (packedArity (m := m) k) :=
  ⟨Nat.pair k j.val, Nat.lt_succ_of_le (Finset.le_sup
    (f := fun i : Fin (m k) => Nat.pair k i.val) (Finset.mem_univ j))⟩

private def packedRenaming (k : ℕ) :
    Context.Renaming (D k) (prefixContext (packedContext D filler) (packedArity (m := m) k))
  | _, .ofIndex j =>
    packedSort_eq D filler j (Nat.unpair_pair k j.val) ▸ .ofIndex (packedIndex k j)

private theorem pullAssignment_packedRenaming (a : ∀ k, M.Assignment (D k)) (k : ℕ) :
    Context.Renaming.pullAssignment (packedRenaming D filler k)
      (truncate (packedArity (m := m) k) (packedTuple D filler a)) = a k := by
  funext j
  let E := prefixContext (packedContext D filler) (packedArity (m := m) k)
  let v : Context.Variable E (packedSort D filler (Nat.unpair (Nat.pair k j.val))) :=
    Context.Variable.ofIndex (packedIndex k j)
  change (packedSort_eq D filler j (Nat.unpair_pair k j.val) ▸
    v).lookup
      (truncate (packedArity (m := m) k) (packedTuple D filler a)) = a k j
  rw [Context.Variable.lookup_castSort]
  exact packedEntry_eq D filler a j (Nat.unpair_pair k j.val)

private def packedSchema (f : (k : ℕ) → Formula L (Context.prepend (Context.sorts (D k)) Ω)) :
    Schema (packedContext D filler) Ω where
  arity := packedArity
  formulas k := renameParameters (packedRenaming D filler k) (f k)

private theorem stageValue_packedSchema (f : (k : ℕ) → Formula L (Context.prepend (Context.sorts (D k)) Ω))
    (a : ∀ k, M.Assignment (D k)) (b : M.Assignment Ω) (k : ℕ) :
    stageValue (packedSchema D filler f) M k (packedTuple D filler a) b =
      (f k).realize M (Context.prependSortsAssignment M (D k) (a k) Ω b) := by
  simp only [stageValue, packedSchema, realize_renameParameters, pullAssignment_packedRenaming]

end

/-- A representation of one predicate as an instance of a uniformly approximated family.
The countable tuple is a representative of the predicate's code in the completed quotient. -/
structure Representation (q : M.Assignment Ω → TruthValue) where
  context : RealContext L
  schema : Schema context Ω
  predicates : Predicates context Ω M
  approximates : Approximates schema predicates
  code : Tuple context M
  represents (b : M.Assignment Ω) : predicates code b = q b

namespace Representation

variable {q : M.Assignment Ω → TruthValue} (R : Representation q)

/-- The canonical parameter as a point of the quotient sort in the finitary expansion. -/
def canonicalParameter :=
  expandedCanonicalParameter R.schema R.predicates R.approximates R.code

/-- The automorphisms fixing the canonical parameter are exactly those preserving the predicate. -/
theorem fixes_canonicalParameter_iff (σ : Isomorphism M M) :
    CountableDefinableMetricQuotient.mapQuotientAutomorphism (distanceSchema R.schema)
      (predicateDistance R.predicates) (approximates_distanceSchema R.schema R.predicates R.approximates)
      (predicateDistance_isPseudometric R.predicates) σ none R.canonicalParameter =
        R.canonicalParameter ↔ ∀ b, q (σ.toEmbedding.mapAssignment b) = q b := by
  simpa only [canonicalParameter, R.represents] using
    fixes_expandedCanonicalParameter_iff R.schema R.predicates R.approximates σ R.code

end Representation

variable {Names : L.SortType → Type z} {parameter : ∀ s, Names s → M.Carrier s}

/-- Package a definable predicate's finite formula approximants in a single countable real tuple,
then normalize the formulas to obtain a uniformly approximated family in every model. -/
def ofDefinablePredicate [Nonempty L.SortType] (p : StructureDefinablePredicate L Names Ω M parameter) :
    Representation p.toFun := by
  let filler : L.SortType := Classical.choice inferInstance
  let φ (k : ℕ) := Classical.choose (p.exists_formula_uniformly_close (rawApproximationError_pos k))
  let D (k : ℕ) := (φ k).finiteCodeDomain
  let a (k : ℕ) := (φ k).restrictFormulaCode M parameter
  let F := packedSchema D filler (fun k => (φ k).finiteCodeEvaluationFormula)
  let code := packedTuple D filler a
  refine ⟨packedContext D filler, normalize F, normalizedPredicates F M, normalize_approximates F, code, ?_⟩
  intro b
  apply normalizedPredicates_eq_of_dist_le
  intro k
  change dist (stageValue (packedSchema D filler _) M k (packedTuple D filler a) b) (p.toFun b) ≤ _
  rw [stageValue_packedSchema]
  change dist ((φ k).finiteCodeEvaluationFormula.realize M
    (Context.prependSortsAssignment M (φ k).finiteCodeDomain (a k) Ω b)) (p.toFun b) ≤ _
  rw [(φ k).realize_finiteCodeEvaluationFormula,
    (φ k).value_eq_of_agree_on_finiteCodeNames M _ parameter
      ((φ k).extendFormulaCode_restrictFormulaCode_of_mem M parameter)]
  exact (Classical.choose_spec (p.exists_formula_uniformly_close (rawApproximationError_pos k)) b).le

end

end ContinuousLogic.CountablePredicateQuotient
