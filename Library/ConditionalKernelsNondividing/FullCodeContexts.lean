import ConditionalKernelsNondividing.CountableCodeContexts
import Mathlib.Logic.Denumerable

/-! Countable real coordinate contexts for full codes and finite mixed code arrays. -/

namespace ContinuousLogic.CountableDefinableMetricQuotientFamily

noncomputable section

open CountableDefinableMetricQuotient (Tuple)

universe u v w a b x

variable {L : Signature.{u, v, w}} {ι : Type a} (F : Schema L ι)

/-- The countable real context of a full code, repeating a real sort when necessary. -/
def fullCodeContext : (signature F).SortType → ℕ → L.SortType
  | .inl r, _ => r
  | .inr i, n => F.domain i n

/-- Write a full code as a countable real tuple in its fixed context. -/
def fullCodeTuple {M : Prestructure.{u, v, w, x} L} :
    {s : (signature F).SortType} → ValueCode F M s → Tuple (fullCodeContext F s) M
  | .inl _, c => fun _ => c
  | .inr _, c => c

/-- Recover a full code; for a real code only coordinate zero is used. -/
def valueCodeOfFullTuple {M : Prestructure.{u, v, w, x} L} :
    (s : (signature F).SortType) → Tuple (fullCodeContext F s) M → ValueCode F M s
  | .inl _, c => c 0
  | .inr _, c => c

@[simp]
theorem valueCodeOfFullTuple_fullCodeTuple {M : Prestructure.{u, v, w, x} L}
    {s : (signature F).SortType} (c : ValueCode F M s) :
    valueCodeOfFullTuple F s (fullCodeTuple F c) = c := by
  cases s <;> rfl

/-- The existing sigma-valued coordinate enumeration has this fixed real sort. -/
theorem codeCoordinate_eq_fullCodeTuple {M : Prestructure.{u, v, w, x} L}
    {s : (signature F).SortType} (c : ValueCode F M s) (n : ℕ) :
    codeCoordinate F c n = ⟨fullCodeContext F s n, fullCodeTuple F c n⟩ := by
  cases s <;> rfl

/-- The coordinate read by a finite code block. Real blocks always read coordinate zero. -/
def fullCodePrefixIndex (stage : ℕ) :
    {s : (signature F).SortType} → Fin (codeArity F stage s) → ℕ
  | .inl _, _ => 0
  | .inr _, j => j.val

theorem fullCodeContext_prefixIndex (stage : ℕ) {s : (signature F).SortType}
    (j : Fin (codeArity F stage s)) :
    fullCodeContext F s (fullCodePrefixIndex F stage j) = codeContext F stage s j := by
  cases s <;> rfl

/-- Every finite prefix of a recovered code reads the corresponding full-tuple coordinate. -/
theorem truncateCode_valueCodeOfFullTuple {M : Prestructure.{u, v, w, x} L}
    (stage : ℕ) {s : (signature F).SortType} (c : Tuple (fullCodeContext F s) M)
    (j : Fin (codeArity F stage s)) :
    truncateCode F stage (valueCodeOfFullTuple F s c) j =
      (fullCodeContext_prefixIndex F stage j) ▸ c (fullCodePrefixIndex F stage j) := by
  cases s <;> rfl

section Arrays

variable {Index : Type b} (sorts : Index → (signature F).SortType) (enumeration : ℕ ≃ Index × ℕ)

/-- The fixed real context obtained by enumerating all coordinates of a code array. -/
def countableCodeArrayContext (n : ℕ) : L.SortType :=
  fullCodeContext F (sorts (enumeration n).1) (enumeration n).2

/-- Flatten all full codes into one countable real tuple. -/
def countableCodeArrayTuple {M : Prestructure.{u, v, w, x} L}
    (codes : ∀ i, ValueCode F M (sorts i)) : Tuple (countableCodeArrayContext F sorts enumeration) M :=
  fun n => fullCodeTuple F (codes (enumeration n).1) (enumeration n).2

@[simp]
theorem countableCodeArrayContext_symm_apply (i : Index) (n : ℕ) :
    countableCodeArrayContext F sorts enumeration (enumeration.symm (i, n)) =
      fullCodeContext F (sorts i) n := by
  simp only [countableCodeArrayContext, Equiv.apply_symm_apply]

/-- Read one typed coordinate from a flattened real tuple. -/
def countableCodeArrayCoordinate {M : Prestructure.{u, v, w, x} L}
    (tuple : Tuple (countableCodeArrayContext F sorts enumeration) M) (i : Index) (n : ℕ) :
    M.Carrier (fullCodeContext F (sorts i) n) :=
  (countableCodeArrayContext_symm_apply F sorts enumeration i n) ▸ tuple (enumeration.symm (i, n))

@[simp]
theorem countableCodeArrayCoordinate_tuple {M : Prestructure.{u, v, w, x} L}
    (codes : ∀ i, ValueCode F M (sorts i)) (i : Index) (n : ℕ) :
    countableCodeArrayCoordinate F sorts enumeration (countableCodeArrayTuple F sorts enumeration codes) i n =
      fullCodeTuple F (codes i) n := by
  let sort := fun p : Index × ℕ => fullCodeContext F (sorts p.1) p.2
  let value : ∀ p, M.Carrier (sort p) := fun p => fullCodeTuple F (codes p.1) p.2
  have transport {p q : Index × ℕ} (hpq : p = q) :
      (congrArg sort hpq) ▸ value p = value q := by
    cases hpq
    rfl
  exact transport (enumeration.apply_symm_apply (i, n))

/-- Recover all full codes from one countable real tuple. -/
def decodeCountableCodeArray {M : Prestructure.{u, v, w, x} L}
    (tuple : Tuple (countableCodeArrayContext F sorts enumeration) M) : ∀ i, ValueCode F M (sorts i) :=
  fun i => valueCodeOfFullTuple F (sorts i) (countableCodeArrayCoordinate F sorts enumeration tuple i)

@[simp]
theorem decodeCountableCodeArray_tuple {M : Prestructure.{u, v, w, x} L}
    (codes : ∀ i, ValueCode F M (sorts i)) :
    decodeCountableCodeArray F sorts enumeration (countableCodeArrayTuple F sorts enumeration codes) = codes := by
  funext i
  have hc : countableCodeArrayCoordinate F sorts enumeration (countableCodeArrayTuple F sorts enumeration codes) i =
      fullCodeTuple F (codes i) := funext (countableCodeArrayCoordinate_tuple F sorts enumeration codes i)
  change valueCodeOfFullTuple F (sorts i) _ = codes i
  rw [hc, valueCodeOfFullTuple_fullCodeTuple]

/-- A finite code block in the recovered array is a selection from the flattened real tuple. -/
theorem truncateCode_decodeCountableCodeArray {M : Prestructure.{u, v, w, x} L}
    (tuple : Tuple (countableCodeArrayContext F sorts enumeration) M) (stage : ℕ) (i : Index)
    (j : Fin (codeArity F stage (sorts i))) :
    truncateCode F stage (decodeCountableCodeArray F sorts enumeration tuple i) j =
      (fullCodeContext_prefixIndex F stage j) ▸
        countableCodeArrayCoordinate F sorts enumeration tuple i (fullCodePrefixIndex F stage j) :=
  truncateCode_valueCodeOfFullTuple F stage _ j

end Arrays

/-- Enumerate every real coordinate of a nonempty finite mixed code array. -/
def finiteCodeEnumeration (k : ℕ) : ℕ ≃ Fin (k + 1) × ℕ := by
  letI := Denumerable.ofEncodableOfInfinite (Fin (k + 1) × ℕ)
  exact (Denumerable.eqv (Fin (k + 1) × ℕ)).symm

/-- The countable real context of a nonempty finite expanded context. -/
def finiteFullCodeContext {k : ℕ} (Ξ : Context (signature F) (k + 1)) : ℕ → L.SortType :=
  countableCodeArrayContext F Ξ (finiteCodeEnumeration k)

/-- Every nonempty finite mixed full-code array is recoverable from a single countable real tuple. -/
theorem decodeCountableCodeArray_surjective_finite {M : Prestructure.{u, v, w, x} L}
    {k : ℕ} (Ξ : Context (signature F) (k + 1)) :
    Function.Surjective (decodeCountableCodeArray (M := M) F Ξ (finiteCodeEnumeration k)) := by
  intro codes
  exact ⟨countableCodeArrayTuple F Ξ (finiteCodeEnumeration k) codes,
    decodeCountableCodeArray_tuple F Ξ (finiteCodeEnumeration k) codes⟩

end

end ContinuousLogic.CountableDefinableMetricQuotientFamily
