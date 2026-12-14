import ConditionalKernelsNondividing.FullCodeContexts
import ConditionalKernelsNondividing.CountableTupleNames

/-! Typed names for finite blocks of decoded countable real code tuples. -/

namespace ContinuousLogic.CountableDefinableMetricQuotientFamily

noncomputable section

open CountableDefinableMetricQuotient (Tuple)

universe u v w a b x y z

variable {L : Signature.{u, v, w}} {ι : Type a} (F : Schema L ι)

private theorem interpret_cast {Names : L.SortType → Type z}
    (M : Prestructure.{u, v, w, x} L) (parameter : ∀ s, Names s → M.Carrier s)
    {s t : L.SortType} (h : s = t) (name : Names s) :
    parameter t (h ▸ name) = h ▸ parameter s name := by
  cases h
  rfl

private def prependNames (Names : L.SortType → Type z) :
    {n : ℕ} → (front : Context L n) → Assignment Names front → {m : ℕ} →
      (suffix : Context L m) → Assignment Names suffix →
      Assignment Names (Context.prepend (Context.sorts front) suffix)
  | 0, _, _, _, _, right => right
  | n + 1, front, left, _, suffix, right =>
    Fin.cons (left 0) (prependNames Names (fun i : Fin n => front i.succ)
      (fun i => left i.succ) suffix right)

private theorem interpret_prependNames {Names : L.SortType → Type z}
    (M : Prestructure.{u, v, w, x} L) (parameter : ∀ s, Names s → M.Carrier s) :
    {n : ℕ} → (front : Context L n) → (left : Assignment Names front) → {m : ℕ} →
      (suffix : Context L m) → (right : Assignment Names suffix) →
      (fun i => parameter _ (prependNames Names front left suffix right i)) =
        Context.prependSortsAssignment M front (fun i => parameter _ (left i))
          suffix (fun i => parameter _ (right i))
  | 0, _, _, _, _, _ => rfl
  | n + 1, front, left, _, suffix, right => by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      exact congrFun (interpret_prependNames M parameter (fun j : Fin n => front j.succ)
        (fun j => left j.succ) suffix right) i

/-- Concatenate named finite code blocks in the fixed finite real code context. -/
def finiteCodeNameAssignment (stage : ℕ) (Names : L.SortType → Type z) :
    {k : ℕ} → (Ξ : Context (signature F) k) →
      (∀ j, Assignment Names (codeContext F stage (Ξ j))) →
        Assignment Names (finiteCodeDomain F stage Ξ)
  | 0, _, _ => fun j => Fin.elim0 j
  | k + 1, Ξ, names =>
    prependNames Names (codeContext F stage (Ξ 0)) (names 0)
      (finiteCodeDomain F stage (fun j : Fin k => Ξ j.succ))
      (finiteCodeNameAssignment stage Names (fun j : Fin k => Ξ j.succ) (fun j => names j.succ))

/-- Interpreting named code blocks gives the canonical finite real code assignment. -/
theorem finiteCodeNameAssignment_value (stage : ℕ) {Names : L.SortType → Type z}
    (M : Prestructure.{u, v, w, x} L) (parameter : ∀ s, Names s → M.Carrier s) :
    {k : ℕ} → (Ξ : Context (signature F) k) →
      (names : ∀ j, Assignment Names (codeContext F stage (Ξ j))) →
      (codes : ∀ j, ValueCode F M (Ξ j)) →
      (∀ j i, parameter _ (names j i) = truncateCode F stage (codes j) i) →
      (fun i => parameter _ (finiteCodeNameAssignment F stage Names Ξ names i)) =
        finiteCodeAssignment F stage M Ξ codes
  | 0, _, _, _, _ => by funext j; exact Fin.elim0 j
  | k + 1, Ξ, names, codes, hcodes => by
    change (fun i => parameter _ (prependNames Names (codeContext F stage (Ξ 0)) (names 0)
      (finiteCodeDomain F stage (fun j : Fin k => Ξ j.succ))
      (finiteCodeNameAssignment F stage Names (fun j : Fin k => Ξ j.succ) (fun j => names j.succ)) i)) = _
    rw [interpret_prependNames,
      finiteCodeNameAssignment_value stage M parameter (fun j : Fin k => Ξ j.succ)
        (fun j => names j.succ) (fun j => codes j.succ) (fun j => hcodes j.succ)]
    have hhead : (fun i => parameter _ (names 0 i)) = truncateCode F stage (codes 0) := funext (hcodes 0)
    rw [hhead]
    rfl

section Arrays

variable {Index : Type b} (sorts : Index → (signature F).SortType) (enumeration : ℕ ≃ Index × ℕ)
    (B : L.SortType → Type (max u z))

local notation "Γ" => countableCodeArrayContext F sorts enumeration

/-- The typed name of one coordinate in the flattened countable real tuple. -/
def codeArrayCoordinateName (i : Index) (n : ℕ) :
    CountableTupleNames.{u, v, w, z} B Γ (fullCodeContext F (sorts i) n) :=
  .inr ⟨enumeration.symm (i, n), countableCodeArrayContext_symm_apply F sorts enumeration i n⟩

/-- Interpreting a coordinate name reads precisely its decoded coordinate. -/
theorem countableNamedParameters_coordinateName (M : Prestructure.{u, v, w, x} L)
    (base : ∀ s, B s → M.Carrier s) (tuple : Tuple Γ M) (i : Index) (n : ℕ) :
    countableNamedParameters.{u, v, w, x, z} base tuple _ (codeArrayCoordinateName F sorts enumeration B i n) =
      countableCodeArrayCoordinate F sorts enumeration tuple i n := rfl

/-- The typed name of a coordinate in a finite approximation block of a decoded code. -/
def codeArrayPrefixName (stage : ℕ) (i : Index) (j : Fin (codeArity F stage (sorts i))) :
    CountableTupleNames.{u, v, w, z} B Γ (codeContext F stage (sorts i) j) :=
  (fullCodeContext_prefixIndex F stage j) ▸
    codeArrayCoordinateName F sorts enumeration B i (fullCodePrefixIndex F stage j)

/-- Finite block names evaluate to the prefixes of the recovered full codes. -/
theorem countableNamedParameters_prefixName (M : Prestructure.{u, v, w, x} L)
    (base : ∀ s, B s → M.Carrier s) (tuple : Tuple Γ M) (stage : ℕ) (i : Index)
    (j : Fin (codeArity F stage (sorts i))) :
    countableNamedParameters.{u, v, w, x, z} base tuple _ (codeArrayPrefixName F sorts enumeration B stage i j) =
      truncateCode F stage (decodeCountableCodeArray F sorts enumeration tuple i) j := by
  rw [codeArrayPrefixName, interpret_cast M (countableNamedParameters.{u, v, w, x, z} base tuple),
    countableNamedParameters_coordinateName]
  exact (truncateCode_decodeCountableCodeArray F sorts enumeration tuple stage i j).symm

end Arrays

/-- Agreement of the full countable named diagrams preserves every real formula on a
canonical finite code assignment of the recovered mixed object tuple. -/
theorem realFormula_value_decodedCodes_eq
    {M : Prestructure.{u, v, w, x} L} {N : Prestructure.{u, v, w, y} L}
    {k : ℕ} (Ξ : Context (signature F) k) (enumeration : ℕ ≃ Fin k × ℕ)
    {B : L.SortType → Type (max u z)}
    (source : ∀ s, B s → M.Carrier s) (target : ∀ s, B s → N.Carrier s)
    (a : Tuple (countableCodeArrayContext F Ξ enumeration) M)
    (b : Tuple (countableCodeArrayContext F Ξ enumeration) N)
    (hsame : ParameterInterpretationsHaveSameType M N
      (countableNamedParameters.{u, v, w, x, z} source a)
      (countableNamedParameters.{u, v, w, y, z} target b))
    (stage : ℕ) (φ : Formula L (finiteCodeDomain F stage Ξ)) :
    φ.realize M (finiteCodeAssignment F stage M Ξ (decodeCountableCodeArray F Ξ enumeration a)) =
      φ.realize N (finiteCodeAssignment F stage N Ξ (decodeCountableCodeArray F Ξ enumeration b)) := by
  let names := fun j => codeArrayPrefixName F Ξ enumeration B stage j
  have ha := finiteCodeNameAssignment_value F stage M
    (countableNamedParameters.{u, v, w, x, z} source a) Ξ names
    (decodeCountableCodeArray F Ξ enumeration a)
    (countableNamedParameters_prefixName F Ξ enumeration B M source a stage)
  have hb := finiteCodeNameAssignment_value F stage N
    (countableNamedParameters.{u, v, w, y, z} target b) Ξ names
    (decodeCountableCodeArray F Ξ enumeration b)
    (countableNamedParameters_prefixName F Ξ enumeration B N target b stage)
  have hv := hsame φ (finiteCodeNameAssignment F stage _ Ξ names)
  rw [ha, hb] at hv
  exact hv

/-- Equality of all real formulas on the fixed finite code blocks implies equality of
expanded formula values. This requires neither saturation nor an elementary embedding. -/
theorem formula_value_eq_of_codeAssignments
    {M : Prestructure.{u, v, w, x} L} {N : Prestructure.{u, v, w, y} L}
    (δM : Distances F M) (hM : Approximates F δM) (hδM : IsPseudometric F δM)
    (δN : Distances F N) (hN : Approximates F δN) (hδN : IsPseudometric F δN)
    {k : ℕ} {Ξ : Context (signature F) k}
    (c : ∀ j, ValueCode F M (Ξ j)) (d : ∀ j, ValueCode F N (Ξ j))
    (hsame : ∀ (stage : ℕ) (φ : Formula L (finiteCodeDomain F stage Ξ)),
      φ.realize M (finiteCodeAssignment F stage M Ξ c) =
        φ.realize N (finiteCodeAssignment F stage N Ξ d))
    (f : Formula (signature F) Ξ) :
    f.realize (expand F δM hM) (realizeCodes F δM hM c) =
      f.realize (expand F δN hN) (realizeCodes F δN hN d) := by
  let p := f.realize (expand F δM hM) (realizeCodes F δM hM c)
  let q := f.realize (expand F δN hN) (realizeCodes F δN hN d)
  change p = q
  apply dist_eq_zero.mp
  apply le_antisymm _ dist_nonneg
  by_contra! hpos
  let ε := dist p q / 2
  have hε : 0 < ε := half_pos hpos
  obtain ⟨stage, ht, hu⟩ := ((eventually_dist_translateFormula_lt F δM hM hδM f hε).and
    (eventually_dist_translateFormula_lt F δN hN hδN f hε)).exists
  let σ : CodeSubstitution F stage Ξ (finiteCodeDomain F stage Ξ) := finiteCodeSubstitution F stage Ξ
  let r := (translateFormula F stage σ f).realize M (finiteCodeAssignment F stage M Ξ c)
  let s := (translateFormula F stage σ f).realize N (finiteCodeAssignment F stage N Ξ d)
  have hr : r = s := hsame stage (translateFormula F stage σ f)
  have hp : dist r p < ε := ht σ _ c (finiteCodeAssignment_matches F stage M Ξ c)
  have hq : dist s q < ε := hu σ _ d (finiteCodeAssignment_matches F stage N Ξ d)
  apply lt_irrefl (dist p q)
  calc
    _ ≤ dist p r + dist r q := dist_triangle _ _ _
    _ = dist r p + dist s q := by rw [dist_comm p r, hr]
    _ < ε + ε := add_lt_add hp hq
    _ = _ := add_halves _

/-- The full real named diagram of a flattened code tuple determines every expanded
formula value at the decoded mixed tuple, in any two compatible quotient expansions. -/
theorem formula_value_decodedCodes_eq
    {M : Prestructure.{u, v, w, x} L} {N : Prestructure.{u, v, w, y} L}
    (δM : Distances F M) (hM : Approximates F δM) (hδM : IsPseudometric F δM)
    (δN : Distances F N) (hN : Approximates F δN) (hδN : IsPseudometric F δN)
    {k : ℕ} (Ξ : Context (signature F) k) (enumeration : ℕ ≃ Fin k × ℕ)
    {B : L.SortType → Type (max u z)}
    (source : ∀ s, B s → M.Carrier s) (target : ∀ s, B s → N.Carrier s)
    (a : Tuple (countableCodeArrayContext F Ξ enumeration) M)
    (b : Tuple (countableCodeArrayContext F Ξ enumeration) N)
    (hsame : ParameterInterpretationsHaveSameType M N
      (countableNamedParameters.{u, v, w, x, z} source a)
      (countableNamedParameters.{u, v, w, y, z} target b))
    (f : Formula (signature F) Ξ) :
    f.realize (expand F δM hM) (realizeCodes F δM hM (decodeCountableCodeArray F Ξ enumeration a)) =
      f.realize (expand F δN hN) (realizeCodes F δN hN (decodeCountableCodeArray F Ξ enumeration b)) :=
  formula_value_eq_of_codeAssignments F δM hM hδM δN hN hδN _ _
    (realFormula_value_decodedCodes_eq F Ξ enumeration source target a b hsame) f

end

end ContinuousLogic.CountableDefinableMetricQuotientFamily
