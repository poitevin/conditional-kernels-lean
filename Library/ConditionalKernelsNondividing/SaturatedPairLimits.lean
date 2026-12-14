import ConditionalKernelsNondividing.SaturatedFormulaLimits
import ContinuousLogic.Types.QuantifierFree

/-!
Exact realization of a quantifier-free pair limit while its first
coordinate is fixed as one named parameter. No formula-cardinality bound
or source saturation is needed.
-/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter
open scoped Topology

universe u v w x y z

/-- One parameter name at a prescribed sort, lifted to the required
parameter universe, and no names at other sorts. -/
def fixedSortNames (L : Signature.{u, v, w}) (r s : L.SortType) : Type (max u v w x) :=
  ULift.{max u v w x} (PLift (s = r))

instance fixedSortNames_sigma_subsingleton {L : Signature.{u, v, w}} {r : L.SortType} :
    Subsingleton (Σ s, fixedSortNames.{u, v, w, x} L r s) := by
  constructor
  rintro ⟨s, ⟨⟨hs⟩⟩⟩ ⟨t, ⟨⟨ht⟩⟩⟩
  cases hs
  cases ht
  rfl

instance fixedSortNames_sigma_nonempty {L : Signature.{u, v, w}} {r : L.SortType} :
    Nonempty (Σ s, fixedSortNames.{u, v, w, x} L r s) :=
  ⟨⟨r, ⟨⟨rfl⟩⟩⟩⟩

/-- Interpret the unique fixed-sort name by one given point. -/
def fixedSortParameter {L : Signature.{u, v, w}} {M : Prestructure.{u, v, w, y} L}
    {r : L.SortType} (a : M.Carrier r) :
    ∀ s, fixedSortNames.{u, v, w, x} L r s → M.Carrier s :=
  fun _ name => name.down.down.symm ▸ a

/-- Regard a pair formula as a one-object formula over the first
coordinate's fixed parameter name. -/
def pairFormulaOverFirst {L : Signature.{u, v, w}} (r : L.SortType)
    (φ : Formula L (fun _ : Fin 2 => r)) :
    ParameterizedFormula L (fixedSortNames.{u, v, w, x} L r) (fun _ : Fin 1 => r) where
  formulaArity := 2
  formulaDomain := fun _ => r
  source := fun i => if i = 0 then .parameter ⟨⟨rfl⟩⟩ else .variable (.ofIndex 0)
  formula := φ

/-- Parameter sourcing gives exactly the intended fixed-first pair. -/
theorem pairFormulaOverFirst_value
    {L : Signature.{u, v, w}} {M : Prestructure.{u, v, w, y} L}
    {r : L.SortType} (φ : Formula L (fun _ : Fin 2 => r))
    (a : M.Carrier r) (b : M.Assignment (fun _ : Fin 1 => r)) :
    (pairFormulaOverFirst.{u, v, w, x} r φ).value M (fixedSortParameter a) b =
      φ.realize M ![a, b 0] := by
  change φ.realize M _ = φ.realize M _
  apply congrArg (φ.realize M)
  funext i
  fin_cases i <;>
    simp [ParameterizedFormula.assignment, pairFormulaOverFirst,
      TupleVariableSource.value, fixedSortParameter, Context.Variable.lookup]

/-- A saturated target realizes the limit quantifier-free diagram of a
pair while keeping its first coordinate fixed. Only the one-point base
must be smaller than the target saturation cardinal. -/
theorem exists_pair_quantifierFree_limit_of_isSaturated
    {L : Signature.{u, v, w}} {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L} {κ : Cardinal.{max u v w y}}
    (hsat : IsSaturated N κ) (hκ : 1 < κ) (r : L.SortType)
    (a₀ a₁ : M.Carrier r) (b₀ : N.Carrier r) (b₁ : ℕ → N.Carrier r)
    (hlim : ∀ φ : Formula L (fun _ : Fin 2 => r), φ.IsQuantifierFree →
      Tendsto (fun k => φ.realize N ![b₀, b₁ k]) atTop
        (𝓝 (φ.realize M ![a₀, a₁]))) :
    ∃ b : N.Carrier r, ∀ φ : Formula L (fun _ : Fin 2 => r),
      φ.IsQuantifierFree → φ.realize N ![b₀, b] = φ.realize M ![a₀, a₁] := by
  let Names := fixedSortNames.{u, v, w, y} L r
  let parameter : ∀ s, Names s → N.Carrier s := fixedSortParameter b₀
  have hNames : Cardinal.mk (Σ s, Names s) < κ := by
    simpa only [Cardinal.mk_eq_one] using hκ
  let Index := {φ : Formula L (fun _ : Fin 2 => r) // φ.IsQuantifierFree}
  let formulas (φ : Index) : ParameterizedFormula L Names (fun _ : Fin 1 => r) :=
    pairFormulaOverFirst r φ.1
  let values (φ : Index) := φ.1.realize M ![a₀, a₁]
  let tuples (k : ℕ) : N.Assignment (fun _ : Fin 1 => r) := fun _ => b₁ k
  have hvalues (φ : Index) :
      Tendsto (fun k => (formulas φ).value N parameter (tuples k)) atTop
        (𝓝 (values φ)) := by
    simpa only [formulas, parameter, tuples, values, pairFormulaOverFirst_value] using
      hlim φ.1 φ.2
  obtain ⟨tuple, htuple⟩ := exists_formulaValues_of_isSaturated_of_tendsto
    hsat parameter hNames formulas values tuples hvalues
  refine ⟨tuple 0, fun φ hφ => ?_⟩
  simpa only [formulas, parameter, values, pairFormulaOverFirst_value] using htuple ⟨φ, hφ⟩

end ConditionalKernelsNondividing
