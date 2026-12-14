import ConditionalKernelsNondividing.SaturatedFormulaLimits
import ContinuousLogic.Types.QuantifierFree
import ContinuousLogic.FormulaContinuity

/-! Realize a simultaneous qf limit over a literally fixed finite
tuple. Only the number of parameter coordinates is bounded by the
saturation cardinal; the formula family has no cardinal bound. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter
open scoped Topology

universe u v w x y z

/-- One lifted name for every coordinate of a finite typed tuple. -/
def fixedTupleNames {L : Signature.{u, v, w}} {m : ℕ} (Γ : Context L m)
    (s : L.SortType) : Type (max u v w x) :=
  ULift.{max u v w x} (Context.Variable Γ s)

def fixedTupleNamesEquiv {L : Signature.{u, v, w}} {m : ℕ} (Γ : Context L m) :
    (Σ s, fixedTupleNames.{u, v, w, x} Γ s) ≃ ULift.{max u v w x} (Fin m) where
  toFun := fun ⟨_, ⟨.ofIndex i⟩⟩ => ⟨i⟩
  invFun := fun i => ⟨Γ i.down, ⟨.ofIndex i.down⟩⟩
  left_inv := by
    rintro ⟨s, ⟨name⟩⟩
    cases name
    rfl
  right_inv := fun _ => rfl

theorem mk_fixedTupleNames {L : Signature.{u, v, w}} {m : ℕ} (Γ : Context L m) :
    Cardinal.mk (Σ s, fixedTupleNames.{u, v, w, x} Γ s) = m := by
  rw [Cardinal.mk_congr (fixedTupleNamesEquiv.{u, v, w, x} Γ)]
  simp

/-- Interpret the coordinate names by the given fixed tuple. -/
def fixedTupleParameter {L : Signature.{u, v, w}} {M : Prestructure.{u, v, w, y} L}
    {m : ℕ} {Γ : Context L m} (a : M.Assignment Γ) :
    ∀ s, fixedTupleNames.{u, v, w, x} Γ s → M.Carrier s :=
  fun _ name => name.down.lookup a

/-- Move the tail coordinates of a formula into the fixed parameter
names, leaving its head coordinate as the only object variable. -/
def formulaOverFixedTail {L : Signature.{u, v, w}} {m : ℕ} (Γ : Context L m)
    (r : L.SortType) (φ : Formula L (Context.cons r Γ)) :
    ParameterizedFormula L (fixedTupleNames.{u, v, w, x} Γ) (fun _ : Fin 1 => r) where
  formulaArity := m + 1
  formulaDomain := Context.cons r Γ
  source := Fin.cons (.variable (.ofIndex 0)) (fun i => .parameter ⟨.ofIndex i⟩)
  formula := φ

theorem formulaOverFixedTail_value
    {L : Signature.{u, v, w}} {M : Prestructure.{u, v, w, y} L}
    {m : ℕ} {Γ : Context L m} {r : L.SortType}
    (φ : Formula L (Context.cons r Γ)) (a : M.Assignment Γ)
    (b : M.Assignment (fun _ : Fin 1 => r)) :
    (formulaOverFixedTail.{u, v, w, x} Γ r φ).value M (fixedTupleParameter a) b =
      φ.realize (Γ := Context.cons r Γ) M (Fin.cons (b 0) a) := by
  change φ.realize M _ = φ.realize M _
  apply congrArg (φ.realize M)
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

/-- A saturated target realizes a qf limit while retaining all finite
base coordinates literally. The filter may be arbitrary and nontrivial,
and the source and target carrier universes may differ. -/
theorem exists_fixedTuple_quantifierFree_limit_of_isSaturated
    {L : Signature.{u, v, w}} {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L} {κ : Cardinal.{max u v w y}}
    {m : ℕ} {Γ : Context L m} (hsat : IsSaturated N κ) (hκ : (m : Cardinal) < κ)
    (r : L.SortType) (a : M.Assignment Γ) (z₀ : M.Carrier r)
    (b : N.Assignment Γ) {J : Type z} {l : Filter J} [NeBot l]
    (z₁ : J → N.Carrier r)
    (hlim : ∀ φ : Formula L (Context.cons r Γ), φ.IsQuantifierFree →
      Tendsto (fun j => φ.realize (Γ := Context.cons r Γ) N (Fin.cons (z₁ j) b)) l
        (𝓝 (φ.realize (Γ := Context.cons r Γ) M (Fin.cons z₀ a)))) :
    ∃ z : N.Carrier r, ∀ φ : Formula L (Context.cons r Γ), φ.IsQuantifierFree →
      φ.realize (Γ := Context.cons r Γ) N (Fin.cons z b) =
        φ.realize (Γ := Context.cons r Γ) M (Fin.cons z₀ a) := by
  let Names := fixedTupleNames.{u, v, w, y} Γ
  let parameter : ∀ s, Names s → N.Carrier s := fixedTupleParameter b
  have hNames : Cardinal.mk (Σ s, Names s) < κ := by
    simpa only [Names, mk_fixedTupleNames] using hκ
  let Index := {φ : Formula L (Context.cons r Γ) // φ.IsQuantifierFree}
  let formulas (φ : Index) : ParameterizedFormula L Names (fun _ : Fin 1 => r) :=
    formulaOverFixedTail Γ r φ.1
  let values (φ : Index) := φ.1.realize (Γ := Context.cons r Γ) M (Fin.cons z₀ a)
  let tuples (j : J) : N.Assignment (fun _ : Fin 1 => r) := fun _ => z₁ j
  have hvalues (φ : Index) :
      Tendsto (fun j => (formulas φ).value N parameter (tuples j)) l
        (𝓝 (values φ)) := by
    simpa only [formulas, parameter, tuples, values, formulaOverFixedTail_value] using hlim φ.1 φ.2
  obtain ⟨tuple, htuple⟩ := exists_formulaValues_of_isSaturated_of_tendsto
    hsat parameter hNames formulas values tuples hvalues
  refine ⟨tuple 0, fun φ hφ => ?_⟩
  simpa only [formulas, parameter, values, formulaOverFixedTail_value] using htuple ⟨φ, hφ⟩

/-- Exact copies of approximating source qf diagrams realize the
limiting source diagram in a saturated target. Convergence is needed
only for the source points; the target points need not be Cauchy. -/
theorem exists_fixedTuple_quantifierFree_of_source_tendsto
    {L : Signature.{u, v, w}} {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L} {κ : Cardinal.{max u v w y}}
    {m : ℕ} {Γ : Context L m} (hsat : IsSaturated N κ) (hκ : (m : Cardinal) < κ)
    (r : L.SortType) (a : M.Assignment Γ) (z₀ : M.Carrier r) (b : N.Assignment Γ)
    {J : Type z} {l : Filter J} [NeBot l]
    (source : J → M.Carrier r) (hsource : Tendsto source l (𝓝 z₀))
    (target : J → N.Carrier r)
    (hcopy : ∀ j, ∀ φ : Formula L (Context.cons r Γ), φ.IsQuantifierFree →
      φ.realize (Γ := Context.cons r Γ) N (Fin.cons (target j) b) =
        φ.realize (Γ := Context.cons r Γ) M (Fin.cons (source j) a)) :
    ∃ z : N.Carrier r, ∀ φ : Formula L (Context.cons r Γ), φ.IsQuantifierFree →
      φ.realize (Γ := Context.cons r Γ) N (Fin.cons z b) =
        φ.realize (Γ := Context.cons r Γ) M (Fin.cons z₀ a) := by
  have htuple : Tendsto (fun j => (Fin.cons (source j) a : M.Assignment (Context.cons r Γ))) l
      (𝓝 (Fin.cons z₀ a)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    exact Fin.cases hsource (fun _ => tendsto_const_nhds) i
  apply exists_fixedTuple_quantifierFree_limit_of_isSaturated (l := l) hsat hκ r a z₀ b target
  intro φ hφ
  have h := ((φ.realize_uniformContinuous M).continuous.tendsto _).comp htuple
  exact h.congr' (Eventually.of_forall fun j => (hcopy j φ hφ).symm)

end ConditionalKernelsNondividing
