import NakanoFoundations.StableRelationLimits
import ConditionalKernelsNondividing.StableQuantifierFreeReduction
import NakanoLattices.Stability.ConstantBandStability

/-! Quantifier-free stability on the original Boolean algebra at finite exponent range. -/

namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing ContinuousLogic ContinuousLogic.CompleteTypeSpace
open Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section

set_option quotPrecheck false

variable {C : Type*} [BooleanAlgebra C] {cSup : (ℕ → C) → C}
  {hcSup : ∀ u, IsLUB (range u) (cSup u)} {m : BooleanSigmaMeasureData C cSup}
  {p : BooleanNakanoExponent cSup hcSup}

local notation "X" => BooleanNakanoSpace m p
local notation "Θ" => cutModular (m := m) (p := p)

namespace FiniteExponentBands

private theorem exponentValue_finset_eq_sup (values : Finset ℝ) :
    (booleanScalarEvaluation cSup hcSup p.scalar).value (↑values : Set ℝ)
      values.measurableSet = values.sup (exponentLevel p) := by
  classical
  let β := booleanScalarEvaluation cSup hcSup p.scalar
  induction values using Finset.induction_on with
  | empty => simpa using β.map_empty
  | @insert q values hq ih =>
    rw [Finset.sup_insert, ← ih]
    change β.value (↑(insert q values) : Set ℝ) _ =
      β.value {q} (measurableSet_singleton q) ⊔ β.value (↑values : Set ℝ) values.measurableSet
    rw [← β.map_union hcSup]
    congr 1
    ext x
    simp

/-- A Boolean-full finite set of exponent values yields the level bands.
Intersecting with the Boolean-full bounding interval removes irrelevant values. -/
def ofFullFinset (values : Finset ℝ)
    (hfull : (booleanScalarEvaluation cSup hcSup p.scalar).value (↑values : Set ℝ)
      values.measurableSet = ⊤) :
    FiniteExponentBands p (values.filter (fun x => x ∈ Icc p.lower p.upper)) := by
  classical
  let β := booleanScalarEvaluation cSup hcSup p.scalar
  let S := values.filter (fun x => x ∈ Icc p.lower p.upper)
  have hS : β.value (↑S : Set ℝ) S.measurableSet = ⊤ := calc
    _ = β.value ((↑values : Set ℝ) ∩ Icc p.lower p.upper)
        (values.measurableSet.inter measurableSet_Icc) := by
      congr 1
      ext x
      simp [S]
    _ = _ := by
      rw [β.map_inter hcSup _ _ values.measurableSet measurableSet_Icc,
        hfull, p.full, top_inf_eq]
  refine ofLevels (p := p) (fun x : S => (x : ℝ)) ?_ Subtype.val_injective ?_
  · intro x
    exact p.one_le_lower.trans ((Finset.mem_filter.mp x.property).2.1)
  · change S.attach.sup (fun x => exponentLevel p x.1) = ⊤
    rw [Finset.sup_attach, ← exponentValue_finset_eq_sup]
    exact hS

variable {ι : Type*} [Fintype ι] (bands : FiniteExponentBands p ι)
  {L : LanguageParameters} (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)
  {n k l : ℕ} {Γ : Context (nakanoSignature L) n}
  {Δ : Context (nakanoSignature L) k} {Ξ : Context (nakanoSignature L) l}

local notation "M" => Structure.toPrestructure (originalBallStructure (m := m) L hp)
local notation "J" => (Fin.addCases Δ Ξ : Context (nakanoSignature L) (k + l))

/-- Each free variable can refer to either input tuple, retaining its original sort. -/
private abbrev Sources (Γ : Context (nakanoSignature L) n)
    (Δ : Context (nakanoSignature L) k) (Ξ : Context (nakanoSignature L) l) :=
  ∀ i, TupleVariableSource Δ (Context.Variable Ξ) (Γ i)

private def sourceAssignment (source : Sources Γ Δ Ξ)
    (a : (M).Assignment Δ) (b : (M).Assignment Ξ) : (M).Assignment Γ :=
  fun i => (source i).value M (fun _ v => v.lookup b) a

private def embedLeft {s : (nakanoSignature L).SortType} (v : Context.Variable Δ s) :
    Context.Variable J s := by
  cases v with
  | ofIndex i =>
    have h : J (i.castAdd l) = Δ i := Fin.addCases_left i
    exact h ▸ Context.Variable.ofIndex (i.castAdd l)

private def embedRight {s : (nakanoSignature L).SortType} (v : Context.Variable Ξ s) :
    Context.Variable J s := by
  cases v with
  | ofIndex i =>
    have h : J (i.natAdd k) = Ξ i := Fin.addCases_right i
    exact h ▸ Context.Variable.ofIndex (i.natAdd k)

private def sourceVariable {s : (nakanoSignature L).SortType}
    (source : TupleVariableSource Δ (Context.Variable Ξ) s) : Context.Variable J s :=
  match source with
  | .variable v => embedLeft v
  | .parameter v => embedRight v

private def sourceRenaming (source : Sources Γ Δ Ξ) : Context.Renaming Γ J
  | _, .ofIndex i => sourceVariable (source i)

private def toLeft (a : (M).Assignment Δ) (i : Fin k) : ClosedBall X (J (i.castAdd l)) :=
  (show J (i.castAdd l) = Δ i from Fin.addCases_left i).symm ▸ a i

private def toRight (b : (M).Assignment Ξ) (j : Fin l) : ClosedBall X (J (j.natAdd k)) :=
  (show J (j.natAdd k) = Ξ j from Fin.addCases_right j).symm ▸ b j

private theorem lookupTransport {s t : (nakanoSignature L).SortType}
    (eq : s = t) (v : Context.Variable J s) (a : (M).Assignment J) :
    (eq ▸ v : Context.Variable J t).lookup a = eq ▸ v.lookup a := by
  cases eq
  rfl

private theorem projectBallTransport {s t : BallRadius} (eq : s = t) (e : C)
    (x : ClosedBall X t) :
    (eq ▸ projectBall e (eq.symm ▸ x) : ClosedBall X t) = projectBall e x := by
  cases eq
  rfl

private theorem lookup_sourceVariable {s : (nakanoSignature L).SortType}
    (src : TupleVariableSource Δ (Context.Variable Ξ) s) (e : C)
    (a : (M).Assignment Δ) (b : (M).Assignment Ξ) :
    (sourceVariable src).lookup
        (projectedAssignment e (toLeft (Ξ := Ξ) hp a) (toRight (Δ := Δ) hp b)) =
      projectBall e (src.value M (fun _ v => v.lookup b) a) := by
  cases src with
  | «variable» v =>
    cases v with
    | ofIndex j =>
      simp only [sourceVariable, embedLeft, TupleVariableSource.value]
      refine (lookupTransport hp (Fin.addCases_left j) (.ofIndex (j.castAdd l)) _).trans ?_
      simp only [Context.Variable.lookup, projectedAssignment, Fin.addCases_left, toLeft]
      exact projectBallTransport (m := m) (p := p) (Fin.addCases_left j) e (a j)
  | parameter v =>
    cases v with
    | ofIndex j =>
      simp only [sourceVariable, embedRight, TupleVariableSource.value]
      refine (lookupTransport hp (Fin.addCases_right j) (.ofIndex (j.natAdd k)) _).trans ?_
      simp only [Context.Variable.lookup, projectedAssignment, Fin.addCases_right, toRight]
      exact projectBallTransport (m := m) (p := p) (Fin.addCases_right j) e (b j)

private theorem projectedSourceLookup (source : Sources Γ Δ Ξ) (e : C)
    (a : (M).Assignment Δ) (b : (M).Assignment Ξ) (i : Fin n) :
    (sourceRenaming source (.ofIndex i)).lookup
        (projectedAssignment e (toLeft (Ξ := Ξ) hp a) (toRight (Δ := Δ) hp b)) =
      projectBall e (sourceAssignment hp source a b i) :=
  lookup_sourceVariable hp (source i) e a b

/-- Each projected term norm is stable for independently chosen object and parameter tuples. -/
private theorem stableProjectedTerm (source : Sources Γ Δ Ξ) {r : BallRadius}
    (t : Term (nakanoSignature L) Γ r) (i : ι) :
    IsStableRelation (fun (a : (M).Assignment Δ) (b : (M).Assignment Ξ) =>
      normalizedNormPredicate r (t.realize M
        (fun j => projectBall (bands.event i) (sourceAssignment hp source a b j)))) := by
  have h := (isStableRelation_constantBand_termNorm (m := m) (n := k) (m₀ := l) hp
    (bands.event i) (bands.exponent i) (bands.one_le i) (bands.constant_on i)
    (t.rename (sourceRenaming source))).precompose
      (toLeft (Ξ := Ξ) hp) (toRight (Δ := Δ) hp)
  convert h using 1
  funext a b
  change normalizedNormPredicate r
      (t.realize M (fun j => projectBall (bands.event i) (sourceAssignment hp source a b j))) =
    normalizedNormPredicate r ((t.rename (sourceRenaming source)).realize M
      (projectedAssignment (bands.event i) (toLeft (Ξ := Ξ) hp a) (toRight (Δ := Δ) hp b)))
  rw [Term.realize_rename]
  have ha := funext (projectedSourceLookup hp source (bands.event i) a b)
  exact congrArg (fun u => normalizedNormPredicate r (t.realize M u)) ha.symm

/-- A continuous real function of stable coordinates produces a stable atom
whenever it agrees with the atom's truth value on the actual inputs. -/
private theorem stableAtomOfCoordinates {A B : Type*} (coords : ι → A → B → TruthValue)
    (hcoords : ∀ i, IsStableRelation (coords i)) (F : (ι → TruthValue) → ℝ)
    (hF : Continuous F) (atom : A → B → TruthValue)
    (he : ∀ a b, F (fun i => coords i a b) = (atom a b : ℝ)) :
    IsStableRelation atom := by
  have h := isStableRelation_finiteConnective coords hcoords
    (fun z => projIcc 0 1 zero_le_one (F z)) (continuous_projIcc.comp hF)
  convert h using 1
  funext a b
  change atom a b = projIcc 0 1 zero_le_one (F (fun i => coords i a b))
  rw [he]
  exact (projIcc_of_mem zero_le_one (atom a b).property).symm

include bands in
private theorem stableNormTerm (source : Sources Γ Δ Ξ) {r : BallRadius}
    (t : Term (nakanoSignature L) Γ r) :
    IsStableRelation (fun (a : (M).Assignment Δ) (b : (M).Assignment Ξ) =>
      (Formula.predicate (L := nakanoSignature L) (.norm r) (fun _ => t)).realize M (sourceAssignment hp source a b)) := by
  let R : ℝ := (r : ℕ)
  have hR : 0 < R := by dsimp [R]; exact_mod_cast r.pos
  let F : (ι → TruthValue) → ℝ :=
    fun z => finiteBandLuxemburgNorm bands.exponent (fun i => R * (z i : ℝ)) / R
  have hF : Continuous F := ((continuous_finiteBandLuxemburgNorm bands.exponent
    bands.one_le).comp (continuous_pi (fun i => continuous_const.mul
      (continuous_subtype_val.comp (continuous_apply i))))).div_const _
  apply stableAtomOfCoordinates _ (fun i => bands.stableProjectedTerm hp source t i) F hF
  intro a b
  change finiteBandLuxemburgNorm bands.exponent (fun i => R *
    (‖(t.realize M (fun j => projectBall (bands.event i) (sourceAssignment hp source a b j))).1‖ / R)) /
      R = ‖(t.realize M (sourceAssignment hp source a b)).1‖ / R
  simp only [mul_div_cancel₀ _ hR.ne']
  exact congrArg (· / R) (bands.term_norm_eq_finiteBandLuxemburgNorm hp t
    (sourceAssignment hp source a b)).symm

include bands in
private theorem stableModularTerm (source : Sources Γ Δ Ξ) {r : BallRadius}
    (t : Term (nakanoSignature L) Γ r) :
    IsStableRelation (fun (a : (M).Assignment Δ) (b : (M).Assignment Ξ) =>
      (Formula.predicate (L := nakanoSignature L) (.modular r) (fun _ => t)).realize M (sourceAssignment hp source a b)) := by
  let R : ℝ := (r : ℕ)
  have hR : 0 < R := by dsimp [R]; exact_mod_cast r.pos
  let F : (ι → TruthValue) → ℝ :=
    fun z => (∑ i, (R * (z i : ℝ)) ^ bands.exponent i) / (modularBound L r : ℝ)
  have hF : Continuous F := (continuous_finset_sum _ fun i _ =>
    (Real.continuous_rpow_const (zero_le_one.trans (bands.one_le i))).comp
      (continuous_const.mul (continuous_subtype_val.comp (continuous_apply i)))).div_const _
  apply stableAtomOfCoordinates _ (fun i => bands.stableProjectedTerm hp source t i) F hF
  intro a b
  change (∑ i, (R *
    (‖(t.realize M (fun j => projectBall (bands.event i) (sourceAssignment hp source a b j))).1‖ / R)) ^
    bands.exponent i) / (modularBound L r : ℝ) =
      (Θ (t.realize M (sourceAssignment hp source a b)).1).toReal / (modularBound L r : ℝ)
  simp only [mul_div_cancel₀ _ hR.ne']
  exact congrArg (· / (modularBound L r : ℝ)) (bands.term_realModular_eq_sum hp t
    (sourceAssignment hp source a b)).symm

private def differenceTerm {r : BallRadius} (s t : Term (nakanoSignature L) Γ r) :
    Term (nakanoSignature L) Γ (r + r) :=
  .func (.add r) (Fin.cons s (Fin.cons (.func (.smul (-1) r r (by
    have h : (-1 : ℚ).nnabs = 1 := by
      apply Subtype.ext
      norm_num [Rat.coe_nnabs]
    simp [h])) (fun _ => t)) nofun))

private theorem differenceTerm_realize {r : BallRadius} (s t : Term (nakanoSignature L) Γ r)
    (a : (M).Assignment Γ) :
    ((differenceTerm s t).realize M a).1 = (s.realize M a).1 - (t.realize M a).1 := by
  change (s.realize M a).1 + ((-1 : ℚ) : ℝ) • (t.realize M a).1 = _
  simp only [Rat.cast_neg, Rat.cast_one, neg_one_smul, sub_eq_add_neg]

include bands in
private theorem stableDistanceTerm (source : Sources Γ Δ Ξ) {r : BallRadius}
    (s t : Term (nakanoSignature L) Γ r) :
    IsStableRelation (fun (a : (M).Assignment Δ) (b : (M).Assignment Ξ) =>
      (Formula.distance s t).realize M (sourceAssignment hp source a b)) := by
  convert bands.stableNormTerm hp source (differenceTerm s t) using 1
  funext a b
  apply Subtype.ext
  let u := sourceAssignment hp source a b
  change (normalizedDistance M r (s.realize M u) (t.realize M u) : ℝ) =
    ‖((differenceTerm s t).realize M u).1‖ / (((r + r : BallRadius) : ℕ) : ℝ)
  rw [originalBallStructure_normalizedDistance, differenceTerm_realize]
  congr 1
  rw [PNat.add_coe]
  push_cast
  ring

include bands in
/-- All quantifier-free formulas on the original finite-range Boolean algebra
are stable, with the actual object and parameter sources of each variable. -/
private theorem isStableRelation_quantifierFree (source : Sources Γ Δ Ξ)
    {φ : Formula (nakanoSignature L) Γ} (hφ : φ.IsQuantifierFree) :
    IsStableRelation (fun (a : (M).Assignment Δ) (b : (M).Assignment Ξ) =>
      φ.realize M (sourceAssignment hp source a b)) := by
  induction hφ with
  | distance s t => exact bands.stableDistanceTerm hp source s t
  | predicate symbol args =>
    change NakanoPredicate _ at symbol
    cases symbol with
    | norm r => exact bands.stableNormTerm hp source (args 0)
    | modular r => exact bands.stableModularTerm hp source (args 0)
  | constant value =>
    exact isStableRelation_finiteConnective (fun i : Fin 0 => i.elim0)
      (fun i => i.elim0) (fun _ => value) continuous_const
  | connective gate children _ ih =>
    exact isStableRelation_finiteConnective
      (fun i a b => (children i).realize M (sourceAssignment hp source a b))
      ih gate gate.uniformContinuous.continuous

include bands in
/-- The assembly gives the project's stability property for all actual qf schemas. -/
theorem hasStableQuantifierFreeFormulas : HasStableQuantifierFreeFormulas M := by
  intro n Γ θ hθ
  exact bands.isStableRelation_quantifierFree hp θ.formula.source hθ

end FiniteExponentBands

variable {L : LanguageParameters} (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)
  (values : Finset ℝ)
  (hfull : (booleanScalarEvaluation cSup hcSup p.scalar).value (↑values : Set ℝ)
    values.measurableSet = ⊤)

local notation "M" => Structure.toPrestructure (originalBallStructure (m := m) L hp)

include hfull in
/-- Finite Boolean exponent range implies stability for all quantifier-free
schemas on the original many-ball structure. -/
theorem hasStableQuantifierFreeFormulas_of_finiteExponentRange : HasStableQuantifierFreeFormulas M :=
  (FiniteExponentBands.ofFullFinset (p := p) values hfull).hasStableQuantifierFreeFormulas hp

include hfull in
/-- Section 5.4 in its absolute-gap formulation, for the actual formula schema. -/
theorem not_exists_infinite_absolute_gap_quantifierFree_of_finiteExponentRange
    {n : ℕ} {Γ : Context (nakanoSignature L) n} (θ : FormulaSchema Γ)
    (hθ : θ.formula.formula.IsQuantifierFree) {ε : ℝ} (hε : 0 < ε) :
    ¬ ∃ (a : ℕ → (M).Assignment Γ) (b : ℕ → (M).Assignment θ.domain), ∀ i j, i < j →
      ε ≤ |(θ.formula.value M (fun _ v => v.lookup (b j)) (a i) : ℝ) -
        (θ.formula.value M (fun _ v => v.lookup (b i)) (a j) : ℝ)| :=
  (hasStableQuantifierFreeFormulas_of_finiteExponentRange (m := m) hp values hfull
    n Γ θ hθ).noInfiniteOrderPatterns ε hε

end
end NakanoLattices.BooleanNakanoSpace
