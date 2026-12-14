import Nakano.ContinuousLogic.ComponentTerms
import ContinuousLogic.Elementary.Enlargement

/-!
# The reciprocal decomposition type from `axioms`
-/

namespace Nakano.ContinuousLogic

noncomputable section

open _root_.ContinuousLogic

/-- Forget the modular predicate of a full Nakano prestructure. -/
def banachLatticeReduct (parameters : LanguageParameters)
    (M : Prestructure (nakanoSignature parameters)) :
    Prestructure banachLatticeSignature where
  Carrier := M.Carrier
  carrierNonempty := M.carrierNonempty
  carrierPseudoMetric := M.carrierPseudoMetric
  diameter_le := M.diameter_le
  functionInterpretation := M.functionInterpretation
  predicateInterpretation := by
    intro arity domain symbol
    cases symbol with
    | norm n => exact M.predicateInterpretation (.norm n)
  function_control := M.function_control
  predicate_control := by
    intro arity domain symbol a b
    cases symbol with
    | norm n => exact M.predicate_control (.norm n) a b

namespace BanachLatticeTerm

/-- Translate a term of the Banach-lattice reduct into the full Nakano
language. -/
def toNakano (parameters : LanguageParameters) {arity : ℕ}
    {Γ : Context banachLatticeSignature arity} :
    {sort : BallRadius} → Term banachLatticeSignature Γ sort →
      Term (nakanoSignature parameters) Γ sort
  | _, .variable (.ofIndex i) => .variable (.ofIndex i)
  | _, .func symbol arguments =>
      .func symbol (fun i ↦ toNakano parameters (arguments i))

@[simp]
theorem realize_toNakano (parameters : LanguageParameters) {arity : ℕ}
    {Γ : Context banachLatticeSignature arity} :
    {sort : BallRadius} → (term : Term banachLatticeSignature Γ sort) →
      (M : Prestructure (nakanoSignature parameters)) →
      (assignment : M.Assignment Γ) →
      (toNakano parameters term).realize M assignment =
        term.realize (banachLatticeReduct parameters M) assignment
  | _, .variable (.ofIndex i), _, _ => rfl
  | _, .func symbol arguments, M, assignment => by
      apply congrArg (M.functionInterpretation symbol)
      funext i
      exact realize_toNakano parameters (arguments i) M assignment

end BanachLatticeTerm

namespace BanachLatticeFormula

/-- Translate a formula of the Banach-lattice reduct into the full Nakano
language by sending the norm predicate to the norm predicate. -/
def toNakano (parameters : LanguageParameters) :
    {arity : ℕ} → {Γ : Context banachLatticeSignature arity} →
      Formula banachLatticeSignature Γ → Formula (nakanoSignature parameters) Γ
  | _, _, .distance left right =>
      .distance (BanachLatticeTerm.toNakano parameters left)
        (BanachLatticeTerm.toNakano parameters right)
  | _, _, .predicate (.norm n) arguments =>
      .predicate (.norm n)
        (fun i ↦ BanachLatticeTerm.toNakano parameters (arguments i))
  | _, _, .constant value => .constant value
  | _, _, .connective gate children =>
      .connective gate (fun i ↦ toNakano parameters (children i))
  | _, _, .iSup sort body => .iSup sort (toNakano parameters body)
  | _, _, .iInf sort body => .iInf sort (toNakano parameters body)

@[simp]
theorem realize_toNakano (parameters : LanguageParameters) {arity : ℕ}
    {Γ : Context banachLatticeSignature arity}
    (formula : Formula banachLatticeSignature Γ)
    (M : Prestructure (nakanoSignature parameters))
    (assignment : M.Assignment Γ) :
    (toNakano parameters formula).realize M assignment =
      formula.realize (banachLatticeReduct parameters M) assignment := by
  induction formula with
  | distance left right =>
      simp only [toNakano, Formula.realize, BanachLatticeTerm.realize_toNakano]
      apply Subtype.ext
      rfl
  | predicate symbol arguments =>
      cases symbol with
      | norm n =>
          simp only [toNakano, Formula.realize, banachLatticeReduct]
          apply congrArg (M.predicateInterpretation (.norm n))
          funext i
          exact BanachLatticeTerm.realize_toNakano parameters (arguments i) M assignment
  | constant value => rfl
  | connective gate children induction =>
      simp only [toNakano, Formula.realize]
      apply congrArg gate
      funext i
      exact induction i assignment
  | iSup sort body induction =>
      simp only [toNakano, Formula.realize]
      apply iSup_congr
      intro value
      exact induction (Fin.cons value assignment)
  | iInf sort body induction =>
      simp only [toNakano, Formula.realize]
      apply iInf_congr
      intro value
      exact induction (Fin.cons value assignment)

end BanachLatticeFormula

namespace DecompositionType

universe x z p

/-- The `k + 1` object variables representing the decomposition pieces. -/
def pieceContext (k : ℕ) (n : BallRadius) :
    Context (nakanoSignature parameters) (k + 1) :=
  fun _ ↦ n

/-- Formula variables consist of the named whole followed by the pieces. -/
def formulaContext (N : BallRadius) (k : ℕ) (n : BallRadius) :
    Context (nakanoSignature parameters) (k + 2) :=
  Fin.cons N (pieceContext (parameters := parameters) k n)

/-- The sole parameter name, inhabited only at the ambient sort. -/
abbrev WholeParameter (N sort : BallRadius) :=
  ULift.{p} (PLift (sort = N))

instance wholeParameterSigmaSubsingleton (N : BallRadius) :
    Subsingleton (Σ sort, WholeParameter.{p} N sort) := ⟨by
  intro left right
  rcases left with ⟨left, hleft⟩
  rcases right with ⟨right, hright⟩
  cases hleft.down.down
  cases hright.down.down
  have hnames : hleft = hright := Subsingleton.elim _ _
  cases hnames
  rfl⟩

instance wholeParameterSigmaCountable (N : BallRadius) :
    Countable (Σ sort, WholeParameter.{p} N sort) :=
  Subsingleton.to_countable

/-- Interpret the sole parameter name by the fixed whole element. -/
def wholeParameterInterpretation
    (M : Prestructure (nakanoSignature parameters)) {N : BallRadius}
    (whole : M.Carrier N) :
    ∀ sort, WholeParameter.{p} N sort → M.Carrier sort :=
  fun _ h ↦ h.down.down.symm ▸ whole

/-- The full-language normalized decomposition formula, with the whole in
coordinate zero and the pieces in the remaining coordinates. -/
def formula (parameters : LanguageParameters) {n N : BallRadius} {k : ℕ}
    (h : BanachLatticeTerm.sumRadius k n ≤ N) :
    Formula (nakanoSignature parameters)
      (formulaContext (parameters := parameters) N k n) :=
  let Γ : Context banachLatticeSignature (k + 2) :=
    formulaContext (parameters := parameters) N k n
  let whole : Term banachLatticeSignature Γ N := .variable (.ofIndex 0)
  let pieces : Fin (k + 1) → Term banachLatticeSignature Γ n :=
    fun i ↦ .variable (.ofIndex i.succ)
  BanachLatticeFormula.toNakano parameters
    (BanachLatticeFormula.decomposition h whole pieces)

/-- Source each formula coordinate from either the named whole or an object
tuple coordinate. -/
def source (parameters : LanguageParameters) {n N : BallRadius} (k : ℕ) :
    ∀ i, TupleVariableSource
      (pieceContext (parameters := parameters) k n) (WholeParameter.{p} N)
      (formulaContext (parameters := parameters) N k n i) :=
  fun i ↦ Fin.cases (.parameter ⟨⟨rfl⟩⟩)
    (fun j ↦ .variable (.ofIndex j)) i

/-- The decomposition formula as a parameterized formula over its fixed
whole element. -/
def parameterizedFormula (parameters : LanguageParameters)
    {n N : BallRadius} {k : ℕ}
    (h : BanachLatticeTerm.sumRadius k n ≤ N) :
    ParameterizedFormula (nakanoSignature parameters) (WholeParameter.{p} N)
      (pieceContext (parameters := parameters) k n) where
  formulaArity := k + 2
  formulaDomain := formulaContext (parameters := parameters) N k n
  source := source.{p} parameters k
  formula := formula parameters h

/-- The manuscript's countable reciprocal decomposition conditions. -/
def reciprocalCondition (parameters : LanguageParameters)
    {n N : BallRadius} {k : ℕ}
    (h : BanachLatticeTerm.sumRadius k n ≤ N) (q : ℕ) :
    ParameterizedFormulaCondition (nakanoSignature parameters)
      (WholeParameter.{p} N) (pieceContext (parameters := parameters) k n) :=
  (parameterizedFormula.{p} parameters h).upperReciprocal q

@[simp]
theorem parameterizedFormula_assignment
    (M : Prestructure (nakanoSignature parameters)) {n N : BallRadius} {k : ℕ}
    (h : BanachLatticeTerm.sumRadius k n ≤ N) (whole : M.Carrier N)
    (pieces : M.Assignment (pieceContext (parameters := parameters) k n)) :
    (parameterizedFormula.{p} parameters h).exact.assignment M
        (wholeParameterInterpretation M whole) pieces =
      Fin.cons whole pieces := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rfl
  · rfl

theorem exact_satisfiedBy_iff
    (M : Prestructure (nakanoSignature parameters)) {n N : BallRadius} {k : ℕ}
    (h : BanachLatticeTerm.sumRadius k n ≤ N) (whole : M.Carrier N)
    (pieces : M.Assignment (pieceContext (parameters := parameters) k n)) :
    (parameterizedFormula.{p} parameters h).exact.SatisfiedBy M
        (wholeParameterInterpretation M whole) pieces ↔
      (formula parameters h).realize M (Fin.cons whole pieces) = trueValue := by
  change (FormulaCondition.exact (formula parameters h)).SatisfiedBy M
      ((parameterizedFormula.{p} parameters h).exact.assignment M
        (wholeParameterInterpretation M whole) pieces) ↔ _
  rw [FormulaCondition.exact_satisfiedBy_iff,
    parameterizedFormula_assignment]
  rfl

/-- For this nested reciprocal family, finite satisfiability is equivalent to
having one witness at every individual precision.  A witness for the largest
index in a finite fragment satisfies all weaker indices. -/
theorem sequenceFinitelySatisfiable_iff_forall
    (M : Prestructure (nakanoSignature parameters)) {n N : BallRadius} {k : ℕ}
    (h : BanachLatticeTerm.sumRadius k n ≤ N) (whole : M.Carrier N) :
    TuplePartialType.SequenceFinitelySatisfiableIn
        (reciprocalCondition.{p} parameters h) M
        (wholeParameterInterpretation M whole) ↔
      ∀ q, ∃ pieces : M.Assignment
          (pieceContext (parameters := parameters) k n),
        (reciprocalCondition.{p} parameters h q).SatisfiedBy M
          (wholeParameterInterpretation M whole) pieces := by
  constructor
  · intro hfinite q
    obtain ⟨pieces, hpieces⟩ := hfinite {q}
    exact ⟨pieces, hpieces q (by simp)⟩
  · intro hall indices
    obtain ⟨pieces, hpieces⟩ := hall (indices.sup id)
    refine ⟨pieces, ?_⟩
    intro index hindex
    apply ParameterizedFormula.upperReciprocal_satisfiedBy_of_le
      (parameterizedFormula.{p} parameters h) M
      (wholeParameterInterpretation M whole) pieces
      (Finset.le_sup (f := id) hindex)
    exact hpieces

/-- Specialization of the generic countable saturation step to the
decomposition type from `axioms`. -/
theorem AlephOneSaturatedExtension.realizes_exact_decomposition
    {M : Structure.{0, 0, 0, x} (nakanoSignature parameters)}
    (extension : AlephOneSaturatedExtension.{0, 0, 0, x, z} M)
    {n N : BallRadius} {k : ℕ}
    (h : BanachLatticeTerm.sumRadius k n ≤ N) (whole : M.Carrier N)
    (hfinite : TuplePartialType.SequenceFinitelySatisfiableIn
      (reciprocalCondition.{z} parameters h) M.toPrestructure
      (wholeParameterInterpretation M.toPrestructure whole)) :
    ∃ pieces : extension.target.toPrestructure.Assignment
        (pieceContext (parameters := parameters) k n),
      (parameterizedFormula.{z} parameters h).exact.SatisfiedBy
        extension.target.toPrestructure
        (fun sort name ↦ extension.embedding sort
          (wholeParameterInterpretation M.toPrestructure whole sort name))
        pieces := by
  letI : Countable
      (Σ sort : (nakanoSignature parameters).SortType,
        WholeParameter.{z} N sort) := by
    change Countable (Σ sort : BallRadius, WholeParameter.{z} N sort)
    exact wholeParameterSigmaCountable N
  exact extension.realizes_source_exact_of_reciprocal
    (wholeParameterInterpretation M.toPrestructure whole)
    (parameterizedFormula.{z} parameters h) hfinite

/-- Direct formula-value form of the specialized saturation theorem. -/
theorem AlephOneSaturatedExtension.realizes_decomposition_formula
    {M : Structure.{0, 0, 0, x} (nakanoSignature parameters)}
    (extension : AlephOneSaturatedExtension.{0, 0, 0, x, z} M)
    {n N : BallRadius} {k : ℕ}
    (h : BanachLatticeTerm.sumRadius k n ≤ N) (whole : M.Carrier N)
    (hfinite : TuplePartialType.SequenceFinitelySatisfiableIn
      (reciprocalCondition.{z} parameters h) M.toPrestructure
      (wholeParameterInterpretation M.toPrestructure whole)) :
    ∃ pieces : extension.target.toPrestructure.Assignment
        (pieceContext (parameters := parameters) k n),
      (formula parameters h).realize extension.target.toPrestructure
        (Fin.cons (extension.embedding N whole) pieces) = trueValue := by
  obtain ⟨pieces, hpieces⟩ :=
    Nakano.ContinuousLogic.DecompositionType.AlephOneSaturatedExtension.realizes_exact_decomposition
      extension h whole hfinite
  refine ⟨pieces, (exact_satisfiedBy_iff extension.target.toPrestructure h
    (extension.embedding N whole) pieces).mp ?_⟩
  have hparameter :
      (fun sort name ↦ extension.embedding sort
        (wholeParameterInterpretation M.toPrestructure whole sort name)) =
      wholeParameterInterpretation extension.target.toPrestructure
        (extension.embedding N whole) := by
    funext sort name
    rcases name with ⟨⟨hsort⟩⟩
    cases hsort
    rfl
  rw [← hparameter]
  exact hpieces

end DecompositionType

end

end Nakano.ContinuousLogic
