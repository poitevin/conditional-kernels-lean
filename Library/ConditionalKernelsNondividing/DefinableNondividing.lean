import ConditionalKernelsNondividing.ModelInvariantExtensions

/-! Nondividing from definability or finite satisfiability without ambient homogeneity. -/

namespace ContinuousLogic

noncomputable section

universe u v w x z z'

variable {L : Signature.{u, v, w}} {M : Prestructure.{u, v, w, x} L}
  {Base : L.SortType → Type z} {Names : L.SortType → Type z'}
  {n : ℕ} {Γ : Context L n}

namespace ParameterizedFormula

private def finiteCodeName (φ : ParameterizedFormula L Names Γ) :
    {s : L.SortType} → Context.Variable φ.finiteCodeDomain s → Names s
  | _, .ofIndex i => ((Fintype.equivFin (↥φ.finiteCodeNames)).symm i).1.2

private theorem lookup_restrictFormulaCode (φ : ParameterizedFormula L Names Γ)
    (c : ∀ s, Names s → M.Carrier s) {s : L.SortType} (v : Context.Variable φ.finiteCodeDomain s) :
    v.lookup (φ.restrictFormulaCode M c) = c s (finiteCodeName φ v) := by
  cases v
  rfl

/-- Equal joint parameter types induce equal types of the finite tuples of names used by a formula. -/
theorem realizedType_restrictFormulaCode_eq (φ : ParameterizedFormula L Names Γ)
    (base : ∀ s, Base s → M.Carrier s) (first second : ∀ s, Names s → M.Carrier s)
    (htype : ParameterInterpretationsHaveSameType M M
      (fun s => Sum.elim (base s) (first s)) (fun s => Sum.elim (base s) (second s))) :
    CompleteTypeSpace.realizedType M base (φ.restrictFormulaCode M first) =
      CompleteTypeSpace.realizedType M base (φ.restrictFormulaCode M second) := by
  apply CompleteTypeSpace.ext
  intro ψ
  let names (i : Fin ψ.formulaArity) : Base (ψ.formulaDomain i) ⊕ Names (ψ.formulaDomain i) :=
    match ψ.source i with
    | .variable v => .inr (finiteCodeName φ v)
    | .parameter a => .inl a
  have hassignment (c : ∀ s, Names s → M.Carrier s) :
      ψ.assignment M base (φ.restrictFormulaCode M c) =
        fun i => Sum.elim (base (ψ.formulaDomain i)) (c (ψ.formulaDomain i)) (names i) := by
    funext i
    cases hi : ψ.source i with
    | «variable» v =>
      simpa only [ParameterizedFormula.assignment, names, hi, TupleVariableSource.value, Sum.elim_inr]
        using lookup_restrictFormulaCode φ c v
    | parameter a =>
      simp only [ParameterizedFormula.assignment, names, hi, TupleVariableSource.value, Sum.elim_inl]
  change ψ.formula.realize M (ψ.assignment M base (φ.restrictFormulaCode M first)) =
    ψ.formula.realize M (ψ.assignment M base (φ.restrictFormulaCode M second))
  rw [hassignment, hassignment]
  exact htype ψ.formula names

end ParameterizedFormula

namespace CompleteTypeSpace

/-- A definable type assigns equal values to parameter families with the same type over its base.
Automorphisms or homogeneity are not needed. -/
theorem HasDefinableFormulaSections.value_eq_of_parameterSameType
    {base : ∀ s, Base s → M.Carrier s} {q : OverModel M Γ}
    (hq : HasDefinableFormulaSections base q)
    (first second : ∀ s, Names s → M.Carrier s)
    (htype : ParameterInterpretationsHaveSameType M M
      (fun s => Sum.elim (base s) (first s)) (fun s => Sum.elim (base s) (second s)))
    (φ : ParameterizedFormula L Names Γ) :
    q.1 (φ.reindexParameters first) = q.1 (φ.reindexParameters second) := by
  let θ : FormulaSchema Γ := ⟨_, φ.finiteCodeDomain, φ.finiteCodeSchema⟩
  let d := θ.sectionDefinition q hq
  have h := congrArg d.toContinuousMap (φ.realizedType_restrictFormulaCode_eq base first second htype)
  simp only [StructureDefinablePredicate.toContinuousMap_realizedType] at h
  change q.1 (θ.formula.reindexParameters (fun _ v => v.lookup (φ.restrictFormulaCode M first))) =
    q.1 (θ.formula.reindexParameters (fun _ v => v.lookup (φ.restrictFormulaCode M second))) at h
  simpa only [θ, ParameterizedFormula.reindex_finiteCodeSchema_restrictFormulaCode] using h

/-- Restrictions of a definable global type are nondividing for all indiscernible tests
in the ambient prestructure. No saturation, stability, or homogeneity is assumed. -/
theorem HasDefinableFormulaSections.restriction_doesNotDivideOver
    {base : ∀ s, Base s → M.Carrier s} {q : OverModel M Γ}
    (hq : HasDefinableFormulaSections base q) (parameter : ∀ s, Names s → M.Carrier s) :
    DoesNotDivideOver base (parameterRestriction parameter M (fun _ a => a) q) := by
  intro copies hzero hind
  refine ⟨_, ultrapowerElementaryEmbedding q, ultrapowerTuple q, ?_⟩
  intro i
  funext φ
  have hv := congrFun (realizedCompleteTypeProfile_ultrapowerTuple q) (φ.reindexParameters (copies i))
  simp only [realizedCompleteTypeProfile_apply, ParameterizedFormula.value_reindexParameters] at hv
  have heq := hq.value_eq_of_parameterSameType (copies i) (copies 0) (hind.sameTypeAt i 0) φ
  rw [hzero] at heq
  exact hv.trans heq

private theorem lookup_baseAssignment (base : ∀ s, Base s → M.Carrier s)
    (a : ∀ i, Base (Γ i)) {s : L.SortType} (v : Context.Variable Γ s) :
    v.lookup (fun i => base (Γ i) (a i)) = base s (v.lookup a) := by
  cases v
  rfl

/-- Finite satisfiability gives invariance under equality of parameter types over the base,
without requiring that the correspondence extend to an ambient automorphism. -/
theorem FinitelySatisfiableIn.value_eq_of_parameterSameType
    {base : ∀ s, Base s → M.Carrier s} {q : OverModel M Γ}
    (hq : FinitelySatisfiableIn base q)
    (first second : ∀ s, Names s → M.Carrier s)
    (htype : ParameterInterpretationsHaveSameType M M
      (fun s => Sum.elim (base s) (first s)) (fun s => Sum.elim (base s) (second s)))
    (φ : ParameterizedFormula L Names Γ) :
    q.1 (φ.reindexParameters first) = q.1 (φ.reindexParameters second) := by
  apply closure_minimal _
    (isClosed_eq (continuous_evaluation (φ.reindexParameters first))
      (continuous_evaluation (φ.reindexParameters second))) hq
  rintro _ ⟨a, rfl⟩
  let names (i : Fin φ.formulaArity) : Base (φ.formulaDomain i) ⊕ Names (φ.formulaDomain i) :=
    match φ.source i with
    | .variable v => .inl (v.lookup a)
    | .parameter b => .inr b
  have hassignment (c : ∀ s, Names s → M.Carrier s) :
      φ.assignment M c (fun i => base (Γ i) (a i)) =
        fun i => Sum.elim (base (φ.formulaDomain i)) (c (φ.formulaDomain i)) (names i) := by
    funext i
    cases hi : φ.source i with
    | «variable» v =>
      simpa only [ParameterizedFormula.assignment, names, hi, TupleVariableSource.value, Sum.elim_inl]
        using lookup_baseAssignment base a v
    | parameter b =>
      simp only [ParameterizedFormula.assignment, names, hi, TupleVariableSource.value, Sum.elim_inr]
  change (φ.reindexParameters first).value M (fun _ a => a) (fun i => base (Γ i) (a i)) =
    (φ.reindexParameters second).value M (fun _ a => a) (fun i => base (Γ i) (a i))
  simp only [ParameterizedFormula.value_reindexParameters]
  change φ.formula.realize M (φ.assignment M first _) = φ.formula.realize M (φ.assignment M second _)
  rw [hassignment, hassignment]
  exact htype φ.formula names

/-- A global type finitely satisfiable in a named family is nondividing over that family
for every indiscernible test in the ambient prestructure, in any theory. -/
theorem FinitelySatisfiableIn.restriction_doesNotDivideOver
    {base : ∀ s, Base s → M.Carrier s} {q : OverModel M Γ}
    (hq : FinitelySatisfiableIn base q) (parameter : ∀ s, Names s → M.Carrier s) :
    DoesNotDivideOver base (parameterRestriction parameter M (fun _ a => a) q) := by
  intro copies hzero hind
  refine ⟨_, ultrapowerElementaryEmbedding q, ultrapowerTuple q, ?_⟩
  intro i
  funext φ
  have hv := congrFun (realizedCompleteTypeProfile_ultrapowerTuple q) (φ.reindexParameters (copies i))
  simp only [realizedCompleteTypeProfile_apply, ParameterizedFormula.value_reindexParameters] at hv
  have heq := hq.value_eq_of_parameterSameType (copies i) (copies 0) (hind.sameTypeAt i 0) φ
  rw [hzero] at heq
  exact hv.trans heq

variable {U : Structure.{u, v, w, x} L} {κ : Cardinal.{max u v w x}}
  {B A : L.SortType → Type (max u v w x)}

/-- Saturation transfers the homogeneity-free nondividing theorem to tests in elementary extensions. -/
theorem HasDefinableFormulaSections.restriction_doesNotDivideOverInExtensions
    (hsat : IsSaturated U.toPrestructure κ) (hcountable : Cardinal.aleph0 < κ)
    (hbase : Cardinal.mk (Σ s, B s) < κ) (hnames : Cardinal.mk (Σ s, A s) < κ)
    {base : ∀ s, B s → U.Carrier s} {q : OverModel U.toPrestructure Γ}
    (hq : HasDefinableFormulaSections base q) (parameter : ∀ s, A s → U.Carrier s) :
    DoesNotDivideOverInExtensions (U := U) base
      (parameterRestriction parameter U.toPrestructure (fun _ a => a) q) :=
  (doesNotDivideOver_iff_inExtensions hsat hcountable.le
    (indiscernibleTestNames_small hcountable hbase hnames) base _).mp
      (hq.restriction_doesNotDivideOver parameter)

/-- With saturation, finite satisfiability also passes all tests beginning in elementary extensions. -/
theorem FinitelySatisfiableIn.restriction_doesNotDivideOverInExtensions
    (hsat : IsSaturated U.toPrestructure κ) (hcountable : Cardinal.aleph0 < κ)
    (hbase : Cardinal.mk (Σ s, B s) < κ) (hnames : Cardinal.mk (Σ s, A s) < κ)
    {base : ∀ s, B s → U.Carrier s} {q : OverModel U.toPrestructure Γ}
    (hq : FinitelySatisfiableIn base q) (parameter : ∀ s, A s → U.Carrier s) :
    DoesNotDivideOverInExtensions (U := U) base
      (parameterRestriction parameter U.toPrestructure (fun _ a => a) q) :=
  (doesNotDivideOver_iff_inExtensions hsat hcountable.le
    (indiscernibleTestNames_small hcountable hbase hnames) base _).mp
      (hq.restriction_doesNotDivideOver parameter)

/-- An exact value belonging to a base-definable global type does not divide over that base. -/
theorem HasDefinableFormulaSections.valueDoesNotDivideOver
    (hsat : IsSaturated U.toPrestructure κ) (hcountable : Cardinal.aleph0 < κ)
    (hbase : Cardinal.mk (Σ s, B s) < κ) (hnames : Cardinal.mk (Σ s, A s) < κ)
    {base : ∀ s, B s → U.Carrier s} {q : OverModel U.toPrestructure Γ}
    (hq : HasDefinableFormulaSections base q) (parameter : ∀ s, A s → U.Carrier s)
    (φ : ParameterizedFormula L A Γ) :
    φ.ValueDoesNotDivideOver base parameter (q.1 (φ.reindexParameters parameter)) := by
  intro V e copies hfirst hind
  obtain ⟨W, f, a, ha⟩ :=
    hq.restriction_doesNotDivideOverInExtensions hsat hcountable hbase hnames parameter V e copies hfirst hind
  exact ⟨W, f, a, fun i => congrFun (ha i) φ⟩

end CompleteTypeSpace

end

end ContinuousLogic
