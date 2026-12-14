import ConditionalKernelsNondividing.IndiscernibleLift
import ContinuousLogic.Types.Metric

/-! Compactness of finite tests for nondividing and invariant extensions. -/

namespace ContinuousLogic

universe u v w x z z'

namespace ParameterizedFormula

variable {L : Signature.{u, v, w}} {Names : L.SortType → Type z}
  {n : ℕ} {Γ : Context L n}

private def prependSources :
    {k : ℕ} → (front : Context L k) →
      (∀ i, TupleVariableSource Γ Names (front i)) → {m : ℕ} →
      (suffix : Context L m) → (∀ i, TupleVariableSource Γ Names (suffix i)) →
      ∀ i, TupleVariableSource Γ Names ((Context.prepend (Context.sorts front) suffix) i)
  | 0, _, _, _, _, right => right
  | k + 1, front, left, _, suffix, right =>
    Fin.cons (left 0) (prependSources (fun i : Fin k => front i.succ) (fun i => left i.succ) suffix right)

private theorem prependSources_value (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ r, Names r → M.Carrier r) (a : M.Assignment Γ) :
    {k : ℕ} → (front : Context L k) →
      (left : ∀ i, TupleVariableSource Γ Names (front i)) → {m : ℕ} →
      (suffix : Context L m) → (right : ∀ i, TupleVariableSource Γ Names (suffix i)) →
      (fun i => (prependSources front left suffix right i).value M parameter a) =
        Context.prependSortsAssignment M front (fun i => (left i).value M parameter a)
          suffix (fun i => (right i).value M parameter a)
  | 0, _, _, _, _, _ => rfl
  | k + 1, front, left, _, suffix, right => by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      exact congrFun (prependSources_value M parameter a (fun j : Fin k => front j.succ)
        (fun j => left j.succ) suffix right) i

open ParameterizedFormulaCondition in
/-- The maximum violation of finitely many conditions as a single
parameterized formula. -/
noncomputable def finiteConjunction {k : ℕ}
    (conditions : Fin k → ParameterizedFormulaCondition L Names Γ) :
    ParameterizedFormula L Names Γ where
  formulaArity := _
  formulaDomain := Context.prepend (Context.sorts Γ) (parameterOccurrenceDomain conditions)
  source := prependSources Γ (fun i => .variable (.ofIndex i)) (parameterOccurrenceDomain conditions)
    (fun i => .parameter (parameterOccurrenceNames conditions i))
  formula := parameterCommonViolationFormula conditions

open ParameterizedFormulaCondition in
/-- The maximum violation formula is zero exactly when every constituent
condition holds. -/
theorem finiteConjunction_value_eq_trueValue_iff {k : ℕ}
    (conditions : Fin k → ParameterizedFormulaCondition L Names Γ)
    (M : Prestructure.{u, v, w, x} L) (parameter : ∀ r, Names r → M.Carrier r) (a : M.Assignment Γ) :
    (finiteConjunction conditions).value M parameter a = trueValue ↔
      ∀ i, (conditions i).SatisfiedBy M parameter a := by
  have hassignment : (finiteConjunction conditions).assignment M parameter a =
      parameterCommonAssignment conditions M parameter a :=
    prependSources_value M parameter a Γ (fun i => .variable (.ofIndex i))
      (parameterOccurrenceDomain conditions) (fun i => .parameter (parameterOccurrenceNames conditions i))
  change (parameterCommonViolationFormula conditions).realize M
    ((finiteConjunction conditions).assignment M parameter a) = _ ↔ _
  rw [hassignment, realize_parameterCommonViolationFormula, Connective.finiteSup_eq_trueValue_iff]
  exact forall_congr' fun i => (conditions i).condition.violationFormula_realize_eq_trueValue_iff
    M ((conditions i).assignment M parameter a)

/-- A finite list of exact values is encoded by the maximum distance from
the prescribed values, with zero denoting satisfaction. -/
noncomputable def finiteValueTest {k : ℕ} (formulas : Fin k → ParameterizedFormula L Names Γ)
    (values : Fin k → TruthValue) : ParameterizedFormula L Names Γ :=
  finiteConjunction fun i => ((formulas i).distanceFrom (values i)).exact

@[simp]
theorem finiteValueTest_value_eq_trueValue_iff {k : ℕ}
    (formulas : Fin k → ParameterizedFormula L Names Γ) (values : Fin k → TruthValue)
    (M : Prestructure.{u, v, w, x} L) (parameter : ∀ r, Names r → M.Carrier r) (a : M.Assignment Γ) :
    (finiteValueTest formulas values).value M parameter a = trueValue ↔
      ∀ i, (formulas i).value M parameter a = values i := by
  rw [finiteValueTest, finiteConjunction_value_eq_trueValue_iff]
  apply forall_congr'
  intro i
  let φ := (formulas i).distanceFrom (values i)
  change (FormulaCondition.exact φ.formula).SatisfiedBy M (φ.assignment M parameter a) ↔ _
  rw [FormulaCondition.exact_satisfiedBy_iff]
  change φ.value M parameter a = trueValue ↔ _
  rw [distanceFrom_value, TruthValue.metricDistance_eq_trueValue_iff]

/-- Every formula is a reindexing of a formula over a finite family of
names, which can be chosen from its parameter occurrences. -/
theorem exists_finite_parameterization (φ : ParameterizedFormula L Names Γ) :
    ∃ (Family : L.SortType → Type z) (inc : ∀ r, Family r → Names r)
      (ψ : ParameterizedFormula L Family Γ),
      Finite (Σ r, Family r) ∧ ψ.reindexParameters inc = φ := by
  classical
  let Used (i : Fin φ.formulaArity) := ∃ a : Names (φ.formulaDomain i), φ.source i = .parameter a
  let Family (r : L.SortType) := ULift.{z} {i : Subtype Used // φ.formulaDomain i.1 = r}
  let named (i : Fin φ.formulaArity) (hi : Used i) := Classical.choose hi
  have hnamed (i : Fin φ.formulaArity) (hi : Used i) : φ.source i = .parameter (named i hi) :=
    Classical.choose_spec hi
  let inc (r : L.SortType) (i : Family r) : Names r := i.down.2 ▸ named i.down.1.1 i.down.1.2
  let source (i : Fin φ.formulaArity) : TupleVariableSource Γ Family (φ.formulaDomain i) :=
    match h : φ.source i with
    | .variable v => .variable v
    | .parameter a => .parameter (ULift.up ⟨⟨i, ⟨a, h⟩⟩, rfl⟩)
  have hs (i : Fin φ.formulaArity) : (source i).reindexParameters inc = φ.source i := by
    unfold source
    split
    next v h => exact h.symm
    next a h => exact (hnamed i ⟨a, h⟩).symm
  have hfinite : Finite (Σ r, Family r) := by
    let position (i : Σ r, Family r) := i.2.down.1.1
    apply Finite.of_injective position
    rintro ⟨r, ⟨⟨⟨i, hi⟩, hr⟩⟩⟩ ⟨s, ⟨⟨⟨j, hj⟩, hsort⟩⟩⟩ h
    change i = j at h
    subst j
    subst r
    subst s
    rfl
  refine ⟨Family, inc, ⟨φ.formulaArity, φ.formulaDomain, source, φ.formula⟩, hfinite, ?_⟩
  unfold ParameterizedFormula.reindexParameters
  rw [funext hs]

end ParameterizedFormula

/-- Restricting the named coordinates of a sequence preserves
indiscernibility over the base. -/
theorem IsIndiscernibleOver.reindex_names
    {L : Signature.{u, v, w}} {M : Prestructure.{u, v, w, x} L}
    {Base : L.SortType → Type z} {Small : L.SortType → Type z'} {Large : L.SortType → Type*}
    {base : ∀ r, Base r → M.Carrier r} {copies : ℕ → ∀ r, Large r → M.Carrier r}
    (hind : IsIndiscernibleOver base copies) (inc : ∀ r, Small r → Large r) :
    IsIndiscernibleOver base (fun i r a => copies i r (inc r a)) := by
  intro k first second hfirst hsecond m Δ φ names
  let rename (r : L.SortType) :
      Base r ⊕ (Fin k × Small r) → Base r ⊕ (Fin k × Large r) :=
    Sum.map id (fun j => (j.1, inc r j.2))
  have heval (indices : Fin k → ℕ) (r : L.SortType) (a : Base r ⊕ (Fin k × Small r)) :
      Sum.elim (base r) (fun j => copies (indices j.1) r j.2) (rename r a) =
        Sum.elim (base r) (fun j => copies (indices j.1) r (inc r j.2)) a := by
    cases a <;> rfl
  simpa only [heval] using hind k first second hfirst hsecond φ (fun i => rename (Δ i) (names i))

namespace CompleteTypeSpace

variable {L : Signature.{u, v, w}} {M : Prestructure.{u, v, w, x} L}
  {Names : L.SortType → Type (max u v w x)} {Base : L.SortType → Type z}
  {n : ℕ} {Γ : Context L n} {parameter : ∀ r, Names r → M.Carrier r}

/-- Evaluating a finite conjunction in a complete type is equivalent to
testing its constituent formula values in that type. -/
theorem finiteValueTest_eq_trueValue_iff (p : CompleteTypeSpace M parameter Γ)
    {k : ℕ} (formulas : Fin k → ParameterizedFormula L Names Γ) (values : Fin k → TruthValue) :
    p.1 (ParameterizedFormula.finiteValueTest formulas values) = trueValue ↔
      ∀ i, p.1 (formulas i) = values i := by
  let conjunction := ParameterizedFormula.finiteValueTest formulas values
  have hprofile := realizedCompleteTypeProfile_ultrapowerTuple p
  rw [← congrFun hprofile conjunction]
  change conjunction.value _ (ultrapowerParameter p) (ultrapowerTuple p) = trueValue ↔ _
  rw [ParameterizedFormula.finiteValueTest_value_eq_trueValue_iff]
  apply forall_congr'
  intro i
  rw [← congrFun hprofile (formulas i)]
  rfl

/-- The conjunction of finitely many values of a complete type holds in
that type. -/
theorem finiteValueTest_self_eq_trueValue (p : CompleteTypeSpace M parameter Γ)
    {k : ℕ} (formulas : Fin k → ParameterizedFormula L Names Γ) :
    p.1 (ParameterizedFormula.finiteValueTest formulas (fun j => p.1 (formulas j))) = trueValue :=
  (finiteValueTest_eq_trueValue_iff p formulas (fun j => p.1 (formulas j))).mpr (fun _ => rfl)

/-- A closed class of complete types contains a type with all the prescribed
formula values if every finite selection of values is realized in the class. -/
theorem exists_mem_of_finite_evaluations {I : Type*} {TestNames : L.SortType → Type z'}
    {interpret : ∀ r, TestNames r → M.Carrier r}
    (C : Set (CompleteTypeSpace M interpret Γ)) (hC : IsClosed C)
    (test : I → ParameterizedFormula L TestNames Γ) (value : I → TruthValue)
    (hfinite : ∀ F : Finset I, ∃ q ∈ C, ∀ i ∈ F, q.1 (test i) = value i) :
    ∃ q ∈ C, ∀ i, q.1 (test i) = value i := by
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hC.isCompact
  let fiber (i : I) : Set C := {q | q.1.1 (test i) = value i}
  have hclosed (i : I) : IsClosed (fiber i) :=
    isClosed_eq ((continuous_evaluation (test i)).comp continuous_subtype_val) continuous_const
  have hnonempty (F : Finset I) : (⋂ i ∈ F, fiber i).Nonempty := by
    obtain ⟨q, hq, htest⟩ := hfinite F
    exact ⟨⟨q, hq⟩, Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun hi => htest i hi⟩
  obtain ⟨q, hq⟩ := CompactSpace.iInter_nonempty hclosed hnonempty
  exact ⟨q.1, q.2, fun i => Set.mem_iInter.mp hq i⟩

/-- The copies of a complete type along one sequence admit a common
realization exactly when each finite collection of formula tests does. -/
theorem exists_realizingCopies_iff_finiteTests
    (p : CompleteTypeSpace M parameter Γ) (copies : ℕ → ∀ r, Names r → M.Carrier r) :
    (∃ (N : Prestructure.{u, v, w, max u v w x} L) (e : ElementaryEmbedding M N) (a : N.Assignment Γ),
      ∀ i, realizedCompleteTypeProfile N (fun r b => e r (copies i r b)) a = p.1) ↔
    (∀ F : Finset (ℕ × ParameterizedFormula L Names Γ),
      ∃ (N : Prestructure.{u, v, w, max u v w x} L) (e : ElementaryEmbedding M N) (a : N.Assignment Γ),
        ∀ i ∈ F, i.2.value N (fun r b => e r (copies i.1 r b)) a = p.1 i.2) := by
  constructor
  · rintro ⟨N, e, a, ha⟩ F
    exact ⟨N, e, a, fun i _ => congrFun (ha i.1) i.2⟩
  · intro hfinite
    let combined (r : L.SortType) (b : ℕ × Names r) := copies b.1 r b.2
    let test (i : ℕ × ParameterizedFormula L Names Γ) :=
      i.2.reindexParameters (fun _ b => (i.1, b))
    have htest (F : Finset (ℕ × ParameterizedFormula L Names Γ)) :
        ∃ q : CompleteTypeSpace M combined Γ, q ∈ (Set.univ : Set (CompleteTypeSpace M combined Γ)) ∧
          ∀ i ∈ F, q.1 (test i) = p.1 i.2 := by
      obtain ⟨N, e, a, ha⟩ := hfinite F
      refine ⟨typeOfElementaryExtension (parameter := combined) e a, Set.mem_univ _, fun i hi => ?_⟩
      change (test i).value N (fun r b => e r (combined r b)) a = p.1 i.2
      simpa only [test, ParameterizedFormula.value_reindexParameters] using ha i hi
    obtain ⟨q, _, hq⟩ := exists_mem_of_finite_evaluations Set.univ isClosed_univ test (fun i => p.1 i.2) htest
    refine ⟨_, ultrapowerElementaryEmbedding q, ultrapowerTuple q, fun i => ?_⟩
    funext φ
    have heval := (congrFun (realizedCompleteTypeProfile_ultrapowerTuple q) (test (i, φ))).trans (hq (i, φ))
    simpa only [realizedCompleteTypeProfile_apply, test, ParameterizedFormula.value_reindexParameters]
      using heval

/-- Inconsistency along an indiscernible sequence is witnessed by a finite
conjunction of exact formula values tested along that sequence. -/
theorem doesNotDivideOver_iff_finiteFormulaTests
    (base : ∀ r, Base r → M.Carrier r) (p : CompleteTypeSpace M parameter Γ) :
    DoesNotDivideOver base p ↔
    (∀ (copies : ℕ → ∀ r, Names r → M.Carrier r), copies 0 = parameter → IsIndiscernibleOver base copies →
      ∀ F : Finset (ParameterizedFormula L Names Γ),
        ∃ (N : Prestructure.{u, v, w, max u v w x} L) (e : ElementaryEmbedding M N) (a : N.Assignment Γ),
          ∀ i φ, φ ∈ F → φ.value N (fun r b => e r (copies i r b)) a = p.1 φ) := by
  classical
  constructor
  · intro hp copies hfirst hind F
    obtain ⟨N, e, a, ha⟩ := hp copies hfirst hind
    exact ⟨N, e, a, fun i φ _ => congrFun (ha i) φ⟩
  · intro hfinite copies hfirst hind
    apply (exists_realizingCopies_iff_finiteTests p copies).mpr
    intro F
    obtain ⟨N, e, a, ha⟩ := hfinite copies hfirst hind (F.image Prod.snd)
    exact ⟨N, e, a, fun i hi => ha i.1 i.2 (Finset.mem_image_of_mem Prod.snd hi)⟩

/-- Nondividing is preserved by restricting the object variables. -/
theorem DoesNotDivideOver.variableRestriction {m : ℕ} {Δ : Context L m}
    (map : Context.Renaming Δ Γ) {base : ∀ r, Base r → M.Carrier r}
    {p : CompleteTypeSpace M parameter Γ} (hp : DoesNotDivideOver base p) :
    DoesNotDivideOver base (variableRestriction map M parameter p) := by
  intro copies hfirst hind
  obtain ⟨N, e, a, ha⟩ := hp copies hfirst hind
  refine ⟨N, e, fun i => (map (.ofIndex i)).lookup a, fun i => ?_⟩
  exact (CompleteTypeProfile.restrictVariables_realizedCompleteTypeProfile map N
    (fun r b => e r (copies i r b)) a).symm.trans
      (congrArg (CompleteTypeProfile.restrictVariables map) (ha i))

/-- Nondividing in elementary extensions is preserved by restricting the
object variables. -/
theorem DoesNotDivideOverInExtensions.variableRestriction
    {U : Structure.{u, v, w, x} L} {B : L.SortType → Type (max u v w x)}
    {m : ℕ} {Δ : Context L m} (map : Context.Renaming Δ Γ)
    {base : ∀ r, B r → U.Carrier r} {names : ∀ r, Names r → U.Carrier r}
    {p : CompleteTypeSpace U.toPrestructure names Γ} (hp : DoesNotDivideOverInExtensions (U := U) base p) :
    DoesNotDivideOverInExtensions (U := U) base (variableRestriction map U.toPrestructure names p) := by
  intro V e copies hfirst hind
  obtain ⟨N, f, a, ha⟩ := hp V e copies hfirst hind
  refine ⟨N, f, fun i => (map (.ofIndex i)).lookup a, fun i => ?_⟩
  exact (CompleteTypeProfile.restrictVariables_realizedCompleteTypeProfile map N
    (fun r b => f r (copies i r b)) a).symm.trans
      (congrArg (CompleteTypeProfile.restrictVariables map) (ha i))

/-- A complete type passes nondividing tests in elementary extensions
exactly when each finite conjunction of its values passes the same tests. -/
theorem doesNotDivideOverInExtensions_iff_finiteConjunctionTests
    {U : Structure.{u, v, w, x} L} {B : L.SortType → Type (max u v w x)}
    (base : ∀ r, B r → U.Carrier r) {names : ∀ r, Names r → U.Carrier r}
    (p : CompleteTypeSpace U.toPrestructure names Γ) :
    DoesNotDivideOverInExtensions (U := U) base p ↔
    (∀ (V : Structure.{u, v, w, x} L) (e : ElementaryEmbedding U.toPrestructure V.toPrestructure)
      (copies : ℕ → ∀ r, Names r → V.Carrier r),
      copies 0 = (fun r a => e r (names r a)) →
      IsIndiscernibleOver (fun r a => e r (base r a)) copies →
      ∀ (k : ℕ) (formulas : Fin k → ParameterizedFormula L Names Γ),
        ∃ (W : Prestructure.{u, v, w, max u v w x} L)
          (f : ElementaryEmbedding V.toPrestructure W) (a : W.Assignment Γ),
          ∀ i, (ParameterizedFormula.finiteValueTest formulas (fun j => p.1 (formulas j))).value
            W (fun r b => f r (copies i r b)) a = trueValue) := by
  classical
  constructor
  · intro hp V e copies hfirst hind k formulas
    obtain ⟨N, f, a, ha⟩ := hp V e copies hfirst hind
    refine ⟨N, f, a, fun i => ?_⟩
    rw [ParameterizedFormula.finiteValueTest_value_eq_trueValue_iff]
    exact fun j => congrFun (ha i) (formulas j)
  · intro hfinite V e copies hfirst hind
    let copiedType := elementaryEmbeddingMap e p
    change ∃ (N : Prestructure.{u, v, w, max u v w x} L)
      (f : ElementaryEmbedding V.toPrestructure N) (a : N.Assignment Γ),
        ∀ i, realizedCompleteTypeProfile N (fun r b => f r (copies i r b)) a = copiedType.1
    apply (exists_realizingCopies_iff_finiteTests copiedType copies).mpr
    intro F
    let enumeration := Fintype.equivFin (↥F)
    let formulas (j : Fin (Fintype.card (↥F))) := (enumeration.symm j).1.2
    obtain ⟨N, f, a, ha⟩ := hfinite V e copies hfirst hind _ formulas
    refine ⟨N, f, a, fun i hi => ?_⟩
    have hvalues := (ParameterizedFormula.finiteValueTest_value_eq_trueValue_iff
      formulas (fun j => p.1 (formulas j)) N (fun r b => f r (copies i.1 r b)) a).mp (ha i.1)
    simpa only [formulas, Equiv.symm_apply_apply] using hvalues (enumeration ⟨i, hi⟩)

/-- A complete type is nondividing exactly when every formula value using
finitely many named parameters is nondividing on that finite family. -/
theorem doesNotDivideOverInExtensions_iff_finiteParameterTests
    {U : Structure.{u, v, w, x} L} {B : L.SortType → Type (max u v w x)}
    {κ : Cardinal.{max u v w x}}
    (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
    (hcountable : Cardinal.aleph0 < κ)
    (hbase : Cardinal.mk (Σ r, B r) < κ) (hlarge : Cardinal.mk (Σ r, Names r) < κ)
    (base : ∀ r, B r → U.Carrier r) {names : ∀ r, Names r → U.Carrier r}
    (p : CompleteTypeSpace U.toPrestructure names Γ) :
    DoesNotDivideOverInExtensions (U := U) base p ↔
    (∀ (Family : L.SortType → Type (max u v w x)) (inc : ∀ r, Family r → Names r),
      Finite (Σ r, Family r) → ∀ (φ : ParameterizedFormula L Family Γ)
        (V : Structure.{u, v, w, x} L) (e : ElementaryEmbedding U.toPrestructure V.toPrestructure)
        (copies : ℕ → ∀ r, Family r → V.Carrier r),
        copies 0 = (fun r a => e r (names r (inc r a))) →
        IsIndiscernibleOver (fun r a => e r (base r a)) copies →
        ∃ (W : Prestructure.{u, v, w, max u v w x} L)
          (f : ElementaryEmbedding V.toPrestructure W) (a : W.Assignment Γ),
          ∀ i, φ.value W (fun r b => f r (copies i r b)) a = p.1 (φ.reindexParameters inc)) := by
  constructor
  · intro hp Family inc hfinite φ V e copies hfirst hind
    letI : Finite (Σ r, Family r) := hfinite
    have hrestricted := DoesNotDivideOverInExtensions.parameterRestriction hsat hhom hcountable hbase
      (Cardinal.mk_lt_aleph0.trans hcountable) hlarge inc hp
    obtain ⟨W, f, a, ha⟩ := hrestricted V e copies hfirst hind
    exact ⟨W, f, a, fun i => congrFun (ha i) φ⟩
  · intro htest
    apply (doesNotDivideOverInExtensions_iff_finiteConjunctionTests base p).mpr
    intro V e copies hfirst hind k formulas
    let θ := ParameterizedFormula.finiteValueTest formulas (fun j => p.1 (formulas j))
    obtain ⟨Family, inc, ψ, hfinite, hψ⟩ := θ.exists_finite_parameterization
    let smaller (i : ℕ) (r : L.SortType) (a : Family r) := copies i r (inc r a)
    have hzero : smaller 0 = fun r a => e r (names r (inc r a)) :=
      funext fun r => funext fun a => congrFun (congrFun hfirst r) (inc r a)
    obtain ⟨W, f, a, ha⟩ := htest Family inc hfinite ψ V e smaller hzero (hind.reindex_names inc)
    refine ⟨W, f, a, fun i => ?_⟩
    change θ.value W (fun r b => f r (copies i r b)) a = trueValue
    rw [← hψ, ParameterizedFormula.value_reindexParameters, ha i, hψ]
    exact finiteValueTest_self_eq_trueValue p formulas

/-- The finite intersection step for invariant extensions. A type extends
to a global type invariant over a prescribed base if each finite part
extends to such a global type. -/
theorem exists_invariantExtension_iff_finite
    (base : ∀ r, Base r → M.Carrier r) (p : CompleteTypeSpace M parameter Γ) :
    (∃ q : CompleteTypeSpace M (fun _ a => a) Γ,
      IsInvariantOver base q ∧ parameterRestriction parameter M (fun _ a => a) q = p) ↔
    (∀ F : Finset (ParameterizedFormula L Names Γ),
      ∃ q : CompleteTypeSpace M (fun _ a => a) Γ,
        IsInvariantOver base q ∧ ∀ φ ∈ F, q.1 (φ.reindexParameters parameter) = p.1 φ) := by
  constructor
  · rintro ⟨q, hq, hrestrict⟩ F
    exact ⟨q, hq, fun φ _ => congrFun (congrArg Subtype.val hrestrict) φ⟩
  · intro hfinite
    let test (φ : ParameterizedFormula L Names Γ) : ParameterizedFormula L M.Carrier Γ :=
      φ.reindexParameters parameter
    obtain ⟨q, hq, hrestrict⟩ := exists_mem_of_finite_evaluations
      (M := M) (TestNames := M.Carrier) (interpret := fun _ a => a)
      {q : CompleteTypeSpace M (fun _ a => a) Γ | IsInvariantOver base q}
      (isClosed_setOf_isInvariantOver base) test p.1 hfinite
    exact ⟨q, hq, CompleteTypeSpace.ext hrestrict⟩

end CompleteTypeSpace
end ContinuousLogic
