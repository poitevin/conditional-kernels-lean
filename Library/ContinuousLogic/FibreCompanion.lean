import ContinuousLogic.ExistentialClosure
import ContinuousLogic.Types.QuantifierFreeFibres
import ContinuousLogic.UniversalTheory

/-!
# Dyadic axioms for the fibre companion

An open restriction of quantifier-free type spaces gives uniform
quantifier-free approximations of the fibre minimum. The companion
axioms impose those same bounds on the existential infima in each model.
-/

namespace ContinuousLogic

noncomputable section

universe u v w x

variable {L : Signature.{u, v, w}} {T : Theory L}
  {n m : ℕ} {Γ : Context L n} {Δ : Context L m}

namespace QuantifierFreeParameterizedFormula

/-- Regard an ordinary formula as a type coordinate by selecting its own variables. -/
def ofFormula (body : Formula L Γ) (qf : body.IsQuantifierFree) :
    QuantifierFreeParameterizedFormula L (ParameterFreeNames L) Γ :=
  ⟨⟨n, Γ, fun i ↦ .variable (.ofIndex i), body⟩, qf⟩

private def variableTerm {sort : L.SortType}
    (source : TupleVariableSource Γ (ParameterFreeNames L) sort) : Term L Γ sort :=
  match source with
  | .variable var => .variable var
  | .parameter name => nomatch name

private def objectSubstitution
    (coordinate : QuantifierFreeParameterizedFormula L (ParameterFreeNames L) Γ) :
    Term.Substitution coordinate.1.formulaDomain Γ
  | _, .ofIndex i => variableTerm (coordinate.1.source i)

/-- A parameter-free coordinate is an ordinary formula after substituting its
selected object variables for the variables of its underlying formula. -/
def toFormula
    (coordinate : QuantifierFreeParameterizedFormula L (ParameterFreeNames L) Γ) :
    Formula L Γ :=
  coordinate.1.formula.substitute (objectSubstitution coordinate)

theorem toFormula_isQuantifierFree
    (coordinate : QuantifierFreeParameterizedFormula L (ParameterFreeNames L) Γ) :
    coordinate.toFormula.IsQuantifierFree :=
  coordinate.2.substitute _

theorem realize_toFormula
    (coordinate : QuantifierFreeParameterizedFormula L (ParameterFreeNames L) Γ)
    (M : Prestructure.{u, v, w, x} L) (a : M.Assignment Γ) :
    coordinate.toFormula.realize M a = realizedQuantifierFreeTypeProfile M a coordinate := by
  rw [toFormula, Formula.realize_substitute]
  apply congrArg (coordinate.1.formula.realize M)
  funext i
  change (variableTerm (coordinate.1.source i)).realize M a =
    (coordinate.1.source i).value M (parameterFreeInterpretation M) a
  cases coordinate.1.source i with
  | «variable» var => exact Term.realize_variable var M a
  | parameter name => cases name

@[simp]
theorem realizedProfile_ofFormula (body : Formula L Γ) (qf : body.IsQuantifierFree)
    (M : Prestructure.{u, v, w, x} L) (a : M.Assignment Γ) :
    realizedQuantifierFreeTypeProfile M a (ofFormula body qf) = body.realize M a :=
  rfl

end QuantifierFreeParameterizedFormula

namespace QuantifierFreeTheoryTypeSpace

/-- The suffix restriction pulls a joined assignment back to its parameter block. -/
private theorem pullAssignment_prepend
    (M : Prestructure.{u, v, w, x} L) (a : M.Assignment Γ) (b : M.Assignment Δ) :
    (Context.Renaming.pullAssignment
      (fun var ↦ var.prependSuffix (Context.sorts Δ)) :
        M.Assignment (Context.prepend (Context.sorts Δ) Γ) → M.Assignment Γ)
      (Context.prependSortsAssignment M Δ b Γ a) = a := by
  funext i
  exact Context.Variable.lookup_prependSuffix_prependSortsAssignment M Δ b Γ a
    (.ofIndex i)

/-- The fibre minimum of a quantifier-free body over a fixed parameter type. -/
def existentialFibreMinimum
    (body : Formula L (Context.prepend (Context.sorts Δ) Γ))
    (qf : body.IsQuantifierFree)
    (p : QuantifierFreeTheoryTypeSpace.{u, v, w, x} T Γ) : ℝ :=
  fibreMinimum (fun var ↦ var.prependSuffix (Context.sorts Δ))
    (QuantifierFreeParameterizedFormula.ofFormula body qf) p

/-- The fibre minimum is a lower bound on the existential infimum in every
extension of the fixed tuple. -/
theorem existentialFibreMinimum_le_infimum
    {M P : Theory.CompleteModel.{u, v, w, x} T}
    (e : Embedding M.model.toPrestructure P.model.toPrestructure)
    (a : M.model.toPrestructure.Assignment Γ)
    (body : Formula L (Context.prepend (Context.sorts Δ) Γ))
    (qf : body.IsQuantifierFree) :
    existentialFibreMinimum body qf (realizedType ⟨_, M.models, a⟩) ≤
      ((body.iInfList (Context.sorts Δ) Γ).realize P.model.toPrestructure
        (e.mapAssignment a) : ℝ) := by
  rw [body.realize_iInfList_eq_iInf Δ]
  obtain ⟨q, _, eq, _⟩ := exists_fibreMinimum_eq _
    (suffixVariableRestriction_surjective (theory := T) Δ Γ)
    (QuantifierFreeParameterizedFormula.ofFormula body qf)
    (realizedType ⟨_, M.models, a⟩)
  rw [existentialFibreMinimum, eq]
  change formulaEvaluation (QuantifierFreeParameterizedFormula.ofFormula body qf) q ≤ _
  apply le_iInf
  intro b
  have bound := fibreMinimum_le_extensionValue a
    (fun var ↦ var.prependSuffix (Context.sorts Δ))
    (suffixVariableRestriction_surjective (theory := T) Δ Γ)
    (QuantifierFreeParameterizedFormula.ofFormula body qf) e
    (Context.prependSortsAssignment P.model.toPrestructure Δ b Γ (e.mapAssignment a))
    (pullAssignment_prepend P.model.toPrestructure (e.mapAssignment a) b)
  rw [eq, QuantifierFreeParameterizedFormula.realizedProfile_ofFormula] at bound
  exact bound

/-- The existential infimum in some extension is exactly the fibre minimum. -/
theorem exists_extension_infimum_eq_existentialFibreMinimum
    (amalgamation : Theory.HasQuantifierFreeAmalgamation.{u, v, w, max u v w x} T Γ)
    {M : Theory.CompleteModel.{u, v, w, max u v w x} T}
    (a : M.model.toPrestructure.Assignment Γ)
    (body : Formula L (Context.prepend (Context.sorts Δ) Γ))
    (qf : body.IsQuantifierFree) :
    ∃ P : Theory.CompleteModel.{u, v, w, max u v w x} T,
      ∃ e : Embedding M.model.toPrestructure P.model.toPrestructure,
        ((body.iInfList (Context.sorts Δ) Γ).realize P.model.toPrestructure
          (e.mapAssignment a) : ℝ) =
          existentialFibreMinimum body qf (realizedType ⟨_, M.models, a⟩) := by
  obtain ⟨P, e, b, pullback, value⟩ :=
    exists_extension_attains_fibreMinimum_of_quantifierFreeAmalgamation amalgamation a
      (fun var ↦ var.prependSuffix (Context.sorts Δ))
      (suffixVariableRestriction_surjective (theory := T) Δ Γ)
      (QuantifierFreeParameterizedFormula.ofFormula body qf)
  refine ⟨P, e, le_antisymm ?_ (existentialFibreMinimum_le_infimum e a body qf)⟩
  have suffix : Context.dropPrepend P.model.toPrestructure (Context.sorts Δ) b =
      e.mapAssignment a := by
    rw [← pullback]
    let M' := P.model.toPrestructure
    let pre := Context.takeSortsPrepend M' Δ b
    let suf := Context.dropPrepend M' (Context.sorts Δ) b
    have rebuild := Context.prependSortsAssignment_take_drop M' Δ Γ b
    conv_rhs => rw [← rebuild]
    exact (pullAssignment_prepend M' suf pre).symm
  have lower := body.iInfList_realize_le (Context.sorts Δ) Γ P.model.toPrestructure b
  rw [suffix] at lower
  rw [existentialFibreMinimum, ← value, QuantifierFreeParameterizedFormula.realizedProfile_ofFormula]
  exact lower

end QuantifierFreeTheoryTypeSpace

namespace Theory

open QuantifierFreeTheoryTypeSpace

/-- The projection forgetting one variable is open in every typed context. -/
def HasOpenQuantifierFreeRestrictions (T : Theory L) : Prop :=
  ∀ {n : ℕ} (Γ : Context L n) (sort : L.SortType),
    IsOpenMap (variableRestriction (theory := T) (Context.Renaming.weaken sort) :
      QuantifierFreeTheoryTypeSpace.{u, v, w, x} T (Context.cons sort Γ) →
        QuantifierFreeTheoryTypeSpace.{u, v, w, x} T Γ)

/-- Openness of single-variable restrictions gives openness for finite blocks. -/
theorem HasOpenQuantifierFreeRestrictions.isOpenMap_suffix
    (opens : HasOpenQuantifierFreeRestrictions.{u, v, w, x} T)
    (Δ : Context L m) (Γ : Context L n) :
    IsOpenMap (suffixVariableRestriction (theory := T) Δ Γ :
      QuantifierFreeTheoryTypeSpace.{u, v, w, x} T
        (Context.prepend (Context.sorts Δ) Γ) →
        QuantifierFreeTheoryTypeSpace.{u, v, w, x} T Γ) := by
  induction m with
  | zero =>
      have eq : (suffixVariableRestriction (theory := T) Δ Γ :
          QuantifierFreeTheoryTypeSpace.{u, v, w, x} T Γ → _) = id := by
        funext p
        apply Subtype.ext
        funext coordinate
        suffices coordinate.reindexVariables Context.Renaming.id = coordinate by
          exact congrArg p.1 this
        cases coordinate with
        | mk f qf =>
            apply Subtype.ext
            cases f with
            | mk k domain source body =>
                change ParameterizedFormula.mk k domain
                  (fun i ↦ (source i).reindexVariables Context.Renaming.id) body = _
                apply congrArg (fun sources ↦ ParameterizedFormula.mk k domain sources body)
                funext i
                cases source i <;> rfl
      rw [eq]
      exact IsOpenMap.id
  | succ m ih =>
      let tail : Context L m := fun i ↦ Δ i.succ
      let rest := Context.prepend (Context.sorts tail) Γ
      let head : QuantifierFreeTheoryTypeSpace.{u, v, w, x} T (Context.cons (Δ 0) rest) →
          QuantifierFreeTheoryTypeSpace.{u, v, w, x} T rest :=
        variableRestriction (Context.Renaming.weaken (Δ 0))
      have eq : suffixVariableRestriction (theory := T) Δ Γ =
          suffixVariableRestriction tail Γ ∘ head := by
        funext p
        apply Subtype.ext
        funext coordinate
        change p.1 (coordinate.reindexVariables _) =
          p.1 ((coordinate.reindexVariables _).reindexVariables _)
        apply congrArg p.1
        apply Subtype.ext
        obtain ⟨⟨k, domain, source, body⟩, _⟩ := coordinate
        change ParameterizedFormula.mk k domain
          (fun i ↦ (source i).reindexVariables
            (fun var ↦ var.prependSuffix (Context.sorts Δ))) body =
          ParameterizedFormula.mk k domain
            (fun i ↦ ((source i).reindexVariables
              (fun var ↦ var.prependSuffix (Context.sorts tail))).reindexVariables
                (Context.Renaming.weaken (Δ 0))) body
        apply congrArg (fun sources ↦ ParameterizedFormula.mk k domain sources body)
        funext i
        cases source i <;> rfl
      rw [eq]
      exact (ih tail).comp (opens rest (Δ 0))

private def dyadicValue (k : ℕ) : TruthValue :=
  ⟨(1 / 2 : ℝ) ^ k, by
    exact ⟨pow_nonneg (by norm_num) _, pow_le_one₀ (by norm_num) (by norm_num)⟩⟩

private theorem exists_fibreApproximant
    (sat : SatisfiableIn.{u, v, w, x} T)
    (opens : HasOpenQuantifierFreeRestrictions.{u, v, w, x} T)
    (body : Formula L (Context.prepend (Context.sorts Δ) Γ))
    (qf : body.IsQuantifierFree) (k : ℕ) :
    ∃ ψ : {ψ : Formula L Γ // ψ.IsQuantifierFree},
      ∀ (M : Prestructure.{u, v, w, x} L) (models : T.Models M) (a : M.Assignment Γ),
        |(ψ.1.realize M a : ℝ) -
          existentialFibreMinimum body qf (realizedType ⟨M, models, a⟩)| ≤
          (1 / 2 : ℝ) ^ k := by
  obtain ⟨coordinate, close⟩ := exists_formula_uniformly_close_fibreMinimum sat
    (fun var ↦ var.prependSuffix (Context.sorts Δ))
    (suffixVariableRestriction_surjective (theory := T) Δ Γ) (opens.isOpenMap_suffix Δ Γ)
    (QuantifierFreeParameterizedFormula.ofFormula body qf)
    (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k)
  refine ⟨⟨coordinate.toFormula, coordinate.toFormula_isQuantifierFree⟩, fun M models a ↦ ?_⟩
  rw [coordinate.realize_toFormula]
  exact (close (realizedType ⟨M, models, a⟩)).le

/-- A quantifier-free approximant to the fibre minimum at dyadic accuracy. -/
def fibreApproximant
    (sat : SatisfiableIn.{u, v, w, x} T)
    (opens : HasOpenQuantifierFreeRestrictions.{u, v, w, x} T)
    (body : Formula L (Context.prepend (Context.sorts Δ) Γ))
    (qf : body.IsQuantifierFree) (k : ℕ) :
    {ψ : Formula L Γ // ψ.IsQuantifierFree} :=
  Classical.choose (exists_fibreApproximant sat opens body qf k)

/-- One dyadic axiom asserting that the local infimum has the prescribed approximation. -/
def fibreApproximationCondition
    (sat : SatisfiableIn.{u, v, w, x} T)
    (opens : HasOpenQuantifierFreeRestrictions.{u, v, w, x} T)
    (body : Formula L (Context.prepend (Context.sorts Δ) Γ))
    (qf : body.IsQuantifierFree) (k : ℕ) : ClosedCondition L :=
  universalFormulaLeCondition
    (Formula.valueDistance (fibreApproximant sat opens body qf k).1
      (body.iInfList (Context.sorts Δ) Γ)) (.constant (dyadicValue k))

theorem fibreApproximationCondition_satisfiedBy_iff
    (sat : SatisfiableIn.{u, v, w, x} T)
    (opens : HasOpenQuantifierFreeRestrictions.{u, v, w, x} T)
    (body : Formula L (Context.prepend (Context.sorts Δ) Γ))
    (qf : body.IsQuantifierFree) (k : ℕ) (M : Prestructure.{u, v, w, x} L) :
    (fibreApproximationCondition sat opens body qf k).SatisfiedBy M ↔
      ∀ a : M.Assignment Γ, |((fibreApproximant sat opens body qf k).1.realize M a : ℝ) -
        (body.iInfList (Context.sorts Δ) Γ).realize M a| ≤ (1 / 2 : ℝ) ^ k := by
  rw [fibreApproximationCondition, universalFormulaLeCondition_satisfiedBy_iff]
  simp only [Formula.realize_valueDistance, Formula.realize, ← Subtype.coe_le_coe,
    TruthValue.metricDistance_coe, Subtype.dist_eq, Real.dist_eq, dyadicValue]

/-- The base theory with its dyadic fibre approximation axioms. -/
def fibreCompanion (sat : SatisfiableIn.{u, v, w, x} T)
    (opens : HasOpenQuantifierFreeRestrictions.{u, v, w, x} T) : Theory L :=
  T ∪ { condition | ∃ (n m : ℕ) (Γ : Context L n) (Δ : Context L m)
    (body : Formula L (Context.prepend (Context.sorts Δ) Γ))
    (qf : body.IsQuantifierFree) (k : ℕ),
      condition = fibreApproximationCondition sat opens body qf k }

/-- The companion axioms impose equality with the fibre minimum on each local infimum. -/
theorem models_fibreCompanion_iff
    (sat : SatisfiableIn.{u, v, w, x} T)
    (opens : HasOpenQuantifierFreeRestrictions.{u, v, w, x} T)
    (M : Prestructure.{u, v, w, x} L) (models : T.Models M) :
    (fibreCompanion sat opens).Models M ↔
      ∀ {n m : ℕ} {Γ : Context L n} (Δ : Context L m)
        (body : Formula L (Context.prepend (Context.sorts Δ) Γ)) (qf : body.IsQuantifierFree)
        (a : M.Assignment Γ),
        ((body.iInfList (Context.sorts Δ) Γ).realize M a : ℝ) =
          existentialFibreMinimum body qf (realizedType ⟨M, models, a⟩) := by
  constructor
  · intro companion n m Γ Δ body qf a
    apply sub_eq_zero.mp
    apply abs_eq_zero.mp
    apply le_antisymm _ (abs_nonneg _)
    by_contra! positive
    obtain ⟨k, small⟩ := exists_pow_lt_of_lt_one (half_pos positive)
      (by norm_num : (1 / 2 : ℝ) < 1)
    have localBound := (fibreApproximationCondition_satisfiedBy_iff sat opens body qf k M).mp
      (companion _ (Or.inr ⟨n, m, Γ, Δ, body, qf, k, rfl⟩)) a
    have globalBound := Classical.choose_spec (exists_fibreApproximant sat opens body qf k)
      M models a
    change |((fibreApproximant sat opens body qf k).1.realize M a : ℝ) - _| ≤ _ at globalBound
    rw [abs_sub_comm] at localBound
    have triangle := abs_sub_le
      ((body.iInfList (Context.sorts Δ) Γ).realize M a : ℝ)
      ((fibreApproximant sat opens body qf k).1.realize M a : ℝ)
      (existentialFibreMinimum body qf (realizedType ⟨M, models, a⟩))
    linarith
  · intro equal condition hcondition
    rcases hcondition with hbase | ⟨n, m, Γ, Δ, body, qf, k, rfl⟩
    · exact models _ hbase
    · apply (fibreApproximationCondition_satisfiedBy_iff sat opens body qf k M).mpr
      intro a
      rw [equal Δ body qf a]
      exact Classical.choose_spec (exists_fibreApproximant sat opens body qf k) M models a

/-- The complete models of the dyadic companion are the existentially closed
complete models of the base theory, provided tuples of the same
quantifier-free type can be amalgamated. -/
theorem CompleteModel.models_fibreCompanion_iff_isExistentiallyClosed
    (sat : SatisfiableIn.{u, v, w, max u v w x} T)
    (opens : HasOpenQuantifierFreeRestrictions.{u, v, w, max u v w x} T)
    (amalgamation : ∀ {n : ℕ} (Γ : Context L n),
      HasQuantifierFreeAmalgamation.{u, v, w, max u v w x} T Γ)
    (M : CompleteModel.{u, v, w, max u v w x} T) :
    (fibreCompanion sat opens).Models M.model.toPrestructure ↔ M.IsExistentiallyClosed := by
  rw [models_fibreCompanion_iff sat opens _ M.models]
  constructor
  · intro equal P e n m Γ Δ body qf a
    apply le_antisymm
    · change ((body.iInfList (Context.sorts Δ) Γ).realize M.model.toPrestructure a : ℝ) ≤ _
      rw [equal Δ body qf a]
      exact existentialFibreMinimum_le_infimum e a body qf
    · rw [body.realize_iInfList_eq_iInf Δ, body.realize_iInfList_eq_iInf Δ]
      apply le_iInf
      intro b
      refine (iInf_le _ (e.mapAssignment b)).trans_eq ?_
      have h := Formula.realize_embedding_of_quantifierFree e qf
        (Context.prependSortsAssignment M.model.toPrestructure Δ b Γ a)
      rw [CompleteModel.mapAssignment_prepend e Δ b a] at h
      exact h.symm
  · intro closed n m Γ Δ body qf a
    obtain ⟨P, e, eq⟩ := exists_extension_infimum_eq_existentialFibreMinimum
      (amalgamation Γ) a body qf
    rw [closed P e Δ body qf a]
    exact eq

end Theory

end

end ContinuousLogic
