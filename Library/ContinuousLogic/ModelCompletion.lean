import ContinuousLogic.FibreCompanion
import ContinuousLogic.Types.PartialAmalgamation
import ContinuousLogic.WitnessAmalgamation

/-!
# Model completion from open quantifier-free restrictions

The dyadic fibre axioms remove a single infimum over a quantifier-free
body. Truth-value complementation handles a supremum. Uniform continuity
of each connective gives the inductive step for arbitrary formulas.
-/

namespace ContinuousLogic

noncomputable section

universe u v w x y

namespace Theory

variable {L : Signature.{u, v, w}} {T : Theory L}

/-- Every formula is uniformly approximated by a quantifier-free formula on
all models of the theory in the specified carrier universe. -/
def HasUniformQuantifierElimination (T : Theory L) : Prop :=
  ∀ {n : ℕ} {Γ : Context L n} (body : Formula L Γ) {ε : ℝ}, 0 < ε →
    ∃ approximation : Formula L Γ, approximation.IsQuantifierFree ∧
      ∀ (M : Prestructure.{u, v, w, x} L), T.Models M →
        ∀ a : M.Assignment Γ,
          |(approximation.realize M a : ℝ) - body.realize M a| < ε

/-- Uniform quantifier elimination makes every embedding between models elementary. -/
theorem HasUniformQuantifierElimination.isElementary
    (qe : HasUniformQuantifierElimination.{u, v, w, x} T)
    {M N : Prestructure.{u, v, w, x} L} (hM : T.Models M) (hN : T.Models N)
    (e : Embedding M N) : e.IsElementary := by
  intro n Γ body a
  apply Subtype.ext
  by_contra unequal
  have positive := abs_pos.mpr (sub_ne_zero.mpr unequal)
  obtain ⟨approximation, qf, close⟩ := qe body (half_pos positive)
  have left := close M hM a
  have right := close N hN (e.mapAssignment a)
  rw [← Formula.realize_embedding_of_quantifierFree e qf a] at right
  rw [abs_sub_comm] at left
  have triangle := abs_sub_le (body.realize M a : ℝ) (approximation.realize M a : ℝ)
    (body.realize N (e.mapAssignment a) : ℝ)
  linarith

private theorem fibreCompanion_approximate_iInf
    (sat : SatisfiableIn.{u, v, w, x} T)
    (opens : HasOpenQuantifierFreeRestrictions.{u, v, w, x} T)
    {n : ℕ} {Γ : Context L n} (sort : L.SortType) (body : Formula L (Context.cons sort Γ))
    (qf : body.IsQuantifierFree) (k : ℕ) :
    ∃ approximation : Formula L Γ, approximation.IsQuantifierFree ∧
      ∀ (M : Prestructure.{u, v, w, x} L), (fibreCompanion sat opens).Models M →
        ∀ a : M.Assignment Γ,
          |(approximation.realize M a : ℝ) - (Formula.iInf sort body).realize M a| ≤
            (1 / 2 : ℝ) ^ k := by
  let Δ := Context.cons sort (Context.empty L)
  let approximation := fibreApproximant sat opens (Δ := Δ) body qf k
  refine ⟨approximation.1, approximation.2, fun M models a ↦ ?_⟩
  exact (fibreApproximationCondition_satisfiedBy_iff sat opens (Δ := Δ) body qf k M).mp
    (models _ (Or.inr ⟨n, 1, Γ, Δ, body, qf, k, rfl⟩)) a

private def complementValue (value : TruthValue) : TruthValue :=
  ⟨1 - (value : ℝ), sub_nonneg.mpr value.2.2, sub_le_self _ value.2.1⟩

private def complementOrderIso : TruthValue ≃o TruthValueᵒᵈ where
  toFun := complementValue
  invFun := complementValue
  left_inv value := Subtype.ext (by
    change (1 : ℝ) - (1 - (value : ℝ)) = value
    ring)
  right_inv value := Subtype.ext (by
    let v : TruthValue := OrderDual.ofDual value
    change (1 : ℝ) - (1 - (v : ℝ)) = v
    ring)
  map_rel_iff' := by
    intro left right
    change (1 : ℝ) - (right : ℝ) ≤ 1 - (left : ℝ) ↔ (left : ℝ) ≤ right
    exact sub_le_sub_iff_left 1

private def complementConnective : Connective 1 :=
  Connective.ofContinuous (fun values ↦ complementValue (values 0))
    ((continuous_const.sub (continuous_subtype_val.comp
      (continuous_apply (0 : Fin 1)))).subtype_mk _)

private def complement {n : ℕ} {Γ : Context L n} (body : Formula L Γ) : Formula L Γ :=
  .connective complementConnective (fun _ ↦ body)

private theorem complement_isQuantifierFree
    {n : ℕ} {Γ : Context L n} {body : Formula L Γ} (qf : body.IsQuantifierFree) :
    (complement body).IsQuantifierFree :=
  .connective _ _ fun _ ↦ qf

private theorem fibreCompanion_approximate_iSup
    (sat : SatisfiableIn.{u, v, w, x} T)
    (opens : HasOpenQuantifierFreeRestrictions.{u, v, w, x} T)
    {n : ℕ} {Γ : Context L n} (sort : L.SortType) (body : Formula L (Context.cons sort Γ))
    (qf : body.IsQuantifierFree) (k : ℕ) :
    ∃ approximation : Formula L Γ, approximation.IsQuantifierFree ∧
      ∀ (M : Prestructure.{u, v, w, x} L), (fibreCompanion sat opens).Models M →
        ∀ a : M.Assignment Γ,
          |(approximation.realize M a : ℝ) - (Formula.iSup sort body).realize M a| ≤
            (1 / 2 : ℝ) ^ k := by
  obtain ⟨approximation, aqf, close⟩ := fibreCompanion_approximate_iInf sat opens sort
    (complement body) (complement_isQuantifierFree qf) k
  refine ⟨complement approximation, complement_isQuantifierFree aqf, fun M models a ↦ ?_⟩
  have duality : (Formula.iInf sort (complement body)).realize M a =
      complementValue ((Formula.iSup sort body).realize M a) :=
    (complementOrderIso.map_iSup (fun point : M.Carrier sort ↦
      body.realize M (Fin.cons point a))).symm
  have bound := close M models a
  rw [duality] at bound
  change |(1 - (approximation.realize M a : ℝ)) -
    (Formula.iSup sort body).realize M a| ≤ _
  change |(approximation.realize M a : ℝ) -
    (1 - ((Formula.iSup sort body).realize M a : ℝ))| ≤ _ at bound
  rw [abs_sub_comm] at bound
  convert bound using 2
  ring

/-- The dyadic companion eliminates quantifiers by uniform approximation in
the full continuous language. -/
theorem fibreCompanion_hasUniformQuantifierElimination
    (sat : SatisfiableIn.{u, v, w, x} T)
    (opens : HasOpenQuantifierFreeRestrictions.{u, v, w, x} T) :
    HasUniformQuantifierElimination.{u, v, w, x} (fibreCompanion sat opens) := by
  intro n Γ body
  induction body with
  | distance left right =>
      intro ε positive
      exact ⟨_, .distance left right, fun M _ a ↦ by simpa using positive⟩
  | predicate symbol arguments =>
      intro ε positive
      exact ⟨_, .predicate symbol arguments, fun M _ a ↦ by simpa using positive⟩
  | @constant arity domain value =>
      intro ε positive
      exact ⟨.constant value, .constant (Γ := domain) value,
        fun M _ a ↦ by simpa using positive⟩
  | connective gate children ih =>
      intro ε positive
      obtain ⟨δ, δPositive, gateClose⟩ := gate.exists_coordinatewise_tolerance positive
      choose approximation aqf close using fun i ↦ ih i δPositive
      refine ⟨.connective gate approximation, .connective _ _ aqf, fun M models a ↦ ?_⟩
      exact gateClose _ _ (fun i ↦ close i M models a)
  | iInf sort body ih =>
      intro ε positive
      obtain ⟨approximation, aqf, bodyClose⟩ := ih (half_pos positive)
      obtain ⟨k, small⟩ := exists_pow_lt_of_lt_one (half_pos positive)
        (by norm_num : (1 / 2 : ℝ) < 1)
      obtain ⟨formula, qf, close⟩ := fibreCompanion_approximate_iInf sat opens sort
        approximation aqf k
      refine ⟨formula, qf, fun M models a ↦ ?_⟩
      have stable := abs_coe_iInf_sub_coe_iInf_le
        (fun value : M.Carrier sort ↦ approximation.realize M (Fin.cons value a))
        (fun value : M.Carrier sort ↦ body.realize M (Fin.cons value a))
        (fun value ↦ (bodyClose M models (Fin.cons value a)).le)
      exact (abs_sub_le _ ((Formula.iInf sort approximation).realize M a : ℝ) _).trans_lt
        ((add_le_add (close M models a) stable).trans_lt (by linarith))
  | iSup sort body ih =>
      intro ε positive
      obtain ⟨approximation, aqf, bodyClose⟩ := ih (half_pos positive)
      obtain ⟨k, small⟩ := exists_pow_lt_of_lt_one (half_pos positive)
        (by norm_num : (1 / 2 : ℝ) < 1)
      obtain ⟨formula, qf, close⟩ := fibreCompanion_approximate_iSup sat opens sort
        approximation aqf k
      refine ⟨formula, qf, fun M models a ↦ ?_⟩
      have stable := abs_coe_iSup_sub_coe_iSup_le
        (fun value : M.Carrier sort ↦ approximation.realize M (Fin.cons value a))
        (fun value : M.Carrier sort ↦ body.realize M (Fin.cons value a))
        (fun value ↦ (bodyClose M models (Fin.cons value a)).le)
      exact (abs_sub_le _ ((Formula.iSup sort approximation).realize M a : ℝ) _).trans_lt
        ((add_le_add (close M models a) stable).trans_lt (by linarith))

/-- A theory extending the base theory, admitting an extension for every
complete base model, and eliminating quantifiers in the original language. -/
structure IsModelCompletion (T Tstar : Theory L) : Prop where
  extendsBase : T ⊆ Tstar
  modelExtensions : ∀ M : CompleteModel.{u, v, w, x} T,
    ∃ N : CompleteModel.{u, v, w, x} Tstar,
      Nonempty (Embedding M.model.toPrestructure N.model.toPrestructure)
  quantifierElimination : HasUniformQuantifierElimination.{u, v, w, x} Tstar

/-- Embeddings between models of the completion are elementary. -/
theorem IsModelCompletion.isElementary {Tstar : Theory L}
    (completion : IsModelCompletion.{u, v, w, x} T Tstar)
    {M N : Prestructure.{u, v, w, x} L}
    (hM : Tstar.Models M) (hN : Tstar.Models N) (e : Embedding M N) :
    e.IsElementary :=
  HasUniformQuantifierElimination.isElementary completion.quantifierElimination hM hN e

/-- The dyadic theory is a model completion when amalgamation supplies both
witness extensions and alignment of equal quantifier-free types. -/
theorem fibreCompanion_isModelCompletion
    (sat : SatisfiableIn.{u, v, w, max u v w x} T)
    (opens : HasOpenQuantifierFreeRestrictions.{u, v, w, max u v w x} T)
    (inductiveTheory : IsInductive.{u, v, w, max u v w x, 0} T)
    (amalgamation : HasAmalgamation.{u, v, w, max u v w x} T)
    (alignment : ∀ {n : ℕ} (Γ : Context L n),
      HasQuantifierFreeAmalgamation.{u, v, w, max u v w x} T Γ) :
    IsModelCompletion.{u, v, w, max u v w x} T (fibreCompanion sat opens) where
  extendsBase := Set.subset_union_left
  modelExtensions := by
    intro M
    obtain ⟨P, closed, into⟩ := CompleteModel.exists_isExistentiallyClosed_extension_of_amalgamation
      inductiveTheory amalgamation M
    have models := (CompleteModel.models_fibreCompanion_iff_isExistentiallyClosed
      sat opens alignment P).mpr closed
    exact ⟨⟨P.model, models, P.complete⟩, into⟩
  quantifierElimination := fibreCompanion_hasUniformQuantifierElimination sat opens

/-- Ordinary amalgamation suffices for the dyadic companion in a language
with a ground term in each sort. -/
theorem fibreCompanion_isModelCompletion_of_groundTerms
    (sat : SatisfiableIn.{u, v, w, max u v w x} T)
    (opens : HasOpenQuantifierFreeRestrictions.{u, v, w, max u v w x} T)
    (inductiveTheory : IsInductive.{u, v, w, max u v w x, 0} T)
    (amalgamation : HasAmalgamation.{u, v, w, max u v w x} T)
    (ground : ∀ sort, Nonempty (Term L (Context.empty L) sort)) :
    IsModelCompletion.{u, v, w, max u v w x} T (fibreCompanion sat opens) :=
  fibreCompanion_isModelCompletion sat opens inductiveTheory amalgamation
    (fun _ ↦ amalgamation.hasQuantifierFreeAmalgamation ground)

/-- The Ben Yaacov–Henson criterion. Amalgamation is over common
substructures, whose generated sorts are allowed to be empty. -/
theorem exists_modelCompletion_of_openQuantifierFreeRestrictions
    (inductiveTheory : IsInductive.{u, v, w, max u v w x, 0} T)
    (amalgamation : HasPartialAmalgamation.{u, v, w, max u v w x} T)
    (opens : HasOpenQuantifierFreeRestrictions.{u, v, w, max u v w x} T) :
    ∃ Tstar : Theory L, IsModelCompletion.{u, v, w, max u v w x} T Tstar ∧
      ∀ M : CompleteModel.{u, v, w, max u v w x} T,
        Tstar.Models M.model.toPrestructure ↔ M.IsExistentiallyClosed := by
  by_cases sat : SatisfiableIn.{u, v, w, max u v w x} T
  · exact ⟨fibreCompanion sat opens,
      fibreCompanion_isModelCompletion sat opens inductiveTheory amalgamation.hasAmalgamation
        (amalgamation.hasQuantifierFreeAmalgamation ·),
      CompleteModel.models_fibreCompanion_iff_isExistentiallyClosed sat opens
        (amalgamation.hasQuantifierFreeAmalgamation ·)⟩
  · refine ⟨T, ⟨Set.Subset.rfl, ?_, ?_⟩, ?_⟩
    · intro M
      exact (sat ⟨M.model.toPrestructure, M.models⟩).elim
    · intro n Γ body ε positive
      exact ⟨.constant trueValue, .constant (Γ := Γ) trueValue,
        fun M models _ ↦ (sat ⟨M, models⟩).elim⟩
    · intro M
      exact (sat ⟨M.model.toPrestructure, M.models⟩).elim

end Theory

end

end ContinuousLogic
