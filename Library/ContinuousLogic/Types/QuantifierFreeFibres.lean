import ContinuousLogic.Types.Definable
import ContinuousLogic.Types.QuantifierFreeAmalgamation

/-!
# Quantifier-free fibre minima

An open restriction map makes the minimum value of a formula over each
restriction fibre continuous. Formula density then produces uniform
quantifier-free approximations on the base type space.
-/

namespace ContinuousLogic.QuantifierFreeTheoryTypeSpace

noncomputable section

open Set

universe u v w x

variable {L : Signature.{u, v, w}} {T : Theory L}
  {n m : ℕ} {Γ : Context L n} {Δ : Context L m}

/-- The least value of a formula on the fibre over a base type. -/
def fibreMinimum (rename : Context.Renaming Γ Δ)
    (formula : QuantifierFreeParameterizedFormula L (ParameterFreeNames L) Δ)
    (p : QuantifierFreeTheoryTypeSpace.{u, v, w, x} T Γ) : ℝ :=
  sInf ((fun q : QuantifierFreeTheoryTypeSpace.{u, v, w, x} T Δ ↦
    (formulaEvaluation formula q : ℝ)) '' {q | variableRestriction rename q = p})

/-- A surjective restriction has a type minimizing the formula in each
fibre. -/
theorem exists_fibreMinimum_eq (rename : Context.Renaming Γ Δ)
    (onto : Function.Surjective (variableRestriction (theory := T) rename :
      QuantifierFreeTheoryTypeSpace.{u, v, w, x} T Δ →
        QuantifierFreeTheoryTypeSpace.{u, v, w, x} T Γ))
    (formula : QuantifierFreeParameterizedFormula L (ParameterFreeNames L) Δ)
    (p : QuantifierFreeTheoryTypeSpace.{u, v, w, x} T Γ) :
    ∃ q : QuantifierFreeTheoryTypeSpace.{u, v, w, x} T Δ,
      variableRestriction rename q = p ∧
      fibreMinimum rename formula p = (formulaEvaluation formula q : ℝ) ∧
      ∀ q' : QuantifierFreeTheoryTypeSpace.{u, v, w, x} T Δ,
        variableRestriction rename q' = p →
        (formulaEvaluation formula q : ℝ) ≤ (formulaEvaluation formula q' : ℝ) := by
  have compact : IsCompact
      {q : QuantifierFreeTheoryTypeSpace.{u, v, w, x} T Δ |
        variableRestriction rename q = p} :=
    (isClosed_eq (continuous_variableRestriction rename) continuous_const).isCompact
  have nonempty : {q | variableRestriction rename q = p}.Nonempty := onto p
  have values : Continuous (fun q : QuantifierFreeTheoryTypeSpace.{u, v, w, x} T Δ ↦
      (formulaEvaluation formula q : ℝ)) :=
    continuous_subtype_val.comp (formulaEvaluation formula).continuous
  exact compact.exists_sInf_image_eq_and_le nonempty values.continuousOn

/-- The fibre minimum varies continuously if the restriction is open. -/
theorem continuous_fibreMinimum (rename : Context.Renaming Γ Δ)
    (onto : Function.Surjective (variableRestriction (theory := T) rename :
      QuantifierFreeTheoryTypeSpace.{u, v, w, x} T Δ →
        QuantifierFreeTheoryTypeSpace.{u, v, w, x} T Γ))
    (openMap : IsOpenMap (variableRestriction (theory := T) rename :
      QuantifierFreeTheoryTypeSpace.{u, v, w, x} T Δ →
        QuantifierFreeTheoryTypeSpace.{u, v, w, x} T Γ))
    (formula : QuantifierFreeParameterizedFormula L (ParameterFreeNames L) Δ) :
    Continuous (fibreMinimum rename formula :
      QuantifierFreeTheoryTypeSpace.{u, v, w, x} T Γ → ℝ) := by
  let project : QuantifierFreeTheoryTypeSpace.{u, v, w, x} T Δ →
      QuantifierFreeTheoryTypeSpace.{u, v, w, x} T Γ :=
    variableRestriction rename
  let value (q : QuantifierFreeTheoryTypeSpace.{u, v, w, x} T Δ) :=
    (formulaEvaluation formula q : ℝ)
  have valueContinuous : Continuous value :=
    continuous_subtype_val.comp (formulaEvaluation formula).continuous
  have closedSublevel (r : ℝ) :
      (fibreMinimum rename formula) ⁻¹' Set.Iic r = project '' {q | value q ≤ r} := by
    ext p
    constructor
    · intro hp
      obtain ⟨q, hq, eq, _⟩ := exists_fibreMinimum_eq rename onto formula p
      change fibreMinimum rename formula p ≤ r at hp
      rw [eq] at hp
      exact ⟨q, hp, hq⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨q', _, eq, least⟩ := exists_fibreMinimum_eq rename onto formula (project q)
      change fibreMinimum rename formula (project q) ≤ r
      rw [eq]
      exact (least q rfl).trans hq
  have openSublevel (r : ℝ) :
      (fibreMinimum rename formula) ⁻¹' Set.Iio r = project '' {q | value q < r} := by
    ext p
    constructor
    · intro hp
      obtain ⟨q, hq, eq, _⟩ := exists_fibreMinimum_eq rename onto formula p
      change fibreMinimum rename formula p < r at hp
      rw [eq] at hp
      exact ⟨q, hp, hq⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨q', _, eq, least⟩ := exists_fibreMinimum_eq rename onto formula (project q)
      change fibreMinimum rename formula (project q) < r
      rw [eq]
      exact (least q rfl).trans_lt hq
  rw [OrderTopology.continuous_iff]
  intro r
  constructor
  · have closed : IsClosed ((fibreMinimum rename formula :
        QuantifierFreeTheoryTypeSpace.{u, v, w, x} T Γ → ℝ) ⁻¹' Set.Iic r) := by
      rw [closedSublevel]
      exact ((isClosed_le valueContinuous continuous_const).isCompact.image
        (continuous_variableRestriction rename)).isClosed
    simpa only [← Set.preimage_compl, Set.compl_Iic] using closed.isOpen_compl
  · rw [openSublevel]
    exact openMap _ (isOpen_lt valueContinuous continuous_const)

/-- Openness gives uniform approximation of the fibre minimum by one
quantifier-free formula in the base context. -/
theorem exists_formula_uniformly_close_fibreMinimum
    (sat : Theory.SatisfiableIn.{u, v, w, x} T) (rename : Context.Renaming Γ Δ)
    (onto : Function.Surjective (variableRestriction (theory := T) rename :
      QuantifierFreeTheoryTypeSpace.{u, v, w, x} T Δ →
        QuantifierFreeTheoryTypeSpace.{u, v, w, x} T Γ))
    (openMap : IsOpenMap (variableRestriction (theory := T) rename :
      QuantifierFreeTheoryTypeSpace.{u, v, w, x} T Δ →
        QuantifierFreeTheoryTypeSpace.{u, v, w, x} T Γ))
    (formula : QuantifierFreeParameterizedFormula L (ParameterFreeNames L) Δ)
    {ε : ℝ} (positive : 0 < ε) :
    ∃ approximation : QuantifierFreeParameterizedFormula L (ParameterFreeNames L) Γ,
      ∀ p : QuantifierFreeTheoryTypeSpace.{u, v, w, x} T Γ,
        |(formulaEvaluation approximation p : ℝ) - fibreMinimum rename formula p| < ε := by
  have bounded (p : QuantifierFreeTheoryTypeSpace.{u, v, w, x} T Γ) :
      fibreMinimum rename formula p ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨q, _, eq, _⟩ := exists_fibreMinimum_eq rename onto formula p
    rw [eq]
    exact (formulaEvaluation formula q).2
  let target : C(QuantifierFreeTheoryTypeSpace.{u, v, w, x} T Γ, TruthValue) :=
    ⟨fun p ↦ ⟨_, bounded p⟩,
      (continuous_fibreMinimum rename onto openMap formula).subtype_mk bounded⟩
  exact exists_formula_uniformly_close sat target positive

/-- Every evaluation in an extension of the fixed tuple bounds the fibre
minimum from above. -/
theorem fibreMinimum_le_extensionValue
    {M P : Theory.CompleteModel.{u, v, w, x} T}
    (a : M.model.toPrestructure.Assignment Γ)
    (rename : Context.Renaming Γ Δ)
    (onto : Function.Surjective (variableRestriction (theory := T) rename :
      QuantifierFreeTheoryTypeSpace.{u, v, w, x} T Δ →
        QuantifierFreeTheoryTypeSpace.{u, v, w, x} T Γ))
    (formula : QuantifierFreeParameterizedFormula L (ParameterFreeNames L) Δ)
    (f : Embedding M.model.toPrestructure P.model.toPrestructure)
    (b : P.model.toPrestructure.Assignment Δ)
    (extendsTuple : rename.pullAssignment b = f.mapAssignment a) :
    fibreMinimum rename formula (realizedType ⟨M.model.toPrestructure, M.models, a⟩) ≤
      (realizedQuantifierFreeTypeProfile P.model.toPrestructure b formula : ℝ) := by
  have fibre : variableRestriction rename
      (realizedType ⟨P.model.toPrestructure, P.models, b⟩) =
      realizedType ⟨M.model.toPrestructure, M.models, a⟩ := by
    apply Subtype.ext
    change (realizedQuantifierFreeTypeProfile P.model.toPrestructure b).restrictVariables rename =
      realizedQuantifierFreeTypeProfile M.model.toPrestructure a
    rw [← realizedQuantifierFreeTypeProfile_pullAssignment, extendsTuple,
      f.realizedQuantifierFreeTypeProfile_mapAssignment]
  obtain ⟨q, _, eq, least⟩ := exists_fibreMinimum_eq rename onto formula
    (realizedType ⟨M.model.toPrestructure, M.models, a⟩)
  rw [eq]
  exact least _ fibre

/-- Under amalgamation the fibre minimum is attained in an extension of the
given model, with the original tuple carried by the embedding. -/
theorem exists_extension_attains_fibreMinimum_of_quantifierFreeAmalgamation
    (amalgamation : Theory.HasQuantifierFreeAmalgamation.{u, v, w, max u v w x} T Γ)
    {M : Theory.CompleteModel.{u, v, w, max u v w x} T}
    (a : M.model.toPrestructure.Assignment Γ)
    (rename : Context.Renaming Γ Δ)
    (onto : Function.Surjective (variableRestriction (theory := T) rename :
      QuantifierFreeTheoryTypeSpace.{u, v, w, max u v w x} T Δ →
        QuantifierFreeTheoryTypeSpace.{u, v, w, max u v w x} T Γ))
    (formula : QuantifierFreeParameterizedFormula L (ParameterFreeNames L) Δ) :
    ∃ P : Theory.CompleteModel.{u, v, w, max u v w x} T,
      ∃ f : Embedding M.model.toPrestructure P.model.toPrestructure,
        ∃ b : P.model.toPrestructure.Assignment Δ,
          rename.pullAssignment b = f.mapAssignment a ∧
          (realizedQuantifierFreeTypeProfile P.model.toPrestructure b formula : ℝ) =
            fibreMinimum rename formula (realizedType ⟨M.model.toPrestructure, M.models, a⟩) := by
  obtain ⟨q, restricts, eq, _⟩ := exists_fibreMinimum_eq rename onto formula
    (realizedType ⟨M.model.toPrestructure, M.models, a⟩)
  obtain ⟨P, f, b, extendsTuple, realized⟩ :=
    exists_extension_realizing_of_quantifierFreeAmalgamation amalgamation a rename q
      (congrArg Subtype.val restricts)
  refine ⟨P, f, b, extendsTuple, ?_⟩
  rw [realized, eq]
  rfl

/-- Under amalgamation the fibre minimum is attained in an extension of the
given model, with the original tuple carried by the embedding. -/
theorem exists_extension_attains_fibreMinimum
    (amalgamation : Theory.HasAmalgamation.{u, v, w, max u v w x} T)
    {M : Theory.CompleteModel.{u, v, w, max u v w x} T}
    (a : M.model.toPrestructure.Assignment Γ)
    (terms : ∀ sort, Nonempty (Term L Γ sort))
    (rename : Context.Renaming Γ Δ)
    (onto : Function.Surjective (variableRestriction (theory := T) rename :
      QuantifierFreeTheoryTypeSpace.{u, v, w, max u v w x} T Δ →
        QuantifierFreeTheoryTypeSpace.{u, v, w, max u v w x} T Γ))
    (formula : QuantifierFreeParameterizedFormula L (ParameterFreeNames L) Δ) :
    ∃ P : Theory.CompleteModel.{u, v, w, max u v w x} T,
      ∃ f : Embedding M.model.toPrestructure P.model.toPrestructure,
        ∃ b : P.model.toPrestructure.Assignment Δ,
          rename.pullAssignment b = f.mapAssignment a ∧
          (realizedQuantifierFreeTypeProfile P.model.toPrestructure b formula : ℝ) =
            fibreMinimum rename formula (realizedType ⟨M.model.toPrestructure, M.models, a⟩) :=
  exists_extension_attains_fibreMinimum_of_quantifierFreeAmalgamation
    (fun left right same ↦
      amalgamation.exists_jointEmbedding_of_quantifierFreeProfile_eq left right terms same)
    a rename onto formula

end

end ContinuousLogic.QuantifierFreeTheoryTypeSpace
