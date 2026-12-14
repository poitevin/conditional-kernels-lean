import ContinuousLogic.CompleteModels
import ContinuousLogic.Types.GeneratedSubstructure
import ContinuousLogic.Types.QuantifierFree

/-!
# Joint realization of quantifier-free types

Amalgamation over a generated substructure realizes a quantifier-free
extension type over any fixed tuple of its restricted type.
-/

namespace ContinuousLogic

noncomputable section

universe u v w x y

variable {L : Signature.{u, v, w}} {T : Theory L}
  {n m : ℕ} {Γ : Context L n} {Δ : Context L m}

/-- The parameter-free quantifier-free profile of a tuple. -/
def realizedQuantifierFreeTypeProfile (M : Prestructure.{u, v, w, x} L)
    (a : M.Assignment Γ) : QuantifierFreeTypeProfile L (ParameterFreeNames L) Γ :=
  (realizedCompleteTypeProfile M (parameterFreeInterpretation M) a).quantifierFreeRestriction

theorem quantifierFreeValues_eq_of_profile_eq
    {M : Prestructure.{u, v, w, x} L} {N : Prestructure.{u, v, w, y} L}
    {a : M.Assignment Γ} {b : N.Assignment Γ}
    (same : realizedQuantifierFreeTypeProfile M a = realizedQuantifierFreeTypeProfile N b)
    (formula : Formula L Γ) (qf : formula.IsQuantifierFree) :
    formula.realize M a = formula.realize N b := by
  let coordinate : QuantifierFreeParameterizedFormula L (ParameterFreeNames L) Γ :=
    ⟨⟨n, Γ, fun i ↦ .variable (.ofIndex i), formula⟩, qf⟩
  exact congrFun same coordinate

namespace Embedding

private theorem lookup_mapAssignment
    {M : Prestructure.{u, v, w, x} L} {N : Prestructure.{u, v, w, y} L}
    (e : Embedding M N) (a : M.Assignment Γ) {sort : L.SortType}
    (var : Context.Variable Γ sort) :
    var.lookup (e.mapAssignment a) = e sort (var.lookup a) := by
  cases var
  rfl

/-- Ordinary embeddings preserve the realized quantifier-free profile. -/
theorem realizedQuantifierFreeTypeProfile_mapAssignment
    {M : Prestructure.{u, v, w, x} L} {N : Prestructure.{u, v, w, y} L}
    (e : Embedding M N) (a : M.Assignment Γ) :
    realizedQuantifierFreeTypeProfile N (e.mapAssignment a) =
      realizedQuantifierFreeTypeProfile M a := by
  funext coordinate
  let f := coordinate.1
  have values : e.mapAssignment (f.assignment M (parameterFreeInterpretation M) a) =
      f.assignment N (parameterFreeInterpretation N) (e.mapAssignment a) := by
    funext i
    change e _ ((f.source i).value M (parameterFreeInterpretation M) a) =
      (f.source i).value N (parameterFreeInterpretation N) (e.mapAssignment a)
    cases f.source i with
    | «variable» var => exact (e.lookup_mapAssignment a var).symm
    | parameter name => cases name
  change f.formula.realize N _ = f.formula.realize M _
  rw [← values]
  exact (Formula.realize_embedding_of_quantifierFree e coordinate.2 _).symm

end Embedding

/-- Pulling back a tuple realizes the restriction of its quantifier-free
profile. -/
theorem realizedQuantifierFreeTypeProfile_pullAssignment
    (rename : Context.Renaming Γ Δ) (M : Prestructure.{u, v, w, x} L)
    (a : M.Assignment Δ) :
    realizedQuantifierFreeTypeProfile M (rename.pullAssignment a) =
      (realizedQuantifierFreeTypeProfile M a).restrictVariables rename := by
  simp only [realizedQuantifierFreeTypeProfile,
    QuantifierFreeTypeProfile.restrictVariables_quantifierFreeRestriction,
    CompleteTypeProfile.restrictVariables_realizedCompleteTypeProfile]
  rfl

namespace Theory

/-- Amalgamation aligns tuples of the same quantifier-free type over a common
generated substructure. -/
theorem HasAmalgamation.exists_jointEmbedding_of_quantifierFreeProfile_eq
    (amalgamation : HasAmalgamation.{u, v, w, x} T)
    {M N : CompleteModel.{u, v, w, x} T}
    (a : M.model.toPrestructure.Assignment Γ)
    (b : N.model.toPrestructure.Assignment Γ)
    (terms : ∀ sort, Nonempty (Term L Γ sort))
    (same : realizedQuantifierFreeTypeProfile M.model.toPrestructure a =
      realizedQuantifierFreeTypeProfile N.model.toPrestructure b) :
    ∃ P : CompleteModel.{u, v, w, x} T,
      ∃ f : Embedding M.model.toPrestructure P.model.toPrestructure,
        ∃ g : Embedding N.model.toPrestructure P.model.toPrestructure,
          f.mapAssignment a = g.mapAssignment b := by
  let A := Substructure.generatedByTuple a terms
  let B := Substructure.generatedByTuple b terms
  obtain ⟨iso, termMap⟩ := Substructure.exists_generatedByTuple_isomorphism a b terms
    (quantifierFreeValues_eq_of_profile_eq same)
  obtain ⟨P, f, g, commutes⟩ :=
    amalgamation (A := A.toStructure) A.inclusion (B.inclusion.comp iso.toEmbedding)
  refine ⟨P, f, g, funext fun i ↦ ?_⟩
  have point := commutes (Γ i) (Substructure.tupleTermValue a terms (.variable (.ofIndex i)))
  change f (Γ i) (a i) =
    g (Γ i) (B.inclusion _ (iso (Γ i) (Substructure.tupleTermValue a terms
      (.variable (.ofIndex i))))) at point
  rwa [termMap] at point

/-- A finite tuple can be aligned with any tuple of the same quantifier-free
type in a common model extension. -/
def HasQuantifierFreeAmalgamation (T : Theory L) (Γ : Context L n) : Prop :=
  ∀ {M N : CompleteModel.{u, v, w, x} T}
    (a : M.model.toPrestructure.Assignment Γ) (b : N.model.toPrestructure.Assignment Γ),
    realizedQuantifierFreeTypeProfile M.model.toPrestructure a =
      realizedQuantifierFreeTypeProfile N.model.toPrestructure b →
    ∃ P : CompleteModel.{u, v, w, x} T,
      ∃ f : Embedding M.model.toPrestructure P.model.toPrestructure,
        ∃ g : Embedding N.model.toPrestructure P.model.toPrestructure,
          f.mapAssignment a = g.mapAssignment b

/-- Ordinary amalgamation suffices to align tuples when every sort has a ground term. -/
theorem HasAmalgamation.hasQuantifierFreeAmalgamation
    (amalgamation : HasAmalgamation.{u, v, w, x} T)
    (ground : ∀ sort, Nonempty (Term L (Context.empty L) sort)) :
    HasQuantifierFreeAmalgamation.{u, v, w, x} T Γ :=
  fun a b same ↦ amalgamation.exists_jointEmbedding_of_quantifierFreeProfile_eq a b
    (Substructure.terms_in_context_of_groundTerms ground) same

end Theory

namespace QuantifierFreeTheoryTypeSpace

/-- An extension type over the profile of an actual tuple is realized in a
model extension over that very tuple. The carrier universe also accommodates
the profile-indexed reduced product used to realize the type. -/
theorem exists_extension_realizing_of_quantifierFreeAmalgamation
    (amalgamation : Theory.HasQuantifierFreeAmalgamation.{u, v, w, max u v w x} T Γ)
    {M : Theory.CompleteModel.{u, v, w, max u v w x} T}
    (a : M.model.toPrestructure.Assignment Γ)
    (rename : Context.Renaming Γ Δ)
    (p : QuantifierFreeTheoryTypeSpace.{u, v, w, max u v w x} T Δ)
    (restricts : (variableRestriction rename p).1 =
      realizedQuantifierFreeTypeProfile M.model.toPrestructure a) :
    ∃ P : Theory.CompleteModel.{u, v, w, max u v w x} T,
      ∃ f : Embedding M.model.toPrestructure P.model.toPrestructure,
        ∃ b : P.model.toPrestructure.Assignment Δ,
          rename.pullAssignment b = f.mapAssignment a ∧
          realizedQuantifierFreeTypeProfile P.model.toPrestructure b = p.1 := by
  obtain ⟨q, eq⟩ := ofFullType_surjective p
  let N : Theory.CompleteModel.{u, v, w, max u v w x} T :=
    ⟨TheoryTypeSpace.realizingModel q, TheoryTypeSpace.realizingModel_models q, fun sort ↦ by
      unfold TheoryTypeSpace.realizingModel
      infer_instance⟩
  let b : N.model.toPrestructure.Assignment Δ := TheoryTypeSpace.realizingTuple q
  have realized : realizedQuantifierFreeTypeProfile N.model.toPrestructure b = p.1 :=
    (congrArg CompleteTypeProfile.quantifierFreeRestriction
      (TheoryTypeSpace.profile_realizingTuple q)).trans
      (congrArg Subtype.val eq)
  have source : realizedQuantifierFreeTypeProfile M.model.toPrestructure a =
      realizedQuantifierFreeTypeProfile N.model.toPrestructure (rename.pullAssignment b) := by
    rw [realizedQuantifierFreeTypeProfile_pullAssignment, realized]
    exact restricts.symm
  obtain ⟨P, f, g, same⟩ :=
    amalgamation a (rename.pullAssignment b) source
  refine ⟨P, f, g.mapAssignment b, ?_, ?_⟩
  · rw [same]
    funext i
    simp only [Context.Renaming.pullAssignment_apply]
    exact g.lookup_mapAssignment b (rename (.ofIndex i))
  · rw [g.realizedQuantifierFreeTypeProfile_mapAssignment, realized]

/-- An extension type over the profile of an actual tuple is realized in a
model extension over that very tuple. The carrier universe also accommodates
the profile-indexed reduced product used to realize the type. -/
theorem exists_extension_realizing
    (amalgamation : Theory.HasAmalgamation.{u, v, w, max u v w x} T)
    {M : Theory.CompleteModel.{u, v, w, max u v w x} T}
    (a : M.model.toPrestructure.Assignment Γ)
    (terms : ∀ sort, Nonempty (Term L Γ sort))
    (rename : Context.Renaming Γ Δ)
    (p : QuantifierFreeTheoryTypeSpace.{u, v, w, max u v w x} T Δ)
    (restricts : (variableRestriction rename p).1 =
      realizedQuantifierFreeTypeProfile M.model.toPrestructure a) :
    ∃ P : Theory.CompleteModel.{u, v, w, max u v w x} T,
      ∃ f : Embedding M.model.toPrestructure P.model.toPrestructure,
        ∃ b : P.model.toPrestructure.Assignment Δ,
          rename.pullAssignment b = f.mapAssignment a ∧
          realizedQuantifierFreeTypeProfile P.model.toPrestructure b = p.1 :=
  exists_extension_realizing_of_quantifierFreeAmalgamation
    (fun left right same ↦
      amalgamation.exists_jointEmbedding_of_quantifierFreeProfile_eq left right terms same)
    a rename p restricts

end QuantifierFreeTheoryTypeSpace

end

end ContinuousLogic
