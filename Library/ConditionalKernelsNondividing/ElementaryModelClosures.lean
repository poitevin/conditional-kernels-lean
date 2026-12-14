import ConditionalKernelsNondividing.ModelStationarity
import ContinuousLogic.Types.AlgebraicElementaryExtension

/-! Definable and algebraic closure of the image of a complete elementary submodel. -/

namespace ContinuousLogic.CompleteTypeSpace

noncomputable section

universe u v w x y

variable {L : Signature.{u, v, w}} {M : Structure.{u, v, w, y} L}
    {U : Structure.{u, v, w, x} L} (e : ElementaryEmbedding M.toPrestructure U.toPrestructure)

private theorem parameterImage_univ_eq_elementaryModelBase :
    e.parameterImage (fun _ => Set.univ) = elementaryModelBase e :=
  funext fun s => e.parameterImage_univ s

/-- A complete elementary submodel image is definably closed in the ambient model. -/
theorem definableClosure_elementaryModelBase [∀ s, CompleteSpace (M.Carrier s)] :
    definableClosure U (elementaryModelBase e) = elementaryModelBase e := by
  funext s
  rw [← parameterImage_univ_eq_elementaryModelBase e,
    e.definableClosure_parameterImage_univ, e.parameterImage_univ]

/-- Algebraic parameters of a complete elementary submodel remain in that submodel.
This applies equally to elementary embeddings between completed imaginary expansions. -/
theorem algebraicClosure_elementaryModelBase
    [∀ s, CompleteSpace (M.Carrier s)] [∀ s, CompleteSpace (U.Carrier s)] :
    algebraicClosure U (elementaryModelBase e) = elementaryModelBase e := by
  funext s
  rw [← parameterImage_univ_eq_elementaryModelBase e,
    ← e.parameterImage_algebraicClosure, algebraicClosure_univ, Set.image_univ,
    e.parameterImage_univ]

/-- Inclusion of sorted parameter families gives an injection of their lifted names. -/
theorem cardinal_liftedSubsetNames_mono
    {A B : ∀ s, Set (U.Carrier s)} (hAB : ∀ s, A s ⊆ B s) :
    Cardinal.mk (Σ s, LiftedSubsetNames U A s) ≤ Cardinal.mk (Σ s, LiftedSubsetNames U B s) := by
  let includeNames (p : Σ s, LiftedSubsetNames U A s) : Σ s, LiftedSubsetNames U B s :=
    ⟨p.1, subsetNameInclusion hAB p.1 p.2⟩
  apply Cardinal.mk_le_of_injective (f := includeNames)
  rintro ⟨s, a⟩ ⟨t, b⟩ heq
  have hsort := congrArg Sigma.fst heq
  change s = t at hsort
  subst t
  have hnames := eq_of_heq (Sigma.ext_iff.mp heq).2
  exact congrArg (Sigma.mk s)
    (ULift.down_injective (Subtype.ext (congrArg (fun n => n.down.1) hnames)))

end

end ContinuousLogic.CompleteTypeSpace
