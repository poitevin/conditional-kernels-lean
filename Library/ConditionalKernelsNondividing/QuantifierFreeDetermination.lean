import ContinuousLogic.ModelCompletion
import Mathlib.Topology.Homeomorph.Lemmas

/-! Semantic determination by qf diagrams gives uniform quantifier
elimination. Exact realization identifies the full and qf compact type
spaces; Stone-Weierstrass density then supplies actual qf formulas. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Set

noncomputable section

universe v

variable {L : Signature.{0, 0, 0}}

/-- Full actual formula values are determined by ordinary qf diagrams
across all models in the chosen carrier universe. -/
def HasSemanticQuantifierFreeDetermination (T : Theory L) : Prop :=
  ∀ (M N : Prestructure.{0, 0, 0, v} L), T.Models M → T.Models N →
    ∀ {m : ℕ} {Γ : Context L m} (a : M.Assignment Γ) (b : N.Assignment Γ),
      (∀ ψ : Formula L Γ, ψ.IsQuantifierFree → ψ.realize N b = ψ.realize M a) →
        ∀ φ : Formula L Γ, φ.realize N b = φ.realize M a

variable {T : Theory L} (hdet : HasSemanticQuantifierFreeDetermination.{v} T)

include hdet

/-- Exact type realizations make the qf restriction injective under
semantic determination; selected and repeated object coordinates are included. -/
theorem fullTypeRestriction_injective_of_semanticDetermination
    {m : ℕ} {Γ : Context L m} :
    Function.Injective (QuantifierFreeTheoryTypeSpace.ofFullType :
      TheoryTypeSpace.{0, 0, 0, v} T Γ → QuantifierFreeTheoryTypeSpace.{0, 0, 0, v} T Γ) := by
  intro P Q hPQ
  let M := (TheoryTypeSpace.realizingModel P).toPrestructure
  let N := (TheoryTypeSpace.realizingModel Q).toPrestructure
  let a := TheoryTypeSpace.realizingTuple P
  let b := TheoryTypeSpace.realizingTuple Q
  have hP (θ : ParameterizedFormula L (ParameterFreeNames L) Γ) :
      θ.value M (parameterFreeInterpretation M) a = P.1 θ :=
    congrFun (TheoryTypeSpace.profile_realizingTuple P) θ
  have hQ (θ : ParameterizedFormula L (ParameterFreeNames L) Γ) :
      θ.value N (parameterFreeInterpretation N) b = Q.1 θ :=
    congrFun (TheoryTypeSpace.profile_realizingTuple Q) θ
  apply Subtype.ext
  funext θ
  have hbase (ψ : Formula L θ.formulaDomain) (hψ : ψ.IsQuantifierFree) :
      ψ.realize N (θ.assignment N (parameterFreeInterpretation N) b) =
        ψ.realize M (θ.assignment M (parameterFreeInterpretation M) a) := by
    let coordinate : QuantifierFreeParameterizedFormula L (ParameterFreeNames L) Γ :=
      ⟨⟨θ.formulaArity, θ.formulaDomain, θ.source, ψ⟩, hψ⟩
    have h := congrArg (fun t : QuantifierFreeTheoryTypeSpace.{0, 0, 0, v} T Γ =>
      t.1 coordinate) hPQ
    exact (hQ coordinate.1).trans (h.symm.trans (hP coordinate.1).symm)
  have h := hdet M N (TheoryTypeSpace.realizingModel_models P)
    (TheoryTypeSpace.realizingModel_models Q)
    (θ.assignment M (parameterFreeInterpretation M) a)
    (θ.assignment N (parameterFreeInterpretation N) b) hbase θ.formula
  exact (hP θ).symm.trans (h.symm.trans (hQ θ))

/-- The full and qf compact type spaces coincide topologically when qf
diagrams determine all formula values. -/
def fullTypeQuantifierFreeHomeomorph {m : ℕ} (Γ : Context L m) :
    TheoryTypeSpace.{0, 0, 0, v} T Γ ≃ₜ QuantifierFreeTheoryTypeSpace.{0, 0, 0, v} T Γ := by
  let e := Equiv.ofBijective (QuantifierFreeTheoryTypeSpace.ofFullType :
      TheoryTypeSpace.{0, 0, 0, v} T Γ → QuantifierFreeTheoryTypeSpace.{0, 0, 0, v} T Γ)
    ⟨fullTypeRestriction_injective_of_semanticDetermination hdet,
      QuantifierFreeTheoryTypeSpace.ofFullType_surjective⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := e)
    QuantifierFreeTheoryTypeSpace.continuous_ofFullType

/-- Semantic qf determination implies the actual uniform-approximation
definition of QE, with no separate satisfiability assumption. -/
theorem hasUniformQuantifierElimination_of_semanticDetermination :
    Theory.HasUniformQuantifierElimination.{0, 0, 0, v} T := by
  intro m Γ body ε hε
  by_cases hs : Theory.SatisfiableIn.{0, 0, 0, v} T
  · let E := fullTypeQuantifierFreeHomeomorph hdet Γ
    let θ : ParameterizedFormula L (ParameterFreeNames L) Γ :=
      ⟨m, Γ, fun i => .variable (.ofIndex i), body⟩
    let target : C(QuantifierFreeTheoryTypeSpace.{0, 0, 0, v} T Γ, TruthValue) :=
      ⟨fun q => TheoryTypeSpace.evaluation θ (E.symm q),
        (TheoryTypeSpace.continuous_evaluation θ).comp E.symm.continuous⟩
    obtain ⟨approximation, hclose⟩ :=
      QuantifierFreeTheoryTypeSpace.exists_formula_uniformly_close hs target hε
    refine ⟨approximation.toFormula, approximation.toFormula_isQuantifierFree, ?_⟩
    intro M hM a
    let realization : TheoryRealization.{0, 0, 0, v} T Γ := ⟨M, hM, a⟩
    let P := TheoryTypeSpace.realizedType realization
    have hback : E.symm (QuantifierFreeTheoryTypeSpace.ofFullType P) = P :=
      E.symm_apply_apply P
    have h := hclose (QuantifierFreeTheoryTypeSpace.ofFullType P)
    change |(QuantifierFreeTheoryTypeSpace.formulaEvaluation approximation
        (QuantifierFreeTheoryTypeSpace.ofFullType P) : ℝ) -
      (TheoryTypeSpace.evaluation θ (E.symm (QuantifierFreeTheoryTypeSpace.ofFullType P)) : ℝ)| < ε at h
    rw [hback] at h
    rw [approximation.realize_toFormula M a]
    exact h
  · refine ⟨.constant 0, .constant (Γ := Γ) 0, ?_⟩
    intro M hM a
    exact False.elim (hs ⟨M, hM⟩)

end
end ConditionalKernelsNondividing
