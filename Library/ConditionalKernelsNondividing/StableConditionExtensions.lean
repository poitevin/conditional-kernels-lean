import ConditionalKernelsNondividing.StableMorleyNondividing
import ConditionalKernelsNondividing.ElementaryTypeExtensions

/-! Nondividing conditions have invariant extensions over bases admitting invariant parameter types. -/

namespace ContinuousLogic.CompleteTypeSpace

open Set

noncomputable section

universe u v w x

variable {L : Signature.{u, v, w}} {U : Structure.{u, v, w, x} L}
  {κ : Cardinal.{max u v w x}} {n : ℕ} {Γ : Context L n}

private theorem uniform_positive_gap (C : Set (OverModel U.toPrestructure Γ)) (hC : IsClosed C)
    (φ : ParameterizedFormula L U.Carrier Γ)
    (hnone : ¬ ∃ q ∈ C, q.1 φ = trueValue) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q ∈ C, ε ≤ (q.1 φ : ℝ) := by
  let evaluate (q : OverModel U.toPrestructure Γ) := q.1 φ
  have hc : Continuous evaluate := continuous_evaluation φ
  have hclosed : IsClosed (evaluate '' C) := (hC.isCompact.image hc).isClosed
  have hnot : trueValue ∉ evaluate '' C := hnone
  have hnotapprox : ¬ ∀ ε : ℝ, 0 < ε → ∃ q ∈ C, dist trueValue (evaluate q) < ε := by
    intro h
    have hmem : trueValue ∈ closure (evaluate '' C) := Metric.mem_closure_iff.mpr fun ε hε => by
      obtain ⟨q, hq, hv⟩ := h ε hε
      exact ⟨evaluate q, ⟨q, hq, rfl⟩, hv⟩
    rw [hclosed.closure_eq] at hmem
    exact hnot hmem
  push Not at hnotapprox
  obtain ⟨ε, hε, hgap⟩ := hnotapprox
  refine ⟨ε, hε, fun q hq => ?_⟩
  have h := hgap q hq
  change ε ≤ |0 - (q.1 φ : ℝ)| at h
  simpa only [zero_sub, abs_neg, abs_of_nonneg (q.1 φ).property.1] using h

variable {A : ∀ s, Set (U.Carrier s)}

local notation "base" => liftedSubsetParameter U A

/-- In a stable saturated homogeneous model, a nondividing zero condition has a global
base-invariant extension whenever finite parameter-tuple types have such extensions. -/
theorem exists_invariant_zeroExtension_of_hasInvariantExtensions
    (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
    (hcountable : Cardinal.aleph0 < κ)
    (hA : Cardinal.mk (Σ s, LiftedSubsetNames U A s) < κ)
    (hstable : HasStableFormulas U.toPrestructure) (hexists : HasInvariantExtensions U A)
    (θ : FormulaSchema Γ) (b : U.toPrestructure.Assignment θ.domain)
    (hnd : (FormulaSchema.liftedFormula.{u, v, w, x} θ).ValueDoesNotDivideOver base
      (liftedTupleParameters b) trueValue) :
    ∃ q : OverModel U.toPrestructure Γ, IsInvariantOver base q ∧ θ.sectionValue q b = trueValue := by
  by_contra hnone
  let C : Set (OverModel U.toPrestructure Γ) := {q | IsInvariantOver base q}
  obtain ⟨ε, hε, hgap⟩ := uniform_positive_gap C (isClosed_setOf_isInvariantOver base)
    (θ.formula.reindexParameters (fun _ v => v.lookup b)) hnone
  obtain ⟨r, hr, hrb⟩ := hexists θ.arity θ.domain b
  have hrdef := hasDefinableFormulaSections_of_invariant_of_stable hstable hsat hhom hcountable.le hA hr
  have hhigh (a : U.toPrestructure.Assignment Γ) : ε ≤ (θ.transpose.sectionValue r a : ℝ) := by
    obtain ⟨p, hp, hpa⟩ := hexists n Γ a
    have hpdef := hasDefinableFormulaSections_of_invariant_of_stable hstable hsat hhom hcountable.le hA hp
    have hcomm := θ.commute_sectionDefinitions (hstable n Γ θ) p r hpdef hrdef
    have hleft := congrArg (θ.transpose.sectionDefinition r hrdef).toContinuousMap hpa
    have hright := congrArg (θ.sectionDefinition p hpdef).toContinuousMap hrb
    have hvalues := hleft.symm.trans (hcomm.trans hright)
    have hcommValues : θ.transpose.sectionValue r a = θ.sectionValue p b := by
      exact ((θ.transpose.sectionDefinition r hrdef).toContinuousMap_realizedType a).symm.trans
        (hvalues.trans ((θ.sectionDefinition p hpdef).toContinuousMap_realizedType b))
    rw [hcommValues]
    exact hgap p hp
  have hrtype := hrdef.isTypeInvariantOver
  obtain ⟨sequence, hzero, hseq, _⟩ := hrtype.exists_indiscernible_isMorleySequenceOver_startingWith
    hsat hcountable.le hA b hrb.symm
  have htranspose : IsStableRelation (fun (d : U.toPrestructure.Assignment θ.domain)
      (a : U.toPrestructure.Assignment Γ) => θ.formula.value U.toPrestructure (fun _ v => v.lookup d) a) := by
    have heq : (fun (d : U.toPrestructure.Assignment θ.domain) (a : U.toPrestructure.Assignment Γ) =>
        θ.transpose.formula.value U.toPrestructure (fun _ v => v.lookup a) d) =
        (fun (d : U.toPrestructure.Assignment θ.domain) (a : U.toPrestructure.Assignment Γ) =>
          θ.formula.value U.toPrestructure (fun _ v => v.lookup d) a) := by
      funext d a
      exact θ.value_transpose a d
    exact Eq.mp (congrArg IsStableRelation heq) (hstable θ.arity θ.domain θ.transpose)
  apply θ.not_valueDoesNotDivideOver_of_morley_gap hsat hhom hcountable base hA hrtype hseq hε hhigh htranspose
  simpa only [hzero] using hnd

end

end ContinuousLogic.CompleteTypeSpace
