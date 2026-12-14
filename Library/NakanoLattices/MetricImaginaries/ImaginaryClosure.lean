import NakanoLattices.MetricImaginaries.RealAlgebraicClosure
import NakanoLattices.MetricImaginaries.RealCodes
import ConditionalKernelsNondividing.IsomorphismHomogeneity
import ConditionalKernelsNondividing.IsomorphismInvariantExtensions
import ContinuousLogic.Types.AlgebraicElementaryExtension

/-! The real part of imaginary algebraic closure over real parameters. -/

namespace NakanoLattices

open ConditionalKernelsNondividing ContinuousLogic GurarijBanachLattice Nakano.ContinuousLogic
open scoped ENNReal

set_option autoImplicit false
universe v a

variable {K : CompactNakanoRange} {L : LanguageParameters}
  (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
  {M : Structure.{0, 0, 0, v} (nakanoSignature L)}
  (hM : (atomlessCompactRangeTheory L K).Models M.toPrestructure)
  {κ : Cardinal.{v}} (hsat : IsSaturated M.toPrestructure κ)
  (hκ : Cardinal.aleph0 < κ) (hhom : IsStronglyHomogeneous M κ)
  {A : ∀ r, Set (M.Carrier r)} (hA : Cardinal.mk (Σ r, LiftedSubsetNames M A r) < κ)

include hK hM hsat hκ hhom hA

/-- Transport Lemma 11.2 through the Boolean principal-band presentation of
Chapter 3. No assumptions on a chosen presentation are needed here. -/
theorem real_algebraicClosure_eq_definableClosure :
    algebraicClosure M A = definableClosure M A := by
  have hω := Cardinal.aleph0_lt_iff_aleph_one_le.mp hκ
  letI := hsat.completeSpace_carrier hω
  obtain ⟨C, inst, μ, p, hp, _, hfull, _, _, _, ⟨iso⟩⟩ := exists_originalBooleanPresentation hM hK
  letI := inst
  let N := BooleanNakanoSpace.originalBallStructure (m := μ) L hp
  let j := ElementaryEmbedding.ofIsomorphism iso
  have hN : (atomlessCompactRangeTheory L K).Models N.toPrestructure := (j.models_iff _).mp hM
  have hsatN : IsSaturated N.toPrestructure κ := hsat.of_isomorphism iso
  have hhomN : IsStronglyHomogeneous N κ := hhom.of_isomorphism iso
  letI : ∀ r, CompleteSpace (N.Carrier r) := hsatN.completeSpace_carrier hω
  have hsmall : Cardinal.mk (Σ r, LiftedSubsetNames N (j.parameterImage A) r) < κ :=
    (j.cardinal_liftedNames_parameterImage_le A).trans_lt hA
  have he := BooleanNakanoSpace.algebraicClosure_eq_definableClosure hp hK hN hfull
    hsatN hκ hhomN hsmall
  funext r
  apply Set.Subset.antisymm _ (definableClosure_subset_algebraicClosure M A r)
  intro u hu
  apply j.mem_definableClosure_of_map_mem A r u
  rw [← he]
  exact j.map_mem_algebraicClosure A r u hu

open CountableDefinableMetricQuotientFamily

/-- Any simultaneous expansion by completed countable quotients has the
same real algebraic closure over real parameters, including the expansion
containing all admissible pseudometrics. -/
theorem imaginary_algebraicClosure_realBase {ι : Type a}
    (F : Schema (nakanoSignature L) ι) (δ : Distances F M.toPrestructure)
    (h : Approximates F δ) (hδ : IsPseudometric F δ) (r : BallRadius) :
    algebraicClosure (expandStructure F M δ h) (realBase F δ h A) (.inl r) =
      definableClosure M A r :=
  (algebraicClosure_realBase F δ h hδ hsat hhom hκ A hA r).trans
    (congrFun (real_algebraicClosure_eq_definableClosure hK hM hsat hκ hhom hA) r)

end NakanoLattices
