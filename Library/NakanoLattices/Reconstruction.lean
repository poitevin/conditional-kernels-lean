import Axioms2.Theory
import NakanoLattices.Reconstruction.ModelModularBalls
import NakanoLattices.Reconstruction.ModelOrderProduct
import NakanoLattices.Signatures.BooleanNakanoGuards
import NakanoLattices.Signatures.BooleanNakanoPartition
import NakanoLattices.Signatures.OriginalBallEmbeddings

/-! Chapter 3's enclosing-interval reconstruction on localizable measure algebras. -/

namespace NakanoLattices

open Axioms2 ConditionalKernelsNondividing ContinuousLogic GurarijBanachLattice MeasureTheory
  Nakano.ContinuousLogic Nakano.ContinuousLogic.NakanoTheory
  Nakano.ContinuousLogic.BanachLatticeTheory Set
open scoped ENNReal

noncomputable section

universe v

set_option autoImplicit false
set_option quotPrecheck false

theorem intervalRange_lower (I : WeightedDefect.ExponentInterval) : (intervalRange I).lower = I.lower :=
  (intervalRange I).isLeast_lower.unique ⟨⟨le_rfl, I.lower_le_upper⟩, fun _ hx => hx.1⟩

theorem intervalRange_upper (I : WeightedDefect.ExponentInterval) : (intervalRange I).upper = I.upper :=
  (intervalRange I).isGreatest_upper.unique ⟨⟨I.lower_le_upper, le_rfl⟩, fun _ hx => hx.2⟩

attribute [local instance] modelOrderProductBandAlgebra

section ModelOrderProduct

variable {I : WeightedDefect.ExponentInterval} {L : LanguageParameters}
  {P : Structure.{0, 0, 0, v} (nakanoSignature L)} [∀ r, CompleteSpace (P.Carrier r)]
  (hR : (reconstructionTheory L I).Models P.toPrestructure)

local notation "E" => ClosedBallModel.CompletedSeparatedDirectedPoint (modelReduct hR)

local instance reconstructedRealBanachLattice : RealBanachLattice E where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

set_option maxHeartbeats 700000 in
/-- The product of the original band algebras carries the entire reconstructed
many-ball structure, with the actual modular and all sort radii. -/
def reconstructedProductIsomorphism (cover : PrincipalBandCover E)
    (hL : (2 : ℝ≥0∞) ^ I.upper ≤ L.k₀) :
    Isomorphism (modelReconstructedModularStructure hR).toPrestructure
      (BooleanNakanoSpace.originalBallStructure (m := modelOrderProductMeasure hR cover)
        (p := modelOrderProductBoundedExponent hR cover) L hL).toPrestructure := by
  let J := modelOrderProductCutLatticeIsometry hR cover
  have hmod (x : E) : BooleanNakanoSpace.cutModular (J x) = ENNReal.ofReal (modelModular hR x) :=
    modelOrderProductCutLatticeIsometry_modular hR cover x
  let e := modularBallEmbedding (fun x => ENNReal.ofReal (modelModular hR x))
    BooleanNakanoSpace.cutModular
    (modelModular_reconstructedBall_bound hR)
    (BooleanNakanoSpace.cutModular_toReal_le_modularBound L hL)
    (modelModular_reconstructedBall_diff hR)
    (BooleanNakanoSpace.abs_cutModular_toReal_sub_le_on_ball L hL) J hmod
  refine ⟨e, fun (r : BallRadius) => ⟨?_, ?_⟩⟩
  · intro x y heq
    exact Subtype.ext (J.toLinearIsometry.injective (congrArg Subtype.val heq))
  · intro y
    obtain ⟨x, hy⟩ := modelOrderProductCutLatticeIsometry_surjective hR cover y.1
    have hnorm : ‖x‖ ≤ (r : ℕ) := calc
      _ = ‖J x‖ := (J.toLinearIsometry.norm_map x).symm
      _ ≤ _ := by rw [show J x = y.1 from hy]; exact y.2
    exact ⟨⟨x, hnorm⟩, Subtype.ext hy⟩

end ModelOrderProduct

/-- The five reconstruction families hold on the original cut balls. -/
theorem BooleanNakanoSpace.originalBallStructure_models_reconstructionTheory
    {C : Type v} [BooleanAlgebra C] {join : (ℕ → C) → C}
    {hj : ∀ f, IsLUB (range f) (join f)} {m : BooleanSigmaMeasureData C join}
    {p : BooleanNakanoExponent join hj} (L : LanguageParameters)
    (hL : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀) :
    (reconstructionTheory L (cutExponentInterval p)).Models
      (originalBallStructure (m := m) L hL).toPrestructure :=
  models_reconstructionTheory_iff.mpr
    ⟨originalBallStructure_models_orliczCore L hL,
     originalBallStructure_models_logConvexityTheory L hL,
     originalBallStructure_models_partitionTheory L hL⟩

/-- A localizable Boolean measure algebra and a cut exponent bounded by the
given interval. The endpoints are bounds, with no requirement of exact range. -/
def HasBooleanNakanoPresentation (L : LanguageParameters) (I : WeightedDefect.ExponentInterval)
    (M : Structure.{0, 0, 0, v} (nakanoSignature L)) : Prop :=
  ∃ (C : Type v) (inst : CompleteBooleanAlgebra C),
    letI := inst
    ∃ (join : (ℕ → C) → C) (hj : ∀ f, IsLUB (range f) (join f))
      (m : BooleanSigmaMeasureData C join) (p : BooleanNakanoExponent join hj)
      (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀),
      BooleanNakanoSpace.cutExponentInterval p = I ∧
      (∀ a : C, a ≠ ⊥ → ∃ b, b ≤ a ∧ b ≠ ⊥ ∧ m.mass b < ∞) ∧
      Nonempty (Isomorphism M.toPrestructure
        (BooleanNakanoSpace.originalBallStructure (m := m) L hp).toPrestructure)

/-- Reconstruction for an enclosing interval on the original Boolean algebras
of a maximal disjoint family of principal bands (thm:axiom-interval-reconstruction). -/
theorem models_reconstructionTheory_iff_hasBooleanNakanoPresentation
    {L : LanguageParameters} {I : WeightedDefect.ExponentInterval}
    (hL : (2 : ℝ≥0∞) ^ I.upper ≤ (L.k₀ : ℝ≥0∞))
    (M : Structure.{0, 0, 0, v} (nakanoSignature L)) [∀ n, CompleteSpace (M.Carrier n)] :
    Theory.Models (reconstructionTheory L I) M.toPrestructure ↔ HasBooleanNakanoPresentation L I M := by
  constructor
  · intro hM
    let cover := maximalPrincipalBandCover (modelReduct hM).CompletedSeparatedDirectedPoint
    exact ⟨(∀ i, modelOrderProductEvent hM cover i), inferInstance, _, _,
      modelOrderProductMeasure hM cover, modelOrderProductBoundedExponent hM cover,
      hL, rfl, modelOrderProductMeasure_semifinite hM cover,
      ⟨(reconstructedProductIsomorphism hM cover hL).comp (modelReconstructedModularIsomorphism hM)⟩⟩
  · rintro ⟨C, inst, join, hj, m, p, hp, rfl, _, ⟨iso⟩⟩
    exact ((ElementaryEmbedding.ofIsomorphism iso).models_iff _).mpr
      (BooleanNakanoSpace.originalBallStructure_models_reconstructionTheory L hp)

end
end NakanoLattices
