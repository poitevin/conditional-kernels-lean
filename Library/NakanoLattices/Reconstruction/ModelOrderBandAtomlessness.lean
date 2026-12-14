import Axioms2.ModelFragmentationWitnesses
import NakanoLattices.Reconstruction.ModelPrincipalBand

/-! The half-weight splitting test on the original Boolean band algebras. -/

namespace NakanoLattices

open Axioms2 ContinuousLogic GurarijBanachLattice
open Nakano.ContinuousLogic Nakano.ContinuousLogic.NakanoTheory BanachLatticeTheory

noncomputable section

universe v

variable {L : LanguageParameters} {I : WeightedDefect.ExponentInterval}
  {M : Structure.{0, 0, 0, v} (nakanoSignature L)}
  (hM : Theory.Models (reconstructionTheory L I) M.toPrestructure)
  [∀ n, CompleteSpace (M.Carrier n)]

local notation "E" => ClosedBallModel.CompletedSeparatedDirectedPoint (modelReduct hM)

local instance fragmentationAmbientBanachLattice : RealBanachLattice E where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

local instance fragmentationAmbientOrder : ConditionallyCompleteLattice E :=
  modelConditionallyCompleteLattice hM

variable (hfrag : Theory.Models (fragmentationTheory L standardFragmentationGuardSchedule)
  M.toPrestructure)
  (u : ClosedBallModel.CompletedSeparatedDirectedPoint (modelReduct hM)) (hu : 0 ≤ u)

set_option quotPrecheck false

local notation "U" => (principalBandSublattice u hu).Space
local notation "unit" => principalBandUnit u hu

local instance fragmentationBandBanachLattice : RealBanachLattice U :=
  (principalBandSublattice u hu).spaceRealBanachLattice

local instance fragmentationBandOrder : ConditionallyCompleteLattice U :=
  conditionallyCompleteLatticeOfDisjointSequences
    (principalBand_disjointSequences_normNull (model_disjointSequences_normNull hM) hu)

set_option maxHeartbeats 800000

include hfrag

/-- The original order-defined indicator of any nonzero band can be split
into two nonzero indicators using the half-weight fragmentation witnesses. -/
theorem modelOrderBand_exists_nonzero_partition_of_fragmentation (A : BandEvents U)
    (hA : letI := modelOrderBandAlgebra hM u hu; A ≠ ⊥) :
    letI := modelOrderBandAlgebra hM u hu
    ∃ a : Fin 2 → BandEvents U, Pairwise (fun i j => Disjoint (a i) (a j)) ∧
      (⨆ i, a i) = A ∧ ∀ i, a i ≠ ⊥ := by
  letI := modelOrderBandAlgebra hM u hu
  let χ := modelOrderBandIndicator hM u hu
  let x := χ A
  have hx : 0 ≤ x := (A.positiveProjection_spec (x := unit) (by exact hu)).2.1
  have hxne : x.1 ≠ 0 := fun h => hA
    ((BandEvents.positiveProjection_eq_zero_iff (u := unit) (by exact hu)
      (modelBandUnit_weak hM u hu) A).mp (Subtype.ext h))
  let mass := modelModular hM x.1
  have hmass : 0 < mass := lt_of_le_of_ne (modelModular_nonneg hM _)
    (fun h => hxne ((modelModular_eq_zero_iff hM _).mp h.symm))
  obtain ⟨δ, hδ, hsmall⟩ := Metric.continuousAt_iff.mp
    ((continuous_modelModular hM).continuousAt (x := (0 : E))) (mass / 4) (by positivity)
  let η := min (δ / 56) (mass / 4)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨e, he, hclip, hcomp, hbalance⟩ :=
    model_exists_balanced_fragments_of_fragmentation hM hfrag x.1 hx hmass hη
  let valid (a : Fin 2 → BandEvents U) :=
    Pairwise (fun i j => Disjoint (a i) (a j)) ∧ (⨆ i, a i) = A
  obtain ⟨a, ha, hcorr⟩ := principalBand_correction_of_ambient hu x hx χ valid
    (by
      intro y d hsum hclip' hcomp'
      obtain ⟨a, hd, hcover, hclose⟩ := BandEvents.exists_indicator_partition_of_decomposition
        (by decide : 0 < 2) (u := unit) (by exact hu) A y hsum hclip' hcomp'
      exact ⟨a, ⟨hd, hcover⟩, hclose⟩) e he hclip hcomp
  refine ⟨a, ha.1, ha.2, fun i hzero => ?_⟩
  have hind : (χ (a i)).1 = 0 := by
    change ((a i).positiveProjection unit).1 = 0
    rw [hzero, show (⊥ : BandEvents U).positiveProjection unit = 0 from
      BandEvents.positiveProjection_zeroBand (by exact hu)]
    rfl
  have hnorm := (hcorr i).1
  rw [hind, sub_zero] at hnorm
  have hdist : dist (e i) (0 : E) < δ := by
    have hηδ : η ≤ δ / 56 := min_le_left _ _
    rw [dist_zero_right]
    norm_num at hnorm
    linarith
  have hsmall' := hsmall hdist
  rw [Real.dist_eq, modelModular_zero hM, sub_zero,
    abs_of_nonneg (modelModular_nonneg hM _)] at hsmall'
  have hlower := (abs_lt.mp (hbalance i)).1
  have hηmass : η ≤ mass / 4 := min_le_right _ _
  change -η < modelModular hM (e i) - mass / 2 at hlower
  linarith

/-- Every nonzero event in each original principal-band algebra has a nonzero
proper subevent when the model satisfies the splitting sentences. -/
theorem modelOrderBand_exists_nonzero_proper_of_fragmentation (A : BandEvents U)
    (hA : letI := modelOrderBandAlgebra hM u hu; A ≠ ⊥) :
    letI := modelOrderBandAlgebra hM u hu
    ∃ B : BandEvents U, ⊥ < B ∧ B < A := by
  letI := modelOrderBandAlgebra hM u hu
  obtain ⟨a, hd, hcover, hne⟩ :=
    modelOrderBand_exists_nonzero_partition_of_fragmentation hM hfrag u hu A hA
  have hle (i : Fin 2) : a i ≤ A := hcover ▸ le_iSup a i
  refine ⟨a 0, bot_lt_iff_ne_bot.mpr (hne 0), lt_of_le_of_ne (hle 0) fun h => ?_⟩
  have hdis := hd (show (0 : Fin 2) ≠ 1 by decide)
  exact hne 1 (disjoint_self.mp (hdis.mono_left ((hle 1).trans h.ge)))

end
end NakanoLattices
