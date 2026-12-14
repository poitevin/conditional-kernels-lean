import ConditionalKernelsNondividing.FairBitFlip
import ConditionalKernelsNondividing.FreshCopy
import ConditionalKernelsNondividing.ParameterBand
import ConditionalKernelsNondividing.ScheduledQuantifierElimination

/-! The same example in the disjoint complement of a nonzero named base:
all supported parts vanish, coordinate residual empty types agree, and the
joint residual empty types differ. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter GurarijBanachLattice MeasureTheory Nakano.Analysis
  Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section

variable (parameters : LanguageParameters) (K : WeightedDefect.ExponentInterval)
  (hbound : (2 : ℝ≥0∞) ^ K.upper ≤ (parameters.k₀ : ℝ≥0∞))

local notation "P" => fairBitIntervalExponent K
local notation "V" => fairBitIntervalMeasure
local notation "M" => Structure.toPrestructure (fairBitIntervalStructure parameters K hbound)

abbrev fairBitResidualStructure :=
  standardNakanoStructure parameters (doubledExponent (P)) (doubledMeasure (V)) hbound

local notation "N" => Structure.toPrestructure (fairBitResidualStructure parameters K hbound)

abbrev fairBitResidualLeft : Embedding (M) (N) :=
  splitNakanoEmbedding (p := P) (μ := V) hbound univ MeasurableSet.univ

abbrev fairBitResidualRight : Embedding (M) (N) :=
  splitNakanoEmbedding (p := P) (μ := V) hbound ∅ MeasurableSet.empty

theorem fairBitResidualStructure_models : Theory.Models (Axioms2.theory parameters K) (N) :=
  doubled_standard_models (p := P) (μ := V) (parameters := parameters) (interval := K)
    (show parameters.Compatible (P) from hbound) fairBitIntervalMeasure_atomless ⟨le_rfl, le_rfl⟩
    (fairBitIntervalExponent_hasEssentialRange K)

def fairBitResidualRightElementary : ElementaryEmbedding (M) (N) :=
  ⟨fairBitResidualRight parameters K hbound,
    scheduled_embedding_isElementary (fairBitIntervalStructure_models parameters K hbound)
      (fairBitResidualStructure_models parameters K hbound) hbound _⟩

def fairBitResidualBaseName :
    ClosedBall ((doubledExponent (P)).Space (doubledMeasure (V))) (1 : BallRadius) :=
  fairBitResidualLeft parameters K hbound (1 : BallRadius)
    ⟨fairBitAnchor volume (P), by rw [norm_fairBitAnchor]; norm_num⟩

def fairBitResidualBase : Set ((doubledExponent (P)).Space (doubledMeasure (V))) :=
  {(fairBitResidualBaseName parameters K hbound).1}

theorem norm_fairBitResidualBaseName : ‖(fairBitResidualBaseName parameters K hbound).1‖ = 1 := by
  change ‖splitNakanoIsometry (p := P) (μ := V) univ MeasurableSet.univ
    (fairBitAnchor volume (P))‖ = 1
  rw [LatticeLinearIsometry.norm_map, norm_fairBitAnchor]

theorem fairBitResidual_projection (f : (P).Space (V)) :
    parameterBandPart (fairBitResidualBase parameters K hbound)
        (splitNakanoIsometry ∅ MeasurableSet.empty f) = 0 ∧
      parameterBandResidual (fairBitResidualBase parameters K hbound)
        (splitNakanoIsometry ∅ MeasurableSet.empty f) =
          splitNakanoIsometry ∅ MeasurableSet.empty f := by
  have hz : (0 : (doubledExponent (P)).Space (doubledMeasure (V))) ∈
      latticeDisjointComplement (latticeDisjointComplement (fairBitResidualBase parameters K hbound)) :=
    fun _ _ => LatticeDisjoint.zero_left _
  have hf : splitNakanoIsometry ∅ MeasurableSet.empty f ∈
      latticeDisjointComplement (fairBitResidualBase parameters K hbound) := by
    intro z hz
    change z = (fairBitResidualBaseName parameters K hbound).1 at hz
    subst z
    exact (splitNakanoIsometry_univ_disjoint_empty (fairBitAnchor volume (P)) f).symm
  simpa only [zero_add] using parameterBand_parts_of_add hz hf

def fairBitResidualDiagonal :
    (N).Assignment (fun _ : Fin 2 => (1 : BallRadius)) :=
  (fairBitResidualRight parameters K hbound).mapAssignment (diagonalBitNames volume (P))

def fairBitResidualOpposite :
    (N).Assignment (fun _ : Fin 2 => (1 : BallRadius)) :=
  (fairBitResidualRight parameters K hbound).mapAssignment (oppositeBitNames volume (P))

theorem fairBitResidual_supported_and_residual (i : Fin 2) :
    parameterBandPart (fairBitResidualBase parameters K hbound)
        (fairBitResidualDiagonal parameters K hbound i).1 = 0 ∧
      parameterBandPart (fairBitResidualBase parameters K hbound)
        (fairBitResidualOpposite parameters K hbound i).1 = 0 ∧
      parameterBandResidual (fairBitResidualBase parameters K hbound)
        (fairBitResidualDiagonal parameters K hbound i).1 =
          (fairBitResidualDiagonal parameters K hbound i).1 ∧
      parameterBandResidual (fairBitResidualBase parameters K hbound)
        (fairBitResidualOpposite parameters K hbound i).1 =
          (fairBitResidualOpposite parameters K hbound i).1 := by
  have hd := fairBitResidual_projection parameters K hbound (diagonalBitNames volume (P) i).1
  have ho := fairBitResidual_projection parameters K hbound (oppositeBitNames volume (P) i).1
  exact ⟨hd.1, ho.1, hd.2, ho.2⟩

theorem fairBitResidual_coordinate_profiles_eq (i : Fin 2) :
    realizedCompleteTypeProfile (N) (parameterFreeInterpretation (N))
        (fun _ : Fin 1 => fairBitResidualDiagonal parameters K hbound i) =
      realizedCompleteTypeProfile (N) (parameterFreeInterpretation (N))
        (fun _ : Fin 1 => fairBitResidualOpposite parameters K hbound i) := by
  have hs : realizedCompleteTypeProfile (M) (parameterFreeInterpretation (M))
      (fun _ : Fin 1 => diagonalBitNames volume (P) i) =
      realizedCompleteTypeProfile (M) (parameterFreeInterpretation (M))
        (fun _ : Fin 1 => oppositeBitNames volume (P) i) := by
    fin_cases i
    · rfl
    · exact fairBitCoordinates_parameterFreeProfile_eq volume (unitIntervalExponent K) hbound
  exact (parameterFreeProfile_mapAssignment (fairBitResidualRightElementary parameters K hbound)
    (fun _ : Fin 1 => diagonalBitNames volume (P) i)).trans
      (hs.trans (parameterFreeProfile_mapAssignment
        (fairBitResidualRightElementary parameters K hbound)
        (fun _ : Fin 1 => oppositeBitNames volume (P) i)).symm)

theorem fairBitResidual_joint_profiles_ne :
    realizedCompleteTypeProfile (N) (parameterFreeInterpretation (N))
        (fairBitResidualDiagonal parameters K hbound) ≠
      realizedCompleteTypeProfile (N) (parameterFreeInterpretation (N))
        (fairBitResidualOpposite parameters K hbound) := by
  intro h
  have hd := parameterFreeProfile_mapAssignment
    (fairBitResidualRightElementary parameters K hbound) (diagonalBitNames volume (P))
  have ho := parameterFreeProfile_mapAssignment
    (fairBitResidualRightElementary parameters K hbound) (oppositeBitNames volume (P))
  exact fairBitNames_completeTypeProfile_ne volume (P) hbound (parameterFreeInterpretation (M))
    (hd.symm.trans (h.trans ho))

end
end ConditionalKernelsNondividing
