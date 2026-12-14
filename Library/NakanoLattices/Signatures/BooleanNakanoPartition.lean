import NakanoLattices.Signatures.BooleanExponentPartition

/-! The scheduled partition axioms on the original Boolean cut lattice. -/

namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing ContinuousLogic GurarijBanachLattice Set
  Nakano.ContinuousLogic Nakano.ContinuousLogic.NakanoTheory
open scoped BigOperators ENNReal NNRat

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

variable {C : Type*} [BooleanAlgebra C] {cSup : (ℕ → C) → C}
  {hcSup : ∀ a, IsLUB (range a) (cSup a)}
  {m : BooleanSigmaMeasureData C cSup} {p : BooleanNakanoExponent cSup hcSup}

local notation "X" => BooleanNakanoSpace m p
local notation "Θ" => cutModular (m := m) (p := p)
local notation "I" => cutExponentInterval p

variable (L : LanguageParameters) (hL : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)

local notation "P" => (originalBallStructure (m := m) L hL).toPrestructure

section Terms

variable {arity : ℕ} {domain : Context (nakanoSignature L) arity} {n N : BallRadius}

private theorem realize_smul (t : ℚ) (h : t.nnabs * ((n : ℕ) : ℚ≥0) ≤ ((N : ℕ) : ℚ≥0))
    (τ : Term (nakanoSignature L) domain n) (a : Prestructure.Assignment P domain) :
    ((NakanoTerm.smul t n N h τ).realize P a).1 = (t : ℝ) • (τ.realize P a).1 := rfl

private theorem realize_partitionInclusion (h : n ≤ N)
    (τ : Term (nakanoSignature L) domain n) (a : Prestructure.Assignment P domain) :
    ((partitionInclusionTerm h τ).realize P a).1 = (τ.realize P a).1 := rfl

private theorem realize_partitionAdd (u v : Term (nakanoSignature L) domain n) (a : Prestructure.Assignment P domain) :
    ((partitionAddTerm u v).realize P a).1 = (u.realize P a).1 + (v.realize P a).1 := rfl

private theorem realize_partitionInf (u v : Term (nakanoSignature L) domain n) (a : Prestructure.Assignment P domain) :
    ((partitionInfTerm u v).realize P a).1 = (u.realize P a).1 ⊓ (v.realize P a).1 := rfl

private theorem realize_partitionAbs (u : Term (nakanoSignature L) domain n) (a : Prestructure.Assignment P domain) :
    ((partitionAbsTerm u).realize P a).1 = |(u.realize P a).1| := rfl

private theorem realize_partitionSub (u v : Term (nakanoSignature L) domain n) (a : Prestructure.Assignment P domain) :
    ((partitionSubTerm u v).realize P a).1 = (u.realize P a).1 - (v.realize P a).1 := by
  simp [partitionSubTerm, partitionNegTerm, realize_partitionAdd, realize_smul, sub_eq_add_neg]

private theorem realize_partitionIteratedSum (k : ℕ) (u : Fin (k + 1) → Term (nakanoSignature L) domain n)
    (a : Prestructure.Assignment P domain) :
    ((partitionIteratedSumTerm k u).realize P a).1 = ∑ i, ((u i).realize P a).1 := by
  induction k with
  | zero => simp [partitionIteratedSumTerm]
  | succ k ih =>
      rw [partitionIteratedSumTerm]
      change ((partitionIteratedSumTerm k (fun i => u i.castSucc)).realize P a).1 +
        ((partitionInclusionTerm (BanachLatticeTerm.le_sumRadius k n)
          (u (Fin.last (k + 1)))).realize P a).1 = _
      rw [ih, realize_partitionInclusion]
      exact (Fin.sum_univ_castSucc (f := fun i : Fin (k + 2) => ((u i).realize P a).1)).symm

private theorem rawWeightedValue_eq {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    (j : Fin scaleCount) (τ : Term (nakanoSignature L) domain n) (a : Prestructure.Assignment P domain) :
    PartitionDefect.rawWeightedValue L I scales j P τ a =
      WeightedDefect.semanticRaw (WeightedDefect.Window.ofScale I (scales.scale j) (scales.positive j))
        (Θ (τ.realize P a).1).toReal
        (Θ ((scales.scale j : ℝ) • (τ.realize P a).1)).toReal
        (Θ ((((scales.scale j)⁻¹ : ℚ) : ℝ) • (τ.realize P a).1)).toReal := by
  change WeightedDefect.semanticRaw _
    (rawModularValue L P n (τ.realize P a))
    (rawModularValue L P N ((NakanoTerm.smul (scales.scale j) n N
      (scales.forwardBound j) τ).realize P a))
    (rawModularValue L P N ((NakanoTerm.smul (scales.scale j)⁻¹ n N
      (scales.backwardBound j) τ).realize P a)) = _
  rw [originalBallStructure_rawModularValue, originalBallStructure_rawModularValue,
    originalBallStructure_rawModularValue, realize_smul, realize_smul]

end Terms

theorem originalBallStructure_fragmentationPositivityGuardTerm_val (n : BallRadius)
    (a : Prestructure.Assignment P (fragmentationOuterContext (parameters := L) n)) :
    ((fragmentationPositivityGuardTerm L n).realize P a).1 = |(a 0).1| - (a 0).1 := by
  rw [fragmentationPositivityGuardTerm, BanachLatticeTerm.realize_toNakano]
  change ((BanachLatticeTerm.positivityDifference
    (.variable (.ofIndex 0) : Term banachLatticeSignature
      (fragmentationOuterContext (parameters := L) n) n)).realize
    (standardBanachLatticeStructure (E := X)).toPrestructure a).1 = _
  simp

section Assignment

variable {n : BallRadius} {k : ℕ}

private def partitionPieceBall (x : ClosedBall X n) (i : Fin (k + 1)) : ClosedBall X n :=
  ⟨uniformExponentPiece x.1 k i, (norm_uniformExponentPiece_le x.1 k i).trans x.2⟩

private def cutPartitionAssignment (a : Prestructure.Assignment P (partitionOuterContext L n)) :
    Prestructure.Assignment P (partitionTargetContext L n k) :=
  Context.prependSortsAssignment P (partitionPieceContext L n k)
    (partitionPieceBall (k := k) (a 0)) (partitionOuterContext L n) a

private theorem realize_partitionPiece (a : Prestructure.Assignment P (partitionOuterContext L n)) (i : Fin (k + 1)) :
    ((partitionPieceTerm L n k i).realize P (cutPartitionAssignment L hL (k := k) a)).1 =
      uniformExponentPiece (a 0).1 k i := by
  rw [partitionPieceTerm, Term.realize_variable, cutPartitionAssignment]
  exact congrArg Subtype.val (Context.Variable.lookup_inSortsPrepend_prependSortsAssignment
    P (partitionPieceContext L n k) (partitionPieceBall (k := k) (a 0)) (partitionOuterContext L n)
    a (Context.Variable.ofIndex i))

private theorem realize_partitionWhole (a : Prestructure.Assignment P (partitionOuterContext L n)) :
    ((partitionWholeTerm L n k).realize P (cutPartitionAssignment L hL (k := k) a)).1 = (a 0).1 := by
  rw [partitionWholeTerm, Term.realize_variable, cutPartitionAssignment]
  exact congrArg Subtype.val (Context.Variable.lookup_prependSuffix_prependSortsAssignment
    P (partitionPieceContext L n k) (partitionPieceBall (k := k) (a 0)) (partitionOuterContext L n)
    a (Context.Variable.ofIndex 0))

private theorem drop_cutPartitionAssignment (a : Prestructure.Assignment P (partitionOuterContext L n)) :
    Context.dropPrepend P (partitionWitnessSorts L n k) (cutPartitionAssignment L hL (k := k) a) = a :=
  Context.dropPrepend_prependSortsAssignment P (partitionPieceContext L n k)
    (partitionPieceBall (k := k) (a 0)) (partitionOuterContext L n) a

end Assignment

private theorem partitionDecompositionNormTerm_le {n N : BallRadius} {k : ℕ}
    (h : BanachLatticeTerm.sumRadius k n ≤ N) (a : Prestructure.Assignment P (partitionOuterContext L n))
    (j : Fin (Fintype.card (PartitionDecompositionIndex k))) :
    let τ := partitionDecompositionNormTerm L h j
    rawNormValue L P τ.1 (τ.2.realize P (cutPartitionAssignment L hL a)) ≤ ‖|(a 0).1| - (a 0).1‖ := by
  dsimp only
  rw [originalBallStructure_rawNormValue]
  let x : X := (a 0).1
  generalize hj : partitionDecompositionIndexEquivFin k j = index
  rcases index with (_ | (⟨i, kind⟩ | pair))
  · unfold partitionDecompositionNormTerm
    rw [hj]
    dsimp only
    simp only [partitionReconstructionDifferenceTerm, realize_partitionSub, realize_partitionIteratedSum,
      realize_partitionInclusion, realize_partitionWhole, realize_partitionPiece, sum_uniformExponentPiece_eq_abs]
    rw [← norm_neg, neg_sub]
  · let whole := partitionWholeTerm L n k
    let piece := partitionPieceTerm L n k i
    let target := cutPartitionAssignment L hL (k := k) a
    let y := uniformExponentPiece x k i
    fin_cases kind <;> unfold partitionDecompositionNormTerm <;> rw [hj]
    · change ‖((partitionPositivityDifferenceTerm whole).realize P target).1‖ ≤ _
      simp [whole, target, partitionPositivityDifferenceTerm, realize_partitionSub,
        realize_partitionAbs, realize_partitionWhole]
    · change ‖((partitionPositivityDifferenceTerm piece).realize P target).1‖ ≤ _
      simp only [piece, target, partitionPositivityDifferenceTerm, realize_partitionSub,
        realize_partitionAbs, realize_partitionPiece]
      change ‖|y| - y‖ ≤ ‖|x| - x‖
      rw [abs_of_nonneg (uniformExponentPiece_nonneg x k i), sub_self, norm_zero]
      exact norm_nonneg _
    · change ‖((partitionComponentOrderDifferenceTerm piece whole).realize P target).1‖ ≤ _
      simp only [piece, whole, target, partitionComponentOrderDifferenceTerm, realize_partitionSub,
        realize_partitionInf, realize_partitionInclusion, realize_partitionWhole, realize_partitionPiece]
      have hle : y ≤ |x| := exponentPiece_le_abs x _ _
      have hmeet := norm_inf_sub_inf_le_norm |x| x y
      rwa [inf_eq_right.mpr hle, inf_comm x y] at hmeet
    · change ‖((partitionComponentDisjointnessTerm piece whole).realize P target).1‖ ≤ _
      simp only [piece, whole, target, partitionComponentDisjointnessTerm, realize_partitionSub,
        realize_partitionInf, realize_partitionInclusion, realize_partitionWhole, realize_partitionPiece]
      have hmeet := norm_inf_sub_inf_le_norm (x - y) (|x| - y) y
      have hzero : (|x| - y) ⊓ y = 0 := by
        rw [inf_comm]
        exact exponentPiece_inf_sub_abs_eq_zero x _ _
      rwa [hzero, sub_zero, sub_sub_sub_cancel_right, inf_comm (x - y) y, ← norm_neg (x - |x|), neg_sub] at hmeet
  · unfold partitionDecompositionNormTerm
    rw [hj]
    dsimp only
    simp only [realize_partitionInf, realize_partitionPiece]
    have hd := uniformExponentPiece_pairwise_disjoint x k pair.2.ne
    change |uniformExponentPiece x k pair.1.1| ⊓ |uniformExponentPiece x k pair.1.2| = 0 at hd
    rw [abs_of_nonneg (uniformExponentPiece_nonneg x k pair.1.1),
      abs_of_nonneg (uniformExponentPiece_nonneg x k pair.1.2)] at hd
    rw [hd, norm_zero]
    exact norm_nonneg _

private theorem rawPartitionTargetValue_le {n N : BallRadius} {scaleCount : ℕ}
    (scales : PartitionDefect.ScaleFamily n N scaleCount) (ε : PositiveRational)
    (h : BanachLatticeTerm.sumRadius (partitionPieceTail L I scales ε) n ≤ N)
    (a : Prestructure.Assignment P (partitionOuterContext L n)) :
    rawPartitionTargetValue L I scales h ε P (cutPartitionAssignment L hL a) ≤
      (Fintype.card (PartitionDecompositionIndex (partitionPieceTail L I scales ε)) : ℝ) *
        ‖|(a 0).1| - (a 0).1‖ := by
  unfold rawPartitionTargetValue
  rw [max_eq_right, add_zero]
  · unfold rawPartitionDecompositionValue
    exact (Finset.sum_le_sum fun j _ => partitionDecompositionNormTerm_le L hL h a j).trans_eq (by simp)
  · apply sub_nonpos.mpr
    unfold rawExactPartitionDefectValue
    apply Finset.sup'_le
    intro j _
    simp only [rawWeightedValue_eq, realize_partitionPiece]
    exact sum_weightedDefect_uniformExponentPiece_le L hL scales ε (a 0) j

/-- The original Boolean many-ball structure satisfies the scheduled
partition theory with the manuscript's common tolerance and piece count. -/
theorem originalBallStructure_models_partitionTheory :
    Theory.Models (partitionTheory L I (standardPartitionGuardSchedule L I)) P := by
  rintro _ ⟨⟨n, N, scaleCount, scales, ε, ρ, h⟩, rfl⟩
  rw [PartitionAxiom.condition_satisfiedBy_iff]
  intro a hguard
  simp only [standardPartitionGuardSchedule, originalBallStructure_rawNormValue,
    originalBallStructure_fragmentationPositivityGuardTerm_val] at hguard
  let target := cutPartitionAssignment L hL (k := partitionPieceTail L I scales ε) a
  have htarget : rawPartitionTargetValue L I scales h ε P target ≤ (ρ.value : ℝ) := by
    apply le_of_lt
    calc
      _ ≤ (Fintype.card (PartitionDecompositionIndex (partitionPieceTail L I scales ε)) : ℝ) *
          ‖|(a 0).1| - (a 0).1‖ := rawPartitionTargetValue_le L hL scales ε h a
      _ < _ * ((standardPartitionGuardRadius L I scales ε ρ).value : ℝ) :=
        mul_lt_mul_of_pos_left hguard (by exact_mod_cast
          partitionDecompositionIndex_card_pos (partitionPieceTail L I scales ε))
      _ = (ρ.value : ℝ) := card_mul_standardPartitionGuardRadius L I scales ε ρ
  unfold partitionResidualFormula
  have hle := Formula.iInfList_realize_le
    (partitionWitnessSorts L n (partitionPieceTail L I scales ε))
    (partitionOuterContext L n)
    (Formula.rawExcess (Connective.rawSumBound (partitionTargetBounds L I scales h ε))
      ρ.value (partitionTargetFormula L I scales h ε)) P target
  rw [show Context.dropPrepend P _ target = a from drop_cutPartitionAssignment L hL a] at hle
  have hexcess :
      (Formula.rawExcess (Connective.rawSumBound (partitionTargetBounds L I scales h ε))
        ρ.value (partitionTargetFormula L I scales h ε)).realize P target = trueValue := by
    rw [Formula.realize_rawExcess, Connective.rawExcess_eq_trueValue_iff]
    simp only [Matrix.cons_val_zero]
    rw [partitionTargetFormula_scaledValue]
    exact htarget
  exact le_antisymm (hle.trans_eq hexcess) bot_le

end
end NakanoLattices.BooleanNakanoSpace
