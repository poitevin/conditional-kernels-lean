import Axioms2.OrderContinuityModel
import NakanoLattices.Signatures.ManyBall

/-! The original model and the modular balls of its norm reconstruction. -/

namespace NakanoLattices

open Axioms2 ContinuousLogic GurarijBanachLattice
  Nakano.ContinuousLogic Nakano.ContinuousLogic.NakanoTheory BanachLatticeTheory
open scoped ENNReal NNReal

noncomputable section

universe v

set_option quotPrecheck false
set_option maxHeartbeats 600000

variable {L : LanguageParameters} {I : WeightedDefect.ExponentInterval}
  {M : Structure.{0, 0, 0, v} (nakanoSignature L)}
  (hM : Theory.Models (reconstructionTheory L I) M.toPrestructure)
  [hcomplete : ∀ n, CompleteSpace (M.Carrier n)]

local notation "A" => modelReduct hM
local notation "X" => ClosedBallModel.CompletedSeparatedDirectedPoint (modelReduct hM)

private def reconstructedBallIso :
    Isomorphism (A).model.toPrestructure (standardBanachLatticeStructure (E := X)).toPrestructure := by
  letI : ∀ n, CompleteSpace ((A).model.Carrier n) := hcomplete
  exact (A).reconstructionIsomorphism

private theorem modelModular_reconstructedBall (n : BallRadius) (a : M.Carrier n) :
    modelModular hM (reconstructedBallIso hM n a).1 = rawModularValue L M.toPrestructure n a :=
  modelModular_ball hM n a

/-- The raw modular on a reconstructed ball has the bound of the original predicate. -/
theorem modelModular_reconstructedBall_bound (n : BallRadius) (x : ClosedBall X n) :
    (ENNReal.ofReal (modelModular hM x.1)).toReal ≤ modularBound L n := by
  obtain ⟨a, rfl⟩ := ((reconstructedBallIso hM).bijective n).surjective x
  rw [ENNReal.toReal_ofReal (modelModular_nonneg hM _), modelModular_reconstructedBall,
    rawModularValue]
  exact mul_le_of_le_one_right (by positivity) (M.predicateInterpretation (.modular n) (fun _ => a)).2.2

/-- The Lipschitz bound on a reconstructed ball is inherited from the same original sort. -/
theorem modelModular_reconstructedBall_diff (n : BallRadius) (x y : ClosedBall X n) :
    |(ENNReal.ofReal (modelModular hM x.1)).toReal -
      (ENNReal.ofReal (modelModular hM y.1)).toReal| ≤
      ((modularBound L (n + n) : ℝ) / (n : ℕ)) * ‖x.1 - y.1‖ := by
  obtain ⟨a, rfl⟩ := ((reconstructedBallIso hM).bijective n).surjective x
  obtain ⟨b, rfl⟩ := ((reconstructedBallIso hM).bijective n).surjective y
  let pa := M.predicateInterpretation (.modular n) (fun _ => a)
  let pb := M.predicateInterpretation (.modular n) (fun _ => b)
  have h := M.predicate_control (.modular n) (fun _ => a) (fun _ => b)
  have htuple : tupleNNDist (L := nakanoSignature L) M.Carrier
      (Γ := fun _ : Fin 1 => n) (fun _ => a) (fun _ => b) = nndist a b := by
    rw [tupleNNDist, Finset.sup_const (by simp)]
    rfl
  rw [htuple] at h
  have hdist : dist a b = ‖(reconstructedBallIso hM n a).1 - (reconstructedBallIso hM n b).1‖ := by
    rw [← ((reconstructedBallIso hM).toEmbedding.isometry n).dist_eq]
    change dist (reconstructedBallIso hM n a).1 (reconstructedBallIso hM n b).1 = _
    exact dist_eq_norm _ _
  have hreal := NNReal.coe_le_coe.mpr h
  change |(pa : ℝ) - (pb : ℝ)| ≤
    ((modularBound L (n + n) / (radiusNNReal n * modularBound L n) : ℝ≥0) : ℝ) * dist a b at hreal
  rw [ENNReal.toReal_ofReal (modelModular_nonneg hM _),
    ENNReal.toReal_ofReal (modelModular_nonneg hM _), modelModular_reconstructedBall,
    modelModular_reconstructedBall, rawModularValue, rawModularValue, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (modularBound L n : ℝ))]
  refine (mul_le_mul_of_nonneg_left hreal (by positivity)).trans_eq ?_
  rw [hdist]
  simp only [NNReal.coe_div, NNReal.coe_mul, radiusNNReal, NNReal.coe_natCast]
  have hn : ((n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast n.pos.ne'
  have hMₙ : (modularBound L n : ℝ) ≠ 0 := by exact_mod_cast (modularBound_pos L n).ne'
  field_simp

/-- The full modular structure on the original norm reconstruction. -/
def modelReconstructedModularStructure : Structure (nakanoSignature L) :=
  modularLatticeStructure L (fun x => ENNReal.ofReal (modelModular hM x))
    (modelModular_reconstructedBall_bound hM) (modelModular_reconstructedBall_diff hM)

/-- The norm reconstruction respects the modular symbols on every original ball. -/
def modelReconstructedModularIsomorphism :
    Isomorphism M.toPrestructure (modelReconstructedModularStructure hM).toPrestructure where
  toEmbedding :=
    { toFun := reconstructedBallIso hM
      isometry := (reconstructedBallIso hM).toEmbedding.isometry
      map_function := fun symbol a => (reconstructedBallIso hM).toEmbedding.map_function symbol a
      map_predicate := by
        intro arity domain symbol a
        change (Fin arity → BallRadius) at domain
        cases symbol with
        | norm n => exact (reconstructedBallIso hM).toEmbedding.map_predicate (.norm n) a
        | modular n =>
          apply Subtype.ext
          change (M.predicateInterpretation (.modular n) a : ℝ) =
            (ENNReal.ofReal (modelModular hM (reconstructedBallIso hM n (a 0)).1)).toReal /
              modularBound L n
          rw [ENNReal.toReal_ofReal (modelModular_nonneg hM _), modelModular_reconstructedBall,
            rawModularValue, mul_div_cancel_left₀ _ (by exact_mod_cast (modularBound_pos L n).ne')]
          have ha : (fun _ : Fin 1 => a 0) = a := by
            funext i
            fin_cases i
            rfl
          rw [ha] }
  bijective := (reconstructedBallIso hM).bijective

end

end NakanoLattices
