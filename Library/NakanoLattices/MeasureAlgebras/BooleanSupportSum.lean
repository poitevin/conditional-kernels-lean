import NakanoLattices.MeasureAlgebras.BooleanScalarOrder
import GurarijBanachLattice.Foundations.ClosedBanachSublattice
import Mathlib.Analysis.SpecificLimits.Basic

/-! The positive support sum from the Banach lattice laws and original Boolean cuts. -/

namespace NakanoLattices

open Filter GurarijBanachLattice Set
open scoped Topology

noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X] [RealBanachLattice X]

/-- The positive summands of the support sum, indexed from zero. -/
def positiveSupportSummand (g : ℕ → X) (j : ℕ) : X :=
  ((1 / 2 : ℝ) ^ (j + 1) / (1 + ‖g j‖)) • |g j|

/-- The normalized positive series in the ambient Banach lattice. -/
def positiveSupportSum (g : ℕ → X) : X := ∑' j, positiveSupportSummand g j

private theorem positiveSupportSummand_nonneg (g : ℕ → X) (j : ℕ) :
    0 ≤ positiveSupportSummand g j := smul_nonneg (by positivity) (abs_nonneg _)

private theorem norm_positiveSupportSummand_le (g : ℕ → X) (j : ℕ) :
    ‖positiveSupportSummand g j‖ ≤ (1 / 2 : ℝ) ^ (j + 1) := by
  let c : ℝ := (1 / 2 : ℝ) ^ (j + 1)
  have hc : 0 ≤ c := by positivity
  change ‖(c / (1 + ‖g j‖)) • |g j|‖ ≤ c
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg hc (by positivity)), norm_abs_eq_norm,
    div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 1 + ‖g j‖)]
  exact mul_le_mul_of_nonneg_left (by linarith) hc

private theorem summable_positiveSupportWeights : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1)) := by
  simpa only [pow_succ] using
    (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)).mul_right (1 / 2)

theorem summable_positiveSupportSummand (g : ℕ → X) : Summable (positiveSupportSummand g) :=
  summable_positiveSupportWeights.of_norm_bounded (norm_positiveSupportSummand_le g)

theorem positiveSupportSum_nonneg (g : ℕ → X) : 0 ≤ positiveSupportSum g :=
  tsum_nonneg (positiveSupportSummand_nonneg g)

theorem positiveSupportSum_norm_le_one (g : ℕ → X) : ‖positiveSupportSum g‖ ≤ 1 := by
  have hs := Summable.of_nonneg_of_le (fun j => norm_nonneg (positiveSupportSummand g j))
    (norm_positiveSupportSummand_le g) summable_positiveSupportWeights
  calc
    ‖positiveSupportSum g‖ ≤ ∑' j, ‖positiveSupportSummand g j‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) :=
      hs.tsum_le_tsum (norm_positiveSupportSummand_le g) summable_positiveSupportWeights
    _ = 1 := by simp only [pow_succ, tsum_mul_right, tsum_geometric_two]; norm_num

theorem positiveSupportSum_mem (S : ClosedBanachSublattice X) (g : ℕ → X) (hg : ∀ j, g j ∈ S) :
    positiveSupportSum g ∈ S := by
  exact S.toClosedSubmodule.isClosed.mem_of_tendsto
    (summable_positiveSupportSummand g).hasSum.tendsto_sum_nat
    (Eventually.of_forall fun n => S.toClosedSubmodule.toSubmodule.sum_mem
      fun j _ => S.toClosedSubmodule.smul_mem _ (S.latticeAbs_mem (hg j)))

variable {C : Type*} [BooleanAlgebra C] (cSup : (ℕ → C) → C)
  (hcSup : ∀ a, IsLUB (range a) (cSup a))

local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤

/-- The support of the norm sum is the join of the individual supports in the
original Boolean algebra. The event projections act on the given cut coordinates. -/
theorem booleanScalarSupport_positiveSupportSum (value : X → Scalar) (hmono : Monotone value)
    (habs : ∀ x, value |x| = booleanScalarAbs cSup hcSup (value x))
    (project : C → X →L[ℝ] X)
    (hproject : ∀ a f, project a f = f ↔ booleanScalarSupport cSup hcSup (value f) ≤ a)
    (g : ℕ → X) :
    booleanScalarSupport cSup hcSup (value (positiveSupportSum g)) =
      cSup (fun j => booleanScalarSupport cSup hcSup (value (g j))) := by
  let support (x : X) := booleanScalarSupport cSup hcSup (value x)
  have hdom {x y : X} (h : |x| ≤ |y|) : support x ≤ support y := by
    dsimp only [support]
    rw [booleanScalarSupport_eq_abs_cut_zero, booleanScalarSupport_eq_abs_cut_zero, ← habs, ← habs]
    exact hmono h 0
  have habsSupport (x : X) : support |x| = support x := by
    apply le_antisymm <;> apply hdom <;> rw [abs_abs]
  have hscale (t : ℝ) (ht : t ≠ 0) (x : X) : support (t • x) = support x := by
    have hle (a : C) : support (t • x) ≤ a ↔ support x ≤ a := by
      rw [← hproject a (t • x), ← hproject a x, map_smul]
      exact (smul_right_injective X ht).eq_iff
    exact le_antisymm ((hle _).mpr le_rfl) ((hle _).mp le_rfl)
  have hsummand (j : ℕ) : support (positiveSupportSummand g j) = support (g j) := by
    rw [positiveSupportSummand, hscale _ (by positivity), habsSupport]
  let a := cSup fun j => support (g j)
  have hjoin : IsLUB (range fun j => support (g j)) a := hcSup _
  change support (positiveSupportSum g) = a
  apply le_antisymm
  · have hfixed (j : ℕ) : project a (positiveSupportSummand g j) = positiveSupportSummand g j :=
      (hproject a _).2 ((hsummand j).trans_le (hjoin.1 (mem_range_self j)))
    have hclosed : IsClosed {x | project a x = x} := isClosed_eq (project a).continuous continuous_id
    apply (hproject a _).1
    apply hclosed.mem_of_tendsto (summable_positiveSupportSummand g).hasSum.tendsto_sum_nat
    exact Eventually.of_forall fun n => by
      change project a (∑ j ∈ Finset.range n, positiveSupportSummand g j) = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => hfixed j
  · apply hjoin.2
    rintro _ ⟨j, rfl⟩
    have hj : positiveSupportSummand g j ≤ positiveSupportSum g :=
      (summable_positiveSupportSummand g).le_tsum j fun k _ => positiveSupportSummand_nonneg g k
    change support (g j) ≤ support (positiveSupportSum g)
    rw [← hsummand j]
    apply hdom
    simpa only [abs_of_nonneg (positiveSupportSummand_nonneg g j),
      abs_of_nonneg (positiveSupportSum_nonneg g)] using hj

end
end NakanoLattices
