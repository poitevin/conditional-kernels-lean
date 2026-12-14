import NakanoLattices.QuantifierElimination.BooleanRatioApproximation
import GurarijBanachLattice.FiniteDimensional.AtomicCoordinates
import Nakano.ContinuousLogic.ComponentTerms

/-! Source approximations over a disjoint family on the original model. -/

namespace NakanoLattices

open Axioms2 ContinuousLogic Filter GurarijBanachLattice Nakano.ContinuousLogic
  Nakano.ContinuousLogic.NakanoTheory BanachLatticeTheory
open scoped Topology

noncomputable section

universe v

variable {L : LanguageParameters} {I : WeightedDefect.ExponentInterval}
  {M : Structure.{0, 0, 0, v} (nakanoSignature L)}
  (hM : Theory.Models (reconstructionTheory L I) M.toPrestructure)
  [∀ n, CompleteSpace (M.Carrier n)]

set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 700000

local notation "E" => ClosedBallModel.CompletedSeparatedDirectedPoint (modelReduct hM)

local instance disjointSourceAmbientLattice : RealBanachLattice E where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

local instance disjointSourceAmbientOrder : ConditionallyCompleteLattice E := modelConditionallyCompleteLattice hM

/-- Apply the signed ratio approximation on the original principal bands of
a disjoint parameter family. The complementary part of the input stays fixed. -/
theorem exists_model_signedRatio_source_approximation {d : ℕ} (u : Fin d → E)
    (hu : ∀ i, 0 ≤ u i) (hd : Pairwise fun i j => LatticeDisjoint (u i) (u j)) (x : E) :
    ∃ (m : ℕ → Fin d → ℕ) (a : ∀ n i, Fin (m n i) → E)
      (c : ∀ n i, Fin (m n i) → ℝ) (z : E),
      (∀ i, LatticeDisjoint z (u i)) ∧
      (∀ n i, BanachLatticeFormula.IsPositiveDisjointDecomposition (u i) (a n i)) ∧
      let w (n : ℕ) := (∑ i, ∑ j, c n i j • a n i j) + z
      (∀ n, |w n| ≤ |x|) ∧ Tendsto w atTop (𝓝 x) := by
  classical
  let P (i : Fin d) := principalBandProjection (u i) (hu i)
  let y (i : Fin d) := P i x
  have hymem (i : Fin d) : y i ∈ principalBand (u i) := by
    rw [← principalBandProjection_range (hu i)]
    exact ⟨x, rfl⟩
  let Y (i : Fin d) : (principalBandSublattice (u i) (hu i)).Space :=
    ⟨y i, by
      change y i ∈ (principalBandSublattice (u i) (hu i) : Set E)
      rw [principalBandSublattice_coe (hu i)]
      exact hymem i⟩
  let z := x - ∑ i, y i
  have hzy : (∑ i, y i) + z = x := by
    dsimp only [z]
    abel
  have hzd (i : Fin d) : LatticeDisjoint z (u i) := by
    apply (principalBandProjection_eq_zero_iff (hu i) z).mp
    change P i (x - ∑ j, y j) = 0
    rw [map_sub, map_sum, Finset.sum_eq_single i]
    · rw [principalBandProjection_eq_self (hu i) (hymem i)]
      exact sub_self _
    · intro j _ hji
      exact (principalBandProjection_eq_zero_iff (hu i) (y j)).mpr
        ((mem_principalBand_iff.mp (hymem j)) (u i) (hd hji).symm)
    · exact fun h => (h (Finset.mem_univ i)).elim
  have hpair (t : Fin d → E) (ht : ∀ i, t i ∈ principalBand (u i)) :
      Pairwise fun i j => LatticeDisjoint (t i) (t j) := by
    intro i j hij
    exact (mem_principalBand_iff.mp (ht i)) (t j)
      ((mem_principalBand_iff.mp (ht j)) (u i) (hd hij))
  have hzsum (t : Fin d → E) (ht : ∀ i, t i ∈ principalBand (u i)) :
      LatticeDisjoint z (∑ i, t i) :=
    LatticeDisjoint.sum_right_of_pairwise z t (hpair t ht)
      (fun i => ((mem_principalBand_iff.mp (ht i)) z (hzd i)).symm) Finset.univ
  have happ (i : Fin d) := exists_modelOrderBand_signedDyadicRatio_approximation hM (u i) (hu i) (Y i)
  choose m a c haDis hcover hsum hcoords hdom hlim using happ
  let b (n : ℕ) (i : Fin d) (j : Fin (m i n)) : E :=
    (modelOrderBandIndicator hM (u i) (hu i) (a i n j)).1
  let w (n : ℕ) (i : Fin d) : E := ∑ j, c i n j • b n i j
  have hwmem (n : ℕ) (i : Fin d) : w n i ∈ principalBand (u i) := by
    rw [← principalBandSublattice_coe (hu i)]
    simpa only [w, b, Submodule.coe_sum, Submodule.coe_smul] using
      (∑ j, c i n j • modelOrderBandIndicator hM (u i) (hu i) (a i n j)).2
  refine ⟨fun n i => m i n, b, fun n i => c i n, z, hzd, ?_, ?_, ?_⟩
  · intro n i
    let T := (principalBandSublattice (u i) (hu i)).Space
    letI : RealBanachLattice T := (principalBandSublattice (u i) (hu i)).spaceRealBanachLattice
    letI : ConditionallyCompleteLattice T := conditionallyCompleteLatticeOfDisjointSequences
      (principalBand_disjointSequences_normNull (model_disjointSequences_normNull hM) (hu i))
    letI := modelOrderBandAlgebra hM (u i) (hu i)
    have hunit : 0 ≤ principalBandUnit (u i) (hu i) := hu i
    refine ⟨?_, ?_, ?_⟩
    · simpa only [b, ← Submodule.coe_sum] using congrArg Subtype.val (hsum i n).symm
    · intro j
      obtain ⟨hp, hle, hmeet⟩ := (a i n j).positiveProjection_isComponent hunit
      exact ⟨hu i, hp, hle, congrArg Subtype.val hmeet⟩
    · intro j k hjk
      have hpos (l : Fin (m i n)) : 0 ≤ (a i n l).positiveProjection (principalBandUnit (u i) (hu i)) :=
        ((a i n l).positiveProjection_spec hunit).2.1
      have he := BandEvents.positiveProjection_latticeDisjoint hunit (disjoint_iff.mpr (haDis i n hjk.ne))
      rw [LatticeDisjoint, abs_of_nonneg (hpos j), abs_of_nonneg (hpos k)] at he
      exact congrArg Subtype.val he
  · intro n
    change |(∑ i, w n i) + z| ≤ |x|
    rw [(hzsum (w n) (hwmem n)).symm.abs_add,
      LatticeDisjoint.abs_sum_of_pairwise (w n) (hpair (w n) (hwmem n)), ← hzy,
      (hzsum y hymem).symm.abs_add, LatticeDisjoint.abs_sum_of_pairwise y (hpair y hymem)]
    refine add_le_add (Finset.sum_le_sum fun i _ => ?_) le_rfl
    have hi := hdom i n
    change |(∑ j, c i n j • modelOrderBandIndicator hM (u i) (hu i) (a i n j)).1| ≤ |y i| at hi
    simpa only [w, b, Submodule.coe_sum, Submodule.coe_smul] using hi
  · have hwlim (i : Fin d) : Tendsto (fun n => w n i) atTop (𝓝 (y i)) :=
      by
        have h := continuous_subtype_val.continuousAt.tendsto.comp (hlim i)
        refine h.congr fun n => ?_
        change (∑ j, c i n j • modelOrderBandIndicator hM (u i) (hu i) (a i n j)).1 = w n i
        simp only [w, b, Submodule.coe_sum, Submodule.coe_smul]
    change Tendsto (fun n => (∑ i, w n i) + z) atTop (𝓝 x)
    rw [← hzy]
    exact (tendsto_finset_sum _ fun i _ => hwlim i).add tendsto_const_nhds

end
end NakanoLattices
