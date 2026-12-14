import Axioms2.IndicatorMeasure
import NakanoFoundations.Mass
import NakanoLattices.Reconstruction.OrderBandAlgebra

/-! The value measure on the original bands, obtained by evaluating the
modular at their order-defined indicators. -/

namespace NakanoLattices.BandEvents

open Axioms2 ConditionalKernelsNondividing Filter GurarijBanachLattice Set
open scoped ENNReal Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ConditionallyCompleteLattice E] [RealBanachLattice E]
  {u : E} (hu : 0 ≤ u) (Θ : IndicatorModular E)

attribute [local instance] orderCompleteBooleanAlgebra

include hu in
/-- Order continuity and modular continuity give countable additivity of
the real modular values at indicators. -/
theorem orderIndicator_modular_hasSum (horder : DisjointSequencesAreNormNull E)
    (a : ℕ → BandEvents E) (ha : Pairwise fun i j => Disjoint (a i) (a j)) :
    HasSum (fun i => Θ.value ((a i).positiveProjection u))
      (Θ.value ((⨆ i, a i).positiveProjection u)) := by
  let s (n : ℕ) := (Finset.range n).sup a
  have hsMono : Monotone s := fun _ _ hle => Finset.sup_mono (Finset.range_subset_range.mpr hle)
  have hsJoin : (⨆ n, s n) = ⨆ i, a i := by
    apply le_antisymm
    · exact iSup_le fun _ => Finset.sup_le fun i _ => le_iSup a i
    · exact iSup_le fun i =>
        (Finset.le_sup (f := a) (Finset.mem_range.mpr (Nat.lt_succ_self i))).trans (le_iSup s (i + 1))
  let v (n : ℕ) := (s n).positiveProjection u
  have hvMono : Monotone v := (positiveProjection_mono_band hu).comp hsMono
  have hvLUB := positiveProjection_iSup_isLUB hu s
  rw [hsJoin] at hvLUB
  obtain ⟨x, hlim⟩ := tendsto_of_monotone_bddAbove horder hvMono
    ⟨u, fun n => ((s n).positiveProjection_spec hu).2.2.1⟩
  have hx : x = (⨆ i, a i).positiveProjection u :=
    (isLUB_of_tendsto_atTop hvMono hlim).unique hvLUB
  rw [hx] at hlim
  have hpartial (n : ℕ) :
      Θ.value (v n) = ∑ i ∈ Finset.range n, Θ.value ((a i).positiveProjection u) := by
    induction n with
    | zero =>
        change Θ.value ((⊥ : BandEvents E).positiveProjection u) = _
        rw [show (⊥ : BandEvents E) = zeroBand from rfl, positiveProjection_zeroBand hu,
          (Θ.eq_zero_iff _).mpr rfl, Finset.range_zero, Finset.sum_empty]
    | succ n ih =>
        have hd : Disjoint (s n) (a n) := Finset.disjoint_sup_left.mpr fun i hi =>
          ha (Finset.mem_range.mp hi).ne
        have hs : s (n + 1) = s n ⊔ a n := by
          change (Finset.range (n + 1)).sup a = (Finset.range n).sup a ⊔ a n
          rw [Finset.range_add_one, Finset.sup_insert, sup_comm]
        change Θ.value ((s (n + 1)).positiveProjection u) = _
        rw [hs, positiveProjection_sup_of_disjoint hu hd,
          Θ.disjoint_add (positiveProjection_latticeDisjoint hu hd), Finset.sum_range_succ]
        exact congrArg (· + Θ.value ((a n).positiveProjection u)) ih
  exact (hasSum_iff_tendsto_nat_of_nonneg (fun i => Θ.nonneg ((a i).positiveProjection u)) _).mpr
    (by simpa only [Function.comp_def, hpartial] using (Θ.continuous.tendsto _).comp hlim)

/-- The order-defined indicator mass gives a finite Boolean measure algebra.
Strict positivity uses the weak-unit property of the anchor. -/
def orderBandMeasureData (hweak : ∀ y : E, LatticeDisjoint y u → y = 0)
    (horder : DisjointSequencesAreNormNull E) :
    BooleanSigmaMeasureData (BandEvents E) (fun a => ⨆ n : ℕ, a n) where
  mass A := ENNReal.ofReal (Θ.value (A.positiveProjection u))
  mass_eq_zero_iff A := by
    have hzero : Θ.value (A.positiveProjection u) ≤ 0 ↔ Θ.value (A.positiveProjection u) = 0 :=
      ⟨fun h => le_antisymm h (Θ.nonneg _), Eq.le⟩
    rw [ENNReal.ofReal_eq_zero, hzero, Θ.eq_zero_iff, positiveProjection_eq_zero_iff hu hweak]
    rfl
  mass_disjointSup a ha := by
    have hsum := orderIndicator_modular_hasSum hu Θ horder a ha
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => Θ.nonneg ((a i).positiveProjection u))
      hsum.summable, hsum.tsum_eq]

theorem orderBandMeasureData_total (hweak : ∀ y : E, LatticeDisjoint y u → y = 0)
    (horder : DisjointSequencesAreNormNull E) :
    (orderBandMeasureData hu Θ hweak horder).mass ⊤ = ENNReal.ofReal (Θ.value u) := by
  change ENNReal.ofReal (Θ.value ((wholeBand : BandEvents E).positiveProjection u)) = _
  rw [positiveProjection_wholeBand hu]

end
end NakanoLattices.BandEvents
