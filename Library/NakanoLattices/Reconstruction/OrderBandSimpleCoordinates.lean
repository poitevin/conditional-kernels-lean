import NakanoLattices.Reconstruction.OrderBandPartition

/-! Rational cuts of finite combinations of order-defined indicators. -/

namespace NakanoLattices.BandEvents

open Axioms2 GurarijBanachLattice Set

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ConditionallyCompleteLattice E] [RealBanachLattice E]

attribute [local instance] orderCompleteBooleanAlgebra

/-- In a band with a weak unit, the indicator determines its original band. -/
theorem generated_positiveProjection {u : E} (hu : 0 ≤ u)
    (hweak : ∀ y : E, LatticeDisjoint y u → y = 0) (A : BandEvents E) :
    generated (A.positiveProjection u) = A := by
  let B := generated (A.positiveProjection u)
  have hBA : B ≤ A := (generated_le_iff _ _).mpr (A.positiveProjection_spec hu).1
  have hB : B.positiveProjection u = A.positiveProjection u :=
    positiveProjection_generated_of_component hu
      ((A.positiveProjection_spec hu).2.2.2 (A.positiveProjection_spec hu).1).symm
  apply le_antisymm hBA
  have hd : Disjoint (A ⊓ Bᶜ) B :=
    le_compl_iff_disjoint_right.mp inf_le_right
  have hv := positiveProjection_latticeDisjoint hu hd
  rw [hB] at hv
  have hle := positiveProjection_mono_band hu (show A ⊓ Bᶜ ≤ A from inf_le_left)
  have hzero : (A ⊓ Bᶜ).positiveProjection u = 0 := by
    have habs : |(A ⊓ Bᶜ).positiveProjection u| ≤ |A.positiveProjection u| := by
      rw [abs_of_nonneg ((A ⊓ Bᶜ).positiveProjection_spec hu).2.1,
        abs_of_nonneg (A.positiveProjection_spec hu).2.1]
      exact hle
    exact (hv.of_abs_le_right habs).eq_zero_of_self
  have hb : A ⊓ Bᶜ = ⊥ := (positiveProjection_eq_zero_iff hu hweak _).mp hzero
  have hdis : Disjoint A Bᶜ := disjoint_iff.mpr hb
  simpa only [compl_compl] using le_compl_iff_disjoint_right.mpr hdis

private theorem sum_positiveProjection_finset_sup {ι : Type*} (a : ι → BandEvents E)
    (hd : Pairwise fun i j => Disjoint (a i) (a j)) (s : Finset ι) {u : E} (hu : 0 ≤ u) :
    (∑ i ∈ s, (a i).positiveProjection u) = (s.sup a).positiveProjection u := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hzero : (⊥ : BandEvents E).positiveProjection u = 0 := positiveProjection_zeroBand hu
    simp only [Finset.sum_empty, Finset.sup_empty, hzero]
  | @insert i s hi ih =>
    have h : Disjoint (a i) (s.sup a) :=
      Finset.disjoint_sup_right.mpr fun j hj => hd (fun hij => hi (hij ▸ hj))
    rw [Finset.sum_insert hi, Finset.sup_insert, ih, positiveProjection_sup_of_disjoint hu h]

/-- The projections of a vector on the cells of a finite partition sum to that vector. -/
theorem sum_projection_eq_of_iSup_eq_top {ι : Type*} [Fintype ι] (a : ι → BandEvents E)
    (hd : Pairwise fun i j => Disjoint (a i) (a j)) (hcover : (⨆ i, a i) = ⊤) (x : E) :
    (∑ i, (a i).isProjectionBand.projection x) = x := by
  have hpos (y : E) (hy : 0 ≤ y) : (∑ i, (a i).isProjectionBand.projection y) = y := by
    simp_rw [projection_apply_of_nonneg _ hy]
    rw [sum_positiveProjection_finset_sup a hd Finset.univ hy, Finset.sup_univ_eq_iSup, hcover]
    exact positiveProjection_wholeBand hy
  calc
    _ = (∑ i, (a i).isProjectionBand.projection x⁺) -
        ∑ i, (a i).isProjectionBand.projection x⁻ := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [← map_sub, posPart_sub_negPart]
    _ = x := by rw [hpos x⁺ (posPart_nonneg x), hpos x⁻ (negPart_nonneg x), posPart_sub_negPart]

/-- On a subband of a cell, the projection of a disjoint simple sum is
the cell coefficient times the subband indicator. -/
theorem projection_sum_indicator_of_le {ι : Type*} [Fintype ι] {u : E} (hu : 0 ≤ u)
    (a : ι → BandEvents E) (hd : Pairwise fun i j => Disjoint (a i) (a j))
    (c : ι → ℝ) (D : BandEvents E) {i : ι} (hD : D ≤ a i) :
    D.isProjectionBand.projection (∑ j, c j • (a j).positiveProjection u) =
      c i • D.positiveProjection u := by
  classical
  rw [map_sum, Finset.sum_eq_single i]
  · rw [map_smul, projection_positiveProjection_eq_inf _ _ hu, inf_eq_left.mpr hD]
  · intro j _ hji
    have hdis : Disjoint D (a j) := (hd hji.symm).mono_left hD
    rw [map_smul, projection_positiveProjection_eq_inf _ _ hu, disjoint_iff.mp hdis]
    rw [show (⊥ : BandEvents E).positiveProjection u = 0 from positiveProjection_zeroBand hu,
      smul_zero]
  · exact fun h => (h (Finset.mem_univ i)).elim

/-- A simple vector has the cut obtained by joining the original cells
whose coefficients exceed the threshold. Coefficients may have either sign. -/
theorem upperCut_sum_indicator_of_cover {ι : Type*} [Fintype ι]
    {u : E} (hu : 0 ≤ u) (hweak : ∀ y : E, LatticeDisjoint y u → y = 0)
    (a : ι → BandEvents E) (hd : Pairwise fun i j => Disjoint (a i) (a j))
    (hcover : (⨆ i, a i) = ⊤) (c : ι → ℝ) (q : ℚ) :
    upperCut u (∑ i, c i • (a i).positiveProjection u) q =
      ⨆ i, if (q : ℝ) < c i then a i else ⊥ := by
  classical
  let x := ∑ i, c i • (a i).positiveProjection u
  let z := x - (q : ℝ) • u
  let D := ⨆ i, if (q : ℝ) < c i then a i else ⊥
  let P (i : ι) := (a i).isProjectionBand.projection
  have hP (i : ι) : P i z = (c i - (q : ℝ)) • (a i).positiveProjection u := by
    have hdiag : P i x = c i • (a i).positiveProjection u :=
      projection_sum_indicator_of_le hu a hd c (a i) le_rfl
    change P i (x - (q : ℝ) • u) = _
    rw [map_sub, map_smul, hdiag, sub_smul]
    exact congrArg (fun v => c i • (a i).positiveProjection u - (q : ℝ) • v)
      (projection_apply_of_nonneg _ hu)
  have hpos (i : ι) : P i z⁺ = ((c i - (q : ℝ)) • (a i).positiveProjection u)⁺ := by
    change (a i).isProjectionBand.projection (z ⊔ 0) = _
    rw [(a i).isProjectionBand.projection_map_sup, map_zero]
    exact congrArg (· ⊔ 0) (hP i)
  change generated z⁺ = D
  apply le_antisymm
  · apply (generated_le_iff _ _).mpr
    rw [← sum_projection_eq_of_iSup_eq_top a hd hcover z⁺]
    have hm (i : ι) : P i z⁺ ∈ D.1 := by
      by_cases h : (q : ℝ) < c i
      · have hi' : (if (q : ℝ) < c i then a i else ⊥) ≤ D :=
          le_iSup (fun i => if (q : ℝ) < c i then a i else ⊥) i
        have hi : a i ≤ D := by simpa only [if_pos h] using hi'
        exact hi ((a i).isProjectionBand.projection_mem _)
      · have hh : (c i - (q : ℝ)) • (a i).positiveProjection u ≤ 0 :=
          smul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt h))
            ((a i).positiveProjection_spec hu).2.1
        rw [hpos, posPart_eq_zero.mpr hh]
        exact D.2.zero_mem
    have hs (s : Finset ι) : (∑ i ∈ s, P i z⁺) ∈ D.1 := by
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using D.2.zero_mem
      | @insert i s hi ih => rw [Finset.sum_insert hi]; exact D.2.add_mem (hm i) ih
    exact hs Finset.univ
  · apply iSup_le
    intro i
    split_ifs with h
    · have hcoef : 0 < c i - (q : ℝ) := sub_pos.mpr h
      have hi : P i z⁺ ≤ z⁺ := by
        change (a i).isProjectionBand.projection z⁺ ≤ z⁺
        rw [projection_apply_of_nonneg _ (posPart_nonneg z)]
        exact ((a i).positiveProjection_spec (posPart_nonneg z)).2.2.1
      have hnp := smul_nonneg hcoef.le ((a i).positiveProjection_spec hu).2.1
      rw [hpos, posPart_of_nonneg hnp] at hi
      have hs : (c i - (q : ℝ)) • (a i).positiveProjection u ∈ (generated z⁺).1 :=
        (generated z⁺).2.solid (generator_mem_principalBand z⁺)
          (by rwa [abs_of_nonneg hnp, abs_of_nonneg (posPart_nonneg z)])
      have hm := (generated z⁺).2.smul_mem (c i - (q : ℝ))⁻¹ hs
      rw [smul_smul, inv_mul_cancel₀ hcoef.ne', one_smul] at hm
      rw [← generated_positiveProjection hu hweak (a i), generated_le_iff]
      exact hm
    · exact bot_le

end
end NakanoLattices.BandEvents
