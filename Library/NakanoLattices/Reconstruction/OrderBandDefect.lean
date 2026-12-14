import Axioms2.IndicatorDefect
import NakanoLattices.Reconstruction.OrderBandAlgebra

/-! Weighted logarithmic defects and finite refinements of original bands. -/

namespace NakanoLattices.BandEvents

open Axioms2 GurarijBanachLattice

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ConditionallyCompleteLattice E] [RealBanachLattice E] {r s : ℝ}

attribute [local instance] orderCompleteBooleanAlgebra

/-- The symmetric logarithmic defect of an original band indicator,
weighted by its modular at scale one. -/
def weightedIndicatorLogDefect (Θ : ScalingModular E r s) (u : E) (A : BandEvents E) (t : ℝ) : ℝ :=
  weightedExponentialLogDefect Θ (A.positiveProjection u) t

@[simp]
theorem weightedIndicatorLogDefect_bot (Θ : ScalingModular E r s) {u : E} (hu : 0 ≤ u) (t : ℝ) :
    weightedIndicatorLogDefect Θ u ⊥ t = 0 := by
  have hzero : (⊥ : BandEvents E).positiveProjection u = 0 := positiveProjection_zeroBand hu
  simp [weightedIndicatorLogDefect, weightedExponentialLogDefect, hzero, (Θ.eq_zero_iff 0).mpr rfl]

private theorem exponentialProfile_finset_sup (Θ : ScalingModular E r s) {u : E} (hu : 0 ≤ u)
    {ι : Type*} (b : ι → BandEvents E) (hd : Pairwise fun i j => Disjoint (b i) (b j))
    (S : Finset ι) (t : ℝ) :
    (∑ i ∈ S, exponentialProfile Θ ((b i).positiveProjection u) t) =
      exponentialProfile Θ ((S.sup b).positiveProjection u) t := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hzero : (⊥ : BandEvents E).positiveProjection u = 0 := positiveProjection_zeroBand hu
    simp [hzero, exponentialProfile, (Θ.eq_zero_iff 0).mpr rfl]
  | @insert i S hi ih =>
    have h : Disjoint (b i) (S.sup b) :=
      Finset.disjoint_sup_right.mpr fun j hj => hd (fun hij => hi (hij ▸ hj))
    rw [Finset.sum_insert hi, Finset.sup_insert, ih, positiveProjection_sup_of_disjoint hu h,
      exponentialProfile_add Θ (positiveProjection_latticeDisjoint hu h)]

/-- At any fixed scale, the indicator profile is additive on an exact
finite partition in the original Boolean algebra. -/
theorem exponentialProfile_iSup (Θ : ScalingModular E r s) {u : E} (hu : 0 ≤ u)
    {ι : Type*} [Fintype ι] (b : ι → BandEvents E)
    (hd : Pairwise fun i j => Disjoint (b i) (b j)) (t : ℝ) :
    (∑ i, exponentialProfile Θ ((b i).positiveProjection u) t) =
      exponentialProfile Θ ((⨆ i, b i).positiveProjection u) t := by
  simpa only [Finset.sup_univ_eq_iSup] using
    exponentialProfile_finset_sup Θ hu b hd Finset.univ t

/-- A finite partition cannot increase the weighted logarithmic defect.
The inequality includes zero cells. -/
theorem sum_weightedIndicatorLogDefect_le (Θ : ScalingModular E r s) {u : E} (hu : 0 ≤ u)
    {ι : Type*} [Fintype ι] (b : ι → BandEvents E)
    (hd : Pairwise fun i j => Disjoint (b i) (b j)) (t : ℝ) :
    (∑ i, weightedIndicatorLogDefect Θ u (b i) t) ≤
      weightedIndicatorLogDefect Θ u (⨆ i, b i) t :=
  sum_weightedExponentialLogDefect_le Θ ((⨆ i, b i).positiveProjection u)
    (fun i => (b i).positiveProjection u) (exponentialProfile_iSup Θ hu b hd) t

/-- Each cell may be refined by its own finite partition. The total
weighted logarithmic defect can only decrease. -/
theorem sum_weightedIndicatorLogDefect_refine_cells (Θ : ScalingModular E r s) {u : E} (hu : 0 ≤ u)
    {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (b : ι → BandEvents E) (c : ∀ i, κ i → BandEvents E)
    (hd : ∀ i, Pairwise fun j k => Disjoint (c i j) (c i k))
    (hcover : ∀ i, (⨆ j, c i j) = b i) (t : ℝ) :
    (∑ i, ∑ j, weightedIndicatorLogDefect Θ u (c i j) t) ≤
      ∑ i, weightedIndicatorLogDefect Θ u (b i) t := by
  apply Finset.sum_le_sum
  intro i _
  simpa only [hcover i] using sum_weightedIndicatorLogDefect_le Θ hu (c i) (hd i) t

/-- Refinement by the intersections with a finite Boolean partition of the
unit decreases the total weighted logarithmic defect. -/
theorem sum_weightedIndicatorLogDefect_refine (Θ : ScalingModular E r s) {u : E} (hu : 0 ≤ u)
    {ι κ : Type*} [Fintype ι] [Fintype κ] (b : ι → BandEvents E) (c : κ → BandEvents E)
    (hd : Pairwise fun j k => Disjoint (c j) (c k)) (hcover : (⨆ j, c j) = ⊤) (t : ℝ) :
    (∑ i, ∑ j, weightedIndicatorLogDefect Θ u (b i ⊓ c j) t) ≤
      ∑ i, weightedIndicatorLogDefect Θ u (b i) t := by
  apply sum_weightedIndicatorLogDefect_refine_cells Θ hu b (fun i j => b i ⊓ c j) _ _ t
  · exact fun _ _ _ hjk => (hd hjk).mono inf_le_right inf_le_right
  · intro i
    rw [← inf_iSup_eq, hcover, inf_top_eq]

/-- Zero indicators can be discarded without changing the partition join or
the weighted sum. The remaining bands are distinct. -/
theorem exists_nonzero_partition_finset (Θ : ScalingModular E r s) {u : E} (hu : 0 ≤ u)
    {ι : Type*} [Fintype ι] (b : ι → BandEvents E) (hd : Pairwise fun i j => Disjoint (b i) (b j))
    (t : ℝ) :
    ∃ P : Finset (BandEvents E), (∀ a ∈ P, a ≠ ⊥) ∧
      (P : Set (BandEvents E)).Pairwise Disjoint ∧ P.sup id = (⨆ i, b i) ∧
      (∑ a ∈ P, weightedIndicatorLogDefect Θ u a t) =
        ∑ i, weightedIndicatorLogDefect Θ u (b i) t := by
  classical
  let S := Finset.univ.filter fun i => b i ≠ ⊥
  let P := S.image b
  have hmem {a : BandEvents E} (ha : a ∈ P) : ∃ i ∈ S, b i = a := Finset.mem_image.mp ha
  have hnz {i : ι} (hi : i ∈ S) : b i ≠ ⊥ := (Finset.mem_filter.mp hi).2
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := hmem ha
    exact hnz hi
  · intro a ha c hc hac
    obtain ⟨i, _, rfl⟩ := hmem ha
    obtain ⟨j, _, rfl⟩ := hmem hc
    exact hd (fun e => hac (congrArg b e))
  · apply le_antisymm
    · apply Finset.sup_le
      intro a ha
      obtain ⟨i, _, rfl⟩ := hmem ha
      exact le_iSup b i
    · apply iSup_le
      intro i
      by_cases hzero : b i = ⊥
      · rw [hzero]
        exact bot_le
      · exact Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨i, by simp [S, hzero], rfl⟩)
  · have hinj : Set.InjOn b (S : Set ι) := by
      intro i hi j _ he
      by_contra hij
      have hd' : Disjoint (b i) (b j) := hd hij
      rw [← he] at hd'
      exact hnz hi (disjoint_self.mp hd')
    change (∑ a ∈ S.image b, weightedIndicatorLogDefect Θ u a t) = _
    rw [Finset.sum_image hinj]
    exact Finset.sum_subset (Finset.filter_subset _ _) (by
      intro i _ hi
      have hz : b i = ⊥ := by simpa [S] using hi
      rw [hz, weightedIndicatorLogDefect_bot Θ hu])

end
end NakanoLattices.BandEvents
