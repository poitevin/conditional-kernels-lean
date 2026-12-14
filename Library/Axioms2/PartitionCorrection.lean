import Axioms2.IndicatorMeasure
import Mathlib.Order.Disjointed

/-! Correct approximate indicator decompositions to measurable partitions. -/

namespace Axioms2

open Set Filter MeasureTheory GurarijBanachLattice
open scoped Function BigOperators

noncomputable section

section Clipping

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [RealBanachLattice E]

/-- The positivity defect and the upper-bound defect control the distance to
the clipped vector. -/
theorem componentClipping_norm_le (x a : E) :
    ‖x - ((x ⊔ 0) ⊓ a)‖ ≤ ‖|x| - x‖ + ‖x - (x ⊓ a)‖ := by
  have h₀ : 0 ≤ (x ⊔ 0) - x := sub_nonneg.mpr le_sup_left
  have h₁ : (x ⊔ 0) - x ≤ |x| - x :=
    sub_le_sub_right (sup_le (le_abs_self x) (abs_nonneg x)) x
  have hnorm : ‖x - (x ⊔ 0)‖ ≤ ‖|x| - x‖ := by
    rw [norm_sub_rev]
    exact norm_le_norm_of_abs_le_abs (by
      rwa [abs_of_nonneg h₀, abs_of_nonneg (h₀.trans h₁)])
  calc
    ‖x - ((x ⊔ 0) ⊓ a)‖ ≤ ‖x - (x ⊓ a)‖ + ‖(x ⊓ a) - ((x ⊔ 0) ⊓ a)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖x - (x ⊓ a)‖ + (‖x - (x ⊔ 0)‖ + ‖a - a‖) :=
      add_le_add le_rfl (norm_inf_sub_inf_le_add_norm x a (x ⊔ 0) a)
    _ ≤ ‖|x| - x‖ + ‖x - (x ⊓ a)‖ := by
      rw [sub_self, norm_zero, add_zero, add_comm]
      exact add_le_add hnorm le_rfl

end Clipping

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [RealBanachLattice E] {u : E} (R : BandRepresentation E u)

local instance partitionCoordinatesMeasurable : MeasurableSpace R.carrier := R.measurable

omit [RealBanachLattice E] in
private theorem ae_map_sub (x y : E) :
    (R.map (x - y) : R.carrier → ℝ) =ᵐ[R.measure]
      (R.map x : R.carrier → ℝ) - (R.map y : R.carrier → ℝ) := by
  rw [R.map.map_sub]
  exact Lp.coeFn_sub _ _

private theorem norm_le_of_ae_abs_le {x y : E}
    (h : ∀ᵐ ω ∂ R.measure,
      |(R.map x : R.carrier → ℝ) ω| ≤ |(R.map y : R.carrier → ℝ) ω|) :
    ‖x‖ ≤ ‖y‖ := by
  apply norm_le_norm_of_abs_le_abs
  apply R.map_le_iff.mp
  rw [R.map.map_latticeAbs, R.map.map_latticeAbs]
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [h, Lp.coeFn_abs (R.map x), Lp.coeFn_abs (R.map y)] with ω hω hx hy
  change (|R.map x| : Lp ℝ 1 R.measure) ω ≤ (|R.map y| : Lp ℝ 1 R.measure) ω
  rwa [hx, hy]

/-- Thresholding at one half measures exactly the pointwise distance
of a clipped vector to the nearer endpoint of its indicator interval. -/
private theorem exists_threshold_indicator {a : Set R.carrier} (ha : MeasurableSet a)
    {z : E} (hz₀ : 0 ≤ z) (hz₁ : z ≤ R.indicator ha) :
    ∃ (b : Set R.carrier) (hb : MeasurableSet b), b ⊆ a ∧
      ‖z - R.indicator hb‖ ≤ ‖z ⊓ (R.indicator ha - z)‖ := by
  letI := R.complete
  let Z := (R.map z : R.carrier → ℝ)
  let b := a ∩ Z ⁻¹' Ioi (1 / 2)
  have hZ : Measurable Z :=
    (Lp.aestronglyMeasurable (R.map z)).aemeasurable.nullMeasurable.measurable_of_complete
  have hb : MeasurableSet b := ha.inter (hZ measurableSet_Ioi)
  refine ⟨b, hb, inter_subset_left, norm_le_of_ae_abs_le R ?_⟩
  have hlo := (Lp.coeFn_nonneg (R.map z)).mpr (by simpa using R.map.monotone hz₀)
  have hhi := (Lp.coeFn_le (R.map z) (R.map (R.indicator ha))).mpr (R.map.monotone hz₁)
  have hinf : (R.map (z ⊓ (R.indicator ha - z)) : R.carrier → ℝ) =ᵐ[R.measure]
      fun ω => min (Z ω) ((R.map (R.indicator ha - z) : R.carrier → ℝ) ω) := by
    rw [R.map.map_inf]
    exact Lp.coeFn_inf _ _
  filter_upwards [hlo, hhi, R.ae_map_indicator ha, R.ae_map_indicator hb, hinf,
    ae_map_sub R z (R.indicator hb), ae_map_sub R (R.indicator ha) z]
    with ω h₀ h₁ haω hbω hmin hleft hright
  change 0 ≤ Z ω at h₀
  change Z ω ≤ (R.map (R.indicator ha) : R.carrier → ℝ) ω at h₁
  rw [haω] at h₁
  rw [hleft, hmin, hright, Pi.sub_apply, Pi.sub_apply, haω, hbω]
  by_cases hω : ω ∈ a
  · rw [indicator_of_mem hω] at h₁ ⊢
    by_cases ht : 1 / 2 < Z ω
    · have hmem : ω ∈ b := ⟨hω, ht⟩
      have hmin' : 1 - Z ω ≤ Z ω := by linarith
      rw [indicator_of_mem hmem, min_eq_right hmin', abs_of_nonneg (sub_nonneg.mpr h₁)]
      rw [abs_of_nonpos (sub_nonpos.mpr h₁), neg_sub]
    · have hmem : ω ∉ b := fun h => ht h.2
      have hmin' : Z ω ≤ 1 - Z ω := by linarith
      rw [indicator_of_notMem hmem, sub_zero, min_eq_left hmin']
  · have hmem : ω ∉ b := fun h => hω h.1
    rw [indicator_of_notMem hω] at h₁ ⊢
    rw [indicator_of_notMem hmem]
    change |Z ω - 0| ≤ |min (Z ω) (0 - Z ω)|
    simp [le_antisymm h₁ h₀]

end Coordinates

section Repair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [RealBanachLattice E] {u : E} (R : BandRepresentation E u)

local instance partitionRepairMeasurable : MeasurableSpace R.carrier := R.measurable

/-- Replace a finite family of subsets of `a` by a partition. The error on
each indicator is bounded by the norm of the reconstruction defect of the
whole family. -/
private theorem repair_indicators {m : ℕ} (hm : 0 < m)
    {a : Set R.carrier} (ha : MeasurableSet a)
    (b : Fin m → Set R.carrier) (hb : ∀ i, MeasurableSet (b i)) (hsub : ∀ i, b i ⊆ a) :
    ∃ (p : Fin m → Set R.carrier) (hp : ∀ i, MeasurableSet (p i)),
      Pairwise (Disjoint on p) ∧ (⋃ i, p i) = a ∧
        ∀ i, ‖R.indicator (hb i) - R.indicator (hp i)‖ ≤
          ‖R.indicator ha - ∑ j, R.indicator (hb j)‖ := by
  classical
  letI : NeZero m := ⟨hm.ne'⟩
  let c (i : Fin m) := if i = ⊤ then a else b i
  have hc (i : Fin m) : MeasurableSet (c i) := by
    unfold c
    split
    · exact ha
    · exact hb i
  have hca (i : Fin m) : c i ⊆ a := by
    unfold c
    split
    · exact Subset.rfl
    · exact hsub i
  let p := disjointed c
  have hp (i : Fin m) : MeasurableSet (p i) := by
    rw [show p i = c i ∩ ⋂ j < i, (c j)ᶜ from disjointed_eq_inter_compl c i]
    exact (hc i).inter (MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => (hc j).compl)
  have hpd : Pairwise (Disjoint on p) := disjoint_disjointed c
  have hpa : ∀ i, p i ⊆ a := fun i => (disjointed_subset c i).trans (hca i)
  have hcover : (⋃ i, p i) = a := by
    rw [show (⋃ i, p i) = ⋃ i, c i from iUnion_disjointed]
    exact subset_antisymm (iUnion_subset hca) (by
      simpa only [c, if_pos rfl] using subset_iUnion c (⊤ : Fin m))
  refine ⟨p, hp, hpd, hcover, fun i => norm_le_of_ae_abs_le R ?_⟩
  have hind (s : Set R.carrier) (hs : MeasurableSet s) :=
    R.ae_map_indicator hs
  filter_upwards [hind a ha, hind (b i) (hb i), hind (p i) (hp i),
    ae_all_iff.mpr (fun j => hind (b j) (hb j)),
    R.ae_map_finset_sum Finset.univ (fun j => R.indicator (hb j)),
    ae_map_sub R (R.indicator (hb i)) (R.indicator (hp i)),
    ae_map_sub R (R.indicator ha) (∑ j, R.indicator (hb j))]
    with ω haω hbω hpω hbωs hsum hl hr
  rw [hl, hr, Pi.sub_apply, Pi.sub_apply, haω, hbω, hpω, hsum]
  simp only [hbωs]
  by_cases hω : ω ∈ a
  · rw [indicator_of_mem hω]
    let S := Finset.univ.filter fun j : Fin m => ω ∈ b j
    have hcount : (∑ j, (b j).indicator (fun _ => (1 : ℝ)) ω) = S.card := by
      simp [S, Set.indicator_apply]
    rw [hcount]
    by_cases hone : S.card = 1
    · obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hone
      have hmem (k : Fin m) : ω ∈ b k ↔ k = j := by
        exact (show ω ∈ b k ↔ k ∈ S by simp [S]).trans
          (by rw [hj, Finset.mem_singleton])
      have hjp : ω ∈ p j := by
        rw [show p j = c j ∩ ⋂ k < j, (c k)ᶜ from disjointed_eq_inter_compl c j]
        constructor
        · by_cases htop : j = ⊤ <;> simp [c, htop, hω, (hmem j).mpr rfl]
        · simp only [mem_iInter, mem_compl_iff]
          intro k hkj
          have hk : k ≠ ⊤ := (hkj.trans_le le_top).ne
          simpa [c, hk, hmem] using hkj.ne
      have hpmem : ω ∈ p i ↔ i = j := by
        constructor
        · intro hi
          by_contra hij
          exact Set.disjoint_left.mp (hpd hij) hi hjp
        · rintro rfl
          exact hjp
      simp [Set.indicator_apply, hmem i, hpmem]
    · have hgap : 1 ≤ |1 - (S.card : ℝ)| := by
        by_cases hz : S.card = 0
        · simp [hz]
        · have htwo : (2 : ℝ) ≤ S.card := by exact_mod_cast (show 2 ≤ S.card by omega)
          rw [abs_of_nonpos (by linarith)]
          linarith
      apply le_trans _ hgap
      by_cases hi : ω ∈ b i <;> by_cases hpi : ω ∈ p i <;> simp [hi, hpi]
  · have hbp (j : Fin m) : ω ∉ b j := fun h => hω (hsub j h)
    have hpp : ω ∉ p i := fun h => hω (hpa i h)
    simp [hω, hbp, hpp]

end Repair

section Correction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [RealBanachLattice E] {u : E} (R : BandRepresentation E u)

local instance partitionCorrectionMeasurable : MeasurableSpace R.carrier := R.measurable

omit [NormedSpace ℝ E] [Lattice E] [RealBanachLattice E] in
/-- The reconstruction error changes by at most the sum of the changes in
the pieces. -/
private theorem norm_sub_sum_le {ι : Type*} [Fintype ι] (a : E) (x y : ι → E) :
    ‖a - ∑ i, y i‖ ≤ ‖a - ∑ i, x i‖ + ∑ i, ‖x i - y i‖ := by
  calc
    ‖a - ∑ i, y i‖ = ‖(a - ∑ i, x i) + ∑ i, (x i - y i)‖ := by
      rw [Finset.sum_sub_distrib]
      congr 1
      abel
    _ ≤ ‖a - ∑ i, x i‖ + ‖∑ i, (x i - y i)‖ := norm_add_le _ _
    _ ≤ _ := add_le_add le_rfl (norm_sum_le _ _)

/-- Correct a finite approximate decomposition of an indicator. Thresholding
at one half and comparing indicator counts give the bound `4 * m + 5`.
The three hypotheses are bounded by the manuscript's decomposition defect. -/
theorem exists_indicator_partition_of_decomposition {m : ℕ} (hm : 0 < m)
    {a : Set R.carrier} (ha : MeasurableSet a) (e : Fin m → E) {d : ℝ}
    (hsum : ‖R.indicator ha - ∑ i, e i‖ ≤ d)
    (hclip : ∀ i, ‖|e i| - e i‖ + ‖e i - (e i ⊓ R.indicator ha)‖ ≤ d)
    (hcomp : ∀ i, ‖e i ⊓ (R.indicator ha - e i)‖ ≤ d) :
    ∃ (p : Fin m → Set R.carrier) (hp : ∀ i, MeasurableSet (p i)),
      Pairwise (Disjoint on p) ∧ (⋃ i, p i) = a ∧
        ∀ i, ‖e i - R.indicator (hp i)‖ ≤ (4 * (m : ℝ) + 5) * d ∧
          ‖R.indicator (hp i)‖ ≤ ‖R.indicator ha‖ := by
  classical
  let f := R.indicator ha
  let z (i : Fin m) := (e i ⊔ 0) ⊓ f
  have hz (i : Fin m) : 0 ≤ z i := le_inf le_sup_right (R.indicator_nonneg ha)
  have hzf (i : Fin m) : z i ≤ f := inf_le_right
  have hez (i : Fin m) : ‖e i - z i‖ ≤ d := (componentClipping_norm_le (e i) f).trans (hclip i)
  have herror (i : Fin m) : ‖z i ⊓ (f - z i)‖ ≤ 3 * d := by
    have he' : ‖z i - e i‖ ≤ d := by rw [norm_sub_rev]; exact hez i
    have he'' : ‖(f - z i) - (f - e i)‖ ≤ d := by
      rw [show (f - z i) - (f - e i) = e i - z i by abel]
      exact hez i
    calc
      ‖z i ⊓ (f - z i)‖ ≤
          ‖e i ⊓ (f - e i)‖ + ‖(z i ⊓ (f - z i)) - (e i ⊓ (f - e i))‖ := by
        rw [add_comm]
        exact norm_le_norm_sub_add _ _
      _ ≤ ‖e i ⊓ (f - e i)‖ + (‖z i - e i‖ + ‖(f - z i) - (f - e i)‖) :=
        add_le_add le_rfl (norm_inf_sub_inf_le_add_norm _ _ _ _)
      _ ≤ _ := by linarith [hcomp i]
  choose b hb hba hzb using fun i => exists_threshold_indicator R ha (hz i) (hzf i)
  have heb (i : Fin m) : ‖e i - R.indicator (hb i)‖ ≤ 4 * d := by
    have h := norm_sub_le_norm_sub_add_norm_sub (e i) (z i) (R.indicator (hb i))
    linarith [hez i, (hzb i).trans (herror i)]
  obtain ⟨p, hp, hd, hcover, hrepair⟩ := repair_indicators R hm ha b hb hba
  refine ⟨p, hp, hd, hcover, fun i => ⟨?_, ?_⟩⟩
  · have hperturb := norm_sub_sum_le f e (fun j => R.indicator (hb j))
    have hperturb' : (∑ j, ‖e j - R.indicator (hb j)‖) ≤ (m : ℝ) * (4 * d) := by
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => heb i)
    have h := norm_sub_le_norm_sub_add_norm_sub (e i) (R.indicator (hb i)) (R.indicator (hp i))
    linarith [heb i, hrepair i]
  · have hpa := (subset_iUnion p i).trans hcover.le
    have hi := R.indicator_nonneg (hp i)
    have hle := R.indicator_mono (hp i) ha hpa
    exact norm_le_norm_of_abs_le_abs (by rw [abs_of_nonneg hi, abs_of_nonneg (hi.trans hle)]; exact hle)

end Correction

section PrincipalBand

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ConditionallyCompleteLattice E] [RealBanachLattice E] {u : E} (hu : 0 ≤ u)
  (R : BandRepresentation (principalBandSublattice u hu).Space (principalBandUnit u hu))

local instance principalBandCorrectionMeasurable : MeasurableSpace R.carrier := R.measurable

/-- A correction for tuples in a principal band also corrects ambient
tuples. Projection preserves the decomposition bounds, and clipping
bounds the distance from each original witness to its projection. -/
theorem principalBand_correction_of_ambient {m : ℕ} {Cell : Type*}
    (f : (principalBandSublattice u hu).Space) (hf₀ : 0 ≤ f)
    (indicator : Cell → (principalBandSublattice u hu).Space)
    (valid : (Fin m → Cell) → Prop)
    (correct : ∀ (e : Fin m → (principalBandSublattice u hu).Space) (d : ℝ),
      ‖f - ∑ i, e i‖ ≤ d →
      (∀ i, ‖|e i| - e i‖ + ‖e i - (e i ⊓ f)‖ ≤ d) →
      (∀ i, ‖e i ⊓ (f - e i)‖ ≤ d) →
      ∃ p, valid p ∧ ∀ i, ‖e i - indicator (p i)‖ ≤ (4 * (m : ℝ) + 5) * d ∧
        ‖indicator (p i)‖ ≤ ‖f‖)
    (e : Fin m → E) {d : ℝ}
    (hsum : ‖f.1 - ∑ i, e i‖ ≤ d)
    (hclip : ∀ i, ‖|e i| - e i‖ + ‖e i - (e i ⊓ f.1)‖ ≤ d)
    (hcomp : ∀ i, ‖e i ⊓ (f.1 - e i)‖ ≤ d) :
    ∃ p, valid p ∧ ∀ i, ‖e i - (indicator (p i)).1‖ ≤ (4 * (m : ℝ) + 6) * d ∧
      ‖(indicator (p i)).1‖ ≤ ‖f.1‖ := by
  classical
  let S := principalBandSublattice u hu
  letI := S.spaceRealBanachLattice
  let P := principalBandProjection u hu
  have hfband : f.1 ∈ principalBand u := by
    rw [← principalBandSublattice_coe hu]
    exact f.2
  have hPf : P f.1 = f.1 := principalBandProjection_eq_self hu hfband
  have hPabs (x : E) : P |x| = |P x| := (carrierCandidateLatticeLinearMap u hu).map_latticeAbs x
  have hPinf (x y : E) : P (x ⊓ y) = P x ⊓ P y := (carrierCandidateLatticeLinearMap u hu).map_inf x y
  let y (i : Fin m) : S.Space := ⟨P (e i), by
    change P (e i) ∈ (S : Set E)
    rw [principalBandSublattice_coe hu, ← principalBandProjection_range hu]
    exact ⟨e i, rfl⟩⟩
  have hy (i : Fin m) : (y i).1 = P (e i) := rfl
  have hysum : ‖f - ∑ i, y i‖ ≤ d := by
    have hproj := (principalBandProjection_norm_le hu (f.1 - ∑ i, e i)).trans hsum
    rw [show principalBandProjection u hu (f.1 - ∑ i, e i) = P (f.1 - ∑ i, e i) by rfl,
      map_sub, hPf, map_sum] at hproj
    change ‖f.1 - (↑(∑ i, y i) : E)‖ ≤ d
    rw [show (↑(∑ i, y i) : E) = ∑ i, (y i).1 from
      map_sum S.inclusion.toLinearIsometry.toLinearMap _ _]
    simpa only [hy] using hproj
  have hyclip (i : Fin m) :
      ‖|y i| - y i‖ + ‖y i - (y i ⊓ f)‖ ≤ d := by
    have h₁ := principalBandProjection_norm_le hu (|e i| - e i)
    have h₂ := principalBandProjection_norm_le hu (e i - (e i ⊓ f.1))
    change ‖P (|e i| - e i)‖ ≤ _ at h₁
    change ‖P (e i - (e i ⊓ f.1))‖ ≤ _ at h₂
    rw [map_sub, hPabs] at h₁
    rw [map_sub, hPinf, hPf] at h₂
    change ‖|P (e i)| - P (e i)‖ + ‖P (e i) - (P (e i) ⊓ f.1)‖ ≤ d
    exact (add_le_add h₁ h₂).trans (hclip i)
  have hycomp (i : Fin m) : ‖y i ⊓ (f - y i)‖ ≤ d := by
    have h := (principalBandProjection_norm_le hu (e i ⊓ (f.1 - e i))).trans (hcomp i)
    change ‖P (e i ⊓ (f.1 - e i))‖ ≤ _ at h
    rw [hPinf, map_sub, hPf] at h
    exact h
  obtain ⟨p, hp, hcorr⟩ := correct y d hysum hyclip hycomp
  refine ⟨p, hp, fun i => ⟨?_, (hcorr i).2⟩⟩
  have hnonneg : 0 ≤ f.1 := hf₀
  let z := (e i ⊔ 0) ⊓ f.1
  have hz₀ : 0 ≤ z := le_inf le_sup_right hnonneg
  have hz₁ : z ≤ f.1 := inf_le_right
  have hz : z ∈ principalBand u := by
    apply mem_principalBand_iff.mpr
    intro w hw
    apply LatticeDisjoint.of_abs_le_left _ (mem_principalBand_iff.mp hfband w hw)
    rwa [abs_of_nonneg hz₀, abs_of_nonneg hnonneg]
  have hdist : ‖e i - P (e i)‖ ≤ d :=
    (principalBandProjection_sub_norm_le hu (e i) hz).trans
      ((componentClipping_norm_le (e i) f.1).trans (hclip i))
  have hc : ‖P (e i) - (indicator (p i)).1‖ ≤ (4 * (m : ℝ) + 5) * d := (hcorr i).1
  have htri := norm_sub_le_norm_sub_add_norm_sub (e i) (P (e i)) (indicator (p i)).1
  linarith

/-- Correct ambient witnesses in the coordinates of a principal band. The
projection preserves the lattice operations in the defect and is contractive.
Clipping bounds the distance from each witness to its projection. -/
theorem exists_principalBand_indicator_partition_of_decomposition {m : ℕ} (hm : 0 < m)
    {a : Set R.carrier} (ha : MeasurableSet a) (e : Fin m → E) {d : ℝ}
    (hsum : ‖(R.indicator ha).1 - ∑ i, e i‖ ≤ d)
    (hclip : ∀ i, ‖|e i| - e i‖ + ‖e i - (e i ⊓ (R.indicator ha).1)‖ ≤ d)
    (hcomp : ∀ i, ‖e i ⊓ ((R.indicator ha).1 - e i)‖ ≤ d) :
    ∃ (p : Fin m → Set R.carrier) (hp : ∀ i, MeasurableSet (p i)),
      Pairwise (Disjoint on p) ∧ (⋃ i, p i) = a ∧
        ∀ i, ‖e i - (R.indicator (hp i)).1‖ ≤ (4 * (m : ℝ) + 6) * d ∧
          ‖(R.indicator (hp i)).1‖ ≤ ‖(R.indicator ha).1‖ := by
  letI := (principalBandSublattice u hu).spaceRealBanachLattice
  let Cell := {s : Set R.carrier // MeasurableSet s}
  let valid (p : Fin m → Cell) := Pairwise (Disjoint on fun i => (p i).1) ∧ (⋃ i, (p i).1) = a
  obtain ⟨p, hp, hcorr⟩ := principalBand_correction_of_ambient hu (R.indicator ha)
    (show 0 ≤ R.indicator ha from R.indicator_nonneg ha)
    (fun b : Cell => R.indicator b.2) valid (by
      intro y δ hy hcy hdy
      obtain ⟨b, hb, hd, hcover, hcorr⟩ :=
        exists_indicator_partition_of_decomposition R hm ha y hy hcy hdy
      exact ⟨fun i => ⟨b i, hb i⟩, ⟨hd, hcover⟩, hcorr⟩) e hsum hclip hcomp
  exact ⟨fun i => (p i).1, fun i => (p i).2, hp.1, hp.2, hcorr⟩

end PrincipalBand

end
end Axioms2
