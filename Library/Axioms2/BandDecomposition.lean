import Axioms2.PrincipalBand
import Mathlib.Order.Zorn

/-! The disjoint principal-band decomposition used in the global representation. -/

namespace Axioms2

open GurarijBanachLattice Filter
open scoped Topology

universe v

/-- Nonzero positive generators of pairwise disjoint principal bands whose
common disjoint complement is zero. -/
structure PrincipalBandCover (E : Type v) [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] where
  Index : Type v
  generator : Index → E
  nonneg : ∀ i, 0 ≤ generator i
  ne_zero : ∀ i, generator i ≠ 0
  pairwise : Pairwise fun i j => LatticeDisjoint (generator i) (generator j)
  separates : ∀ {x : E}, 0 ≤ x → (∀ i, LatticeDisjoint x (generator i)) → x = 0

noncomputable def maximalPrincipalBandCover (E : Type v) [AddCommGroup E]
    [Lattice E] [IsOrderedAddMonoid E] : PrincipalBandCover E := by
  classical
  let admissible : Set (Set E) :=
    {s | (∀ x ∈ s, 0 ≤ x ∧ x ≠ 0) ∧ s.Pairwise LatticeDisjoint}
  have hex : ∃ s, Maximal (· ∈ admissible) s := by
    apply zorn_subset
    intro c hc hchain
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · intro x hx
      obtain ⟨s, hs, hxs⟩ := Set.mem_sUnion.mp hx
      exact (hc hs).1 x hxs
    · intro x hx y hy hxy
      obtain ⟨s, hs, hxs⟩ := Set.mem_sUnion.mp hx
      obtain ⟨t, ht, hyt⟩ := Set.mem_sUnion.mp hy
      rcases hchain.total hs ht with hst | hts
      · exact (hc ht).2 (hst hxs) hyt hxy
      · exact (hc hs).2 hxs (hts hyt) hxy
  let s := hex.choose
  have hs := hex.choose_spec
  refine ⟨s, Subtype.val, fun i => (hs.prop.1 i i.property).1,
    fun i => (hs.prop.1 i i.property).2, ?_, ?_⟩
  · intro i j hij
    exact hs.prop.2 i.property j.property (Subtype.val_injective.ne hij)
  · intro x hx h
    by_contra hne
    have hinsert : insert x s ∈ admissible := by
      refine ⟨?_, ?_⟩
      · intro y hy
        rcases Set.mem_insert_iff.mp hy with rfl | hy
        · exact ⟨hx, hne⟩
        · exact hs.prop.1 y hy
      · intro y hy z hz hyz
        rcases Set.mem_insert_iff.mp hy with hyeq | hys
        · rcases Set.mem_insert_iff.mp hz with hzeq | hzs
          · exact (hyz (hyeq.trans hzeq.symm)).elim
          · exact hyeq ▸ h ⟨z, hzs⟩
        · rcases Set.mem_insert_iff.mp hz with hzeq | hzs
          · exact hzeq ▸ (h ⟨y, hys⟩).symm
          · exact hs.prop.2 hys hzs hyz
    have hxs := hs.2 hinsert (Set.subset_insert x s) (Set.mem_insert x s)
    exact hne (h ⟨x, hxs⟩).eq_zero_of_self

namespace PrincipalBandCover

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ConditionallyCompleteLattice E] [IsOrderedAddMonoid E] [IsOrderedModule ℝ E]
  [HasSolidNorm E] (C : PrincipalBandCover E)

noncomputable def projection (i : C.Index) : E →L[ℝ] E :=
  principalBandProjection (C.generator i) (C.nonneg i)

theorem projection_mem (i : C.Index) (x : E) :
    C.projection i x ∈ principalBand (C.generator i) := by
  rw [← principalBandProjection_range (C.nonneg i)]
  exact ⟨x, rfl⟩

omit [NormedSpace ℝ E] [IsOrderedModule ℝ E] [HasSolidNorm E] in
theorem disjoint_of_mem {i j : C.Index} (hij : i ≠ j) {x y : E}
    (hx : x ∈ principalBand (C.generator i))
    (hy : y ∈ principalBand (C.generator j)) : LatticeDisjoint x y :=
  (mem_principalBand_iff.mp hy x
    (mem_principalBand_iff.mp hx (C.generator j) (C.pairwise hij.symm))).symm

theorem projection_of_mem_ne {i j : C.Index} (hij : i ≠ j) {x : E}
    (hx : x ∈ principalBand (C.generator j)) : C.projection i x = 0 :=
  (principalBandProjection_eq_zero_iff (C.nonneg i) x).mpr
    (mem_principalBand_iff.mp hx _ (C.pairwise hij))

/-- Only the component belonging to the selected band contributes to its
projection of a finite sum. -/
theorem projection_sum [DecidableEq C.Index] (s : Finset C.Index) (f : C.Index → E)
    (hf : ∀ j, f j ∈ principalBand (C.generator j)) (i : C.Index) :
    C.projection i (∑ j ∈ s, f j) = if i ∈ s then f i else 0 := by
  classical
  rw [map_sum]
  split_ifs with hi
  · rw [Finset.sum_eq_single i]
    · exact principalBandProjection_eq_self (C.nonneg i) (hf i)
    · exact fun j _ hji => C.projection_of_mem_ne hji.symm (hf j)
    · exact fun h => (h hi).elim
  · exact Finset.sum_eq_zero fun j hj =>
      C.projection_of_mem_ne (fun (h : i = j) => hi (h.symm ▸ hj)) (hf j)

private theorem finite_sum_le {x : E} (hx : 0 ≤ x) (s : Finset C.Index) :
    ∑ i ∈ s, C.projection i x ≤ x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hx
  | @insert i s hi ih =>
    have hp : C.projection i (∑ j ∈ s, C.projection j x) = 0 := by
      rw [C.projection_sum s (fun j => C.projection j x) (fun j => C.projection_mem j x),
        if_neg hi]
    have hres := principalBandProjection_complement_nonneg (C.nonneg i)
      (sub_nonneg.mpr ih)
    change 0 ≤ (x - ∑ j ∈ s, C.projection j x) -
      C.projection i (x - ∑ j ∈ s, C.projection j x) at hres
    rw [map_sub, hp, sub_zero] at hres
    rw [Finset.sum_insert hi, ← le_sub_iff_add_le]
    exact sub_nonneg.mp hres

variable [CompleteSpace E]

private theorem tendsto_sum_of_nonneg (hE : DisjointSequencesAreNormNull E)
    {x : E} (hx : 0 ≤ x) :
    Tendsto (fun s : Finset C.Index => ∑ i ∈ s, C.projection i x) atTop (𝓝 x) := by
  classical
  let f (s : Finset C.Index) := ∑ i ∈ s, C.projection i x
  have hm : Monotone f := fun _ _ hst =>
    Finset.sum_le_sum_of_subset_of_nonneg hst fun i _ _ =>
      principalBandProjection_nonneg (C.nonneg i) hx
  obtain ⟨y, hy⟩ := tendsto_of_monotone_bddAbove hE hm ⟨x, C.finite_sum_le hx⟩
  have hle : y ≤ x := le_of_tendsto' hy (C.finite_sum_le hx)
  have hproj (i : C.Index) : C.projection i y = C.projection i x := by
    apply tendsto_nhds_unique ((C.projection i).continuous.continuousAt.tendsto.comp hy)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({i} : Finset C.Index)] with s hs
    rw [Function.comp_apply, show f s = ∑ j ∈ s, C.projection j x from rfl,
      C.projection_sum s (fun j => C.projection j x) (fun j => C.projection_mem j x),
      if_pos (Finset.singleton_subset_iff.mp hs)]
  have hzero := C.separates (sub_nonneg.mpr hle) fun i =>
    (principalBandProjection_eq_zero_iff (C.nonneg i) (x - y)).mp (by
      change C.projection i (x - y) = 0
      rw [map_sub, hproj, sub_self])
  simpa only [(sub_eq_zero.mp hzero).symm] using hy

/-- The finite sums of band projections converge in norm to the original
vector, with finite subsets directed by inclusion. -/
theorem tendsto_sum (hE : DisjointSequencesAreNormNull E) (x : E) :
    Tendsto (fun s : Finset C.Index => ∑ i ∈ s, C.projection i x) atTop (𝓝 x) := by
  have h := (C.tendsto_sum_of_nonneg hE (posPart_nonneg x)).sub
    (C.tendsto_sum_of_nonneg hE (negPart_nonneg x))
  rw [posPart_sub_negPart] at h
  convert h using 1
  funext s
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [← map_sub, posPart_sub_negPart]

/-- Each vector has at most countably many nonzero band components. -/
theorem countable_support (hE : DisjointSequencesAreNormNull E) (x : E) :
    (fun i => C.projection i x).support.Countable :=
  (show HasSum (fun i => C.projection i x) x from C.tendsto_sum hE x).summable.countable_support

end PrincipalBandCover
end Axioms2
