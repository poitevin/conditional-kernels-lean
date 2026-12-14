import NakanoLattices.Reconstruction.OrderBandCoordinates
import Mathlib.Order.CompleteBooleanAlgebra

/-! Complete Boolean operations on the original lattice bands. -/

namespace NakanoLattices.BandEvents

open GurarijBanachLattice Set

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ConditionallyCompleteLattice E] [RealBanachLattice E]

/-- The least band containing the union, computed by taking two disjoint complements. -/
def joinBands (S : Set (BandEvents E)) : BandEvents E :=
  ⟨latticeDisjointComplement (latticeDisjointComplement {x | ∃ A ∈ S, x ∈ A.1}),
    isOrderClosedIdeal_disjointComplement _⟩

theorem isLUB_joinBands (S : Set (BandEvents E)) : IsLUB S (joinBands S) := by
  refine ⟨fun A hA x hx => ?_, fun A hA => ?_⟩
  · exact subset_latticeDisjointComplement_latticeDisjointComplement _ ⟨A, hA, hx⟩
  · change latticeDisjointComplement (latticeDisjointComplement {x | ∃ A ∈ S, x ∈ A.1}) ⊆ A.1
    have hsub : {x | ∃ A ∈ S, x ∈ A.1} ⊆ A.1 := fun _ ⟨B, hB, hx⟩ => hA hB hx
    exact (latticeDisjointComplement_antitone (latticeDisjointComplement_antitone hsub)).trans
      A.2.isLatticeBand.le

/-- The intersection of any family of bands, including the empty family. -/
def meetBands (S : Set (BandEvents E)) : BandEvents E :=
  ⟨{x | ∀ A ∈ S, x ∈ A.1},
    { zero_mem := fun A _ => A.2.zero_mem
      add_mem := fun hx hy A hA => A.2.add_mem (hx A hA) (hy A hA)
      smul_mem := by
        intro c x hx A hA
        exact A.2.smul_mem c (hx A hA)
      solid := by
        intro x y hy hxy A hA
        exact A.2.solid (hy A hA) hxy
      isLUB_mem := fun hne hsub hsup A hA =>
        A.2.isLUB_mem hne (fun x hx => hsub hx A hA) hsup }⟩

omit [RealBanachLattice E] in
theorem isGLB_meetBands (S : Set (BandEvents E)) : IsGLB S (meetBands S) :=
  ⟨fun _ hA _ hx => hx _ hA, fun _ hA _ hx _ hB => hA hB hx⟩

/-- Boolean complementation is disjoint complementation inside the original lattice. -/
def disjointCompl (A : BandEvents E) : BandEvents E :=
  ⟨latticeDisjointComplement A.1, isOrderClosedIdeal_disjointComplement A.1⟩

@[implicit_reducible]
private def orderCompleteLattice : CompleteLattice (BandEvents E) := by
  letI : SupSet (BandEvents E) := ⟨joinBands⟩
  exact
    { top := wholeBand
      bot := zeroBand
      le_top := le_wholeBand
      bot_le := zeroBand_le
      sInf := meetBands
      isGLB_sInf := isGLB_meetBands
      inf := fun A B => meetBands {A, B}
      le_inf := fun a b c hab hac => (isGLB_meetBands {b, c}).2 (by simp [hab, hac])
      inf_le_left := fun A B => (isGLB_meetBands {A, B}).1 (mem_insert _ _)
      inf_le_right := fun A B => (isGLB_meetBands {A, B}).1 (mem_insert_of_mem _ (mem_singleton _))
      __ := completeLatticeOfSup (BandEvents E) isLUB_joinBands }

attribute [local instance] orderCompleteLattice

theorem mem_inf {A B : BandEvents E} {x : E} :
    x ∈ (A ⊓ B).1 ↔ x ∈ A.1 ∧ x ∈ B.1 := by
  change (∀ C ∈ ({A, B} : Set (BandEvents E)), x ∈ C.1) ↔ _
  simp

private theorem disjoint_join {A B : BandEvents E} {x : E}
    (hA : x ∈ (disjointCompl A).1) (hB : x ∈ (disjointCompl B).1) :
    x ∈ latticeDisjointComplement {y | ∃ C ∈ ({A, B} : Set (BandEvents E)), y ∈ C.1} := by
  rintro y ⟨C, hC, hy⟩
  simp only [mem_insert_iff, mem_singleton_iff] at hC
  rcases hC with rfl | rfl
  · exact hA hy
  · exact hB hy

private theorem mem_of_nonneg_le {A : BandEvents E} {x y : E}
    (hy : 0 ≤ y) (h : x ≤ y) (hx : 0 ≤ x) (hyA : y ∈ A.1) : x ∈ A.1 :=
  A.2.solid hyA (by rwa [abs_of_nonneg hx, abs_of_nonneg hy])

private theorem bandJoin_decomposition {A B : BandEvents E} {x : E} (hx : 0 ≤ x)
    (hjoin : x ∈ (A ⊔ B).1) :
    ∃ y ∈ A.1, ∃ z ∈ B.1, 0 ≤ y ∧ y ≤ x ∧ 0 ≤ z ∧ z ≤ x ∧ x = y + z := by
  let y := A.positiveProjection x
  obtain ⟨hyA, hy, hyx, hrA⟩ := A.positiveProjection_spec hx
  let r := x - y
  have hr : 0 ≤ r := sub_nonneg.mpr hyx
  have hrx : r ≤ x := sub_le_self _ hy
  let z := B.positiveProjection r
  obtain ⟨hzB, hz, hzr, hwB⟩ := B.positiveProjection_spec hr
  let w := r - z
  have hw : 0 ≤ w := sub_nonneg.mpr hzr
  have hwr : w ≤ r := sub_le_self _ hz
  have hwA : w ∈ (disjointCompl A).1 :=
    mem_of_nonneg_le hr hwr hw hrA
  have hwJoin : w ∈ (A ⊔ B).1 := mem_of_nonneg_le hx (hwr.trans hrx) hw hjoin
  have hwzero : w = 0 := (hwJoin (disjoint_join hwA hwB)).eq_zero_of_self
  refine ⟨y, hyA, z, hzB, hy, hyx, hz, hzr.trans hrx, ?_⟩
  have hrz : x - y = z := sub_eq_zero.mp hwzero
  exact (sub_eq_iff_eq_add.mp hrz).trans (add_comm z y)

private theorem band_inf_sup_le (C A B : BandEvents E) :
    C ⊓ (A ⊔ B) ≤ C ⊓ A ⊔ C ⊓ B := by
  intro x hx
  obtain ⟨hxC, hxAB⟩ := mem_inf.mp hx
  have hx'C : |x| ∈ C.1 := C.2.solid hxC (by rw [abs_abs])
  have hx'AB : |x| ∈ (A ⊔ B).1 := (A ⊔ B).2.solid hxAB (by rw [abs_abs])
  obtain ⟨y, hyA, z, hzB, hy, hyx, hz, hzx, heq⟩ :=
    bandJoin_decomposition (abs_nonneg x) hx'AB
  let T := C ⊓ A ⊔ C ⊓ B
  have hyT : y ∈ T.1 := (le_sup_left : C ⊓ A ≤ T)
    (mem_inf.mpr ⟨mem_of_nonneg_le (abs_nonneg x) hyx hy hx'C, hyA⟩)
  have hzT : z ∈ T.1 := (le_sup_right : C ⊓ B ≤ T)
    (mem_inf.mpr ⟨mem_of_nonneg_le (abs_nonneg x) hzx hz hx'C, hzB⟩)
  exact T.2.solid (heq ▸ T.2.add_mem hyT hzT : |x| ∈ T.1) (by rw [abs_abs])

/-- The complete Boolean algebra of bands in the original inclusion order.
Its operations come from intersections, disjoint complements, and band projections. -/
@[implicit_reducible]
def orderCompleteBooleanAlgebra : CompleteBooleanAlgebra (BandEvents E) where
  __ := orderCompleteLattice
  toBooleanAlgebra :=
    { __ := DistribLattice.ofInfSupLe band_inf_sup_le
      top := wholeBand
      bot := zeroBand
      le_top := le_wholeBand
      bot_le := zeroBand_le
      compl := disjointCompl
      inf_compl_le_bot := by
        intro A x hx
        obtain ⟨hxA, hxC⟩ := mem_inf.mp hx
        exact (mem_zeroBand x).mpr ((hxC hxA).eq_zero_of_self)
      top_le_sup_compl := by
        intro A x _
        suffices h : |x| ∈ (A ⊔ disjointCompl A).1 from
          (A ⊔ disjointCompl A).2.solid h (by rw [abs_abs])
        let p := A.positiveProjection |x|
        have hp := A.positiveProjection_spec (abs_nonneg x)
        have hy : p ∈ (A ⊔ disjointCompl A).1 :=
          (le_sup_left : A ≤ A ⊔ disjointCompl A) hp.1
        have hr : |x| - p ∈ (A ⊔ disjointCompl A).1 :=
          (le_sup_right : disjointCompl A ≤ A ⊔ disjointCompl A) hp.2.2.2
        simpa only [sub_add_cancel] using (A ⊔ disjointCompl A).2.add_mem hr hy }


theorem positiveProjection_mono_band {u : E} (hu : 0 ≤ u) :
    Monotone (fun A : BandEvents E => A.positiveProjection u) := by
  intro A B hAB
  obtain ⟨hA, hnonneg, hle, _⟩ := A.positiveProjection_spec hu
  exact le_csSup ⟨u, fun _ hx => hx.2.2⟩ ⟨hAB hA, hnonneg, hle⟩

@[simp]
theorem positiveProjection_zeroBand {u : E} (hu : 0 ≤ u) :
    (zeroBand : BandEvents E).positiveProjection u = 0 :=
  (mem_zeroBand _).mp (zeroBand.positiveProjection_spec hu).1

@[simp]
theorem positiveProjection_wholeBand {u : E} (hu : 0 ≤ u) :
    (wholeBand : BandEvents E).positiveProjection u = u := by
  apply wholeBand.positiveProjection_eq_of_decomposition hu (mem_univ _)
  rw [sub_self]
  exact (isOrderClosedIdeal_disjointComplement _).zero_mem

theorem positiveProjection_eq_zero_iff {u : E} (hu : 0 ≤ u)
    (hweak : ∀ y : E, LatticeDisjoint y u → y = 0) (A : BandEvents E) :
    A.positiveProjection u = 0 ↔ A = zeroBand := by
  refine ⟨fun h => le_antisymm ?_ (zeroBand_le _), fun h => h ▸ positiveProjection_zeroBand hu⟩
  have hc := (A.positiveProjection_spec hu).2.2.2
  rw [h, sub_zero] at hc
  exact fun x hx => (mem_zeroBand x).mpr (hweak x (hc hx).symm)

/-- A nonempty join of bands projects the positive anchor to the supremum of
the projections onto the individual bands. -/
theorem isLUB_positiveProjection_joinBands {u : E} (hu : 0 ≤ u)
    {S : Set (BandEvents E)} (hne : S.Nonempty) :
    IsLUB ((fun A : BandEvents E => A.positiveProjection u) '' S) ((joinBands S).positiveProjection u) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    exact positiveProjection_mono_band hu ((isLUB_joinBands S).1 hA)
  · intro w hw
    obtain ⟨A, hA⟩ := hne
    have hw0 : 0 ≤ w := ((A.positiveProjection_spec hu).2.1).trans (hw ⟨A, hA, rfl⟩)
    let z := w ⊓ u
    have hz : 0 ≤ z := le_inf hw0 hu
    let P := joinBands S
    have hrem : u - z ∈ latticeDisjointComplement P.1 := by
      change u - z ∈ latticeDisjointComplement
        (latticeDisjointComplement (latticeDisjointComplement {x | ∃ A ∈ S, x ∈ A.1}))
      rw [latticeDisjointComplement_triple]
      rintro x ⟨B, hB, hx⟩
      obtain ⟨_, _, hle, hc⟩ := B.positiveProjection_spec hu
      have hBz : B.positiveProjection u ≤ z := le_inf (hw ⟨B, hB, rfl⟩) hle
      exact ((hc hx).of_abs_le_left (by
        rw [abs_of_nonneg (sub_nonneg.mpr inf_le_right), abs_of_nonneg (sub_nonneg.mpr hle)]
        exact sub_le_sub_left hBz u))
    obtain ⟨hp, _, hle, hq⟩ := P.positiveProjection_spec hz
    have hsum : u - P.positiveProjection z ∈ latticeDisjointComplement P.1 := by
      rw [show u - P.positiveProjection z = (u - z) + (z - P.positiveProjection z) by abel]
      exact (isOrderClosedIdeal_disjointComplement P.1).add_mem hrem hq
    change P.positiveProjection u ≤ w
    rw [P.positiveProjection_eq_of_decomposition hu hp hsum]
    exact hle.trans inf_le_left

theorem positiveProjection_iSup_isLUB {ι : Type*} [Nonempty ι] {u : E} (hu : 0 ≤ u)
    (a : ι → BandEvents E) :
    letI := orderCompleteBooleanAlgebra (E := E)
    IsLUB (range fun i => (a i).positiveProjection u) ((⨆ i, a i).positiveProjection u) := by
  simpa only [← range_comp, Function.comp_def] using
    isLUB_positiveProjection_joinBands hu (range_nonempty a)

theorem positiveProjection_latticeDisjoint {u : E} (hu : 0 ≤ u) {A B : BandEvents E} :
    letI := orderCompleteBooleanAlgebra (E := E)
    Disjoint A B → LatticeDisjoint (A.positiveProjection u) (B.positiveProjection u) := by
  intro hAB
  obtain ⟨hpA, hp, _, _⟩ := A.positiveProjection_spec hu
  obtain ⟨hqB, hq, _, _⟩ := B.positiveProjection_spec hu
  have hinf := le_inf hp hq
  have hm : A.positiveProjection u ⊓ B.positiveProjection u ∈ (A ⊓ B).1 := mem_inf.mpr
    ⟨mem_of_nonneg_le hp inf_le_left hinf hpA, mem_of_nonneg_le hq inf_le_right hinf hqB⟩
  rw [disjoint_iff.mp hAB] at hm
  unfold LatticeDisjoint
  rw [abs_of_nonneg hp, abs_of_nonneg hq]
  exact (mem_zeroBand _).mp hm

theorem positiveProjection_sup_of_disjoint {u : E} (hu : 0 ≤ u) {A B : BandEvents E} :
    letI := orderCompleteBooleanAlgebra (E := E)
    Disjoint A B → (A ⊔ B).positiveProjection u = A.positiveProjection u + B.positiveProjection u := by
  intro hAB
  let p := A.positiveProjection u
  let q := B.positiveProjection u
  have hLUB := isLUB_positiveProjection_joinBands hu
    (show ({A, B} : Set (BandEvents E)).Nonempty from ⟨A, mem_insert _ _⟩)
  rw [image_insert_eq, image_singleton] at hLUB
  change IsLUB ({p, q} : Set E) ((A ⊔ B).positiveProjection u) at hLUB
  have hzero := positiveProjection_latticeDisjoint hu hAB
  change |p| ⊓ |q| = 0 at hzero
  rw [abs_of_nonneg (A.positiveProjection_spec hu).2.1,
    abs_of_nonneg (B.positiveProjection_spec hu).2.1] at hzero
  have hadd := inf_add_sup p q
  rw [hzero, zero_add] at hadd
  exact (hLUB.unique isLUB_pair).trans hadd

end
end NakanoLattices.BandEvents
