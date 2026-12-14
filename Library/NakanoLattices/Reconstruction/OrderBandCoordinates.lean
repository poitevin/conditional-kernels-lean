import Axioms2.PrincipalBand
import NakanoFoundations.CutData
import NakanoLattices.MeasureAlgebras.SupportBands
import Mathlib.Analysis.SpecificLimits.Basic

/-! Rational cuts on the bands of a vector lattice with a positive weak unit. -/

namespace NakanoLattices

open Axioms2 ConditionalKernelsNondividing Filter GurarijBanachLattice Set
open scoped Topology

noncomputable section

/-- Events are the order-closed ideals of the original real vector lattice. -/
abbrev BandEvents (E : Type*) [AddCommGroup E] [Module ℝ E] [Lattice E] :=
  {A : Set E // IsOrderClosedIdeal A}

namespace BandEvents

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ConditionallyCompleteLattice E] [RealBanachLattice E]

private theorem projection_abs_eq_zero_iff (y x : E) :
    principalBandProjection |y| (abs_nonneg y) x = 0 ↔ LatticeDisjoint x y := by
  rw [principalBandProjection_eq_zero_iff]
  simp only [LatticeDisjoint, abs_abs]

theorem isOrderClosedIdeal_disjointComplement (S : Set E) :
    IsOrderClosedIdeal (latticeDisjointComplement S) where
  zero_mem := fun _ _ => LatticeDisjoint.zero_left _
  add_mem := by
    intro x z hx hz y hy
    apply (projection_abs_eq_zero_iff y (x + z)).mp
    rw [map_add, (projection_abs_eq_zero_iff y x).mpr (hx hy),
      (projection_abs_eq_zero_iff y z).mpr (hz hy), add_zero]
  smul_mem := by
    intro c x hx y hy
    apply (projection_abs_eq_zero_iff y (c • x)).mp
    rw [map_smul, (projection_abs_eq_zero_iff y x).mpr (hx hy), smul_zero]
  solid := by
    intro f g hg hfg y hy
    exact (hg hy).of_abs_le_left hfg
  isLUB_mem := by
    intro T z hT hsub hz y hy
    let P := principalBandProjection |y| (abs_nonneg y)
    have hP : Monotone P := (carrierCandidateLatticeLinearMap |y| (abs_nonneg y)).monotone
    have hQ : Monotone (fun x => x - P x) :=
      (carrierCandidateComplementLatticeLinearMap |y| (abs_nonneg y)).monotone
    have hzero (x : E) (hx : x ∈ T) : P x = 0 :=
      (projection_abs_eq_zero_iff y x).mpr ((hsub hx) hy)
    have hzle : z ≤ z - P z := hz.2 (fun x hx => by
      simpa only [hzero x hx, sub_zero] using hQ (hz.1 hx))
    obtain ⟨x, hx⟩ := hT
    have hnonneg : 0 ≤ P z := (hzero x hx).symm.le.trans (hP (hz.1 hx))
    apply (projection_abs_eq_zero_iff y z).mp
    apply le_antisymm _ hnonneg
    exact (add_le_add_iff_left z).mp (by simpa only [add_zero] using (le_sub_iff_add_le).mp hzle)

/-- The least band containing a vector, as an event of the original lattice. -/
def generated (x : E) : BandEvents E :=
  ⟨principalBand x, isOrderClosedIdeal_disjointComplement (latticeDisjointComplement {x})⟩

theorem generated_le_iff (x : E) (A : BandEvents E) : generated x ≤ A ↔ x ∈ A.1 :=
  principalBand_subset_iff A.2.isLatticeBand

/-- The zero band. -/
def zeroBand : BandEvents E := generated (0 : E)

theorem mem_zeroBand (x : E) : x ∈ (zeroBand : BandEvents E).1 ↔ x = 0 := by
  change x ∈ principalBand (0 : E) ↔ x = 0
  refine ⟨fun h => ((mem_principalBand_iff.mp h) x (LatticeDisjoint.zero_right x)).eq_zero_of_self, ?_⟩
  rintro rfl
  exact zero_mem_principalBand 0

theorem zeroBand_le (A : BandEvents E) : zeroBand ≤ A :=
  (generated_le_iff 0 A).mpr A.2.zero_mem

/-- The whole lattice, as a band of itself. -/
def wholeBand : BandEvents E :=
  ⟨univ, { zero_mem := trivial
           add_mem := by intros; trivial
           smul_mem := by intros; trivial
           solid := by intros; trivial
           isLUB_mem := by intros; trivial }⟩

omit [RealBanachLattice E] in
theorem le_wholeBand (A : BandEvents E) : A ≤ wholeBand := subset_univ _

/-- A weak unit generates the whole band in the inclusion order. -/
theorem generated_weakUnit (u : E) (hweak : ∀ y : E, LatticeDisjoint y u → y = 0) :
    generated u = wholeBand := by
  apply le_antisymm (le_wholeBand _)
  intro x _
  exact mem_principalBand_iff.mpr fun y hy => (hweak y hy).symm ▸ LatticeDisjoint.zero_right x

/-- Bands are norm closed, by testing disjointness with the complementary band. -/
theorem isClosed_carrier (A : BandEvents E) : IsClosed A.1 := by
  have heq : A.1 = ⋂ y : latticeDisjointComplement A.1,
      (principalBandProjection |y.1| (abs_nonneg y.1)).ker := by
    ext x
    rw [mem_iInter]
    constructor
    · intro hx y
      have h : x ∈ latticeDisjointComplement (latticeDisjointComplement A.1) := by
        rwa [A.2.isLatticeBand]
      exact (projection_abs_eq_zero_iff y.1 x).mpr (h y.2)
    · intro hx
      have h : x ∈ latticeDisjointComplement (latticeDisjointComplement A.1) :=
        fun y hy => (projection_abs_eq_zero_iff y x).mp (hx ⟨y, hy⟩)
      rwa [A.2.isLatticeBand] at h
  rw [heq]
  exact isClosed_iInter fun y => (principalBandProjection |y.1| (abs_nonneg y.1)).isClosed_ker

/-- The projection of a nonnegative vector onto an original band, computed by an order supremum. -/
def positiveProjection (A : BandEvents E) (x : E) : E :=
  sSup {v ∈ A.1 | 0 ≤ v ∧ v ≤ x}

theorem positiveProjection_spec (A : BandEvents E) {x : E} (hx : 0 ≤ x) :
    A.positiveProjection x ∈ A.1 ∧ 0 ≤ A.positiveProjection x ∧
      A.positiveProjection x ≤ x ∧ x - A.positiveProjection x ∈ latticeDisjointComplement A.1 := by
  let T := {v ∈ A.1 | 0 ≤ v ∧ v ≤ x}
  have hzero : (0 : E) ∈ T := ⟨A.2.zero_mem, le_rfl, hx⟩
  have hLUB : IsLUB T (A.positiveProjection x) :=
    isLUB_csSup ⟨0, hzero⟩ ⟨x, fun _ hv => hv.2.2⟩
  have hm := A.2.isLUB_mem ⟨0, hzero⟩ (fun _ hv => hv.1) hLUB
  have hp := hLUB.1 hzero
  have hle : A.positiveProjection x ≤ x := hLUB.2 fun _ hv => hv.2.2
  refine ⟨hm, hp, hle, ?_⟩
  intro y hy
  let r := x - A.positiveProjection x
  let w := r ⊓ |y|
  have hr : 0 ≤ r := sub_nonneg.mpr hle
  have hw : 0 ≤ w := le_inf hr (abs_nonneg y)
  have hwy : w ∈ A.1 := A.2.solid hy (by rw [abs_of_nonneg hw]; exact inf_le_right)
  have hsum : A.positiveProjection x + w ∈ T :=
    ⟨A.2.add_mem hm hwy, add_nonneg hp hw, by
      calc
        A.positiveProjection x + w ≤ A.positiveProjection x + r := add_le_add le_rfl inf_le_left
        _ = x := by dsimp [r]; abel⟩
  have hle' := hLUB.1 hsum
  have hw0 : w ≤ 0 := (add_le_add_iff_left (A.positiveProjection x)).mp (by simpa using hle')
  change |r| ⊓ |y| = 0
  rw [abs_of_nonneg hr]
  exact le_antisymm hw0 hw

/-- Projecting the unit onto a band produces its component of the unit. -/
theorem positiveProjection_isComponent (A : BandEvents E) {u : E} (hu : 0 ≤ u) :
    0 ≤ A.positiveProjection u ∧ A.positiveProjection u ≤ u ∧
      A.positiveProjection u ⊓ (u - A.positiveProjection u) = 0 := by
  obtain ⟨hmem, hn, hle, hc⟩ := A.positiveProjection_spec hu
  have hd := (hc hmem).symm
  exact ⟨hn, hle, by simpa only [LatticeDisjoint, abs_of_nonneg hn, abs_of_nonneg (sub_nonneg.mpr hle)] using hd⟩

/-- The decomposition into a band and its disjoint complement determines the positive projection. -/
theorem positiveProjection_eq_of_decomposition (A : BandEvents E) {x v : E} (hx : 0 ≤ x)
    (hv : v ∈ A.1) (hc : x - v ∈ latticeDisjointComplement A.1) : A.positiveProjection x = v := by
  obtain ⟨hp, _, _, hpc⟩ := A.positiveProjection_spec hx
  have hsub {B : Set E} (hB : IsOrderClosedIdeal B) {y z : E} (hy : y ∈ B) (hz : z ∈ B) : y - z ∈ B := by
    simpa only [neg_one_smul, ← sub_eq_add_neg] using hB.add_mem hy (hB.smul_mem (-1) hz)
  have hperp := hsub (isOrderClosedIdeal_disjointComplement A.1) hc hpc
  rw [show x - v - (x - A.positiveProjection x) = A.positiveProjection x - v by abel] at hperp
  exact sub_eq_zero.mp ((hperp (hsub A.2 hp hv)).eq_zero_of_self)

/-- Every component of a positive unit is the indicator of its generated band. -/
theorem positiveProjection_generated_of_component {u v : E} (hu : 0 ≤ u)
    (hv : LatticeDisjoint v (u - v)) : (generated v).positiveProjection u = v := by
  apply (generated v).positiveProjection_eq_of_decomposition hu (generator_mem_principalBand v)
  intro y hy
  exact ((mem_principalBand_iff.mp hy) (u - v) hv.symm).symm

variable (u : E)

/-- The strict rational upper cut relative to a weak unit. -/
def upperCut (x : E) (q : ℚ) : BandEvents E := generated (x - (q : ℝ) • u)⁺

/-- At any fixed threshold, taking the strict upper cut preserves order. -/
theorem upperCut_mono (q : ℚ) : Monotone (fun x => upperCut u x q) := by
  intro x y hxy
  change principalBand (x - (q : ℝ) • u)⁺ ⊆ principalBand (y - (q : ℝ) • u)⁺
  apply principalBand_mono_of_abs_le
  rw [abs_of_nonneg (posPart_nonneg _), abs_of_nonneg (posPart_nonneg _)]
  exact sup_le_sup_right (sub_le_sub_right hxy _) 0

/-- The strict cut of a supremum is the join of the original cuts. -/
theorem upperCut_isLUB {ι : Type*} [Nonempty ι] (x : ι → E) {y : E}
    (hy : IsLUB (range x) y) (q : ℚ) :
    IsLUB (range (fun i => upperCut u (x i) q)) (upperCut u y q) := by
  let w : E := (q : ℝ) • u
  have hpos : IsLUB (range (fun i => (x i - w)⁺)) (y - w)⁺ := by
    constructor
    · rintro _ ⟨i, rfl⟩
      exact sup_le_sup_right (sub_le_sub_right (hy.1 (mem_range_self i)) w) 0
    · intro z hz
      inhabit ι
      have hzero : 0 ≤ z := (posPart_nonneg (x default - w)).trans
        (hz (mem_range_self default))
      have hle : y ≤ z + w := hy.2 (by
        rintro _ ⟨i, rfl⟩
        exact sub_le_iff_le_add.mp ((le_sup_left : x i - w ≤ (x i - w)⁺).trans
          (hz (mem_range_self i))))
      exact sup_le (sub_le_iff_le_add.mpr hle) hzero
  constructor
  · rintro _ ⟨i, rfl⟩
    exact upperCut_mono u q (hy.1 (mem_range_self i))
  · intro A hA
    apply (generated_le_iff _ A).mpr
    exact A.2.isLUB_mem (range_nonempty _) (by
      rintro _ ⟨i, rfl⟩
      exact (generated_le_iff _ A).mp (hA (mem_range_self i))) hpos

theorem upperCut_antitone (hu : 0 ≤ u) (x : E) : Antitone (upperCut u x) := by
  intro r s hrs
  change principalBand (x - (s : ℝ) • u)⁺ ⊆ principalBand (x - (r : ℝ) • u)⁺
  apply principalBand_mono_of_abs_le
  rw [abs_of_nonneg (posPart_nonneg _), abs_of_nonneg (posPart_nonneg _)]
  exact sup_le_sup_right
    (sub_le_sub_left (smul_le_smul_of_nonneg_right (by exact_mod_cast hrs) hu) x) 0

/-- The order construction sends the weak unit to the constant one. -/
theorem upperCut_unit (hu : 0 ≤ u) (hweak : ∀ y : E, LatticeDisjoint y u → y = 0) (q : ℚ) :
    upperCut u u q = if q < 1 then wholeBand else zeroBand := by
  classical
  have heq : u - (q : ℝ) • u = (1 - (q : ℝ)) • u := by rw [sub_smul, one_smul]
  rw [upperCut, heq]
  split_ifs with hq
  · have hc : 0 < (1 - (q : ℝ)) := sub_pos.mpr (by exact_mod_cast hq)
    rw [posPart_of_nonneg (smul_nonneg hc.le hu)]
    apply le_antisymm (le_wholeBand _)
    rw [← generated_weakUnit u hweak, generated_le_iff]
    have hm := (generated ((1 - (q : ℝ)) • u)).2.smul_mem (1 - (q : ℝ))⁻¹
      (generator_mem_principalBand ((1 - (q : ℝ)) • u))
    rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at hm
  · have hc : 1 - (q : ℝ) ≤ 0 := sub_nonpos.mpr (by exact_mod_cast le_of_not_gt hq)
    rw [posPart_eq_zero.mpr (smul_nonpos_of_nonpos_of_nonneg hc hu)]
    rfl

/-- The band at a real threshold is the join of the cuts at rational levels above it. -/
theorem upperCut_rounded_real (hu : 0 ≤ u) (x : E) (r : ℝ) :
    IsLUB (range (fun s : {s : ℚ // r < (s : ℝ)} => upperCut u x s.1))
      (generated (x - r • u)⁺) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨s, rfl⟩
    change principalBand (x - (s.1 : ℝ) • u)⁺ ⊆ principalBand (x - r • u)⁺
    apply principalBand_mono_of_abs_le
    rw [abs_of_nonneg (posPart_nonneg _), abs_of_nonneg (posPart_nonneg _)]
    exact sup_le_sup_right (sub_le_sub_left (smul_le_smul_of_nonneg_right s.2.le hu) x) 0
  · intro A hA
    apply (generated_le_iff _ A).mpr
    choose q hq hq' using fun n : ℕ =>
      exists_rat_btwn (show r < r + 1 / ((n : ℝ) + 1) from lt_add_of_pos_right _ (by positivity))
    have hmem (n : ℕ) : (x - (q n : ℝ) • u)⁺ ∈ A.1 := by
      have hle : upperCut u x (q n) ≤ A := hA ⟨⟨q n, hq n⟩, rfl⟩
      exact (generated_le_iff (x - (q n : ℝ) • u)⁺ A).mp hle
    have hupper : Tendsto (fun n : ℕ => r + 1 / ((n : ℝ) + 1)) atTop (𝓝 r) := by
      simpa only [add_zero] using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) :
        Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
    have hlim : Tendsto (fun n => (q n : ℝ)) atTop (𝓝 r) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
        (fun n => (hq n).le) (fun n => (hq' n).le)
    have hcont : Continuous (fun s : ℝ => (x - s • u)⁺) :=
      lipschitzWith_posPart.continuous.comp (continuous_const.sub (continuous_id.smul continuous_const))
    exact A.isClosed_carrier.mem_of_tendsto (hcont.continuousAt.tendsto.comp hlim)
      (Eventually.of_forall hmem)

theorem upperCut_rounded (hu : 0 ≤ u) (x : E) (r : ℚ) :
    IsLUB (range (fun s : {s : ℚ // r < s} => upperCut u x s.1)) (upperCut u x r) := by
  have hr : range (fun s : {s : ℚ // r < s} => upperCut u x s.1) =
      range (fun s : {s : ℚ // (r : ℝ) < (s : ℝ)} => upperCut u x s.1) := by
    ext A
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨⟨s.1, Rat.cast_lt.mpr s.2⟩, rfl⟩
    · rintro ⟨s, rfl⟩
      exact ⟨⟨s.1, Rat.cast_lt.mp s.2⟩, rfl⟩
  rw [hr]
  exact upperCut_rounded_real u hu x (r : ℝ)

private theorem eq_zero_of_nat_smul_le {v z : E} (hv : 0 ≤ v)
    (h : ∀ n : ℕ, (n : ℝ) • v ≤ z) : v = 0 := by
  by_contra hn
  obtain ⟨n, hn'⟩ := exists_nat_gt (‖z‖ / ‖v‖)
  have hnv : 0 ≤ (n : ℝ) • v := smul_nonneg (Nat.cast_nonneg n) hv
  have habs : |(n : ℝ) • v| ≤ |z| := by
    rw [abs_of_nonneg hnv]
    exact (h n).trans (le_abs_self z)
  have hnorm := norm_le_norm_of_abs_le_abs habs
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)] at hnorm
  exact (not_lt_of_ge hnorm) ((div_lt_iff₀ (norm_pos_iff.mpr hn)).mp hn')

private theorem projection_posPart (y x : E) :
    principalBandProjection |y| (abs_nonneg y) x⁺ =
      (principalBandProjection |y| (abs_nonneg y) x)⁺ := by
  let P := carrierCandidateLatticeLinearMap |y| (abs_nonneg y)
  change P (x ⊔ 0) = P x ⊔ 0
  rw [P.map_sup, map_zero]

private theorem projection_negPart (y x : E) :
    principalBandProjection |y| (abs_nonneg y) x⁻ =
      (principalBandProjection |y| (abs_nonneg y) x)⁻ := by
  let P := carrierCandidateLatticeLinearMap |y| (abs_nonneg y)
  change P ((-x) ⊔ 0) = -P x ⊔ 0
  rw [P.map_sup, map_zero, map_neg]

theorem upperCut_exhaustive (hu : 0 ≤ u) (hweak : ∀ y : E, LatticeDisjoint y u → y = 0)
    (x : E) : IsLUB (range (upperCut u x)) (wholeBand : BandEvents E) := by
  refine ⟨fun _ _ => le_wholeBand _, ?_⟩
  intro A hA z _
  have hz : z ∈ latticeDisjointComplement (latticeDisjointComplement A.1) := by
    intro y hy
    let P := principalBandProjection |y| (abs_nonneg y)
    have hall (n : ℕ) : (n : ℝ) • P u ≤ -P x := by
      have hmem : (x - ((-(n : ℚ) : ℚ) : ℝ) • u)⁺ ∈ A.1 :=
        (generated_le_iff _ A).mp (hA (mem_range_self (-(n : ℚ))))
      have hzero := (projection_abs_eq_zero_iff y _).mpr (hy hmem).symm
      rw [projection_posPart, map_sub, map_smul] at hzero
      have hle := posPart_eq_zero.mp hzero
      change P x - ((-(n : ℚ) : ℚ) : ℝ) • P u ≤ 0 at hle
      push_cast at hle
      rw [neg_smul, sub_neg_eq_add] at hle
      rw [← zero_sub (P x)]
      exact le_sub_iff_add_le.mpr (by rwa [add_comm])
    have hyu : P u = 0 := eq_zero_of_nat_smul_le (principalBandProjection_nonneg _ hu) hall
    have hyzero := hweak y ((projection_abs_eq_zero_iff y u).mp hyu).symm
    rw [hyzero]
    exact LatticeDisjoint.zero_right _
  rwa [A.2.isLatticeBand] at hz

theorem upperCut_finite (hu : 0 ≤ u) (hweak : ∀ y : E, LatticeDisjoint y u → y = 0)
    (x : E) : IsGLB (range (upperCut u x)) (zeroBand : BandEvents E) := by
  refine ⟨fun _ _ => zeroBand_le _, ?_⟩
  intro A hA y hy
  apply (mem_zeroBand y).mpr
  let P := principalBandProjection |y| (abs_nonneg y)
  have hall (n : ℕ) : (n : ℝ) • P u ≤ P x := by
    let v := x - (n : ℝ) • u
    have hymem : y ∈ principalBand v⁺ := by
      simpa [upperCut, generated, v] using hA (mem_range_self (n : ℚ)) hy
    have hd := (mem_principalBand_iff.mp hymem) v⁻ (LatticeDisjoint.posPart_negPart v).symm
    have hzero := (projection_abs_eq_zero_iff y v⁻).mpr hd.symm
    rw [projection_negPart] at hzero
    change (P (x - (n : ℝ) • u))⁻ = 0 at hzero
    rw [map_sub, map_smul] at hzero
    exact sub_nonneg.mp (negPart_eq_zero.mp hzero)
  have hyu : P u = 0 := eq_zero_of_nat_smul_le (principalBandProjection_nonneg _ hu) hall
  exact hweak y ((projection_abs_eq_zero_iff y u).mp hyu).symm

/-- The original rational-cut scalar, constructed before any measure or modular. -/
def orderCoordinates (hu : 0 ≤ u) (hweak : ∀ y : E, LatticeDisjoint y u → y = 0) (x : E) :
    IntrinsicRationalScalar (BandEvents E) zeroBand wholeBand where
  cut := upperCut u x
  antitone_cut := upperCut_antitone u hu x
  rounded := upperCut_rounded u hu x
  exhaustive := upperCut_exhaustive u hu hweak x
  finite := upperCut_finite u hu hweak x

theorem orderCoordinates_mono (hu : 0 ≤ u) (hweak : ∀ y : E, LatticeDisjoint y u → y = 0) :
    Monotone (orderCoordinates u hu hweak) :=
  fun _ _ h q => upperCut_mono u q h

/-- Rational-cut coordinates preserve all existing nonempty suprema. -/
theorem orderCoordinates_isLUB (hu : 0 ≤ u) (hweak : ∀ y : E, LatticeDisjoint y u → y = 0)
    {ι : Type*} [Nonempty ι] (x : ι → E) {y : E} (hy : IsLUB (range x) y) :
    IsLUB (range (fun i => orderCoordinates u hu hweak (x i)))
      (orderCoordinates u hu hweak y) := by
  constructor
  · rintro _ ⟨i, rfl⟩
    exact orderCoordinates_mono u hu hweak (hy.1 (mem_range_self i))
  · intro g hg q
    apply (upperCut_isLUB u x hy q).2
    rintro _ ⟨i, rfl⟩
    exact hg (mem_range_self i) q

end BandEvents
end
end NakanoLattices
