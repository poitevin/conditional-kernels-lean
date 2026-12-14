import ConditionalKernelsNondividing.AnchoredOrderClosure
import GurarijBanachLattice.Foundations.ClosedBanachSublattice
import GurarijBanachLattice.Foundations.LatticeBand
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Nakano.Analysis.LuxemburgComplete
import Nakano.Analysis.ModularIndicator

/-! Covering anchors in closed parameter lattices of concrete Nakano spaces. -/

namespace ConditionalKernelsNondividing

open Filter GurarijBanachLattice MeasureTheory Nakano.Analysis Set
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}

local instance : RealBanachLattice (p.Space μ) where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

/-- Disjoint Nakano vectors cannot both be nonzero at almost any point. -/
theorem latticeDisjoint_iff_ae_eq_zero_or {f g : p.Space μ} :
    LatticeDisjoint f g ↔ ∀ᵐ ω ∂μ, f.1 ω = 0 ∨ g.1 ω = 0 := by
  have hmin : (|f.1| ⊓ |g.1| : Ω →ₘ[μ] ℝ) =ᵐ[μ]
      fun ω => min |f.1 ω| |g.1 ω| := by
    filter_upwards [AEEqFun.coeFn_inf |f.1| |g.1|, AEEqFun.coeFn_abs f.1,
      AEEqFun.coeFn_abs g.1] with ω h hf hg
    simpa only [hf, hg] using h
  change (|f| ⊓ |g| : p.Space μ) = 0 ↔ _
  rw [Subtype.ext_iff]
  change (|f.1| ⊓ |g.1| : Ω →ₘ[μ] ℝ) = 0 ↔ _
  have hz := AEEqFun.coeFn_zero (α := Ω) (β := ℝ) (μ := μ)
  constructor
  · intro h
    filter_upwards [hmin, hz] with ω hm hzero
    have hω := hm.symm.trans ((congrArg (fun g : Ω →ₘ[μ] ℝ => g ω) h).trans hzero)
    change min |f.1 ω| |g.1 ω| = 0 at hω
    rcases min_choice |f.1 ω| |g.1 ω| with hf | hg
    · exact Or.inl (abs_eq_zero.mp (hf.symm.trans hω))
    · exact Or.inr (abs_eq_zero.mp (hg.symm.trans hω))
  · intro h
    apply AEEqFun.ext
    filter_upwards [h, hmin, hz] with ω hω hm hzero
    rw [hm, hzero, Pi.zero_apply]
    rcases hω with hf | hg
    · rw [hf, abs_zero, min_eq_left (abs_nonneg _)]
    · rw [hg, abs_zero, min_eq_right (abs_nonneg _)]

/-- A norm-convergent positive sum in the closed submodule covers the
positive supports of all its summands. -/
private theorem exists_positive_sum_cover (S : ClosedSubmodule ℝ (p.Space μ))
    (b : ℕ → p.Space μ) (hbS : ∀ j, b j ∈ S) (hb : ∀ j, 0 ≤ b j) :
    ∃ a ∈ S, 0 ≤ a ∧ ∀ᵐ ω ∂μ, ∀ j, 0 < (b j).1 ω → 0 < a.1 ω := by
  let c (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ (j + 1) / (1 + ‖b j‖)
  let u (j : ℕ) := c j • b j
  have hc (j : ℕ) : 0 < c j := by
    exact div_pos (pow_pos (by norm_num) _) (by positivity)
  have hu (j : ℕ) : 0 ≤ u j := smul_nonneg (hc j).le (hb j)
  have hgeom : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1)) := by
    simpa only [pow_succ] using
      (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)).mul_right (1 / 2)
  have hsum : Summable u := hgeom.of_norm_bounded fun j => by
    rw [show u j = c j • b j from rfl, norm_smul, Real.norm_of_nonneg (hc j).le]
    change (1 / 2 : ℝ) ^ (j + 1) / (1 + ‖b j‖) * ‖b j‖ ≤ (1 / 2 : ℝ) ^ (j + 1)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 1 + ‖b j‖)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  let a := ∑' j, u j
  have haS : a ∈ S := S.isClosed.mem_of_tendsto hsum.hasSum.tendsto_sum_nat
    (Eventually.of_forall fun n => S.toSubmodule.sum_mem fun j _ => S.smul_mem _ (hbS j))
  have hle (j : ℕ) : u j ≤ a := hsum.le_tsum j fun k _ => hu k
  refine ⟨a, haS, (hu 0).trans (hle 0), ae_all_iff.mpr fun j => ?_⟩
  have hleAE := AEEqFun.coeFn_le.mpr (show (u j).1 ≤ a.1 from hle j)
  filter_upwards [hleAE, AEEqFun.coeFn_smul (c j) (b j).1] with ω hω hsmul hpos
  change (c j • (b j).1) ω ≤ a.1 ω at hω
  rw [hsmul, Pi.smul_apply, smul_eq_mul] at hω
  exact (mul_pos (hc j) hpos).trans_le hω

/-- A countable family in a closed sublattice has a positive covering anchor in that sublattice. -/
theorem exists_coveringAnchor_countable (S : ClosedBanachSublattice (p.Space μ))
    {J : Set S} (hJ : J.Countable) :
    ∃ a ∈ S, 0 ≤ a ∧
      (⋃ x ∈ J, {ω | x.val.1 ω ≠ 0}) ≤ᵐ[μ] {ω | 0 < a.1 ω} := by
  let B : Set (p.Space μ) := insert 0 ((fun x : S => |x.val|) '' J)
  have hB : B.Countable := (hJ.image fun x : S => |x.val|).insert 0
  obtain ⟨b, hb⟩ := hB.exists_eq_range ⟨0, mem_insert _ _⟩
  have hbmem (j : ℕ) : b j ∈ B := hb.symm ▸ mem_range_self j
  have hdata (j : ℕ) : b j ∈ S.toClosedSubmodule ∧ 0 ≤ b j := by
    rcases mem_insert_iff.mp (hbmem j) with hzero | ⟨x, _, hx⟩
    · rw [hzero]
      exact ⟨S.toClosedSubmodule.zero_mem, le_rfl⟩
    · rw [← hx]
      exact ⟨S.latticeAbs_mem x.property, abs_nonneg _⟩
  obtain ⟨a, ha, ha₀, hba⟩ :=
    exists_positive_sum_cover S.toClosedSubmodule b (fun j => (hdata j).1) (fun j => (hdata j).2)
  have habs : ∀ᵐ ω ∂μ, ∀ x ∈ J, (|x.val| : p.Space μ).1 ω = |x.val.1 ω| :=
    (ae_ball_iff hJ).mpr fun x _ => AEEqFun.coeFn_abs x.val.1
  refine ⟨a, ha, ha₀, ?_⟩
  filter_upwards [hba, habs] with ω hsum hAbs
  intro hmem
  obtain ⟨x, hx, hxω⟩ := mem_iUnion₂.mp hmem
  have hxB : |x.val| ∈ B := mem_insert_of_mem _ ⟨x, hx, rfl⟩
  obtain ⟨j, hj⟩ := hb ▸ hxB
  apply hsum j
  rw [hj, hAbs x hx]
  exact abs_pos.mpr hxω

/-- Over a finite measure, a single nonnegative vector in a closed
sublattice realizes the essential union of all its vector supports. -/
theorem exists_coveringAnchor_lattice [IsFiniteMeasure μ] (S : ClosedBanachSublattice (p.Space μ)) :
    ∃ a ∈ S, 0 ≤ a ∧ IsEssentialUnion μ (fun x : S => {ω | x.val.1 ω ≠ 0}) {ω | 0 < a.1 ω} := by
  obtain ⟨J, hJ, hU⟩ := exists_countable_isEssentialUnion (μ := μ)
    (fun x : S => {ω | x.val.1 ω ≠ 0})
    (fun x => (measurableSet_eq_fun x.val.1.measurable measurable_const).compl)
  obtain ⟨a, ha, ha₀, hcover⟩ := exists_coveringAnchor_countable S hJ
  refine ⟨a, ha, ha₀, fun x => (hU.1 x).trans hcover, fun u hu => ?_⟩
  filter_upwards [hu ⟨a, ha⟩] with ω hω hpos
  exact hω hpos.ne'

/-- A vector in the band generated by a closed parameter lattice is
supported on the positive support of a single vector of that lattice. -/
theorem exists_coveringAnchor (S : ClosedBanachSublattice (p.Space μ))
    {f : p.Space μ}
    (hf : f ∈ latticeDisjointComplement (latticeDisjointComplement (S : Set (p.Space μ)))) :
    ∃ a ∈ S, 0 ≤ a ∧ ∀ᵐ ω ∂μ, f.1 ω ≠ 0 → 0 < a.1 ω := by
  let w : p.Space μ := |f|
  let e : Set Ω := {ω | 0 < w.1 ω}
  have he : MeasurableSet e := measurableSet_lt measurable_const w.1.measurable
  have hw : w.1 =ᵐ[μ] fun ω => |f.1 ω| := AEEqFun.coeFn_abs f.1
  let ν := (anchorMeasure μ p w.1).restrict e
  letI : IsFiniteMeasure (anchorMeasure μ p w.1) := isFiniteMeasure_anchorMeasure w.property
  have hν : ae ν = ae (μ.restrict e) :=
    ae_anchorMeasure_restrict_pos p.measurable_toFun w.1.measurable p.one_le
  let s (x : S) : Set Ω := {ω | x.val.1 ω ≠ 0}
  have hs (x : S) : MeasurableSet (s x) :=
    (measurableSet_eq_fun x.val.1.measurable measurable_const).compl
  obtain ⟨J, hJ, hessential⟩ := exists_countable_isEssentialUnion (μ := ν) s hs
  let u : Set Ω := ⋃ x ∈ J, s x
  have hu : MeasurableSet u := MeasurableSet.biUnion hJ fun x _ => hs x
  have hsub (x : S) : s x ≤ᵐ[μ.restrict e] u := (hessential.congr_measure hν).1 x
  let d := Exponent.Space.indicatorPart p f (e \ u) (he.diff hu)
  have hdco : d.1 =ᵐ[μ] (e \ u).indicator (f.1 : Ω → ℝ) :=
    aeIndicator_coeFn (e \ u) (he.diff hu) f.1
  have hd : d ∈ latticeDisjointComplement (S : Set (p.Space μ)) := by
    intro x hx
    apply latticeDisjoint_iff_ae_eq_zero_or.mpr
    filter_upwards [hdco, (ae_restrict_iff' he).mp (hsub ⟨x, hx⟩)] with ω hω hbound
    by_cases hmem : ω ∈ e \ u
    · apply Or.inr
      by_contra hxω
      exact hmem.2 (hbound hmem.1 hxω)
    · exact Or.inl (hω.trans (indicator_of_notMem hmem _))
  have hcover : ∀ᵐ ω ∂μ, f.1 ω ≠ 0 → ω ∈ u := by
    filter_upwards [hw, hdco, latticeDisjoint_iff_ae_eq_zero_or.mp (hf hd)] with ω hwω hdω hfd
    intro hfω
    by_contra huω
    have heω : ω ∈ e := by
      change 0 < w.1 ω
      rw [hwω]
      exact abs_pos.mpr hfω
    have hmem : ω ∈ e \ u := ⟨heω, huω⟩
    exact hfω (by simpa only [hdω, indicator_of_mem hmem] using hfd.resolve_left hfω)
  obtain ⟨a, ha, ha₀, hanchor⟩ := exists_coveringAnchor_countable S hJ
  refine ⟨a, ha, ha₀, ?_⟩
  filter_upwards [hcover, hanchor] with ω hω hanchorω hfω
  exact hanchorω (hω hfω)

/-- A single positive vector of the closed parameter lattice covers every
coordinate of a finite tuple in its double disjoint complement. -/
theorem exists_coveringAnchor_tuple {ι : Type*} [Finite ι]
    (S : ClosedBanachSublattice (p.Space μ)) (f : ι → p.Space μ)
    (hf : ∀ i, f i ∈ latticeDisjointComplement (latticeDisjointComplement (S : Set (p.Space μ)))) :
    ∃ a ∈ S, 0 ≤ a ∧
      (∀ i, f i ∈ principalBand a) ∧ ∀ᵐ ω ∂μ, ∀ i, (f i).1 ω ≠ 0 → 0 < a.1 ω := by
  classical
  letI := Fintype.ofFinite ι
  choose b hb hb₀ hcover using fun i => exists_coveringAnchor S (hf i)
  let a := ∑ i, b i
  have ha : a ∈ S := S.toClosedSubmodule.toSubmodule.sum_mem fun i _ => hb i
  have ha₀ : 0 ≤ a := Finset.sum_nonneg fun i _ => hb₀ i
  have hle (i : ι) : b i ≤ a := Finset.single_le_sum (fun j _ => hb₀ j) (Finset.mem_univ i)
  have hae (i : ι) : ∀ᵐ ω ∂μ, (f i).1 ω ≠ 0 → 0 < a.1 ω := by
    have hleAE := AEEqFun.coeFn_le.mpr (show (b i).1 ≤ a.1 from hle i)
    filter_upwards [hcover i, hleAE] with ω hω hbound
    exact fun hfω => (hω hfω).trans_le hbound
  refine ⟨a, ha, ha₀, ?_, ae_all_iff.mpr hae⟩
  intro i
  apply mem_principalBand_iff.mpr
  intro z hz
  apply latticeDisjoint_iff_ae_eq_zero_or.mpr
  filter_upwards [hae i, latticeDisjoint_iff_ae_eq_zero_or.mp hz] with ω hω hdisj
  by_cases hfω : (f i).1 ω = 0
  · exact Or.inl hfω
  · exact Or.inr (hdisj.resolve_right (hω hfω).ne')

/-- The principal-band conclusion transports across any surjective
lattice-linear isometry into a concrete Nakano space. -/
theorem exists_coveringAnchor_tuple_of_nakanoIsometry
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [RealBanachLattice E] [Finite ι]
    (J : LatticeLinearIsometry E (p.Space μ)) (hJ : Function.Surjective J)
    (S : ClosedBanachSublattice E) (f : ι → E)
    (hf : ∀ i, f i ∈ latticeDisjointComplement (latticeDisjointComplement (S : Set E))) :
    ∃ a ∈ S, 0 ≤ a ∧ ∀ i, f i ∈ principalBand a := by
  let e := LinearIsometryEquiv.ofSurjective J.toLinearIsometry hJ
  let T : ClosedBanachSublattice (p.Space μ) :=
    { toClosedSubmodule := S.toClosedSubmodule.mapEquiv e.toContinuousLinearEquiv
      latticeAbs_mem' := by
        intro y hy
        obtain ⟨x, rfl⟩ := hJ y
        have hx := (S.toClosedSubmodule.mem_mapEquiv_iff' e.toContinuousLinearEquiv x).mp hy
        rw [← J.map_latticeAbs]
        exact (S.toClosedSubmodule.mem_mapEquiv_iff' e.toContinuousLinearEquiv |x|).mpr
          (S.latticeAbs_mem hx) }
  have hmem (x : E) : J x ∈ T ↔ x ∈ S :=
    S.toClosedSubmodule.mem_mapEquiv_iff' e.toContinuousLinearEquiv x
  have hdisjoint (x y : E) : LatticeDisjoint (J x) (J y) ↔ LatticeDisjoint x y := by
    unfold LatticeDisjoint
    rw [← J.map_latticeAbs, ← J.map_latticeAbs, ← J.map_inf, ← J.map_zero,
      J.toLinearIsometry.injective.eq_iff]
  have hfT (i : ι) : J (f i) ∈ latticeDisjointComplement
      (latticeDisjointComplement (T : Set (p.Space μ))) := by
    intro y hy
    obtain ⟨z, rfl⟩ := hJ y
    apply (hdisjoint _ _).mpr
    apply hf i
    intro x hx
    exact (hdisjoint _ _).mp (hy ((hmem x).mpr hx))
  obtain ⟨b, hb, hb₀, hband, _⟩ := exists_coveringAnchor_tuple T (fun i => J (f i)) hfT
  obtain ⟨a, rfl⟩ := hJ b
  refine ⟨a, (hmem a).mp hb, ?_, ?_⟩
  · apply sup_eq_right.mp
    apply J.toLinearIsometry.injective
    rw [J.map_sup, J.map_zero, sup_eq_right.mpr hb₀]
  · intro i
    apply mem_principalBand_iff.mpr
    intro z hz
    exact (hdisjoint _ _).mp ((mem_principalBand_iff.mp (hband i)) (J z) ((hdisjoint _ _).mpr hz))

end ConditionalKernelsNondividing
