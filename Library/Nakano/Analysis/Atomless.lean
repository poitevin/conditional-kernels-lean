import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Order.Zorn

/-!
# Atomless finite measures

This file begins the analytic input for the canonical `Sigma_atm` models.  We
use the measure-algebra definition of atomlessness: every measurable set of
positive finite measure has a measurable subset of strictly intermediate
measure.  This is stronger than Mathlib's `MeasureTheory.NoAtoms`, which only
asserts that singletons are null and is not equivalent on arbitrary
measurable spaces.

The first consequences proved here are a balanced binary split and positive
subsets of arbitrarily small measure.  They are the finite-measure lemmas used
in the usual proof that an atomless finite measure has the full interval
`[0, μ s]` as its range on measurable subsets of `s`.
-/

open Set

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- A measure is atomless in the measure-algebra sense if every measurable set
of positive finite measure has a measurable subset of strictly intermediate
measure. -/
def IsAtomlessMeasure (μ : Measure α) : Prop :=
  ∀ ⦃s : Set α⦄, MeasurableSet s → 0 < μ.real s → μ s ≠ ⊤ →
    ∃ t : Set α, MeasurableSet t ∧ t ⊆ s ∧
      0 < μ.real t ∧ μ.real t < μ.real s

namespace IsAtomlessMeasure

variable (hμ : IsAtomlessMeasure μ)

include hμ

/-- The defining intermediate subset gives a genuine measurable partition
into two positive pieces. -/
theorem exists_disjoint_split {s : Set α} (hs : MeasurableSet s)
    (hspos : 0 < μ.real s) (hsfin : μ s ≠ ⊤) :
    ∃ t u : Set α, MeasurableSet t ∧ MeasurableSet u ∧
      t ⊆ s ∧ u ⊆ s ∧ Disjoint t u ∧ t ∪ u = s ∧
      0 < μ.real t ∧ 0 < μ.real u := by
  obtain ⟨t, ht, hts, htpos, htlt⟩ := hμ hs hspos hsfin
  refine ⟨t, s \ t, ht, hs.diff ht, hts, diff_subset,
    disjoint_sdiff_right, ?_, htpos, ?_⟩
  · apply Subset.antisymm (union_subset hts diff_subset)
    intro x hx
    by_cases hxt : x ∈ t
    · exact Or.inl hxt
    · exact Or.inr ⟨hx, hxt⟩
  · rw [measureReal_diff hts ht hsfin]
    exact sub_pos.mpr htlt

/-- Restriction to a measurable set preserves measure-algebra
atomlessness. -/
theorem restrict (s : Set α) (hs : MeasurableSet s) :
    IsAtomlessMeasure (μ.restrict s) := by
  intro t ht htpos htfin
  have hrestrict : (μ.restrict s) t = μ (t ∩ s) :=
    Measure.restrict_apply ht
  have hreal : (μ.restrict s).real t = μ.real (t ∩ s) := by
    simp only [measureReal_def, hrestrict]
  have hinterMeas : MeasurableSet (t ∩ s) := ht.inter hs
  have hinterPos : 0 < μ.real (t ∩ s) := by simpa [hreal] using htpos
  have hinterFin : μ (t ∩ s) ≠ ⊤ := by simpa [hrestrict] using htfin
  obtain ⟨u, hu, huint, hupos, hult⟩ :=
    hμ hinterMeas hinterPos hinterFin
  have hus : u ⊆ s := huint.trans inter_subset_right
  have hut : u ⊆ t := huint.trans inter_subset_left
  have hrestrictU : (μ.restrict s) u = μ u := by
    rw [Measure.restrict_apply hu, inter_eq_self_of_subset_left hus]
  refine ⟨u, hu, hut, ?_, ?_⟩
  · simpa only [measureReal_def, hrestrictU] using hupos
  · rw [hreal]
    simpa only [measureReal_def, hrestrictU] using hult

/-- On a finite measure space with measurable singletons, measure-algebra
atomlessness implies Mathlib's singleton-based `NoAtoms` property.  The
converse is intentionally not asserted for arbitrary measurable spaces. -/
theorem noAtoms [MeasurableSingletonClass α] [IsFiniteMeasure μ] : NoAtoms μ := by
  constructor
  intro x
  by_contra hsingleton
  have hrealpos : 0 < μ.real ({x} : Set α) := by
    exact lt_of_le_of_ne measureReal_nonneg
      (Ne.symm ((measureReal_ne_zero_iff).2 hsingleton))
  obtain ⟨t, _ht, hts, htpos, htlt⟩ :=
    hμ (measurableSet_singleton x) hrealpos (measure_ne_top μ _)
  rcases subset_singleton_iff_eq.mp hts with rfl | rfl
  · simp at htpos
  · exact (lt_irrefl _ htlt).elim

/-- Every positive measurable set of finite measure can be split into two
positive measurable parts, one of which has at most half the original real
measure. -/
theorem exists_subset_measureReal_le_half {s : Set α} (hs : MeasurableSet s)
    (hspos : 0 < μ.real s) (hsfin : μ s ≠ ⊤) :
    ∃ t : Set α, MeasurableSet t ∧ t ⊆ s ∧
      0 < μ.real t ∧ μ.real t ≤ μ.real s / 2 := by
  obtain ⟨u, hu, hus, hupos, hult⟩ := hμ hs hspos hsfin
  have hufin : μ u ≠ ⊤ := measure_ne_top_of_subset hus hsfin
  have hdiff : μ.real (s \ u) = μ.real s - μ.real u :=
    measureReal_diff hus hu hsfin
  have hdiffpos : 0 < μ.real (s \ u) := by
    rw [hdiff]
    exact sub_pos.mpr hult
  by_cases hhalf : μ.real u ≤ μ.real s / 2
  · exact ⟨u, hu, hus, hupos, hhalf⟩
  · refine ⟨s \ u, hs.diff hu, diff_subset, hdiffpos, ?_⟩
    rw [hdiff]
    linarith

/-- Iterating the balanced split produces a positive subset whose measure is
bounded by the corresponding geometric scale. -/
theorem exists_subset_measureReal_le_geometric {s : Set α}
    (hs : MeasurableSet s) (hspos : 0 < μ.real s) (hsfin : μ s ≠ ⊤) :
    ∀ n : ℕ, ∃ t : Set α, MeasurableSet t ∧ t ⊆ s ∧
      0 < μ.real t ∧ μ.real t ≤ μ.real s * (1 / 2 : ℝ) ^ n := by
  intro n
  induction n with
  | zero =>
      exact ⟨s, hs, Subset.rfl, hspos, by simp⟩
  | succ n ih =>
      obtain ⟨u, hu, hus, hupos, hubound⟩ := ih
      have hufin : μ u ≠ ⊤ := measure_ne_top_of_subset hus hsfin
      obtain ⟨t, ht, htu, htpos, htbound⟩ :=
        hμ.exists_subset_measureReal_le_half hu hupos hufin
      refine ⟨t, ht, htu.trans hus, htpos, ?_⟩
      calc
        μ.real t ≤ μ.real u / 2 := htbound
        _ ≤ (μ.real s * (1 / 2 : ℝ) ^ n) / 2 := by gcongr
        _ = μ.real s * (1 / 2 : ℝ) ^ (n + 1) := by
          rw [pow_succ]
          ring

/-- An atomless measure has positive measurable subsets below every positive
real tolerance inside each positive finite measurable set. -/
theorem exists_subset_measureReal_lt {s : Set α} (hs : MeasurableSet s)
    (hspos : 0 < μ.real s) (hsfin : μ s ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Set α, MeasurableSet t ∧ t ⊆ s ∧
      0 < μ.real t ∧ μ.real t < ε := by
  have hratio : 0 < ε / μ.real s := div_pos hε hspos
  obtain ⟨n, hn⟩ :=
    exists_pow_lt_of_lt_one hratio (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨t, ht, hts, htpos, htbound⟩ :=
    hμ.exists_subset_measureReal_le_geometric hs hspos hsfin n
  refine ⟨t, ht, hts, htpos, htbound.trans_lt ?_⟩
  rw [lt_div_iff₀' hspos] at hn
  simpa [mul_comm] using hn

/-! ## Exact prescribed masses -/

/-- A finite measurable set can be partitioned, modulo a null remainder,
into countably many positive measurable pieces smaller than any prescribed
positive tolerance. -/
theorem exists_countable_partition_measureReal_lt {s : Set α}
    (hs : MeasurableSet s) (hsfin : μ s ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Set (Set α), P.Countable ∧ P.PairwiseDisjoint id ∧
      (∀ t ∈ P, MeasurableSet t ∧ t ⊆ s ∧ 0 < μ.real t ∧ μ.real t < ε) ∧
      μ.real (s \ ⋃₀ P) = 0 := by
  let T : Set (Set (Set α)) :=
    {P | P.PairwiseDisjoint id ∧
      ∀ t ∈ P, MeasurableSet t ∧ t ⊆ s ∧ 0 < μ.real t ∧ μ.real t < ε}
  obtain ⟨P, hPmax⟩ : ∃ P, Maximal (fun Q ↦ Q ∈ T) P := by
    refine zorn_subset T (fun U hUT hU ↦ ?_)
    refine ⟨⋃₀ U, ?_, fun Q hQ ↦ subset_sUnion_of_mem hQ⟩
    refine ⟨(pairwiseDisjoint_sUnion hU.directedOn).2 (fun Q hQ ↦ (hUT hQ).1), ?_⟩
    intro t ht
    obtain ⟨Q, hQU, htQ⟩ := mem_sUnion.mp ht
    exact (hUT hQU).2 t htQ
  have hPdata := hPmax.prop
  have hPsub : ⋃₀ P ⊆ s := by
    rw [sUnion_subset_iff]
    intro t ht
    exact (hPdata.2 t ht).2.1
  have hPcount : P.Countable := by
    have hcount : Set.Countable {i : P | 0 < μ i.1} :=
      Measure.countable_meas_pos_of_disjoint_of_meas_iUnion_ne_top μ
        (fun i ↦ (hPdata.2 i.1 i.2).1)
        (fun i j hij ↦ hPdata.1 i.2 j.2 (fun h ↦ hij (Subtype.ext h)))
        (measure_ne_top_of_subset (by simpa [sUnion_eq_iUnion] using hPsub) hsfin)
    have huniv : {i : P | 0 < μ i.1} = Set.univ := by
      ext i
      simp only [mem_setOf_eq, mem_univ, iff_true]
      exact bot_lt_iff_ne_bot.mpr
        ((measureReal_ne_zero_iff
          (measure_ne_top_of_subset (hPdata.2 i.1 i.2).2.1 hsfin)).1
          (ne_of_gt (hPdata.2 i.1 i.2).2.2.1))
    rw [huniv, countable_univ_iff] at hcount
    exact hcount.to_set
  have hPmeas : MeasurableSet (⋃₀ P) :=
    MeasurableSet.sUnion hPcount (fun t ht ↦ (hPdata.2 t ht).1)
  have hresMeas : MeasurableSet (s \ ⋃₀ P) := hs.diff hPmeas
  have hresfin : μ (s \ ⋃₀ P) ≠ ⊤ :=
    measure_ne_top_of_subset diff_subset hsfin
  have hreszero : μ.real (s \ ⋃₀ P) = 0 := by
    by_contra hne
    have hrespos : 0 < μ.real (s \ ⋃₀ P) :=
      lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
    obtain ⟨t, htmeas, htres, htpos, htε⟩ :=
      hμ.exists_subset_measureReal_lt hresMeas hrespos hresfin hε
    have htPdisj : ∀ u ∈ P, Disjoint t u := by
      intro u hu
      exact disjoint_sdiff_left.mono htres (subset_sUnion_of_mem hu)
    have hinT : insert t P ∈ T := by
      refine ⟨hPdata.1.insert ?_, ?_⟩
      · intro u hu _hut
        exact htPdisj u hu
      · intro u hu
        rcases hu with rfl | hu
        · exact ⟨htmeas, htres.trans diff_subset, htpos, htε⟩
        · exact hPdata.2 u hu
    have heq : P = insert t P :=
      hPmax.eq_of_subset hinT (subset_insert t P)
    have htmem : t ∈ P := by rw [heq]; exact mem_insert t P
    have htempty : t = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x hxt
      exact (htres hxt).2 (mem_sUnion_of_mem hxt htmem)
    simp [htempty] at htpos
  exact ⟨P, hPcount, hPdata.1, hPdata.2, hreszero⟩

/-- Inside a finite measurable set, every admissible target can be
approximated from below within an arbitrary positive tolerance. -/
theorem exists_subset_measureReal_approx {s : Set α}
    (hs : MeasurableSet s) (hsfin : μ s ≠ ⊤) {r ε : ℝ}
    (hr0 : 0 ≤ r) (hrs : r ≤ μ.real s) (hε : 0 < ε) :
    ∃ t : Set α, MeasurableSet t ∧ t ⊆ s ∧
      μ.real t ≤ r ∧ r < μ.real t + ε := by
  obtain ⟨P, hPcount, _hPdisj, hPdata, hPres⟩ :=
    hμ.exists_countable_partition_measureReal_lt hs hsfin hε
  have hPmeas : MeasurableSet (⋃₀ P) :=
    MeasurableSet.sUnion hPcount (fun t ht ↦ (hPdata t ht).1)
  have hPsub : ⋃₀ P ⊆ s := by
    rw [sUnion_subset_iff]
    intro t ht
    exact (hPdata t ht).2.1
  by_cases hPempty : P = ∅
  · have hsreal : μ.real s = 0 := by
      simpa [hPempty] using hPres
    have hr : r = 0 := le_antisymm (hrs.trans_eq hsreal) hr0
    refine ⟨∅, MeasurableSet.empty, empty_subset s, ?_, ?_⟩
    · simp [hr]
    · simpa [hr] using hε
  · have hPnonempty : Nonempty P :=
      Set.nonempty_coe_sort.mpr (Set.nonempty_iff_ne_empty.mpr hPempty)
    letI : Countable P := hPcount.to_subtype
    let f : ℕ → P := Classical.choose (exists_surjective_nat P)
    have hf : Function.Surjective f :=
      Classical.choose_spec (exists_surjective_nat P)
    let A : ℕ → Set α := fun n ↦
      Nat.rec ∅ (fun k u ↦ if μ.real (u ∪ (f k).1) ≤ r then u ∪ (f k).1 else u) n
    have hA_zero : A 0 = ∅ := by rfl
    have hA_succ (n : ℕ) :
        A (n + 1) = if μ.real (A n ∪ (f n).1) ≤ r then A n ∪ (f n).1 else A n := by
      rfl
    have hAmeas : ∀ n, MeasurableSet (A n) := by
      intro n
      induction n with
      | zero => simp [hA_zero]
      | succ n ih =>
          rw [hA_succ]
          split_ifs
          · exact ih.union (hPdata (f n).1 (f n).2).1
          · exact ih
    have hAsub : ∀ n, A n ⊆ s := by
      intro n
      induction n with
      | zero => simp [hA_zero]
      | succ n ih =>
          rw [hA_succ]
          split_ifs
          · exact union_subset ih (hPdata (f n).1 (f n).2).2.1
          · exact ih
    have hAstep : ∀ n, A n ⊆ A (n + 1) := by
      intro n
      rw [hA_succ]
      split_ifs
      · exact subset_union_left
      · exact Subset.rfl
    have hAmono : Monotone A := monotone_nat_of_le_succ hAstep
    have hAbound : ∀ n, μ.real (A n) ≤ r := by
      intro n
      induction n with
      | zero => simpa [hA_zero] using hr0
      | succ n ih =>
          rw [hA_succ]
          split_ifs with h
          · exact h
          · exact ih
    let a : Set α := ⋃ n, A n
    have hameas : MeasurableSet a := MeasurableSet.iUnion hAmeas
    have hasub : a ⊆ s := iUnion_subset hAsub
    have hafin : μ a ≠ ⊤ := measure_ne_top_of_subset hasub hsfin
    have habound : μ.real a ≤ r := by
      apply ENNReal.toReal_le_of_le_ofReal hr0
      rw [hAmono.measure_iUnion]
      refine iSup_le fun n ↦ ?_
      exact (ENNReal.le_ofReal_iff_toReal_le
        (measure_ne_top_of_subset (hAsub n) hsfin) hr0).2 (hAbound n)
    refine ⟨a, hameas, hasub, habound, ?_⟩
    by_contra hgap
    have hgap' : μ.real a + ε ≤ r := not_lt.mp hgap
    have hPsuba : ⋃₀ P ⊆ a := by
      rw [sUnion_subset_iff]
      intro q hq
      obtain ⟨n, hn⟩ := hf ⟨q, hq⟩
      have hqf : (f n).1 = q := congrArg Subtype.val hn
      have hfit : μ.real (A n ∪ (f n).1) ≤ r := by
        apply le_of_lt
        calc
          μ.real (A n ∪ (f n).1) ≤ μ.real (A n) + μ.real (f n).1 :=
            measureReal_union_le _ _
          _ ≤ μ.real a + μ.real (f n).1 := by
            linarith [measureReal_mono (subset_iUnion A n) hafin]
          _ < μ.real a + ε := by
            gcongr
            exact (hPdata (f n).1 (f n).2).2.2.2
          _ ≤ r := hgap'
      have hqAnext : q ⊆ A (n + 1) := by
        rw [hA_succ, if_pos hfit, ← hqf]
        exact subset_union_right
      exact hqAnext.trans (subset_iUnion A (n + 1))
    have hsleP : μ.real s ≤ μ.real (⋃₀ P) := by
      rw [measureReal_diff hPsub hPmeas hsfin] at hPres
      exact (sub_eq_zero.mp hPres).le
    have hPleA : μ.real (⋃₀ P) ≤ μ.real a :=
      measureReal_mono hPsuba hafin
    have hrlea : r ≤ μ.real a := hrs.trans (hsleP.trans hPleA)
    linarith

/-- Sierpiński's prescribed-mass theorem: the real-valued range of an
atomless measure on the measurable subsets of a finite measurable set is the
entire interval from zero to the measure of that set. -/
theorem exists_subset_measureReal_eq {s : Set α}
    (hs : MeasurableSet s) (hsfin : μ s ≠ ⊤) {r : ℝ}
    (hr0 : 0 ≤ r) (hrs : r ≤ μ.real s) :
    ∃ t : Set α, MeasurableSet t ∧ t ⊆ s ∧ μ.real t = r := by
  let good : Set (Set α) :=
    {u | MeasurableSet u ∧ u ⊆ s ∧ μ.real u ≤ r}
  have hstep : ∀ n : ℕ, ∀ u : good,
      ∃ v : good, u.1 ⊆ v.1 ∧
        r < μ.real v.1 + 1 / ((n : ℝ) + 1) := by
    intro n u
    have hresMeas : MeasurableSet (s \ u.1) := hs.diff u.2.1
    have hresfin : μ (s \ u.1) ≠ ⊤ :=
      measure_ne_top_of_subset diff_subset hsfin
    have htarget0 : 0 ≤ r - μ.real u.1 := sub_nonneg.mpr u.2.2.2
    have htargetres : r - μ.real u.1 ≤ μ.real (s \ u.1) := by
      rw [measureReal_diff u.2.2.1 u.2.1 hsfin]
      exact tsub_le_tsub_right hrs _
    have heps : 0 < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨b, hbmeas, hbres, hbbound, hbapprox⟩ :=
      hμ.exists_subset_measureReal_approx hresMeas hresfin
        htarget0 htargetres heps
    have hbsub : b ⊆ s := hbres.trans diff_subset
    have hdisj : Disjoint u.1 b :=
      disjoint_sdiff_right.mono_right hbres
    have hubfin : μ u.1 ≠ ⊤ := measure_ne_top_of_subset u.2.2.1 hsfin
    have hbfin : μ b ≠ ⊤ := measure_ne_top_of_subset hbsub hsfin
    have hunion : μ.real (u.1 ∪ b) = μ.real u.1 + μ.real b :=
      measureReal_union hdisj hbmeas hubfin hbfin
    have hunionbound : μ.real (u.1 ∪ b) ≤ r := by
      rw [hunion]
      linarith
    have hunionapprox : r < μ.real (u.1 ∪ b) + 1 / ((n : ℝ) + 1) := by
      rw [hunion]
      linarith
    exact ⟨⟨u.1 ∪ b, u.2.1.union hbmeas,
      union_subset u.2.2.1 hbsub, hunionbound⟩,
      subset_union_left, hunionapprox⟩
  choose next hnextsub hnextapprox using hstep
  let u0 : good := ⟨∅, MeasurableSet.empty, empty_subset s, by simpa using hr0⟩
  let A : ℕ → good := fun n ↦ Nat.rec u0 (fun k u ↦ next k u) n
  have hA_succ (n : ℕ) : A (n + 1) = next n (A n) := by rfl
  have hAstep : ∀ n, (A n).1 ⊆ (A (n + 1)).1 := by
    intro n
    rw [hA_succ]
    exact hnextsub n (A n)
  have hAmono : Monotone (fun n ↦ (A n).1) :=
    monotone_nat_of_le_succ hAstep
  have hAapprox : ∀ n, r < μ.real (A (n + 1)).1 + 1 / ((n : ℝ) + 1) := by
    intro n
    rw [hA_succ]
    exact hnextapprox n (A n)
  let t : Set α := ⋃ n, (A n).1
  have htmeas : MeasurableSet t :=
    MeasurableSet.iUnion (fun n ↦ (A n).2.1)
  have htsub : t ⊆ s :=
    iUnion_subset (fun n ↦ (A n).2.2.1)
  have htfin : μ t ≠ ⊤ := measure_ne_top_of_subset htsub hsfin
  have htbound : μ.real t ≤ r := by
    apply ENNReal.toReal_le_of_le_ofReal hr0
    rw [hAmono.measure_iUnion]
    refine iSup_le fun n ↦ ?_
    exact (ENNReal.le_ofReal_iff_toReal_le
      (measure_ne_top_of_subset (A n).2.2.1 hsfin) hr0).2 (A n).2.2.2
  refine ⟨t, htmeas, htsub, le_antisymm htbound ?_⟩
  by_contra hnot
  have htlt : μ.real t < r := lt_of_not_ge hnot
  have hdelta : 0 < r - μ.real t := sub_pos.mpr htlt
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hdelta
  have hAnle : μ.real (A (n + 1)).1 ≤ μ.real t :=
    measureReal_mono (subset_iUnion (fun k ↦ (A k).1) (n + 1)) htfin
  linarith [hAapprox n]

/-- The prescribed-mass subset and its complement give an exact measurable
two-piece partition. -/
theorem exists_disjoint_split_measureReal_eq {s : Set α}
    (hs : MeasurableSet s) (hsfin : μ s ≠ ⊤) {r : ℝ}
    (hr0 : 0 ≤ r) (hrs : r ≤ μ.real s) :
    ∃ t u : Set α, MeasurableSet t ∧ MeasurableSet u ∧
      t ⊆ s ∧ u ⊆ s ∧ Disjoint t u ∧ t ∪ u = s ∧
      μ.real t = r ∧ μ.real u = μ.real s - r := by
  obtain ⟨t, htmeas, hts, htmass⟩ :=
    hμ.exists_subset_measureReal_eq hs hsfin hr0 hrs
  refine ⟨t, s \ t, htmeas, hs.diff htmeas, hts, diff_subset,
    disjoint_sdiff_right, union_diff_cancel hts, htmass, ?_⟩
  rw [measureReal_diff hts htmeas hsfin, htmass]

/-- A measurable density preserves measure-algebra atomlessness over a finite
base measure.  No global integrability assumption on the density is needed:
the proof applies absolute continuity to its restriction to the finite
weighted set currently being split. -/
theorem withDensity [IsFiniteMeasure μ] {f : α → ENNReal} (hf : Measurable f) :
    IsAtomlessMeasure (μ.withDensity f) := by
  intro s hs hspos hsfin
  have hνsne : (μ.withDensity f) s ≠ 0 :=
    (measureReal_ne_zero_iff hsfin).1 (ne_of_gt hspos)
  have hνspos : 0 < (μ.withDensity f) s := bot_lt_iff_ne_bot.mpr hνsne
  let p : Set α := Function.support f ∩ s
  have hpmeas : MeasurableSet p := (measurableSet_support hf).inter hs
  have hppos : 0 < μ p := by
    apply (setLIntegral_pos_iff hf).1
    rwa [← withDensity_apply f hs]
  have hpfin : μ p ≠ ⊤ := measure_ne_top μ p
  have hprealpos : 0 < μ.real p := ENNReal.toReal_pos hppos.ne' hpfin
  let g : α → ENNReal := s.indicator f
  have hgfin : ∫⁻ x, g x ∂μ ≠ ⊤ := by
    rw [show g = s.indicator f from rfl, lintegral_indicator hs,
      ← withDensity_apply f hs]
    exact hsfin
  obtain ⟨δ, hδpos, hδ⟩ :=
    exists_pos_setLIntegral_lt_of_measure_lt hgfin hνsne
  let d : ENNReal := min δ 1
  have hdpos : 0 < d := by simpa [d] using lt_min hδpos zero_lt_one
  have hdfin : d ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right δ 1)
  have hdrealpos : 0 < d.toReal := ENNReal.toReal_pos hdpos.ne' hdfin
  obtain ⟨t, htmeas, htp, htμpos, htμlt⟩ :=
    hμ.exists_subset_measureReal_lt hpmeas hprealpos hpfin hdrealpos
  have hts : t ⊆ s := htp.trans inter_subset_right
  have htsupport : t ⊆ Function.support f := htp.trans inter_subset_left
  have htμfin : μ t ≠ ⊤ := measure_ne_top μ t
  have htμltδ : μ t < δ := by
    have htμltd : μ t < d :=
      (ENNReal.toReal_lt_toReal htμfin hdfin).1 htμlt
    exact htμltd.trans_le (min_le_left δ 1)
  have hνtlt : (μ.withDensity f) t < (μ.withDensity f) s := by
    rw [withDensity_apply f htmeas]
    calc
      ∫⁻ x in t, f x ∂μ = ∫⁻ x in t, g x ∂μ := by
        rw [show g = s.indicator f from rfl, setLIntegral_indicator hs,
          inter_eq_right.mpr hts]
      _ < (μ.withDensity f) s := hδ t htμltδ
  have hνtfin : (μ.withDensity f) t ≠ ⊤ :=
    measure_ne_top_of_subset hts hsfin
  have hνtne : (μ.withDensity f) t ≠ 0 := by
    intro hzero
    have hbasezero := (withDensity_apply_eq_zero hf).1 hzero
    change μ (Function.support f ∩ t) = 0 at hbasezero
    rw [inter_eq_right.mpr htsupport] at hbasezero
    exact ((measureReal_ne_zero_iff htμfin).1 (ne_of_gt htμpos)) hbasezero
  refine ⟨t, htmeas, hts, ?_, ?_⟩
  · exact ENNReal.toReal_pos hνtne hνtfin
  · exact (ENNReal.toReal_lt_toReal hνtfin hsfin).2 hνtlt

end IsAtomlessMeasure

end MeasureTheory
