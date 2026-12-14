import NakanoLattices.Conditioning.RelativeProductEmbeddings
import NakanoLattices.MeasureAlgebras.BooleanMonotoneClass
import Mathlib.Analysis.SpecificLimits.Basic

/-! Generation of the relative product by its two original Boolean algebras. -/

namespace NakanoLattices.RelativeGridCompletion

open Filter Set
open scoped Classical ENNReal symmDiff Topology

noncomputable section

variable {C : Type*} [CompleteBooleanAlgebra C]
  (μ : BooleanSigmaMeasureData C (fun a : ℕ → C => ⨆ n, a n)) (hμ : μ.mass ⊤ ≠ ∞)
  (H : BooleanSubalgebra C) (hH : IsCountableSupClosed (fun a : ℕ → C => ⨆ n, a n) H)

local notation "P" => RelativeGridCompletion μ hμ H hH
local notation "put" => ofGrid μ hμ H hH
local notation "m" => mass μ hμ H hH
local notation "L" => left μ hμ H hH
local notation "R" => right μ hμ H hH

private theorem le_eventPartition_of_mem (A : Finpartition (⊤ : C)) (x : A.parts) :
    A ≤ eventPartition (x : C) := by
  intro y hy
  by_cases he : y = (x : C)
  · exact ⟨x, Finset.mem_erase.mpr ⟨A.ne_bot x.2, by simp⟩, he.le⟩
  · have hd : Disjoint y (x : C) := A.disjoint hy x.2 he
    have hyc := le_compl_iff_disjoint_right.mpr hd
    exact ⟨(x : C)ᶜ, Finset.mem_erase.mpr
      ⟨fun hz => A.ne_bot hy (le_bot_iff.mp (hz ▸ hyc)), by simp⟩, hyc⟩

/-- The singleton cell on any grid is the intersection of its coordinate events. -/
theorem ofGrid_singleton (A B : Finpartition (⊤ : C)) (x : A.parts × B.parts) :
    put ⟨A, B, {x}⟩ = L x.1 ⊓ R x.2 := by
  rw [left_apply, right_apply,
    leftEvent_on_grid μ hμ H hH x.1 A B (le_eventPartition_of_mem A x.1),
    rightEvent_on_grid μ hμ H hH x.2 A B (le_eventPartition_of_mem B x.2)]
  change _ = intersection μ hμ H hH _ _
  rw [intersection_sameGrid]
  apply congrArg (fun E : RelativeGridEvent A B => put ⟨A, B, E⟩)
  ext y
  simp only [mem_singleton_iff, Prod.ext_iff, mem_inter_iff, mem_setOf_eq]
  have ha := (relativeGridParent_eq_iff (le_refl A) y.1 y.1).mpr le_rfl
  have hb := (relativeGridParent_eq_iff (le_refl B) y.2 y.2).mpr le_rfl
  exact and_congr
    (by rw [← relativeGridParent_eq_iff (le_refl A) y.1 x.1, ha])
    (by rw [← relativeGridParent_eq_iff (le_refl B) y.2 x.2, hb])

private theorem ofGrid_mem_of_mem_copies (D : BooleanSubalgebra P)
    (hl : ∀ a, L a ∈ D) (hr : ∀ a, R a ∈ D)
    (A B : Finpartition (⊤ : C)) (E : RelativeGridEvent A B) : put ⟨A, B, E⟩ ∈ D := by
  induction E, (toFinite E) using Set.Finite.induction_on with
  | empty =>
    rw [← empty_of_partition μ hμ H hH A B]
    exact D.bot_mem
  | @insert x s hx hs ih =>
    rw [← singleton_union, ← union_sameGrid, ofGrid_singleton]
    exact D.sup_mem (D.inf_mem (hl x.1) (hr x.2)) ih

private theorem mass_iSup_le_of_summable (u : ℕ → P) (w : ℕ → ℝ)
    (hw : Summable w) (hw₀ : ∀ n, 0 ≤ w n) (hu : ∀ n, m (u n) ≤ w n) :
    m (⨆ n, u n) ≤ ∑' n, w n := by
  let v (t : Finset ℕ) := t.sup u
  have hv : Monotone v := fun _ _ h => Finset.sup_mono h
  have hsup : (⨆ t, v t) = ⨆ n, u n := le_antisymm
    (iSup_le fun _ => Finset.sup_le fun n _ => le_iSup u n)
    (iSup_le fun n => by simpa only [v, Finset.sup_singleton] using le_iSup v {n})
  have hlim := (continuous_mass μ hμ H hH).continuousAt.tendsto.comp
    (tendsto_iSup_of_monotone μ hμ H hH v hv)
  rw [hsup] at hlim
  apply le_of_tendsto' hlim
  intro t
  have hsum : m (v t) ≤ ∑ n ∈ t, w n := by
    induction t using Finset.induction_on with
    | empty => simp only [v, Finset.sup_empty, mass_bot, Finset.sum_empty, le_refl]
    | insert n t hn ih =>
      simp only [v, Finset.sup_insert, Finset.sum_insert hn] at ih ⊢
      have hm := mass_sup_add_inf μ hμ H hH (u n) (t.sup u)
      linarith [mass_nonneg μ hμ H hH (u n ⊓ t.sup u), hu n]
  exact hsum.trans (hw.sum_le_tsum t (fun n _ => hw₀ n))

private theorem iInf_mem (D : BooleanSubalgebra P)
    (hD : IsCountableSupClosed (fun a : ℕ → P => ⨆ n, a n) D)
    (u : ℕ → P) (hu : ∀ n, u n ∈ D) : (⨅ n, u n) ∈ D := by
  simpa only [compl_iSup, compl_compl] using
    D.compl_mem (hD (fun n => (u n)ᶜ) (fun n => D.compl_mem (hu n)))

/-- Every countably join-closed Boolean subalgebra containing both original
copies contains the whole completion. The approximating grids can be chosen
with geometrically decreasing errors. Their Boolean limit is in the subalgebra. -/
theorem eq_top_of_mem_copies (D : BooleanSubalgebra P)
    (hD : IsCountableSupClosed (fun a : ℕ → P => ⨆ n, a n) D)
    (hl : ∀ a, L a ∈ D) (hr : ∀ a, R a ∈ D) : D = ⊤ := by
  apply top_unique
  intro e _
  have hdense := denseRange_ofGrid μ hμ H hH e
  have hnear (n : ℕ) : ∃ a : RelativeGridPresentation C, dist e (put a) < (1 / 2 : ℝ)^n := by
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Metric.mem_closure_iff.mp hdense _ (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n)
    exact ⟨a, ha⟩
  choose a ha using hnear
  let g n := put (a n)
  have hg (n : ℕ) : g n ∈ D :=
    ofGrid_mem_of_mem_copies μ hμ H hH D hl hr (a n).left (a n).right (a n).event
  let b := ⨆ k : ℕ, ⨅ n : ℕ, g (k + n)
  have hb : b ∈ D := hD _ (fun k => iInf_mem μ hμ H hH D hD _ (fun n => hg (k + n)))
  suffices e = b from this ▸ hb
  let d (k : ℕ) := ⨆ n : ℕ, e ∆ g (k + n)
  have hcell (k n : ℕ) : e ∆ g (k + n) ≤ d k := le_iSup (fun n => e ∆ g (k + n)) n
  have hdiff (k : ℕ) : e ∆ b ≤ d k := by
    apply symmDiff_le
    · rw [sup_comm b (d k)]
      apply sdiff_le_iff.mp
      change e \ d k ≤ ⨆ j : ℕ, ⨅ n : ℕ, g (j + n)
      refine le_iSup_of_le (f := fun j : ℕ => ⨅ n : ℕ, g (j + n)) k ?_
      apply le_iInf
      intro n
      exact sdiff_le_iff.mpr (by
        rw [sup_comm]
        exact (symmDiff_le_iff.mp (hcell k n)).1)
    · apply iSup_le
      intro j
      calc
        (⨅ n, g (j + n)) ≤ g (j + k) := iInf_le _ k
        _ ≤ e ⊔ d k := by rw [Nat.add_comm]; exact (symmDiff_le_iff.mp (hcell k j)).2
  have hgeom : Summable (fun n : ℕ => (1 / 2 : ℝ)^n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have htail (k : ℕ) : m (d k) ≤ (1 / 2 : ℝ)^k * 2 := by
    calc
      _ ≤ ∑' n : ℕ, (1 / 2 : ℝ)^k * (1 / 2 : ℝ)^n := by
        apply mass_iSup_le_of_summable μ hμ H hH _ _ (hgeom.mul_left _) (fun _ => by positivity)
        intro n
        rw [← dist_eq_mass_symmDiff, ← pow_add]
        exact (ha (k + n)).le
      _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  apply symmDiff_eq_bot.mp
  apply (mass_eq_zero_iff μ hμ H hH _).mp
  apply le_antisymm _ (mass_nonneg μ hμ H hH _)
  have hzero : Tendsto (fun k : ℕ => (1 / 2 : ℝ)^k * 2) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_const 2
  exact ge_of_tendsto' hzero fun k => (mass_mono μ hμ H hH (hdiff k)).trans (htail k)

/-- The two original copies generate the relative product as a sigma-algebra. -/
theorem sigmaClosure_copies_eq_top :
    booleanSigmaClosure (range L ∪ range R) = (⊤ : BooleanSubalgebra P) := by
  apply eq_top_of_mem_copies μ hμ H hH
    (booleanSigmaClosure (range L ∪ range R)) (booleanSigmaClosure_countableSupClosed _)
  · intro a
    exact subset_booleanSigmaClosure (Or.inl (mem_range_self a))
  · intro a
    exact subset_booleanSigmaClosure (Or.inr (mem_range_self a))

end

end NakanoLattices.RelativeGridCompletion
