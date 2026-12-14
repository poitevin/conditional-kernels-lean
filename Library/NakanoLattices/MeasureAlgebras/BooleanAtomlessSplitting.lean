import NakanoLattices.MeasureAlgebras.BooleanScalarIntegral
import Mathlib.Order.Zorn

/-! Exact finite-mass splits on the original atomless Boolean algebra. -/

namespace NakanoLattices

open Filter Set
open scoped ENNReal Topology

noncomputable section

variable {C : Type*} [BooleanAlgebra C]
  (cSup : (ℕ → C) → C) (hcSup : ∀ a, IsLUB (range a) (cSup a))
  (μ : BooleanSigmaMeasureData C cSup)

include hcSup

private theorem mass_sdiff_add {b a : C} (hba : b ≤ a) :
    μ.mass b + μ.mass (a \ b) = μ.mass a := by
  rw [← booleanMeasureMass_sup_of_disjoint cSup hcSup μ disjoint_sdiff_self_right,
    sup_sdiff_cancel_right hba]

private theorem mass_lt_of_lt {b a : C} (hba : b < a) (hfin : μ.mass a < ∞) :
    μ.mass b < μ.mass a := by
  have hdiff : a \ b ≠ ⊥ := by
    intro hz
    have heq := sup_sdiff_cancel_right hba.le
    rw [hz, sup_bot_eq] at heq
    exact hba.ne heq
  have hne : μ.mass b ≠ ∞ :=
    ((booleanMeasureMass_mono cSup hcSup μ hba.le).trans_lt hfin).ne
  have hpos := (μ.mass_eq_zero_iff (a \ b)).not.mpr hdiff
  rw [← mass_sdiff_add cSup hcSup μ hba.le]
  exact ENNReal.lt_add_right hne hpos

private theorem exists_mass_toReal_le_half
    (hsplit : ∀ a : C, a ≠ ⊥ → ∃ b, ⊥ < b ∧ b < a)
    {a : C} (ha : a ≠ ⊥) (hfin : μ.mass a < ∞) :
    ∃ b ≤ a, b ≠ ⊥ ∧ (μ.mass b).toReal ≤ (μ.mass a).toReal / 2 := by
  obtain ⟨b, hb, hba⟩ := hsplit a ha
  have hd : a \ b ≠ ⊥ := by
    intro hz
    have heq := sup_sdiff_cancel_right hba.le
    rw [hz, sup_bot_eq] at heq
    exact hba.ne heq
  have hsum := congrArg ENNReal.toReal (mass_sdiff_add cSup hcSup μ hba.le)
  rw [ENNReal.toReal_add
    ((booleanMeasureMass_mono cSup hcSup μ hba.le).trans_lt hfin).ne
    ((booleanMeasureMass_mono cSup hcSup μ sdiff_le).trans_lt hfin).ne] at hsum
  by_cases h : (μ.mass b).toReal ≤ (μ.mass a).toReal / 2
  · exact ⟨b, hba.le, hb.ne', h⟩
  · exact ⟨a \ b, sdiff_le, hd, by linarith⟩

/-- A nonzero event of finite mass contains a positive subevent of arbitrarily small mass. -/
theorem exists_nonzero_subevent_mass_lt
    (hsplit : ∀ a : C, a ≠ ⊥ → ∃ b, ⊥ < b ∧ b < a)
    {a : C} (ha : a ≠ ⊥) (hfin : μ.mass a < ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ b ≤ a, b ≠ ⊥ ∧ μ.mass b < ε := by
  by_cases htop : ε = ∞
  · exact ⟨a, le_rfl, ha, htop ▸ hfin⟩
  have hpos : 0 < (μ.mass a).toReal :=
    ENNReal.toReal_pos ((μ.mass_eq_zero_iff a).not.mpr ha) hfin.ne
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (div_pos (ENNReal.toReal_pos hε.ne' htop) hpos) (by norm_num : (1 / 2 : ℝ) < 1)
  have hhalf (n : ℕ) :
      ∃ b ≤ a, b ≠ ⊥ ∧ (μ.mass b).toReal ≤ (1 / 2 : ℝ) ^ n * (μ.mass a).toReal := by
    induction n with
    | zero => exact ⟨a, le_rfl, ha, by simp⟩
    | succ n ih =>
      obtain ⟨b, hba, hb, hbound⟩ := ih
      obtain ⟨d, hdb, hd, hhalf⟩ :=
        exists_mass_toReal_le_half cSup hcSup μ hsplit hb
          ((booleanMeasureMass_mono cSup hcSup μ hba).trans_lt hfin)
      refine ⟨d, hdb.trans hba, hd, hhalf.trans ?_⟩
      calc
        _ ≤ ((1 / 2 : ℝ) ^ n * (μ.mass a).toReal) / 2 :=
          div_le_div_of_nonneg_right hbound (by norm_num)
        _ = _ := by rw [pow_succ]; ring
  obtain ⟨b, hba, hb, hbound⟩ := hhalf n
  refine ⟨b, hba, hb, (ENNReal.toReal_lt_toReal
    ((booleanMeasureMass_mono cSup hcSup μ hba).trans_lt hfin).ne htop).mp ?_⟩
  exact hbound.trans_lt ((lt_div_iff₀ hpos).mp hn)

private theorem exists_chain_upperBound {a : C} (hfin : μ.mass a < ∞) {t : ℝ≥0∞}
    {S : Set C} (hchain : IsChain (· ≤ ·) S) (hne : S.Nonempty)
    (hS : ∀ b ∈ S, b ≤ a ∧ μ.mass b ≤ t) :
    ∃ b, b ≤ a ∧ μ.mass b ≤ t ∧ ∀ c ∈ S, c ≤ b := by
  obtain ⟨r, hrmono, hrlim, hr⟩ :=
    exists_seq_tendsto_sSup (hne.image μ.mass) (OrderTop.bddAbove _)
  choose x hx hmass using hr
  have hxmono : Monotone x := by
    intro i j hij
    by_contra hn
    obtain h | h := hchain.total (hx i) (hx j)
    · exact hn h
    · have hlt : x j < x i := lt_of_le_not_ge h hn
      have hstrict := mass_lt_of_lt cSup hcSup μ hlt
        ((booleanMeasureMass_mono cSup hcSup μ (hS _ (hx i)).1).trans_lt hfin)
      rw [hmass, hmass] at hstrict
      exact (not_lt_of_ge (hrmono hij)) hstrict
  let b := cSup x
  have hxb (n : ℕ) : x n ≤ b := (hcSup x).1 (mem_range_self n)
  have hba : b ≤ a := (hcSup x).2 (by rintro _ ⟨n, rfl⟩; exact (hS _ (hx n)).1)
  have hbt : μ.mass b ≤ t := by
    rw [booleanMeasureMass_monotone_iSup cSup hcSup μ x hxmono]
    exact iSup_le fun n => (hS _ (hx n)).2
  have hmb : sSup (μ.mass '' S) ≤ μ.mass b := by
    apply le_of_tendsto' hrlim
    intro n
    rw [← hmass n]
    exact booleanMeasureMass_mono cSup hcSup μ (hxb n)
  refine ⟨b, hba, hbt, fun c hc => ?_⟩
  by_contra hn
  have hbc : b ≤ c := (hcSup x).2 (by
    rintro _ ⟨n, rfl⟩
    obtain h | h := hchain.total (hx n) hc
    · exact h
    · exact False.elim (hn (h.trans (hxb n))))
  have hlt := mass_lt_of_lt cSup hcSup μ (lt_of_le_not_ge hbc hn)
    ((booleanMeasureMass_mono cSup hcSup μ (hS c hc).1).trans_lt hfin)
  exact (not_lt_of_ge ((le_sSup (mem_image_of_mem μ.mass hc)).trans hmb)) hlt

/-- Every mass between zero and the finite mass of an event is realized by a
subevent of the original atomless Boolean algebra. Countable joins suffice. -/
theorem exists_subevent_mass_eq
    (hsplit : ∀ a : C, a ≠ ⊥ → ∃ b, ⊥ < b ∧ b < a)
    {a : C} (hfin : μ.mass a < ∞) {t : ℝ≥0∞} (ht : t ≤ μ.mass a) :
    ∃ b ≤ a, μ.mass b = t := by
  let admissible := {b : C | b ≤ a ∧ μ.mass b ≤ t}
  have hbot : (⊥ : C) ∈ admissible := ⟨bot_le, by
    rw [(μ.mass_eq_zero_iff ⊥).mpr rfl]
    exact zero_le _⟩
  obtain ⟨b, -, hb⟩ := zorn_le_nonempty₀ admissible
    (fun S hS hchain c hc => by
      obtain ⟨d, hda, hdt, hub⟩ := exists_chain_upperBound cSup hcSup μ hfin hchain ⟨c, hc⟩
        (fun e he => hS he)
      exact ⟨d, ⟨hda, hdt⟩, hub⟩) ⊥ hbot
  obtain ⟨hba, hbt⟩ := hb.prop
  refine ⟨b, hba, le_antisymm hbt ?_⟩
  by_contra hn
  have hlt : μ.mass b < t := lt_of_not_ge hn
  have hrem : a \ b ≠ ⊥ := by
    intro hz
    have heq := sup_sdiff_cancel_right hba
    rw [hz, sup_bot_eq] at heq
    exact hlt.not_ge (heq ▸ ht)
  obtain ⟨d, hdr, hd, hsmall⟩ := exists_nonzero_subevent_mass_lt cSup hcSup μ
    hsplit hrem ((booleanMeasureMass_mono cSup hcSup μ sdiff_le).trans_lt hfin)
    (tsub_pos_of_lt hlt)
  have hdj : Disjoint b d := disjoint_sdiff_self_right.mono_right hdr
  have hnew : b ⊔ d ∈ admissible := by
    refine ⟨sup_le hba (hdr.trans sdiff_le), ?_⟩
    rw [booleanMeasureMass_sup_of_disjoint cSup hcSup μ hdj, add_comm]
    calc
      _ ≤ (t - μ.mass b) + μ.mass b := add_le_add hsmall.le le_rfl
      _ = t := tsub_add_cancel_of_le hbt
  have heq := hb.eq_of_le hnew le_sup_left
  have hdb : d ≤ b := heq.symm ▸ le_sup_right
  exact hd ((inf_eq_right.mpr hdb).symm.trans (disjoint_iff.mp hdj))


/-- Split a single finite-mass event into a finite list of prescribed masses.
A zero mass forces the corresponding event to be zero. -/
theorem exists_partition_mass_eq
    (hsplit : ∀ a : C, a ≠ ⊥ → ∃ b, ⊥ < b ∧ b < a)
    {n : ℕ} (t : Fin n → ℝ≥0∞) {a : C} (hfin : μ.mass a < ∞)
    (ht : (∑ i, t i) = μ.mass a) :
    ∃ p : Fin n → C, Pairwise (fun i j => Disjoint (p i) (p j)) ∧
      Finset.univ.sup p = a ∧ ∀ i, μ.mass (p i) = t i := by
  induction n generalizing a with
  | zero =>
    have ha : a = ⊥ := (μ.mass_eq_zero_iff a).mp (by simpa using ht.symm)
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, by simp [ha], fun i => Fin.elim0 i⟩
  | succ n ih =>
    have ht₀ : t 0 ≤ μ.mass a := ht ▸ Finset.single_le_sum
      (f := t) (fun i _ => zero_le (t i)) (Finset.mem_univ (0 : Fin (n + 1)))
    obtain ⟨b, hba, hb⟩ := exists_subevent_mass_eq cSup hcSup μ hsplit hfin ht₀
    have hbfin := (booleanMeasureMass_mono cSup hcSup μ hba).trans_lt hfin
    have hrem : (∑ i : Fin n, t i.succ) = μ.mass (a \ b) := by
      have hs : μ.mass b + ∑ i : Fin n, t i.succ = μ.mass a := by
        rw [hb, ← Fin.sum_univ_succ]
        exact ht
      rw [← mass_sdiff_add cSup hcSup μ hba] at hs
      exact (ENNReal.add_left_inj hbfin.ne).mp (by simpa only [add_comm] using hs)
    obtain ⟨p, hd, hp, hmass⟩ := ih (fun i => t i.succ)
      ((booleanMeasureMass_mono cSup hcSup μ sdiff_le).trans_lt hfin) hrem
    have hple (i : Fin n) : p i ≤ a \ b := hp ▸ Finset.le_sup (Finset.mem_univ i)
    have hcross (i : Fin n) : Disjoint b (p i) :=
      disjoint_sdiff_self_right.mono_right (hple i)
    refine ⟨Fin.cons b p, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · intro j
        exact Fin.cases (fun h => (h rfl).elim) (fun j _ => hcross j) j
      · intro j
        exact Fin.cases (fun _ => (hcross i).symm)
          (fun j hij => hd (fun h => hij (congrArg Fin.succ h))) j
    · apply le_antisymm
      · exact Finset.sup_le fun i _ => Fin.cases hba (fun j => (hple j).trans sdiff_le) i
      · rw [← sup_sdiff_cancel_right hba, ← hp]
        apply sup_le
        · exact Finset.le_sup (f := Fin.cons b p) (Finset.mem_univ 0)
        · exact Finset.sup_le fun i _ =>
            Finset.le_sup (f := Fin.cons b p) (Finset.mem_univ i.succ)
    · intro i
      exact Fin.cases hb hmass i

/-- Allocate each cell's mass among the same finite list of parts. Joining
the parts across cells yields one disjoint decomposition with all the prescribed
cell masses. The cells and the pieces are elements of the original algebra. -/
theorem exists_partition_matching_cell_masses
    (hsplit : ∀ a : C, a ≠ ⊥ → ∃ b, ⊥ < b ∧ b < a)
    {ι : Type*} [Fintype ι] (cell : ι → C)
    (hdis : Pairwise fun j k => Disjoint (cell j) (cell k))
    (hfin : ∀ j, μ.mass (cell j) < ∞)
    {n : ℕ} (t : ι → Fin n → ℝ≥0∞) (ht : ∀ j, (∑ i, t j i) = μ.mass (cell j)) :
    ∃ f : Fin n → C, Pairwise (fun i i' => Disjoint (f i) (f i')) ∧
      Finset.univ.sup f = Finset.univ.sup cell ∧
      ∀ i j, μ.mass (f i ⊓ cell j) = t j i := by
  classical
  choose p hd hp hmass using fun j =>
    exists_partition_mass_eq cSup hcSup μ hsplit (t j) (hfin j) (ht j)
  have hple (j : ι) (i : Fin n) : p j i ≤ cell j := hp j ▸ Finset.le_sup (Finset.mem_univ i)
  let f (i : Fin n) := Finset.univ.sup fun j => p j i
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i k hik
    apply Finset.disjoint_sup_left.mpr
    intro j _
    apply Finset.disjoint_sup_right.mpr
    intro l _
    by_cases hjl : j = l
    · subst l
      exact hd j hik
    · exact (hdis hjl).mono (hple j i) (hple l k)
  · change Finset.univ.sup (fun i => Finset.univ.sup (fun j => p j i)) = _
    rw [Finset.sup_comm]
    exact congrArg (Finset.univ.sup) (funext hp)
  · intro i j
    suffices heq : f i ⊓ cell j = p j i by rw [heq, hmass]
    change (Finset.univ.sup fun k => p k i) ⊓ cell j = p j i
    rw [Finset.sup_inf_distrib_right]
    refine le_antisymm (Finset.sup_le fun k _ => ?_) ?_
    · by_cases hkj : k = j
      · subst k
        exact inf_le_left
      · rw [disjoint_iff.mp ((hdis hkj).mono_left (hple k i))]
        exact bot_le
    · exact (inf_eq_left.mpr (hple j i)).symm.le.trans
        (Finset.le_sup (f := fun k => p k i ⊓ cell j) (Finset.mem_univ j))

end

end NakanoLattices
