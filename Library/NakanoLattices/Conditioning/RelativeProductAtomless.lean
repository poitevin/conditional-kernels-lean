import NakanoLattices.Conditioning.RelativeProductEmbeddings
import NakanoLattices.MeasureAlgebras.BooleanAtomlessSplitting

/-! Atomlessness of the point-free relative product. -/

namespace NakanoLattices.RelativeGridCompletion

open scoped ENNReal

noncomputable section

variable {C : Type*} [CompleteBooleanAlgebra C]
  (μ : BooleanSigmaMeasureData C (fun a : ℕ → C => ⨆ n, a n)) (hμ : μ.mass ⊤ ≠ ∞)
  (H : BooleanSubalgebra C) (hH : IsCountableSupClosed (fun a : ℕ → C => ⨆ n, a n) H)

local notation "P" => RelativeGridCompletion μ hμ H hH
local notation "L" => left μ hμ H hH
local notation "m" => mass μ hμ H hH

/-- An atom would lie under one element of each equal-mass partition
in the first coordinate. These partitions have arbitrarily small cell masses. -/
theorem not_isAtom_of_atomless
    (hsplit : ∀ a : C, a ≠ ⊥ → ∃ b, ⊥ < b ∧ b < a) (a : P) : ¬ IsAtom a := by
  classical
  intro hatom
  have ha : 0 < m a :=
    lt_of_le_of_ne (mass_nonneg μ hμ H hH a)
      (Ne.symm ((mass_eq_zero_iff μ hμ H hH a).not.mpr hatom.ne_bot))
  obtain ⟨n, hn⟩ := exists_nat_gt (m ⊤ / m a)
  let k := n + 1
  have hk : 0 < k := Nat.succ_pos _
  have hsmall : m ⊤ / (k : ℝ) < m a := by
    have h : m ⊤ / m a < (k : ℝ) := hn.trans (by exact_mod_cast Nat.lt_succ_self n)
    exact (div_lt_iff₀ (by exact_mod_cast hk)).mpr
      (by simpa only [mul_comm] using (div_lt_iff₀ ha).mp h)
  let t : Fin k → ℝ≥0∞ := fun _ => μ.mass ⊤ / (k : ℝ≥0∞)
  have ht : (∑ i, t i) = μ.mass ⊤ := by
    simp only [t, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_comm, ENNReal.div_mul_cancel (by exact_mod_cast hk.ne') (ENNReal.natCast_ne_top k)]
  obtain ⟨p, _, hp, hm⟩ := exists_partition_mass_eq
    (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup) μ hsplit t hμ.lt_top ht
  have htop : (Finset.univ.sup fun i => L (p i)) = ⊤ := by
    change (Finset.univ.sup (L ∘ p)) = ⊤
    rw [← map_finset_sup L, hp, map_top]
  obtain ⟨i, hi⟩ : ∃ i : Fin k, a ⊓ L (p i) ≠ ⊥ := by
    by_contra! h
    have he : (Finset.univ.sup fun i => a ⊓ L (p i)) = a := by
      rw [← Finset.sup_inf_distrib_left, htop, inf_top_eq]
    have he' : (Finset.univ.sup fun i => a ⊓ L (p i)) = ⊥ := le_bot_iff.mp (Finset.sup_le fun i _ => (h i).le)
    exact hatom.ne_bot (he.symm.trans he')
  have hal : a ≤ L (p i) :=
    ((hatom.le_iff_eq hi).mp inf_le_left).symm.le.trans inf_le_right
  have hmi : m (L (p i)) = m ⊤ / (k : ℝ) := by
    rw [left_apply, mass_leftEvent, hm, mass_top]
    simp only [t, ENNReal.toReal_div, ENNReal.toReal_natCast]
  exact hsmall.not_ge ((mass_mono μ hμ H hH hal).trans_eq hmi)

/-- This is the splitting formulation of atomlessness used in the manuscript. -/
theorem exists_subevent_of_atomless
    (hsplit : ∀ a : C, a ≠ ⊥ → ∃ b, ⊥ < b ∧ b < a) {a : P} (ha : a ≠ ⊥) :
    ∃ b, ⊥ < b ∧ b < a := by
  classical
  by_contra! h
  apply not_isAtom_of_atomless μ hμ H hH hsplit a
  refine ⟨ha, fun b hba => ?_⟩
  by_contra hne
  exact h b (bot_lt_iff_ne_bot.mpr hne) hba

end

end NakanoLattices.RelativeGridCompletion
