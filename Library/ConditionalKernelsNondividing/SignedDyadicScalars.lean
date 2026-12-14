import ConditionalKernelsNondividing.DyadicModularNorm
import Mathlib.Analysis.SpecificLimits.Basic

/-! Signed dyadic rational approximants whose absolute values never
exceed the original coefficient. This preserves literal scalar-symbol
input/output ball bounds. -/

namespace ConditionalKernelsNondividing

open Filter
open scoped Topology

noncomputable section

def IsSignedDyadicRat (q : ℚ) : Prop := ∃ m : ℤ, ∃ k : ℕ, q = (m : ℚ) / (2 : ℚ) ^ k

theorem isSignedDyadicRat_zero : IsSignedDyadicRat 0 := ⟨0, 0, by simp⟩

theorem IsSignedDyadicRat.neg {q : ℚ} (hq : IsSignedDyadicRat q) : IsSignedDyadicRat (-q) := by
  obtain ⟨m, k, rfl⟩ := hq
  exact ⟨-m, k, by push_cast; ring⟩

private theorem exists_nonneg_signedDyadic_near (x : ℝ) (hx : 0 ≤ x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℚ, IsSignedDyadicRat c ∧ 0 ≤ (c : ℝ) ∧ (c : ℝ) ≤ x ∧ |(c : ℝ) - x| < ε := by
  by_cases hxzero : x = 0
  · subst x
    exact ⟨0, isSignedDyadicRat_zero, by norm_num, by norm_num, by simpa using hε⟩
  have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hxzero)
  obtain ⟨d, hd, hlo, hup⟩ := exists_positiveDyadic_between
    (le_max_left 0 (x - ε)) (max_lt hxpos (sub_lt_self x hε))
  obtain ⟨m, k, hm, hrepr⟩ := hd
  let c : ℚ := (m : ℚ) / (2 : ℚ) ^ k
  have hcast : (c : ℝ) = d := by
    rw [hrepr]
    simp only [c, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
  refine ⟨c, ⟨(m : ℤ), k, by simp [c]⟩, ?_, ?_, ?_⟩
  · rw [hcast]
    exact (le_max_left 0 (x - ε)).trans hlo.le
  · rw [hcast]
    exact hup.le
  · rw [hcast, abs_of_nonpos (sub_nonpos.mpr hup.le)]
    have h := (le_max_right 0 (x - ε)).trans_lt hlo
    linarith

/-- Every real coefficient has arbitrarily close signed dyadic rational
approximants from below in absolute value. -/
theorem exists_signedDyadicRat_near (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℚ, IsSignedDyadicRat c ∧ |(c : ℝ)| ≤ |x| ∧ |(c : ℝ) - x| < ε := by
  by_cases hx : 0 ≤ x
  · obtain ⟨c, hc, hcpos, hcle, hdist⟩ := exists_nonneg_signedDyadic_near x hx hε
    exact ⟨c, hc, by simpa only [abs_of_nonneg hcpos, abs_of_nonneg hx] using hcle, hdist⟩
  · have hxneg : x < 0 := lt_of_not_ge hx
    obtain ⟨c, hc, hcpos, hcle, hdist⟩ := exists_nonneg_signedDyadic_near (-x) (neg_nonneg.mpr hxneg.le) hε
    refine ⟨-c, hc.neg, ?_, ?_⟩
    · simpa only [Rat.cast_neg, abs_neg, abs_of_nonneg hcpos, abs_of_neg hxneg] using hcle
    · rw [Rat.cast_neg, show -(c : ℝ) - x = -((c : ℝ) - (-x)) by ring, abs_neg]
      exact hdist

/-- A shared coefficient sequence, usable in every source or target model,
with the original scalar bound at every stage. -/
def signedDyadicApprox (q : ℚ) (j : ℕ) : ℚ :=
  Classical.choose (exists_signedDyadicRat_near (q : ℝ)
    (show 0 < 1 / ((j : ℝ) + 1) by positivity))

theorem signedDyadicApprox_spec (q : ℚ) (j : ℕ) :
    IsSignedDyadicRat (signedDyadicApprox q j) ∧
      |(signedDyadicApprox q j : ℝ)| ≤ |(q : ℝ)| ∧
      |(signedDyadicApprox q j : ℝ) - (q : ℝ)| < 1 / ((j : ℝ) + 1) :=
  Classical.choose_spec (exists_signedDyadicRat_near (q : ℝ)
    (show 0 < 1 / ((j : ℝ) + 1) by positivity))

theorem signedDyadicApprox_nnabs_le (q : ℚ) (j : ℕ) :
    (signedDyadicApprox q j).nnabs ≤ q.nnabs := by
  have h := (signedDyadicApprox_spec q j).2.1
  exact_mod_cast h

theorem tendsto_signedDyadicApprox (q : ℚ) :
    Tendsto (fun j => (signedDyadicApprox q j : ℝ)) atTop (𝓝 (q : ℝ)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    tendsto_one_div_add_atTop_nhds_zero_nat
  exact Eventually.of_forall (fun j => (signedDyadicApprox_spec q j).2.2.le)

end
end ConditionalKernelsNondividing
