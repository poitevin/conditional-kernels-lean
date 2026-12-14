import NakanoLattices.MeasureAlgebras.BooleanHahn

/-! The rational cuts of a bounded density on the original Boolean algebra. -/

namespace NakanoLattices

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joinSeq" => fun a : ℕ → C => ⨆ i, a i
local notation "MData" => BooleanSigmaMeasureData C joinSeq
local notation "S" => IntrinsicRationalScalar C ⊥ ⊤

theorem hasSum_booleanMass_toReal (μ : MData) (hμ : μ.mass ⊤ ≠ ∞)
    (a : ℕ → C) (ha : Pairwise fun i j => Disjoint (a i) (a j)) :
    HasSum (fun i => (μ.mass (a i)).toReal) (μ.mass (⨆ i, a i)).toReal := by
  rw [μ.mass_disjointSup a ha, ENNReal.tsum_toReal_eq (fun i => booleanMass_ne_top μ hμ (a i))]
  exact ENNReal.hasSum_toReal (μ.mass_disjointSup a ha ▸ booleanMass_ne_top μ hμ _)

private def comparisonEvent (μ ν : MData) (hμ : μ.mass ⊤ ≠ ∞) (hν : ν.mass ⊤ ≠ ∞)
    (q : ℚ) : C :=
  (exists_booleanHahnEvent μ ν hμ hν q).choose

variable (μ ν : BooleanSigmaMeasureData C (fun a => ⨆ i : ℕ, a i))
  (hμ : μ.mass ⊤ ≠ ∞) (hν : ν.mass ⊤ ≠ ∞)

private theorem comparisonEvent_lower (q : ℚ) {a : C} (ha : a ≤ comparisonEvent μ ν hμ hν q) :
    (q : ℝ) * (ν.mass a).toReal ≤ (μ.mass a).toReal :=
  (exists_booleanHahnEvent μ ν hμ hν q).choose_spec.1 a ha

private theorem comparisonEvent_upper (q : ℚ) {a : C} (ha : a ≤ (comparisonEvent μ ν hμ hν q)ᶜ) :
    (μ.mass a).toReal ≤ (q : ℝ) * (ν.mass a).toReal :=
  (exists_booleanHahnEvent μ ν hμ hν q).choose_spec.2 a ha

/-- The strict cut at a real threshold joins the comparison events at
all strictly larger rational levels. -/
def booleanDensityCut (μ ν : MData) (hμ : μ.mass ⊤ ≠ ∞) (hν : ν.mass ⊤ ≠ ∞)
    (t : ℝ) : C :=
  ⨆ q : {q : ℚ // t < (q : ℝ)}, comparisonEvent μ ν hμ hν q

local notation "densityCut" => booleanDensityCut (C := C) μ ν hμ hν

theorem booleanDensityCut_antitone : Antitone densityCut := by
  intro t v h
  exact iSup_le fun q => le_iSup (fun q : {q : ℚ // t < (q : ℝ)} =>
    comparisonEvent μ ν hμ hν q) ⟨q.1, h.trans_lt q.2⟩

/-- Each subevent of the strict cut has mass ratio bounded below by its threshold. -/
theorem booleanDensityCut_lower (t : ℝ) {a : C} (ha : a ≤ densityCut t) :
    t * (ν.mass a).toReal ≤ (μ.mass a).toReal := by
  obtain ⟨q, hq⟩ := exists_rat_gt t
  letI : Nonempty {q : ℚ // t < (q : ℝ)} := ⟨⟨q, hq⟩⟩
  obtain ⟨qseq, hseq⟩ := exists_surjective_nat {q : ℚ // t < (q : ℝ)}
  let b (n : ℕ) := a ⊓ comparisonEvent μ ν hμ hν (qseq n)
  let d := disjointed b
  have hd : Pairwise fun i j => Disjoint (d i) (d j) := disjoint_disjointed b
  have hjoin : (⨆ n, d n) = a := by
    rw [iSup_disjointed]
    change (⨆ n, a ⊓ comparisonEvent μ ν hμ hν (qseq n)) = a
    rw [← inf_iSup_eq]
    have he : (⨆ n, comparisonEvent μ ν hμ hν (qseq n)) = densityCut t := by
      apply le_antisymm
      · exact iSup_le fun n => le_iSup (fun q : {q : ℚ // t < (q : ℝ)} =>
          comparisonEvent μ ν hμ hν q) (qseq n)
      · apply iSup_le
        rintro i
        obtain ⟨n, rfl⟩ := hseq i
        exact le_iSup (fun n => comparisonEvent μ ν hμ hν (qseq n)) n
    rw [he, inf_eq_left.mpr ha]
  have hn (n : ℕ) : t * (ν.mass (d n)).toReal ≤ (μ.mass (d n)).toReal :=
    (mul_le_mul_of_nonneg_right (qseq n).2.le ENNReal.toReal_nonneg).trans
      (comparisonEvent_lower μ ν hμ hν (qseq n) ((disjointed_le b n).trans inf_le_right))
  have hνsum := (hasSum_booleanMass_toReal ν hν d hd).mul_left t
  have hμsum := hasSum_booleanMass_toReal μ hμ d hd
  rw [hjoin] at hνsum hμsum
  rw [← hνsum.tsum_eq, ← hμsum.tsum_eq]
  exact hνsum.summable.tsum_le_tsum hn hμsum.summable

/-- Each subevent of the complementary cut has mass ratio bounded above by its threshold. -/
theorem booleanDensityCut_upper (t : ℝ) {a : C} (ha : a ≤ (densityCut t)ᶜ) :
    (μ.mass a).toReal ≤ t * (ν.mass a).toReal := by
  by_cases hzero : (ν.mass a).toReal = 0
  · have he := (booleanMass_toReal_eq_zero_iff ν hν a).mp hzero
    rw [he, (μ.mass_eq_zero_iff ⊥).mpr rfl, (ν.mass_eq_zero_iff ⊥).mpr rfl]
    simp
  · have hp : 0 < (ν.mass a).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hzero)
    by_contra! ht
    have ht' := (lt_div_iff₀ hp).mpr ht
    obtain ⟨q, hq, hqr⟩ := exists_rat_btwn ht'
    have hc : comparisonEvent μ ν hμ hν q ≤ densityCut t :=
      le_iSup (fun q : {q : ℚ // t < (q : ℝ)} => comparisonEvent μ ν hμ hν q) ⟨q, hq⟩
    exact ((lt_div_iff₀ hp).mp hqr).not_ge
      (comparisonEvent_upper μ ν hμ hν q (ha.trans (compl_le_compl hc)))

variable {r s : ℝ}
  (hlo : ∀ a, r * (ν.mass a).toReal ≤ (μ.mass a).toReal)
  (hhi : ∀ a, (μ.mass a).toReal ≤ s * (ν.mass a).toReal)

include hlo in
theorem booleanDensityCut_eq_top {t : ℝ} (ht : t < r) : densityCut t = ⊤ := by
  have hle := (hlo (densityCut t)ᶜ).trans (booleanDensityCut_upper μ ν hμ hν t (a := (densityCut t)ᶜ) le_rfl)
  have hzero : (ν.mass (densityCut t)ᶜ).toReal = 0 := by
    by_contra hn
    exact (not_lt_of_ge hle)
      (mul_lt_mul_of_pos_right ht (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hn)))
  have he := (booleanMass_toReal_eq_zero_iff ν hν _).mp hzero
  simpa using congrArg compl he

include hhi in
theorem booleanDensityCut_eq_bot {t : ℝ} (ht : s ≤ t) : densityCut t = ⊥ := by
  apply le_antisymm (iSup_le ?_) bot_le
  intro q
  let a := comparisonEvent μ ν hμ hν q
  have hle := (comparisonEvent_lower μ ν hμ hν q (a := a) le_rfl).trans (hhi a)
  have hzero : (ν.mass a).toReal = 0 := by
    by_contra hn
    exact (not_lt_of_ge hle) (mul_lt_mul_of_pos_right (ht.trans_lt q.2)
      (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hn)))
  exact ((booleanMass_toReal_eq_zero_iff ν hν a).mp hzero).le

/-- The finite real scalar defined by the strict threshold cuts. -/
def booleanDensity : S where
  cut q := densityCut q
  antitone_cut := fun _ _ h => booleanDensityCut_antitone μ ν hμ hν (by exact_mod_cast h)
  rounded q := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨t, rfl⟩
      exact booleanDensityCut_antitone μ ν hμ hν (by exact_mod_cast t.2.le)
    · intro a ha
      apply iSup_le
      intro t
      have ht : q < t.1 := by exact_mod_cast t.2
      obtain ⟨v, hv, hvt⟩ := exists_between ht
      have hvt' : (v : ℝ) < t.1 := by exact_mod_cast hvt
      exact (le_iSup (fun q : {q : ℚ // (v : ℝ) < (q : ℝ)} =>
        comparisonEvent μ ν hμ hν q) ⟨t.1, hvt'⟩).trans
        (ha (mem_range_self (⟨v, hv⟩ : {v : ℚ // q < v})))
  exhaustive := by
    obtain ⟨q, hq⟩ := exists_rat_lt r
    exact ⟨fun _ _ => le_top, fun a ha =>
      (booleanDensityCut_eq_top μ ν hμ hν hlo hq).symm.trans_le (ha (mem_range_self q))⟩
  finite := by
    obtain ⟨q, hq⟩ := exists_rat_gt s
    exact ⟨fun _ _ => bot_le, fun a ha => (ha (mem_range_self q)).trans_eq
      (booleanDensityCut_eq_bot μ ν hμ hν hhi hq.le)⟩

local notation "density" => booleanDensity μ ν hμ hν hlo hhi

theorem booleanDensity_realCut (t : ℝ) :
    (booleanScalarReal joinSeq (fun _ => isLUB_iSup) density).cut t = densityCut t := by
  have h := (booleanScalarReal joinSeq (fun _ => isLUB_iSup) density).rounded t
  simp only [booleanScalarReal_rat] at h
  change IsLUB (range fun q : {q : ℚ // t < (q : ℝ)} => densityCut q) _ at h
  apply le_antisymm
  · exact h.2 (by
      rintro _ ⟨q, rfl⟩
      exact booleanDensityCut_antitone μ ν hμ hν q.2.le)
  · apply iSup_le
    intro q
    obtain ⟨v, hv, hvq⟩ := exists_rat_btwn q.2
    exact (le_iSup (fun r : {r : ℚ // (v : ℝ) < (r : ℝ)} =>
      comparisonEvent μ ν hμ hν r) ⟨q.1, hvq⟩).trans
      (h.1 (mem_range_self (⟨v, hv⟩ : {q : ℚ // t < (q : ℝ)})))

end
end NakanoLattices
