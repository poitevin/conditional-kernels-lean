import Axioms2.ModularDerivative
import Mathlib.Order.SymmDiff
import NakanoLattices.Reconstruction.OrderBandMeasure

/-! Right derivatives and the derivative measure on the original bands. -/

namespace NakanoLattices.BandEvents

open Axioms2 ConditionalKernelsNondividing Filter GurarijBanachLattice Set
open scoped ENNReal Topology symmDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ConditionallyCompleteLattice E] [RealBanachLattice E]
  {r s : ℝ} (Θ : ScalingModular E r s) {u : E} (hu : 0 ≤ u)

attribute [local instance] orderCompleteBooleanAlgebra

/-- The right derivative of the original modular profile of a band indicator. -/
def orderIndicatorDerivative (u : E) (A : BandEvents E) : ℝ :=
  exponentialProfileRightDeriv Θ (A.positiveProjection u)

local notation "d" => orderIndicatorDerivative Θ u
local notation "m" => (fun A : BandEvents E =>
  IndicatorModular.value (ScalingModular.toIndicatorModular Θ) (positiveProjection A u))

include hu in
theorem orderIndicator_hasRightDeriv (A : BandEvents E) :
    HasDerivWithinAt (exponentialProfile Θ (A.positiveProjection u)) (d A) (Ioi 0) 0 :=
  hasRightDeriv_exponentialProfile Θ (A.positiveProjection_spec hu).2.1

include hu in
theorem orderIndicatorDerivative_bounds (hrs : r ≤ s) (A : BandEvents E) :
    r * m A ≤ d A ∧ d A ≤ s * m A :=
  exponentialProfileRightDeriv_bounds Θ hrs (A.positiveProjection_spec hu).2.1

include hu in
theorem orderIndicatorDerivative_nonneg (hr : 0 ≤ r) (hrs : r ≤ s) (A : BandEvents E) :
    0 ≤ d A :=
  (mul_nonneg hr (Θ.nonneg _)).trans (orderIndicatorDerivative_bounds Θ hu hrs A).1

include hu in
@[simp]
theorem orderIndicatorDerivative_bot : d (⊥ : BandEvents E) = 0 := by
  change exponentialProfileRightDeriv Θ ((zeroBand : BandEvents E).positiveProjection u) = 0
  rw [positiveProjection_zeroBand hu, exponentialProfileRightDeriv_zero]

include hu in
theorem orderIndicatorDerivative_sup {A B : BandEvents E} (h : Disjoint A B) :
    d (A ⊔ B) = d A + d B := by
  unfold orderIndicatorDerivative
  rw [positiveProjection_sup_of_disjoint hu h]
  exact exponentialProfileRightDeriv_add Θ (A.positiveProjection_spec hu).2.1
    (B.positiveProjection_spec hu).2.1 (positiveProjection_latticeDisjoint hu h)

include hu in
private theorem value_sup {A B : BandEvents E} (h : Disjoint A B) :
    m (A ⊔ B) = m A + m B := by
  change Θ.value ((A ⊔ B).positiveProjection u) = _
  rw [positiveProjection_sup_of_disjoint hu h]
  exact Θ.disjoint_add (positiveProjection_latticeDisjoint hu h)

private theorem apply_finset_sup {C ι : Type*} [BooleanAlgebra C] (f : C → ℝ)
    (hf0 : f ⊥ = 0) (hf : ∀ ⦃A B⦄, Disjoint A B → f (A ⊔ B) = f A + f B)
    (a : ι → C) (ha : Pairwise fun i j => Disjoint (a i) (a j)) (F : Finset ι) :
    f (F.sup a) = ∑ i ∈ F, f (a i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [hf0]
  | insert i F hi ih =>
      have hd : Disjoint (a i) (F.sup a) := Finset.disjoint_sup_right.mpr fun j hj =>
        ha (fun hij => hi (hij ▸ hj))
      rw [Finset.sup_insert, hf hd, ih, Finset.sum_insert hi]

include hu in
/-- The remainder after a finite disjoint join has derivative bounded by its
indicator mass. The remainder masses tend to zero by countable additivity. -/
theorem orderIndicatorDerivative_hasSum (hr : 0 ≤ r) (hrs : r ≤ s)
    (horder : DisjointSequencesAreNormNull E)
    (a : ℕ → BandEvents E) (ha : Pairwise fun i j => Disjoint (a i) (a j)) :
    HasSum (fun i => d (a i)) (d (⨆ i, a i)) := by
  let A := ⨆ i, a i
  let accum (n : ℕ) := (Finset.range n).sup a
  have hle (n : ℕ) : accum n ≤ A :=
    Finset.sup_le fun i _ => le_iSup a i
  have hjoin (n : ℕ) : accum n ⊔ (A \ accum n) = A :=
    sup_sdiff_cancel_right (hle n)
  have hval0 : m (⊥ : BandEvents E) = 0 := by
    change Θ.value ((zeroBand : BandEvents E).positiveProjection u) = 0
    rw [positiveProjection_zeroBand hu, (Θ.eq_zero_iff _).mpr rfl]
  have hsum (n : ℕ) : m (accum n) = ∑ i ∈ Finset.range n, m (a i) :=
    apply_finset_sup m hval0 (fun {_ _} h => value_sup Θ hu h) a ha _
  have hpartial : Tendsto (fun n => m (accum n)) atTop (𝓝 (m A)) :=
    (orderIndicator_modular_hasSum hu Θ.toIndicatorModular horder a ha).tendsto_sum_nat.congr
      (fun n => (hsum n).symm)
  have htail : Tendsto (fun n => m (A \ accum n)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := m A)).sub hpartial
    rw [sub_self] at h
    refine h.congr fun n => ?_
    have he := (congrArg m (hjoin n).symm).trans (value_sup Θ hu disjoint_sdiff_self_right)
    exact sub_eq_iff_eq_add.mpr (he.trans (add_comm _ _))
  have htail' : Tendsto (fun n => d (A \ accum n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => orderIndicatorDerivative_nonneg Θ hu hr hrs _)
      (fun n => (orderIndicatorDerivative_bounds Θ hu hrs _).2)
      (by simpa only [mul_zero] using htail.const_mul s)
  have h := (tendsto_const_nhds (x := d A)).sub htail'
  rw [sub_zero] at h
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun i => orderIndicatorDerivative_nonneg Θ hu hr hrs (a i)) _).mpr
    (h.congr fun n => ?_)
  have hsumD : d (accum n) = ∑ i ∈ Finset.range n, d (a i) :=
    apply_finset_sup d (orderIndicatorDerivative_bot Θ hu)
      (fun {_ _} h => orderIndicatorDerivative_sup Θ hu h) a ha _
  have he := (congrArg d (hjoin n).symm).trans
    (orderIndicatorDerivative_sup Θ hu disjoint_sdiff_self_right)
  rw [← hsumD]
  exact sub_eq_iff_eq_add.mpr he

/-- When the lower exponent bound is positive, the right derivatives
give a strictly positive countably additive mass on the same bands. -/
def orderBandDerivativeMeasure (hr : 0 < r) (hrs : r ≤ s)
    (hweak : ∀ y : E, LatticeDisjoint y u → y = 0)
    (horder : DisjointSequencesAreNormNull E) :
    BooleanSigmaMeasureData (BandEvents E) (fun a => ⨆ n : ℕ, a n) where
  mass A := ENNReal.ofReal (d A)
  mass_eq_zero_iff A := by
    rw [ENNReal.ofReal_eq_zero]
    constructor
    · intro h
      have hm : m A ≤ 0 := nonpos_of_mul_nonpos_right
        ((orderIndicatorDerivative_bounds Θ hu hrs A).1.trans h) hr
      exact (positiveProjection_eq_zero_iff hu hweak A).mp
        ((Θ.eq_zero_iff _).mp (le_antisymm hm (Θ.nonneg _)))
    · rintro rfl
      exact (orderIndicatorDerivative_bot Θ hu).le
  mass_disjointSup a ha := by
    have hsum := orderIndicatorDerivative_hasSum Θ hu hr.le hrs horder a ha
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => orderIndicatorDerivative_nonneg Θ hu hr.le hrs (a i))
      hsum.summable, hsum.tsum_eq]

theorem orderBandDerivativeMeasure_bounds (hr : 0 < r) (hrs : r ≤ s)
    (hweak : ∀ y : E, LatticeDisjoint y u → y = 0)
    (horder : DisjointSequencesAreNormNull E) (A : BandEvents E) :
    ENNReal.ofReal r * (orderBandMeasureData hu Θ.toIndicatorModular hweak horder).mass A ≤
      (orderBandDerivativeMeasure Θ hu hr hrs hweak horder).mass A ∧
    (orderBandDerivativeMeasure Θ hu hr hrs hweak horder).mass A ≤
      ENNReal.ofReal s * (orderBandMeasureData hu Θ.toIndicatorModular hweak horder).mass A := by
  change ENNReal.ofReal r * ENNReal.ofReal (m A) ≤ ENNReal.ofReal (d A) ∧
    ENNReal.ofReal (d A) ≤ ENNReal.ofReal s * ENNReal.ofReal (m A)
  rw [← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_mul (hr.le.trans hrs)]
  have h := orderIndicatorDerivative_bounds Θ hu hrs A
  exact ⟨ENNReal.ofReal_le_ofReal h.1, ENNReal.ofReal_le_ofReal h.2⟩

include hu in
/-- The derivative varies by at most the upper exponent bound times
the value mass of the symmetric difference. -/
theorem abs_orderIndicatorDerivative_sub_le (hr : 0 ≤ r) (hrs : r ≤ s)
    (A B : BandEvents E) : |d A - d B| ≤ s * m (A ∆ B) := by
  have hA : A ⊓ B ⊔ (A \ B) = A := by rw [sdiff_eq, ← inf_sup_left, sup_compl_eq_top, inf_top_eq]
  have hB : A ⊓ B ⊔ (B \ A) = B := by
    rw [inf_comm, sdiff_eq, ← inf_sup_left, sup_compl_eq_top, inf_top_eq]
  have hdA : Disjoint (A ⊓ B) (A \ B) :=
    disjoint_sdiff_self_right.mono_left inf_le_right
  have hdB : Disjoint (A ⊓ B) (B \ A) :=
    disjoint_sdiff_self_right.mono_left inf_le_left
  have hd : Disjoint (A \ B) (B \ A) := disjoint_sdiff_self_left.mono_right sdiff_le
  have hDA := orderIndicatorDerivative_sup Θ hu hdA
  have hDB := orderIndicatorDerivative_sup Θ hu hdB
  rw [hA] at hDA
  rw [hB] at hDB
  rw [hDA, hDB, symmDiff_def, value_sup Θ hu hd]
  have hlo (C : BandEvents E) := orderIndicatorDerivative_nonneg Θ hu hr hrs C
  have hhi (C : BandEvents E) := (orderIndicatorDerivative_bounds Θ hu hrs C).2
  have hm (C : BandEvents E) : 0 ≤ s * m C := (hlo C).trans (hhi C)
  rw [abs_le, mul_add]
  constructor <;> linarith [hlo (A \ B), hlo (B \ A), hhi (A \ B), hhi (B \ A),
    hm (A \ B), hm (B \ A)]

end
end NakanoLattices.BandEvents
