import Nakano.Analysis.ModularLaplace
import Mathlib.Order.Interval.Set.Union

/-!
# Canonical finite partitions of bounded exponent fields

This file divides a compact real interval into finitely many consecutive
uniform cells.  All cells except the last are left-closed and right-open; the
last is closed at both ends, so the family is an exact disjoint cover.

Pulling the cells back along a measurable exponent gives canonical measurable
pieces of every finite-modular vector.  The pieces sum to the original vector,
their extended and real modular masses sum exactly, and each positive-mass
piece satisfies the interval-defect estimate at the uniform mesh width.
-/

open scoped ENNReal BigOperators
open MeasureTheory Set

namespace Nakano.Analysis

noncomputable section

namespace Exponent

/-- The width of one cell in a partition having `pieceTail + 1` pieces. -/
def uniformStep (lower upper : ℝ) (pieceTail : ℕ) : ℝ :=
  (upper - lower) / (pieceTail + 1)

/-- The `i`-th endpoint in a uniform partition. -/
def uniformBoundary (lower upper : ℝ) (pieceTail i : ℕ) : ℝ :=
  lower + i * uniformStep lower upper pieceTail

/-- The `i`-th uniform interval.  The last interval includes its right
endpoint; every earlier interval excludes it. -/
def uniformInterval (lower upper : ℝ) (pieceTail : ℕ)
    (i : Fin (pieceTail + 1)) : Set ℝ :=
  if i = Fin.last pieceTail then
    Set.Icc (uniformBoundary lower upper pieceTail i)
      (uniformBoundary lower upper pieceTail (i + 1))
  else
    Set.Ico (uniformBoundary lower upper pieceTail i)
      (uniformBoundary lower upper pieceTail (i + 1))

/-- A uniform step is nonnegative when its ambient interval is ordered. -/
theorem uniformStep_nonneg {lower upper : ℝ} (h : lower ≤ upper)
    (pieceTail : ℕ) : 0 ≤ uniformStep lower upper pieceTail := by
  unfold uniformStep
  have hden : 0 ≤ (pieceTail : ℝ) + 1 := by positivity
  exact div_nonneg (sub_nonneg.2 h) hden

/-- Uniform partition endpoints increase with their natural-number index. -/
theorem uniformBoundary_monotone {lower upper : ℝ} (h : lower ≤ upper)
    (pieceTail : ℕ) : Monotone (uniformBoundary lower upper pieceTail) := by
  intro i j hij
  unfold uniformBoundary
  have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
  have hmul := mul_le_mul_of_nonneg_right hij'
    (uniformStep_nonneg h pieceTail)
  linarith

/-- The zeroth uniform endpoint is the lower ambient endpoint. -/
@[simp]
theorem uniformBoundary_zero (lower upper : ℝ) (pieceTail : ℕ) :
    uniformBoundary lower upper pieceTail 0 = lower := by
  simp [uniformBoundary]

/-- The endpoint after the last cell is the upper ambient endpoint. -/
@[simp]
theorem uniformBoundary_count (lower upper : ℝ) (pieceTail : ℕ) :
    uniformBoundary lower upper pieceTail (pieceTail + 1) = upper := by
  unfold uniformBoundary uniformStep
  have hcount : ((pieceTail + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- Every canonical uniform interval is Borel measurable. -/
theorem measurableSet_uniformInterval (lower upper : ℝ) (pieceTail : ℕ)
    (i : Fin (pieceTail + 1)) :
    MeasurableSet (uniformInterval lower upper pieceTail i) := by
  unfold uniformInterval
  split_ifs
  · exact measurableSet_Icc
  · exact measurableSet_Ico

/-- Each uniform interval lies in its ambient closed interval. -/
theorem uniformInterval_subset_Icc {lower upper : ℝ} (h : lower ≤ upper)
    (pieceTail : ℕ) (i : Fin (pieceTail + 1)) :
    uniformInterval lower upper pieceTail i ⊆ Set.Icc lower upper := by
  intro x hx
  have hmono := uniformBoundary_monotone h pieceTail
  have hilower : lower ≤ uniformBoundary lower upper pieceTail i := by
    calc
      lower = uniformBoundary lower upper pieceTail 0 :=
        (uniformBoundary_zero lower upper pieceTail).symm
      _ ≤ uniformBoundary lower upper pieceTail i := hmono (Nat.zero_le i)
  have hiupper : uniformBoundary lower upper pieceTail (i + 1) ≤ upper := by
    calc
      uniformBoundary lower upper pieceTail (i + 1) ≤
          uniformBoundary lower upper pieceTail (pieceTail + 1) :=
        hmono i.isLt
      _ = upper := uniformBoundary_count lower upper pieceTail
  unfold uniformInterval at hx
  split_ifs at hx
  · exact ⟨hilower.trans hx.1, hx.2.trans hiupper⟩
  · exact ⟨hilower.trans hx.1, hx.2.le.trans hiupper⟩

/-- The canonical uniform intervals cover their ambient closed interval. -/
theorem Icc_subset_iUnion_uniformInterval {lower upper : ℝ}
    (h : lower ≤ upper) (pieceTail : ℕ) :
    Set.Icc lower upper ⊆
      ⋃ i : Fin (pieceTail + 1), uniformInterval lower upper pieceTail i := by
  intro x hx
  by_cases hxu : x = upper
  · rw [hxu]
    apply mem_iUnion.2
    refine ⟨Fin.last pieceTail, ?_⟩
    simp only [uniformInterval]
    constructor
    · have hmono := uniformBoundary_monotone h pieceTail
      calc
        uniformBoundary lower upper pieceTail (Fin.last pieceTail) ≤
            uniformBoundary lower upper pieceTail (pieceTail + 1) :=
          hmono (by simp)
        _ = upper := uniformBoundary_count lower upper pieceTail
    · simp
  · have hxlt : x < upper := lt_of_le_of_ne hx.2 hxu
    have hxico : x ∈ Set.Ico lower upper := ⟨hx.1, hxlt⟩
    have hxico' : x ∈ Set.Ico
        (uniformBoundary lower upper pieceTail 0)
        (uniformBoundary lower upper pieceTail (pieceTail + 1)) := by
      simpa using hxico
    have hcover := Ico_subset_biUnion_Ico (pieceTail + 1)
      (uniformBoundary lower upper pieceTail) hxico'
    simp only [mem_iUnion, Finset.mem_range] at hcover
    obtain ⟨i, hi, hxi⟩ := hcover
    apply mem_iUnion.2
    let fi : Fin (pieceTail + 1) := ⟨i, hi⟩
    refine ⟨fi, ?_⟩
    unfold uniformInterval
    split_ifs
    · exact ⟨hxi.1, hxi.2.le⟩
    · exact hxi

/-- The union of the canonical uniform intervals is exactly the ambient
closed interval. -/
theorem iUnion_uniformInterval {lower upper : ℝ} (h : lower ≤ upper)
    (pieceTail : ℕ) :
    (⋃ i : Fin (pieceTail + 1), uniformInterval lower upper pieceTail i) =
      Set.Icc lower upper := by
  apply Subset.antisymm
  · exact iUnion_subset fun i => uniformInterval_subset_Icc h pieceTail i
  · exact Icc_subset_iUnion_uniformInterval h pieceTail

/-- Distinct canonical uniform intervals are disjoint. -/
theorem pairwise_disjoint_uniformInterval {lower upper : ℝ}
    (h : lower ≤ upper) (pieceTail : ℕ) :
    Pairwise (fun i j : Fin (pieceTail + 1) ↦
      Disjoint (uniformInterval lower upper pieceTail i)
        (uniformInterval lower upper pieceTail j)) := by
  rw [pairwise_disjoint_on]
  intro i j hij
  have hilast : i ≠ Fin.last pieceTail := by
    intro hi
    rw [hi] at hij
    exact (not_lt_of_ge (Fin.le_last j)) hij
  have hboundary :
      uniformBoundary lower upper pieceTail (i + 1) ≤
        uniformBoundary lower upper pieceTail j := by
    apply uniformBoundary_monotone h pieceTail
    exact Nat.succ_le_iff.2 hij
  unfold uniformInterval
  rw [if_neg hilast]
  split_ifs
  · exact disjoint_left.2 fun x hxi hxj ↦
      (hxi.2.trans_le (hboundary.trans hxj.1)).false
  · exact disjoint_left.2 fun x hxi hxj ↦
      (hxi.2.trans_le (hboundary.trans hxj.1)).false

/-- Membership in a uniform interval gives its two endpoint bounds. -/
theorem mem_uniformInterval_bounds {lower upper x : ℝ} {pieceTail : ℕ}
    {i : Fin (pieceTail + 1)}
    (hx : x ∈ uniformInterval lower upper pieceTail i) :
    uniformBoundary lower upper pieceTail i ≤ x ∧
      x ≤ uniformBoundary lower upper pieceTail (i + 1) := by
  unfold uniformInterval at hx
  split_ifs at hx
  · exact hx
  · exact ⟨hx.1, hx.2.le⟩

/-- Consecutive uniform endpoints differ by exactly one uniform step. -/
theorem uniformBoundary_succ_sub (lower upper : ℝ) (pieceTail i : ℕ) :
    uniformBoundary lower upper pieceTail (i + 1) -
      uniformBoundary lower upper pieceTail i =
        uniformStep lower upper pieceTail := by
  unfold uniformBoundary
  push_cast
  ring

/-- A covering bound for the total width bounds the uniform step. -/
theorem uniformStep_le_of_width_le {lower upper mesh : ℝ}
    (pieceTail : ℕ)
    (hwidth : upper - lower ≤ ((pieceTail + 1 : ℕ) : ℝ) * mesh) :
    uniformStep lower upper pieceTail ≤ mesh := by
  unfold uniformStep
  have hcount : (0 : ℝ) < (pieceTail : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hcount]
  simpa only [Nat.cast_add, Nat.cast_one, mul_comm] using hwidth

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The pullback of one canonical uniform interval along a bounded measurable
exponent. -/
def uniformCell (p : Exponent Ω) (lower upper : ℝ) (pieceTail : ℕ)
    (i : Fin (pieceTail + 1)) : Set Ω :=
  p ⁻¹' uniformInterval lower upper pieceTail i

/-- Every canonical exponent cell is measurable. -/
theorem measurableSet_uniformCell (p : Exponent Ω) (lower upper : ℝ)
    (pieceTail : ℕ) (i : Fin (pieceTail + 1)) :
    MeasurableSet (uniformCell p lower upper pieceTail i) :=
  p.measurable_toFun (measurableSet_uniformInterval lower upper pieceTail i)

/-- Uniform exponent cells cover exactly the points whose exponents lie in
the ambient closed interval. -/
theorem iUnion_uniformCell (p : Exponent Ω) {lower upper : ℝ}
    (h : lower ≤ upper) (pieceTail : ℕ) :
    (⋃ i : Fin (pieceTail + 1), uniformCell p lower upper pieceTail i) =
      p ⁻¹' Set.Icc lower upper := by
  change (⋃ i : Fin (pieceTail + 1),
      (p : Ω → ℝ) ⁻¹' uniformInterval lower upper pieceTail i) =
    (p : Ω → ℝ) ⁻¹' Set.Icc lower upper
  rw [← preimage_iUnion, iUnion_uniformInterval h]

/-- Distinct canonical exponent cells are disjoint. -/
theorem pairwise_disjoint_uniformCell (p : Exponent Ω) {lower upper : ℝ}
    (h : lower ≤ upper) (pieceTail : ℕ) :
    Pairwise (fun i j : Fin (pieceTail + 1) ↦
      Disjoint (uniformCell p lower upper pieceTail i)
        (uniformCell p lower upper pieceTail j)) := by
  intro i j hij
  exact (pairwise_disjoint_uniformInterval h pieceTail hij).preimage p

/-- A point of a canonical exponent cell has exponent between that cell's
two consecutive endpoints. -/
theorem uniformCell_range (p : Exponent Ω) {lower upper : ℝ}
    {pieceTail : ℕ} {i : Fin (pieceTail + 1)} {ω : Ω}
    (hω : ω ∈ uniformCell p lower upper pieceTail i) :
    uniformBoundary lower upper pieceTail i ≤ p ω ∧
      p ω ≤ uniformBoundary lower upper pieceTail (i + 1) :=
  mem_uniformInterval_bounds hω

private theorem coeFn_finset_sum {ι : Type*} {μ : Measure Ω}
    (s : Finset ι) (f : ι → Ω →ₘ[μ] ℝ) :
    (((∑ i ∈ s, f i : Ω →ₘ[μ] ℝ) : Ω → ℝ)) =ᵐ[μ]
      fun ω ↦ ∑ i ∈ s, (f i : Ω → ℝ) ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using (AEEqFun.coeFn_zero :
        (((0 : Ω →ₘ[μ] ℝ) : Ω → ℝ)) =ᵐ[μ] (0 : Ω → ℝ))
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      filter_upwards [AEEqFun.coeFn_add (f i) (∑ j ∈ s, f j), ih] with ω hadd hsum
      rw [hadd, Pi.add_apply, hsum]

/-- The finite-modular piece obtained by restricting to one canonical
uniform exponent cell. -/
def uniformPiece (p : Exponent Ω) {μ : Measure Ω} (f : p.Space μ)
    (lower upper : ℝ) (pieceTail : ℕ) (i : Fin (pieceTail + 1)) : p.Space μ :=
  Space.indicatorPart p f (uniformCell p lower upper pieceTail i)
    (measurableSet_uniformCell p lower upper pieceTail i)

/-- A uniform indicator piece of an absolute value is nonnegative. -/
theorem uniformPiece_abs_nonneg
    (p : Exponent Ω) {μ : Measure Ω} (f : p.Space μ)
    (lower upper : ℝ) (pieceTail : ℕ) (i : Fin (pieceTail + 1)) :
    0 ≤ uniformPiece p |f| lower upper pieceTail i := by
  have habs0 : (0 : Ω →ₘ[μ] ℝ) ≤ |f.1| := by
    rw [← AEEqFun.coeFn_le]
    filter_upwards [AEEqFun.coeFn_zero (α := Ω) (μ := μ) (β := ℝ),
      AEEqFun.coeFn_abs f.1] with ω hzero habs
    rw [hzero, habs]
    positivity
  change (0 : Ω →ₘ[μ] ℝ) ≤
    Space.indicatorPart p |f| (uniformCell p lower upper pieceTail i)
      (measurableSet_uniformCell p lower upper pieceTail i)
  exact Space.indicatorPart_nonneg p habs0
    (uniformCell p lower upper pieceTail i)
    (measurableSet_uniformCell p lower upper pieceTail i)

/-- A uniform indicator piece of `|f|` has zero component-order defect with
respect to `|f|`. -/
theorem uniformPiece_abs_componentOrder_eq_zero
    (p : Exponent Ω) {μ : Measure Ω} (f : p.Space μ)
    (lower upper : ℝ) (pieceTail : ℕ) (i : Fin (pieceTail + 1)) :
    uniformPiece p |f| lower upper pieceTail i -
        (uniformPiece p |f| lower upper pieceTail i ⊓ |f|) = 0 := by
  apply norm_eq_zero.mp
  apply le_antisymm
  · simpa [uniformPiece] using
      (Space.norm_indicatorPart_abs_componentOrder_le p |f|
        (uniformCell p lower upper pieceTail i)
        (measurableSet_uniformCell p lower upper pieceTail i))
  · exact norm_nonneg _

/-- A uniform indicator piece of `|f|` is disjoint from its complement in
`|f|`. -/
theorem uniformPiece_abs_componentDisjointness_eq_zero
    (p : Exponent Ω) {μ : Measure Ω} (f : p.Space μ)
    (lower upper : ℝ) (pieceTail : ℕ) (i : Fin (pieceTail + 1)) :
    uniformPiece p |f| lower upper pieceTail i ⊓
        (|f| - uniformPiece p |f| lower upper pieceTail i) = 0 := by
  apply norm_eq_zero.mp
  apply le_antisymm
  · simpa [uniformPiece] using
      (Space.norm_indicatorPart_abs_componentDisjointness_le p |f|
        (uniformCell p lower upper pieceTail i)
        (measurableSet_uniformCell p lower upper pieceTail i))
  · exact norm_nonneg _

/-- Uniform indicator pieces of `|f|` belonging to distinct cells have
lattice infimum zero. -/
theorem uniformPiece_abs_inf_eq_zero
    (p : Exponent Ω) {μ : Measure Ω} (f : p.Space μ)
    {lower upper : ℝ} (hlowerupper : lower ≤ upper) (pieceTail : ℕ)
    {i j : Fin (pieceTail + 1)} (hij : i ≠ j) :
    uniformPiece p |f| lower upper pieceTail i ⊓
      uniformPiece p |f| lower upper pieceTail j = 0 := by
  apply Subtype.ext
  change
    aeIndicator (uniformCell p lower upper pieceTail i)
        (measurableSet_uniformCell p lower upper pieceTail i) |f.1| ⊓
      aeIndicator (uniformCell p lower upper pieceTail j)
        (measurableSet_uniformCell p lower upper pieceTail j) |f.1| = 0
  apply AEEqFun.ext
  have hzero : ((0 : Ω →ₘ[μ] ℝ) : Ω → ℝ) =ᵐ[μ] 0 := AEEqFun.coeFn_zero
  filter_upwards [AEEqFun.coeFn_inf
      (aeIndicator (uniformCell p lower upper pieceTail i)
        (measurableSet_uniformCell p lower upper pieceTail i) |f.1|)
      (aeIndicator (uniformCell p lower upper pieceTail j)
        (measurableSet_uniformCell p lower upper pieceTail j) |f.1|),
    aeIndicator_coeFn (uniformCell p lower upper pieceTail i)
      (measurableSet_uniformCell p lower upper pieceTail i) |f.1|,
    aeIndicator_coeFn (uniformCell p lower upper pieceTail j)
      (measurableSet_uniformCell p lower upper pieceTail j) |f.1|,
    AEEqFun.coeFn_abs f.1, hzero] with ω hinf hi hj hfabs hzeroω
  rw [hinf, hi, hj, hzeroω]
  have hnonneg : 0 ≤ (|f.1| : Ω →ₘ[μ] ℝ) ω := by
    rw [hfabs]
    positivity
  by_cases hωi : ω ∈ uniformCell p lower upper pieceTail i
  · have hωj : ω ∉ uniformCell p lower upper pieceTail j := by
      intro hωj
      exact Set.disjoint_left.1
        (pairwise_disjoint_uniformCell p hlowerupper pieceTail hij) hωi hωj
    simp [hωi, hωj, hnonneg]
  · by_cases hωj : ω ∈ uniformCell p lower upper pieceTail j
    · simp [hωi, hωj, hnonneg]
    · simp [hωi, hωj]

/-- Canonical uniform indicator pieces sum exactly to the original vector
when the ambient interval contains the exponent bounds. -/
theorem sum_uniformPiece_eq (p : Exponent Ω) {μ : Measure Ω}
    (f : p.Space μ) {lower upper : ℝ}
    (hlower : lower ≤ p.lower) (hupper : p.upper ≤ upper)
    (pieceTail : ℕ) :
    ∑ i, uniformPiece p f lower upper pieceTail i = f := by
  apply Subtype.ext
  rw [Submodule.coe_sum]
  apply AEEqFun.ext
  have hsum := coeFn_finset_sum (μ := μ) Finset.univ
    (fun i : Fin (pieceTail + 1) ↦
      (uniformPiece p f lower upper pieceTail i : Ω →ₘ[μ] ℝ))
  have hpieces : ∀ᵐ ω ∂μ, ∀ i : Fin (pieceTail + 1),
      ((uniformPiece p f lower upper pieceTail i : Ω →ₘ[μ] ℝ) : Ω → ℝ) ω =
        (uniformCell p lower upper pieceTail i).indicator
          (f : Ω → ℝ) ω := by
    apply Filter.eventually_all.2
    intro i
    exact aeIndicator_coeFn
      (uniformCell p lower upper pieceTail i)
      (measurableSet_uniformCell p lower upper pieceTail i)
      (f : Ω →ₘ[μ] ℝ)
  filter_upwards [hsum, hpieces] with ω hsumω hpiecesω
  rw [hsumω]
  have hmem : ω ∈ p ⁻¹' Set.Icc lower upper :=
    ⟨hlower.trans (p.lower_le ω), (p.le_upper ω).trans hupper⟩
  rw [← iUnion_uniformCell p (hlower.trans (p.lower_le_upper.trans hupper))
    pieceTail] at hmem
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hmem
  calc
    (∑ j, ((uniformPiece p f lower upper pieceTail j : Ω →ₘ[μ] ℝ) :
        Ω → ℝ) ω) =
        ∑ j, (uniformCell p lower upper pieceTail j).indicator
          (f : Ω → ℝ) ω := by
            apply Finset.sum_congr rfl
            intro j _hj
            exact hpiecesω j
    _ = (uniformCell p lower upper pieceTail i).indicator
          (f : Ω → ℝ) ω := by
      apply Finset.sum_eq_single i
      · intro j _hj hji
        have hnot : ω ∉ uniformCell p lower upper pieceTail j := by
          intro hj
          exact (pairwise_disjoint_uniformCell p
            (hlower.trans (p.lower_le_upper.trans hupper)) pieceTail hji)
              |>.notMem_of_mem_left hj hi
        exact Set.indicator_of_notMem hnot (f : Ω → ℝ)
      · simp
    _ = (f : Ω → ℝ) ω := Set.indicator_of_mem hi (f : Ω → ℝ)

/-- The extended modular masses of the canonical uniform pieces sum exactly
to the modular mass of the original vector. -/
theorem sum_modular_uniformPiece (p : Exponent Ω) {μ : Measure Ω}
    (f : p.Space μ) {lower upper : ℝ}
    (hlower : lower ≤ p.lower) (hupper : p.upper ≤ upper)
    (pieceTail : ℕ) :
    (∑ i, p.modular μ (uniformPiece p f lower upper pieceTail i)) =
      p.modular μ f := by
  let cells : Fin (pieceTail + 1) → Set Ω :=
    uniformCell p lower upper pieceTail
  let ν : Measure Ω := μ.withDensity (variablePower p f)
  have hinterval : lower ≤ upper :=
    hlower.trans (p.lower_le_upper.trans hupper)
  have hcells : Pairwise (fun i j : Fin (pieceTail + 1) ↦
      Disjoint (cells i) (cells j)) := by
    exact pairwise_disjoint_uniformCell p hinterval pieceTail
  have hmeas : ∀ i, MeasurableSet (cells i) := fun i ↦
    measurableSet_uniformCell p lower upper pieceTail i
  have hunion : (⋃ i, cells i) = Set.univ := by
    rw [show (⋃ i, cells i) = p ⁻¹' Set.Icc lower upper by
      exact iUnion_uniformCell p hinterval pieceTail]
    ext ω
    simp only [mem_preimage, mem_Icc, mem_univ, iff_true]
    exact ⟨hlower.trans (p.lower_le ω), (p.le_upper ω).trans hupper⟩
  calc
    (∑ i, p.modular μ (uniformPiece p f lower upper pieceTail i)) =
        ∑ i, ν (cells i) := by
      apply Finset.sum_congr rfl
      intro i _hi
      unfold uniformPiece
      exact modular_indicatorPart p (cells i) (hmeas i)
        (f : Ω →ₘ[μ] ℝ)
    _ = ν (⋃ i, cells i) := by
      rw [measure_iUnion hcells hmeas, tsum_fintype]
    _ = ν Set.univ := by rw [hunion]
    _ = p.modular μ f := by
      rw [show ν = μ.withDensity (variablePower p f) from rfl,
        withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      rfl

/-- The real modular masses of the canonical uniform pieces sum exactly to
the real modular mass of the original vector. -/
theorem sum_toReal_modular_uniformPiece (p : Exponent Ω) {μ : Measure Ω}
    (f : p.Space μ) {lower upper : ℝ}
    (hlower : lower ≤ p.lower) (hupper : p.upper ≤ upper)
    (pieceTail : ℕ) :
    (∑ i, (p.modular μ
      (uniformPiece p f lower upper pieceTail i)).toReal) =
        (p.modular μ f).toReal := by
  have hsum := congrArg ENNReal.toReal
    (sum_modular_uniformPiece p f hlower hupper pieceTail)
  rw [ENNReal.toReal_sum] at hsum
  · exact hsum
  · intro i _hi
    exact ne_of_lt (uniformPiece p f lower upper pieceTail i).property

/-- Each positive-mass canonical uniform piece satisfies the exact weighted
logarithmic interval-defect bound at the uniform mesh width. -/
theorem weightedLogModularDefect_uniformPiece_le
    (p : Exponent Ω) {μ : Measure Ω} (f : p.Space μ)
    (lower upper : ℝ) (pieceTail : ℕ) (i : Fin (pieceTail + 1))
    (hpiecepos : 0 <
      (p.modular μ (uniformPiece p f lower upper pieceTail i)).toReal)
    {c : ℝ} (hc : 0 < c) :
    let piece := uniformPiece p f lower upper pieceTail i
    let mass := (p.modular μ piece).toReal
    mass * max (Real.log
        (((p.modular μ (c • piece)).toReal / mass) *
          ((p.modular μ (c⁻¹ • piece)).toReal / mass))) 0 ≤
      mass * (uniformStep lower upper pieceTail ^ 2 *
        (Real.log c) ^ 2 / 4) := by
  dsimp only
  have hbound := weightedLogModularDefect_indicatorPart_le p f
    (uniformCell p lower upper pieceTail i)
    (measurableSet_uniformCell p lower upper pieceTail i)
    (fun ω hω ↦ uniformCell_range p hω) hpiecepos hc
  simpa only [uniformPiece, uniformBoundary_succ_sub] using hbound

end Exponent
end
end Nakano.Analysis
