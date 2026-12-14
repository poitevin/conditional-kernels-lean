import Mathlib.MeasureTheory.Function.Floor
import NakanoLattices.MeasureAlgebras.BooleanNakanoNormedLattice

/-! Finite Borel rounding of exponents on the original Boolean algebra. -/

namespace NakanoLattices

open MeasureTheory Set

noncomputable section

/-- Round to the left endpoint of the cell, capping the index so the last cell
also contains the right endpoint of the bounding interval. -/
def exponentRoundingMap (r δ : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  r + (min (k - 1) (Nat.floor ((t - r) / δ)) : ℕ) * δ

theorem measurable_exponentRoundingMap (r δ : ℝ) (k : ℕ) :
    Measurable (exponentRoundingMap r δ k) := by
  have hfloor := ((measurable_id.sub_const r).div_const δ).nat_floor
  have hindex : Measurable (fun t : ℝ => min (k - 1) (Nat.floor ((t - r) / δ))) :=
    measurable_const.min hfloor
  exact measurable_const.add (((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
    hindex).mul_const δ)

/-- Values on the half-open cells used before the last cell. -/
theorem exponentRoundingMap_of_mem_Ico {r δ t : ℝ} {k i : ℕ} (hδ : 0 < δ)
    (hi : i < k - 1) (ht : t ∈ Ico (r + i * δ) (r + (i + 1 : ℝ) * δ)) :
    exponentRoundingMap r δ k t = r + i * δ := by
  have hlo : (i : ℝ) ≤ (t - r) / δ := (le_div_iff₀ hδ).mpr (by linarith [ht.1])
  have hhi : (t - r) / δ < (i : ℝ) + 1 := (div_lt_iff₀ hδ).mpr (by linarith [ht.2])
  unfold exponentRoundingMap
  rw [(Nat.floor_eq_iff ((Nat.cast_nonneg i).trans hlo)).mpr ⟨hlo, hhi⟩,
    min_eq_right hi.le]

/-- With at least two cells, the first cell excludes its right endpoint. -/
theorem exponentRoundingMap_eq_lower_iff {r δ t : ℝ} {k : ℕ} (hδ : 0 < δ)
    (hk : 2 ≤ k) (ht : r ≤ t) : exponentRoundingMap r δ k t = r ↔ t < r + δ := by
  constructor
  · intro he
    unfold exponentRoundingMap at he
    have hprod : ((min (k - 1) ⌊(t - r) / δ⌋₊ : ℕ) : ℝ) * δ = 0 := by linarith
    have hmin := Nat.cast_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hδ.ne')
    have hf : ⌊(t - r) / δ⌋₊ = 0 := by omega
    have hlt := Nat.lt_floor_add_one ((t - r) / δ)
    rw [hf, Nat.cast_zero, zero_add, div_lt_iff₀ hδ, one_mul] at hlt
    linarith
  · intro hlt
    simpa using (exponentRoundingMap_of_mem_Ico (r := r) (i := 0) hδ
      (show 0 < k - 1 by omega) (by simpa using (show t ∈ Ico r (r + δ) from ⟨ht, hlt⟩)))

/-- Rounding is constant on the last cell, including its right endpoint. -/
theorem exponentRoundingMap_of_lastCell {r δ t : ℝ} {k : ℕ} (hδ : 0 < δ)
    (ht : r + ((k - 1 : ℕ) : ℝ) * δ ≤ t) :
    exponentRoundingMap r δ k t = r + ((k - 1 : ℕ) : ℝ) * δ := by
  have hlo : ((k - 1 : ℕ) : ℝ) ≤ (t - r) / δ := (le_div_iff₀ hδ).mpr (by linarith)
  have hi := (Nat.le_floor_iff ((Nat.cast_nonneg (k - 1)).trans hlo)).mpr hlo
  unfold exponentRoundingMap
  rw [min_eq_left hi]

/-- The finite set of possible rounded values. -/
def exponentRoundingValues (r δ : ℝ) (k : ℕ) : Finset ℝ := by
  classical
  exact (Finset.range k).image (fun i : ℕ => r + i * δ)

theorem exponentRoundingValues_card_le (r δ : ℝ) (k : ℕ) :
    (exponentRoundingValues r δ k).card ≤ k :=
  Finset.card_image_le.trans_eq (Finset.card_range k)

theorem exponentRoundingMap_mem_values {r δ : ℝ} {k : ℕ} (hk : 0 < k) (t : ℝ) :
    exponentRoundingMap r δ k t ∈ exponentRoundingValues r δ k := by
  classical
  apply Finset.mem_image.mpr
  refine ⟨min (k - 1) (Nat.floor ((t - r) / δ)), Finset.mem_range.mpr ?_, rfl⟩
  exact (min_le_left _ _).trans_lt (by omega)

theorem exponentRoundingValues_subset {r δ : ℝ} {k : ℕ} (hδ : 0 ≤ δ) :
    (↑(exponentRoundingValues r δ k) : Set ℝ) ⊆ Icc r (r + k * δ) := by
  classical
  intro t ht
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
  have hik : (i : ℝ) ≤ k := by exact_mod_cast (Finset.mem_range.mp hi).le
  exact ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hδ),
    add_le_add_right (mul_le_mul_of_nonneg_right hik hδ) _⟩

private theorem exponentRoundingMap_error {r δ t : ℝ} {k : ℕ} (hδ : 0 < δ)
    (hk : 0 < k) (ht : t ∈ Icc r (r + k * δ)) :
    exponentRoundingMap r δ k t ≤ t ∧ t - exponentRoundingMap r δ k t ≤ δ := by
  let i := Nat.floor ((t - r) / δ)
  have hlo : (i : ℝ) * δ ≤ t - r :=
    (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr ht.1) hδ.le))
  have hhi : t - r < ((i : ℝ) + 1) * δ :=
    (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _)
  change r + (↑(min (k - 1) i) : ℝ) * δ ≤ t ∧
    t - (r + (↑(min (k - 1) i) : ℝ) * δ) ≤ δ
  constructor
  · have hmin : (↑(min (k - 1) i) : ℝ) ≤ i := by exact_mod_cast min_le_right (k - 1) i
    linarith [mul_le_mul_of_nonneg_right hmin hδ.le]
  · rcases le_total i (k - 1) with hi | hi
    · rw [min_eq_right hi]
      linarith
    · rw [min_eq_left hi, Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
      linarith [ht.2]

namespace BooleanNakanoExponent

variable {C : Type*} [BooleanAlgebra C] {cSup : (ℕ → C) → C}
  {hcSup : ∀ u, IsLUB (range u) (cSup u)}
  (p : BooleanNakanoExponent cSup hcSup)

local notation "β" => booleanScalarEvaluation cSup hcSup p.scalar
local notation "F" => fun H hH => IntrinsicRealScalar.toRational (coordinateScalar β hcSup H hH)

private theorem coordinateBorelValue (H : ℝ → ℝ) (hH : Measurable H)
    {A : Set ℝ} (hA : MeasurableSet A) :
    (booleanScalarEvaluation cSup hcSup (F H hH)).value A hA =
      (β).value (H ⁻¹' A) (hH hA) := by
  refine (booleanScalarEvaluation cSup hcSup (F H hH)).value_eq_of_ratUpperCuts
    ((β).comap H hH) (fun q => booleanScalarEvaluation_cut cSup hcSup _ q) hA

private theorem coordinateId : F id measurable_id = p.scalar :=
  IntrinsicRationalScalar.ext (booleanScalarEvaluation_cut cSup hcSup p.scalar)

private theorem coordinate_le_on_interval (H G : ℝ → ℝ) (hH : Measurable H) (hG : Measurable G)
    (hle : ∀ t ∈ Icc p.lower p.upper, H t ≤ G t) : F H hH ≤ F G hG := by
  apply (coordinateScalar_le_iff cSup hcSup β H G hH hG).mpr
  apply le_bot_iff.mp
  have hcompl : (β).value (Icc p.lower p.upper)ᶜ measurableSet_Icc.compl = ⊥ := by
    rw [(β).map_compl _ measurableSet_Icc, p.full, compl_top]
  exact (coordinateValue_mono cSup hcSup β (measurableSet_lt hG hH) measurableSet_Icc.compl
    (fun t ht hin => (not_lt_of_ge (hle t hin)) ht)).trans_eq hcompl

private theorem coordinate_rounding_bounds (H : ℝ → ℝ) (hH : Measurable H) {d : ℝ}
    (hle : ∀ t ∈ Icc p.lower p.upper, H t ≤ t)
    (hgap : ∀ t ∈ Icc p.lower p.upper, t - H t ≤ d) :
    F H hH ≤ p.scalar ∧
      booleanScalarAbs cSup hcSup (booleanScalarSub cSup hcSup p.scalar (F H hH)) ≤
        booleanScalarConst cSup hcSup d := by
  refine ⟨(p.coordinate_le_on_interval H id hH measurable_id hle).trans_eq p.coordinateId, ?_⟩
  have hsub : booleanScalarSub cSup hcSup p.scalar (F H hH) =
      booleanScalarSub cSup hcSup (F id measurable_id) (F H hH) :=
    congrArg (fun x => booleanScalarSub cSup hcSup x (F H hH)) p.coordinateId.symm
  rw [hsub, booleanScalarSub_coordinate, booleanScalarAbs_coordinate]
  rw [booleanScalarConst_coordinate cSup hcSup β]
  apply p.coordinate_le_on_interval
  intro t ht
  exact (abs_of_nonneg (sub_nonneg.mpr (hle t ht))).le.trans (hgap t ht)

variable (k : ℕ) (hk : 0 < k)

local notation "δ" => ((p.upper - p.lower) / (k : ℝ))
local notation "R" => exponentRoundingMap p.lower δ k
local notation "values" => exponentRoundingValues p.lower δ k

include hk in
private theorem mesh_endpoint : p.lower + (k : ℝ) * δ = p.upper := by
  have hk₀ : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [mul_div_cancel₀ _ hk₀]
  ring

include hk in
theorem roundingValues_subset : (↑values : Set ℝ) ⊆ Icc p.lower p.upper := calc
  _ ⊆ Icc p.lower (p.lower + k * δ) := exponentRoundingValues_subset
    (div_nonneg (sub_nonneg.mpr p.lower_le_upper) (Nat.cast_nonneg k))
  _ = _ := by rw [p.mesh_endpoint k hk]

/-- The exponent obtained by applying the Borel step map to the existing cut
scalar. The bounding interval, Boolean algebra and countable joins stay fixed. -/
def round : BooleanNakanoExponent cSup hcSup where
  scalar := F R (measurable_exponentRoundingMap _ _ _)
  lower := p.lower
  upper := p.upper
  one_le_lower := p.one_le_lower
  lower_le_upper := p.lower_le_upper
  full := by
    rw [p.coordinateBorelValue]
    have hpre : R ⁻¹' Icc p.lower p.upper = univ :=
      eq_univ_of_forall (fun t => p.roundingValues_subset k hk (exponentRoundingMap_mem_values hk t))
    exact (show _ = (β).value univ MeasurableSet.univ by congr 1).trans (β).map_univ

/-- All Borel events of the rounded exponent are inverse-image events on the
original Boolean algebra. -/
theorem round_borelValue {A : Set ℝ} (hA : MeasurableSet A) :
    (booleanScalarEvaluation cSup hcSup (p.round k hk).scalar).value A hA =
      (β).value (R ⁻¹' A) (measurable_exponentRoundingMap _ _ _ hA) :=
  p.coordinateBorelValue R (measurable_exponentRoundingMap _ _ _) hA

/-- The lowest rounded level is the original strict sublevel of the first cell. -/
theorem round_first_level_eq (h₂ : 2 ≤ k) (hrs : p.lower < p.upper) :
    (booleanScalarEvaluation cSup hcSup (p.round k hk).scalar).value {p.lower}
      (measurableSet_singleton _) = (β).value (Iio (p.lower + δ)) measurableSet_Iio := by
  have hδ : 0 < δ := div_pos (sub_pos.mpr hrs) (by exact_mod_cast hk)
  have hA := measurable_exponentRoundingMap p.lower δ k (measurableSet_singleton p.lower)
  have he : Icc p.lower p.upper ∩ R ⁻¹' {p.lower} =
      Icc p.lower p.upper ∩ Iio (p.lower + δ) := by
    ext t
    change (t ∈ Icc p.lower p.upper ∧ R t = p.lower) ↔ (t ∈ Icc p.lower p.upper ∧ t < p.lower + δ)
    exact and_congr_right fun ht => exponentRoundingMap_eq_lower_iff hδ h₂ ht.1
  rw [p.round_borelValue]
  calc
    _ = (β).value _ (measurableSet_Icc.inter hA) := by
      rw [(β).map_inter hcSup _ _ measurableSet_Icc hA, p.full, top_inf_eq]
    _ = (β).value _ (measurableSet_Icc.inter measurableSet_Iio) := by
      congr 1
    _ = _ := by rw [(β).map_inter hcSup _ _ measurableSet_Icc measurableSet_Iio, p.full, top_inf_eq]

/-- With one cell the lowest rounded level contains the whole algebra. -/
theorem round_single_cell_level :
    (booleanScalarEvaluation cSup hcSup (p.round 1 Nat.zero_lt_one).scalar).value {p.lower}
      (measurableSet_singleton _) = ⊤ := by
  rw [p.round_borelValue]
  have he : exponentRoundingMap p.lower ((p.upper - p.lower) / ((1 : ℕ) : ℝ)) 1 ⁻¹' {p.lower} = univ := by
    simp [exponentRoundingMap]
  exact (show _ = (β).value univ MeasurableSet.univ by congr 1).trans (β).map_univ

/-- The inclusion for the first cell also holds when the grid has one cell. -/
theorem round_first_level_le (hrs : p.lower < p.upper) :
    (β).value (Iio (p.lower + δ)) measurableSet_Iio ≤
      (booleanScalarEvaluation cSup hcSup (p.round k hk).scalar).value {p.lower}
        (measurableSet_singleton _) := by
  by_cases h₂ : 2 ≤ k
  · rw [p.round_first_level_eq k hk h₂ hrs]
  · have h₁ : k = 1 := by omega
    subst k
    rw [p.round_single_cell_level]
    exact le_top

theorem round_finiteRange :
    (booleanScalarEvaluation cSup hcSup (p.round k hk).scalar).value (↑values : Set ℝ)
      (values).measurableSet = ⊤ := by
  rw [p.round_borelValue k hk]
  have hpre : R ⁻¹' (↑values : Set ℝ) = univ :=
    eq_univ_of_forall (exponentRoundingMap_mem_values hk)
  exact (show _ = (β).value univ MeasurableSet.univ by congr 1).trans (β).map_univ

theorem round_error (hrs : p.lower < p.upper) :
    (p.round k hk).scalar ≤ p.scalar ∧
      booleanScalarAbs cSup hcSup (booleanScalarSub cSup hcSup p.scalar (p.round k hk).scalar) ≤
        booleanScalarConst cSup hcSup δ := by
  have hδ : 0 < δ := div_pos (sub_pos.mpr hrs) (by exact_mod_cast hk)
  have herr (t : ℝ) (ht : t ∈ Icc p.lower p.upper) := exponentRoundingMap_error hδ hk
    (show t ∈ Icc p.lower (p.lower + (k : ℝ) * δ) by rwa [p.mesh_endpoint k hk])
  exact p.coordinate_rounding_bounds R (measurable_exponentRoundingMap _ _ _)
    (fun t ht => (herr t ht).1) (fun t ht => (herr t ht).2)

omit k hk in
/-- Section 5.5. Every positive tolerance permits a downward finite-range
approximation with the original bounding interval and the stated cut inequality. -/
theorem exists_finiteRange_rounding {η : ℝ} (hη : 0 < η) :
    ∃ (q : BooleanNakanoExponent cSup hcSup) (V : Finset ℝ),
      q.lower = p.lower ∧ q.upper = p.upper ∧ (↑V : Set ℝ) ⊆ Icc p.lower p.upper ∧
      (booleanScalarEvaluation cSup hcSup q.scalar).value (↑V : Set ℝ) V.measurableSet = ⊤ ∧
      q.scalar ≤ p.scalar ∧
      booleanScalarAbs cSup hcSup (booleanScalarSub cSup hcSup p.scalar q.scalar) ≤
        booleanScalarConst cSup hcSup η := by
  classical
  rcases p.lower_le_upper.lt_or_eq with hrs | hrs
  · obtain ⟨n, hn⟩ := exists_nat_gt ((p.upper - p.lower) / η)
    have hn₀ : 0 < (n : ℝ) := (div_pos (sub_pos.mpr hrs) hη).trans hn
    have hn' : 0 < n := by exact_mod_cast hn₀
    have hmesh : (p.upper - p.lower) / (n : ℝ) < η := (div_lt_iff₀ hn₀).mpr
      ((div_lt_iff₀ hη).mp hn |>.trans_eq (mul_comm _ _))
    obtain ⟨hle, herr⟩ := p.round_error n hn' hrs
    refine ⟨p.round n hn', exponentRoundingValues p.lower ((p.upper - p.lower) / n) n,
      rfl, rfl, p.roundingValues_subset n hn', p.round_finiteRange n hn', hle, herr.trans ?_⟩
    rw [booleanScalarConst_coordinate cSup hcSup β, booleanScalarConst_coordinate cSup hcSup β]
    exact coordinateScalar_le_of_le cSup hcSup β _ _ measurable_const measurable_const
      (fun _ => hmesh.le)
  · have hV : ((↑({p.lower} : Finset ℝ) : Set ℝ)) = Icc p.lower p.upper := by
      rw [← hrs, Icc_self]
      exact Finset.coe_singleton _
    have hfull : (β).value (↑({p.lower} : Finset ℝ) : Set ℝ) (Finset.measurableSet _) = ⊤ :=
      (show _ = (β).value (Icc p.lower p.upper) measurableSet_Icc by congr 1).trans p.full
    have herr := (p.coordinate_rounding_bounds id measurable_id (fun _ _ => le_rfl)
      (fun t _ => by simpa using hη.le : ∀ t ∈ Icc p.lower p.upper, t - id t ≤ η)).2
    rw [p.coordinateId] at herr
    exact ⟨p, {p.lower}, rfl, rfl, hV.subset, hfull, le_rfl, herr⟩

end BooleanNakanoExponent
end
end NakanoLattices
