import NakanoLattices.MeasureAlgebras.BooleanFiniteCoordinate
import NakanoLattices.MeasureAlgebras.BooleanScalarOrder
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.Floor

/-! Increasing dyadic simple approximation on the original Boolean algebra. -/

namespace NakanoLattices

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

variable {C : Type*} [BooleanAlgebra C]
  (cSup : (ℕ → C) → C) (hcSup : ∀ a, IsLUB (range a) (cSup a))

local notation "S" => IntrinsicRationalScalar C ⊥ ⊤

/-- A simple scalar has a finite disjoint partition of the original events
on which it takes constant nonnegative values. -/
def IsBooleanNonnegativeSimple (f : S) : Prop :=
  ∃ (n : ℕ) (a : Fin (n + 1) → C) (c : Fin (n + 1) → ℝ),
    (Pairwise fun i j => Disjoint (a i) (a j)) ∧ IsLUB (range a) ⊤ ∧
      (∀ i, 0 ≤ c i) ∧
      ∀ q : ℚ, IsLUB (range (fun i => if (q : ℝ) < c i then a i else ⊥)) (f.cut q)

private def dyadicFloor (n : ℕ) (x : ℝ) : ℝ :=
  (⌊(2 : ℝ) ^ n * max 0 x⌋₊ : ℝ) / (2 : ℝ) ^ n

/-- Round down on the `2⁻ⁿ` grid and cap the value at `n`. -/
def dyadicLowerApprox (n : ℕ) (x : ℝ) : ℝ := min (n : ℝ) (dyadicFloor n x)

theorem measurable_dyadicLowerApprox (n : ℕ) : Measurable (dyadicLowerApprox n) := by
  have h : Measurable (fun x : ℝ => (2 : ℝ) ^ n * max 0 x) :=
    (measurable_const.max measurable_id).const_mul _
  have hcast : Measurable (fun i : ℕ => (i : ℝ)) := measurable_of_countable _
  exact measurable_const.min ((hcast.comp h.nat_floor).div_const _)

theorem dyadicLowerApprox_monotone (x : ℝ) : Monotone (fun n => dyadicLowerApprox n x) := by
  apply monotone_nat_of_le_succ
  intro n
  apply min_le_min (by exact_mod_cast Nat.le_succ n)
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  let z := max 0 x
  let k := ⌊(2 : ℝ) ^ n * z⌋₊
  have hf : (k : ℝ) ≤ (2 : ℝ) ^ n * z := Nat.floor_le (by dsimp [z]; positivity)
  have hm : 2 * k ≤ ⌊(2 : ℝ) ^ (n + 1) * z⌋₊ := by
    apply Nat.le_floor
    push_cast
    rw [pow_succ']
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hf (zero_le_two : (0 : ℝ) ≤ 2)
  have hm' : (2 : ℝ) * (k : ℝ) ≤ (⌊(2 : ℝ) ^ (n + 1) * z⌋₊ : ℝ) := by exact_mod_cast hm
  change (k : ℝ) / (2 : ℝ) ^ n ≤ (⌊(2 : ℝ) ^ (n + 1) * z⌋₊ : ℝ) / (2 : ℝ) ^ (n + 1)
  rw [pow_succ'] at hm'
  rw [div_le_div_iff₀ hp (by positivity), pow_succ']
  simpa only [mul_left_comm, ← mul_assoc] using mul_le_mul_of_nonneg_right hm' hp.le

private theorem dyadicFloor_le (n : ℕ) (x : ℝ) : dyadicFloor n x ≤ max 0 x := by
  exact (div_le_iff₀ (by positivity)).mpr (by
    simpa only [mul_comm] using Nat.floor_le (show 0 ≤ (2 : ℝ) ^ n * max 0 x by positivity))

/-- The capped dyadic roundings have the positive part as their supremum. -/
theorem dyadicLowerApprox_isLUB (x : ℝ) : IsLUB (range (fun n => dyadicLowerApprox n x)) (max 0 x) := by
  let z := max 0 x
  have hb (n : ℕ) : z - (1 / 2 : ℝ) ^ n ≤ dyadicFloor n x := by
    have hp : (0 : ℝ) < 2 ^ n := by positivity
    rw [div_pow, one_pow, dyadicFloor, le_div_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
    have h := Nat.lt_floor_add_one ((2 : ℝ) ^ n * z)
    linarith only [h, mul_comm z ((2 : ℝ) ^ n)]
  have hε : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hconv : Tendsto (fun n => dyadicFloor n x) atTop (𝓝 z) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa only [sub_zero] using tendsto_const_nhds.sub hε) tendsto_const_nhds hb
      (fun n => dyadicFloor_le n x)
  obtain ⟨N, hN⟩ := exists_nat_gt z
  have he : ∀ᶠ n : ℕ in atTop, dyadicFloor n x = dyadicLowerApprox n x :=
    (eventually_ge_atTop N).mono fun n hn => (min_eq_right ((dyadicFloor_le n x).trans
      (hN.le.trans (by exact_mod_cast hn)))).symm
  exact isLUB_of_tendsto_atTop (dyadicLowerApprox_monotone x) (hconv.congr' he)

private def dyadicCoeff (n : ℕ) (i : Fin (n * 2 ^ n + 1)) : ℝ := (i.1 : ℝ) / (2 : ℝ) ^ n

private theorem dyadicLowerApprox_mem_range (n : ℕ) (x : ℝ) :
    dyadicLowerApprox n x ∈ range (dyadicCoeff n) := by
  let k := ⌊(2 : ℝ) ^ n * max 0 x⌋₊
  refine ⟨⟨min (n * 2 ^ n) k, (min_le_left _ _).trans_lt (Nat.lt_succ_self _)⟩, ?_⟩
  change ((min (n * 2 ^ n) k : ℕ) : ℝ) / (2 : ℝ) ^ n = min (n : ℝ) ((k : ℝ) / (2 : ℝ) ^ n)
  rw [Nat.cast_min, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← min_div_div_right (by positivity),
    mul_div_cancel_right₀ _ (by positivity)]

section Coordinate

variable {Z : Type*} [MeasurableSpace Z] (β : SigmaBooleanEvaluation Z C cSup)

private theorem coordinateScalar_simple_of_range (H : Z → ℝ) (hH : Measurable H)
    (n : ℕ) (c : Fin (n + 1) → ℝ) (hc : Function.Injective c) (hpos : ∀ i, 0 ≤ c i)
    (hcover : ∀ z, H z ∈ range c) :
    IsBooleanNonnegativeSimple (coordinateScalar β hcSup H hH).toRational := by
  obtain ⟨hd, htop, hcuts⟩ := finiteCoordinate_fibers hcSup β H hH c hc hcover
  exact ⟨n, fun i => β.value (H ⁻¹' {c i}) (hH (measurableSet_singleton _)),
    c, hd, htop, hpos, hcuts⟩

end Coordinate

/-- The manuscript's capped dyadic formula gives increasing simple scalars with
the given supremum. The construction uses the original Boolean operations only. -/
theorem exists_booleanSimpleApproximation (f : S) (hf : booleanScalarConst cSup hcSup 0 ≤ f) :
    ∃ s : ℕ → S, Monotone s ∧ IsLUB (range s) f ∧ ∀ n, IsBooleanNonnegativeSimple (s n) := by
  classical
  let β := booleanScalarEvaluation cSup hcSup f
  let X (x : ℝ) := max 0 x
  have hX : Measurable X := measurable_const.max measurable_id
  let s (n : ℕ) := (coordinateScalar β hcSup (dyadicLowerApprox n) (measurable_dyadicLowerApprox n)).toRational
  have hlim : (coordinateScalar β hcSup X hX).toRational = f := by
    apply IntrinsicRationalScalar.ext
    intro q
    by_cases hq : (q : ℝ) < 0
    · have htop : f.cut q = ⊤ := top_unique (by simpa only [booleanScalarConst_cut, if_pos hq] using hf q)
      have he : X ⁻¹' Ioi (q : ℝ) = univ := eq_univ_of_forall fun x => hq.trans_le (le_max_left _ _)
      change β.value (X ⁻¹' Ioi (q : ℝ)) (hX measurableSet_Ioi) = f.cut q
      rw [htop]
      simpa only [he] using β.map_univ
    · have he : X ⁻¹' Ioi (q : ℝ) = Ioi (q : ℝ) := by
        ext x
        simp only [X, mem_preimage, mem_Ioi, lt_max_iff, hq, false_or]
      change β.value (X ⁻¹' Ioi (q : ℝ)) (hX measurableSet_Ioi) = f.cut q
      simpa only [he] using booleanScalarEvaluation_cut cSup hcSup f q
  refine ⟨s, fun i j hij => coordinateScalar_le_of_le cSup hcSup β _ _ _ _
    (fun x => dyadicLowerApprox_monotone x hij), ?_, fun n => ?_⟩
  · rw [← hlim]
    exact coordinateScalar_isLUB cSup hcSup β _ _ _ _ dyadicLowerApprox_isLUB
  · exact coordinateScalar_simple_of_range cSup hcSup β _ (measurable_dyadicLowerApprox n)
      (n * 2 ^ n) (dyadicCoeff n)
      (by
        intro i j hij
        apply Fin.ext
        exact_mod_cast (div_left_inj' (by positivity : (2 : ℝ) ^ n ≠ 0)).mp hij)
      (fun i => by unfold dyadicCoeff; positivity) (dyadicLowerApprox_mem_range n)

end
end NakanoLattices
