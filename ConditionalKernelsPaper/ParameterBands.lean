import NakanoLattices.ParameterBands.CompleteRatioAlgebra

/-! Section 4 of Independence and canonical bases in atomless Nakano lattices.
The ratio algebra statements are checked directly in Audit.lean. -/

namespace ConditionalKernelsPaper
open GurarijBanachLattice NakanoLattices NakanoLattices.BooleanNakanoSpace Set

set_option autoImplicit false

variable {C : Type*} [CompleteBooleanAlgebra C]
  {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ i, f i)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ i, f i) (fun _ => isLUB_iSup)}

local notation "X" => BooleanNakanoSpace μ p

/-- Every finite tuple in the band of the generated sublattice lies in the
principal band of a positive element of that sublattice. -/
theorem principalBandForTuple {ι : Type*} [Finite ι] (A : Set X) (v : ι → X)
    (hv : ∀ i, v i ∈ latticeDisjointComplement
      (latticeDisjointComplement (ClosedBanachSublattice.generated A : Set X))) :
    ∃ a ∈ ClosedBanachSublattice.generated A, 0 ≤ a ∧ ∀ i, v i ∈ principalBand a := by
  simp only [(generated_disjointComplements A).2, mem_eventBand_iff] at hv
  obtain ⟨a, ha, ha₀, hband, _⟩ := exists_parameterCoveringAnchor A v hv
  exact ⟨a, ha, ha₀, hband⟩

open Filter
open scoped ENNReal Topology

local notation "joins" => fun f : ℕ → _ => ⨆ i, f i
local notation "joinLUB" => fun _ => isLUB_iSup
local instance (e : C) : CompleteBooleanAlgebra (Iic e) := principalIdealCompleteBooleanAlgebra e

/-- The support weight is finite and has the same null events as the original
mass on this support. Norm convergence gives convergence of ratios in that
weight and an almost-everywhere convergent subsequence. -/
theorem ratioLimits (a : X) :
    (conditionalScaleSupportMeasure a).mass ⊤ ≠ ∞ ∧
    (∀ c, (conditionalScaleSupportMeasure a).mass c = 0 ↔ μ.mass c.1 = 0) ∧
    ∀ {x : ℕ → X} {y : X}, Tendsto x atTop (𝓝 y) →
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n => (conditionalScaleSupportMeasure a).mass
        (booleanStrictErrorCut joins joinLUB (supportRatio a (x n)) (supportRatio a y) ε))
        atTop (𝓝 0)) ∧
      ∃ k : ℕ → ℕ, StrictMono k ∧
        BooleanAEConverges joins joinLUB (fun n => supportRatio a (x (k n))) (supportRatio a y) := by
  let ν := conditionalScaleSupportMeasure a
  refine ⟨conditionalScaleSupportMeasure_finite a, ?_, ?_⟩
  · intro c
    rw [ν.mass_eq_zero_iff, μ.mass_eq_zero_iff]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  intro x y h
  have hlim := fun (ε : ℝ) (hε : 0 < ε) => supportRatio_error_mass_tendsto_zero a h hε
  refine ⟨hlim, ?_⟩
  -- Make the masses of the dyadic error events summable.
  let err (n : ℕ) := booleanStrictErrorCut joins joinLUB (supportRatio a (x n)) (supportRatio a y)
  let δ (j : ℕ) := (2⁻¹ : ℝ) ^ j
  let w (j : ℕ) := (2⁻¹ : ℝ≥0∞) ^ j
  have small (j : ℕ) : ∀ᶠ n in atTop, ν.mass (err n (δ j)) < w j :=
    (hlim (δ j) (by unfold δ; positivity)).eventually
      (gt_mem_nhds (show 0 < w j by simp [w, pos_iff_ne_zero]))
  obtain ⟨k, hk, hmass⟩ := extraction_forall_of_eventually small
  have hsum : ∑' j, w j ≠ ∞ := by simp [w]
  -- At each fixed tolerance the limsup is bounded by every sufficiently late tail.
  refine ⟨k, hk, (booleanAEConverges_iff_strictCuts joins joinLUB _ _).mpr fun i => ?_⟩
  let ε : ℝ := 1 / ((i : ℝ) + 1)
  let tail (N : ℕ) := ⨆ n, err (k (N + n)) ε
  change booleanCountableInf joins tail = ⊥
  apply (ν.mass_eq_zero_iff _).mp
  refine le_antisymm (ge_of_tendsto (ENNReal.tendsto_sum_nat_add w hsum) ?_) bot_le
  have hδ : Tendsto δ atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (hδ.eventually (gt_mem_nhds (show 0 < ε by unfold ε; positivity)))
  filter_upwards [eventually_ge_atTop M] with N hN
  have hle := (isGLB_booleanCountableInf joins joinLUB tail).1 (mem_range_self N)
  refine (booleanMeasureMass_mono joins joinLUB ν hle).trans ?_
  let D (n : ℕ) := err (k (N + n)) ε
  change ν.mass (⨆ n, D n) ≤ _
  rw [← iSup_disjointed D, ν.mass_disjointSup _ (disjoint_disjointed D)]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [Nat.add_comm n N]
  refine (booleanMeasureMass_mono joins joinLUB ν (disjointed_le D n)).trans
    (le_trans ?_ (hmass (N + n)).le)
  apply booleanMeasureMass_mono joins joinLUB ν
  exact coordinateValue_mono joins joinLUB _ _ _ fun _ hz =>
    lt_trans (hM (N + n) (hN.trans (Nat.le_add_right _ _))) hz

end ConditionalKernelsPaper
