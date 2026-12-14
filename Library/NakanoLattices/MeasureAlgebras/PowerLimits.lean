import ConditionalKernelsNondividing.BooleanStoneNakano
import ConditionalKernelsNondividing.IntrinsicMonotoneIntegral

/-! Increasing limits under the variable power and the intrinsic modular. -/

namespace NakanoLattices

open ConditionalKernelsNondividing Filter MeasureTheory Set
open scoped Topology

noncomputable section

variable {C : Type*} [BooleanAlgebra C]
  (cSup : (ℕ → C) → C) (hcSup : ∀ a, IsLUB (range a) (cSup a))
  (m : BooleanSigmaMeasureData C cSup)

local notation "μ" => booleanStoneMeasure cSup hcSup m
local notation "e" => booleanStoneEventOrderIso cSup hcSup m
local notation "R" => booleanStoneScalarOrderIso cSup hcSup m
local notation "z" => intrinsicScalarConst μ e (booleanStoneEventOrderIso_bot cSup hcSup m)
  (booleanStoneEventOrderIso_top cSup hcSup m) 0

/-- The intrinsic variable power is represented by pointwise power with the exponent clamped at one. -/
theorem booleanStoneVariablePower_rep (p f : IntrinsicRationalScalar C ⊥ ⊤) :
    (R (booleanStoneVariablePower cSup hcSup m f p) : BooleanStonePoint C → ℝ) =ᵐ[μ]
      fun ω => |R f ω| ^ max 1 (R p ω) := by
  unfold booleanStoneVariablePower booleanStoneBorelApply intrinsicBorelApply
  change (R ((R).symm _) : BooleanStonePoint C → ℝ) =ᵐ[μ] _
  rw [(R).apply_symm_apply]
  exact (AEEqFun.coeFn_mk _ _).mono (by
    intro ω h
    simpa [intrinsicVariablePowerGate] using h)

/-- Increasing nonnegative scalars retain their least upper bound after variable exponentiation.
The modular conclusion uses extended nonnegative reals and allows infinite limits. -/
theorem power_monotone_isLUB (p : IntrinsicRationalScalar C ⊥ ⊤)
    (f : ℕ → IntrinsicRationalScalar C ⊥ ⊤) (g : IntrinsicRationalScalar C ⊥ ⊤)
    (hnonneg : ∀ n, z ≤ f n) (hmono : Monotone f) (hg : IsLUB (range f) g) :
    let w := fun n => booleanStoneVariablePower cSup hcSup m (f n) p
    Monotone w ∧ IsLUB (range w) (booleanStoneVariablePower cSup hcSup m g p) ∧
      booleanStoneNakanoModular cSup hcSup m g p =
        ⨆ n, booleanStoneNakanoModular cSup hcSup m (f n) p := by
  let w := fun n => booleanStoneVariablePower cSup hcSup m (f n) p
  let W := booleanStoneVariablePower cSup hcSup m g p
  have hn : IsLUB (range fun n => R (f n)) (R g) := by
    simpa only [← range_comp, Function.comp_def] using (R).isLUB_image'.mpr hg
  have hpos : ∀ᵐ ω ∂μ, ∀ n, 0 ≤ R (f n) ω := by
    have hz : R z = AEEqFun.const _ (0 : ℝ) := intrinsicScalarConst_rep _ _ _ _ _
    have h := ae_all_iff.mpr fun n => AEEqFun.coeFn_le.mpr ((R).monotone (hnonneg n))
    rw [hz] at h
    have hz' : (AEEqFun.const (BooleanStonePoint C) (0 : ℝ) :
        BooleanStonePoint C →ₘ[μ] ℝ) =ᵐ[μ] Function.const _ 0 := AEEqFun.coeFn_const _ _
    filter_upwards [h, hz'] with ω hω hzero
    simpa only [hzero, Function.const_apply] using hω
  have hinc : ∀ᵐ ω ∂μ, Monotone (fun n => R (f n) ω) := by
    have h : ∀ n, ∀ᵐ ω ∂μ, R (f n) ω ≤ R (f (n + 1)) ω :=
      fun n => AEEqFun.coeFn_le.mpr ((R).monotone (hmono (Nat.le_succ n)))
    exact (ae_all_iff.mpr h).mono fun _ => monotone_nat_of_le_succ
  have hbound : ∀ᵐ ω ∂μ, ∀ n, R (f n) ω ≤ R g ω :=
    ae_all_iff.mpr fun n => AEEqFun.coeFn_le.mpr (hn.1 (mem_range_self n))
  have hpoint := aeeqfun_isLUB_coe_iSup μ (fun n => R (f n)) (R g) hn
  have hpower :
      ∀ᵐ ω ∂μ, Monotone (fun n => R (w n) ω) ∧
        IsLUB (range fun n => R (w n) ω) (R W ω) := by
    filter_upwards [hpos, hinc, hbound, hpoint,
      ae_all_iff.mpr (fun n => booleanStoneVariablePower_rep cSup hcSup m p (f n)),
      booleanStoneVariablePower_rep cSup hcSup m p g]
      with ω hp hi hb hs hw hW
    let q := max 1 (R p ω)
    have hq : 0 ≤ q := zero_le_one.trans (le_max_left _ _)
    have hseq (n : ℕ) : R (w n) ω = R (f n) ω ^ q := by
      rw [hw n, abs_of_nonneg (hp n)]
    have hlim : R W ω = R g ω ^ q := by
      rw [hW, abs_of_nonneg ((hp 0).trans (hb 0))]
    have ht : Tendsto (fun n => R (f n) ω) atTop (𝓝 (R g ω)) := by
      rw [hs]
      exact tendsto_atTop_ciSup hi ⟨R g ω, by rintro _ ⟨n, rfl⟩; exact hb n⟩
    refine ⟨fun i j hij => ?_, IsLUB.range_of_tendsto (F := (atTop : Filter ℕ)) (fun n => ?_) ?_⟩
    · change R (w i) ω ≤ R (w j) ω
      rw [hseq i, hseq j]
      exact Real.rpow_le_rpow (hp i) (hi hij) hq
    · change R (w n) ω ≤ R W ω
      rw [hseq n, hlim]
      exact Real.rpow_le_rpow (hp n) (hb n) hq
    · simpa only [hseq, hlim, Function.comp_apply] using
        ((Real.continuous_rpow_const hq).tendsto (R g ω)).comp ht
  have hwmono : Monotone w := fun i j hij => (R).le_iff_le.mp
    (AEEqFun.coeFn_le.mp (hpower.mono fun _ h => h.1 hij))
  have hwLUB : IsLUB (range w) W := by
    constructor
    · rintro _ ⟨n, rfl⟩
      exact (R).le_iff_le.mp (AEEqFun.coeFn_le.mp (hpower.mono fun _ h => h.2.1 (mem_range_self n)))
    · intro a ha
      have hau := ae_all_iff.mpr fun n => AEEqFun.coeFn_le.mpr
        ((R).monotone (ha (mem_range_self n)))
      apply (R).le_iff_le.mp
      apply AEEqFun.coeFn_le.mp
      filter_upwards [hpower, hau] with ω hp hu
      exact hp.2.2 (by rintro _ ⟨n, rfl⟩; exact hu n)
  exact ⟨hwmono, hwLUB,
    booleanStoneScalarPositiveIntegral_monotone_isLUB cSup hcSup m w W hwmono hwLUB⟩

end

end NakanoLattices
