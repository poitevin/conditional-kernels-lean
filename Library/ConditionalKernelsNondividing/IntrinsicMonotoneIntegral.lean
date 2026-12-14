import ConditionalKernelsNondividing.IntrinsicSignedIntegral
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.MonotoneConvergence

/-! Monotone convergence for the ORIGINAL intrinsic scalar order and
distribution integrals, including infinite integral values. The AE supremum
identity is DERIVED from the ORIGINAL scalar least-upper-bound property. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Set
open scoped ENNReal
open scoped Topology

noncomputable section

/-- A countable LUB of actual finite real AE classes is their pointwise
real supremum AE. No representatives or limit certificate are supplied. -/
theorem aeeqfun_isLUB_coe_iSup {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ℕ → Ω →ₘ[μ] ℝ) (F : Ω →ₘ[μ] ℝ) (hF : IsLUB (range f) F) :
    (F : Ω → ℝ) =ᵐ[μ] fun ω => ⨆ n, f n ω := by
  let G : Ω →ₘ[μ] ℝ := AEEqFun.mk (fun ω => ⨆ n, f n ω)
    (Measurable.iSup (fun n => (f n).measurable)).aestronglyMeasurable
  have hG : (G : Ω → ℝ) =ᵐ[μ] fun ω => ⨆ n, f n ω := AEEqFun.coeFn_mk _ _
  have hbound : ∀ᵐ ω ∂μ, ∀ n, f n ω ≤ F ω :=
    ae_all_iff.mpr (fun n => AEEqFun.coeFn_le.mpr (hF.1 (mem_range_self n)))
  have hleast : IsLUB (range f) G := by
    constructor
    · rintro _ ⟨n, rfl⟩
      apply AEEqFun.coeFn_le.mp
      filter_upwards [hG, hbound] with ω hω hb
      rw [hω]
      exact le_ciSup (show BddAbove (range fun n => f n ω) from
        ⟨F ω, by rintro _ ⟨i, rfl⟩; exact hb i⟩) n
    · intro H hH
      apply AEEqFun.coeFn_le.mp
      have hall : ∀ᵐ ω ∂μ, ∀ n, f n ω ≤ H ω :=
        ae_all_iff.mpr (fun n => AEEqFun.coeFn_le.mpr (hH (mem_range_self n)))
      filter_upwards [hG, hall] with ω hω hupper
      rw [hω]
      exact ciSup_le hupper
  rw [hF.unique hleast]
  exact hG

variable {Ω C : Type*} [MeasurableSpace Ω] [BooleanAlgebra C]
  (μ : Measure Ω) (e : C ≃o MeasureAlgebra μ)
  (he0 : e ⊥ = MeasureAlgebra.ofSet μ ∅ MeasurableSet.empty)
  (he1 : e ⊤ = MeasureAlgebra.ofSet μ univ MeasurableSet.univ)

local notation "R" => intrinsicScalarRepresentation μ e he0 he1

/-- The original scalar LUB gives the actual nonnegative representative
supremum; even this AE limit identity is a CONCLUSION. -/
theorem intrinsicScalar_isLUB_ofReal_rep
    (f : ℕ → IntrinsicRationalScalar C ⊥ ⊤) (F : IntrinsicRationalScalar C ⊥ ⊤)
    (hF : IsLUB (range f) F) :
    (fun ω => ENNReal.ofReal (R F ω)) =ᵐ[μ]
      fun ω => ⨆ n, ENNReal.ofReal (R (f n) ω) := by
  have hnative : IsLUB (range fun n => R (f n)) (R F) := by
    simpa only [← range_comp, Function.comp_def] using ((R).isLUB_image').mpr hF
  have hpoint := aeeqfun_isLUB_coe_iSup μ (fun n => R (f n)) (R F) hnative
  have hbound : ∀ᵐ ω ∂μ, ∀ n, R (f n) ω ≤ R F ω :=
    ae_all_iff.mpr (fun n => AEEqFun.coeFn_le.mpr (hnative.1 (mem_range_self n)))
  filter_upwards [hpoint, hbound] with ω hω hb
  rw [hω]
  exact Monotone.map_ciSup_of_continuousAt ENNReal.continuous_ofReal.continuousAt
    (fun _ _ h => ENNReal.ofReal_le_ofReal h)
    (show BddAbove (range fun n => R (f n) ω) from ⟨R F ω, by rintro _ ⟨i, rfl⟩; exact hb i⟩)

variable (mass : C → ℝ≥0∞) (hmass : ∀ a, mass a = MeasureAlgebra.mass μ (e a))

include hmass in
/-- ORIGINAL monotone convergence, including infinite distribution integrals.
It applies in particular to every nonnegative increasing intrinsic sequence. -/
theorem intrinsicScalarPositiveIntegral_monotone_isLUB
    (f : ℕ → IntrinsicRationalScalar C ⊥ ⊤) (F : IntrinsicRationalScalar C ⊥ ⊤)
    (hmono : Monotone f) (hF : IsLUB (range f) F) :
    intrinsicScalarPositiveIntegral μ e he0 he1 mass F =
      ⨆ n, intrinsicScalarPositiveIntegral μ e he0 he1 mass (f n) := by
  calc
    intrinsicScalarPositiveIntegral μ e he0 he1 mass F = ∫⁻ ω, ENNReal.ofReal (R F ω) ∂μ :=
      intrinsicScalarPositiveIntegral_eq μ e he0 he1 mass hmass F
    _ = ∫⁻ ω, ⨆ n, ENNReal.ofReal (R (f n) ω) ∂μ :=
      lintegral_congr_ae (intrinsicScalar_isLUB_ofReal_rep μ e he0 he1 f F hF)
    _ = ⨆ n, ∫⁻ ω, ENNReal.ofReal (R (f n) ω) ∂μ := by
      apply lintegral_iSup_ae (fun n => (R (f n)).measurable.ennreal_ofReal)
      intro n
      exact (AEEqFun.coeFn_le.mpr ((R).monotone (hmono (Nat.le_succ n)))).mono
        fun _ h => ENNReal.ofReal_le_ofReal h
    _ = ⨆ n, intrinsicScalarPositiveIntegral μ e he0 he1 mass (f n) :=
      iSup_congr fun n => (intrinsicScalarPositiveIntegral_eq μ e he0 he1 mass hmass (f n)).symm

include hmass in
/-- Signed L1 monotone convergence is also on the ORIGINAL cut scalars;
native AE monotonicity AND convergence are derived from original order/LUB. -/
theorem intrinsicScalarIntegral_tendsto_of_monotone_isLUB
    (f : ℕ → IntrinsicRationalScalar C ⊥ ⊤) (F : IntrinsicRationalScalar C ⊥ ⊤)
    (hmono : Monotone f) (hF : IsLUB (range f) F)
    (hf : ∀ n, IntrinsicScalarIntegrable μ e he0 he1 mass (f n))
    (hFI : IntrinsicScalarIntegrable μ e he0 he1 mass F) :
    Tendsto (fun n => intrinsicScalarIntegral μ e he0 he1 mass (f n)) atTop
      (𝓝 (intrinsicScalarIntegral μ e he0 he1 mass F)) := by
  have hnative : IsLUB (range fun n => R (f n)) (R F) := by
    simpa only [← range_comp, Function.comp_def] using ((R).isLUB_image').mpr hF
  have hpoint := aeeqfun_isLUB_coe_iSup μ (fun n => R (f n)) (R F) hnative
  have hbound : ∀ᵐ ω ∂μ, ∀ n, R (f n) ω ≤ R F ω :=
    ae_all_iff.mpr (fun n => AEEqFun.coeFn_le.mpr (hnative.1 (mem_range_self n)))
  have hmonotone : ∀ᵐ ω ∂μ, Monotone (fun n => R (f n) ω) := by
    have hadj : ∀ n, ∀ᵐ ω ∂μ, R (f n) ω ≤ R (f (n + 1)) ω :=
      fun n => AEEqFun.coeFn_le.mpr ((R).monotone (hmono (Nat.le_succ n)))
    filter_upwards [ae_all_iff.mpr hadj] with ω hω
    exact monotone_nat_of_le_succ hω
  have hlimit : ∀ᵐ ω ∂μ, Tendsto (fun n => R (f n) ω) atTop (𝓝 (R F ω)) := by
    filter_upwards [hpoint, hbound, hmonotone] with ω hω hb hm
    rw [hω]
    exact tendsto_atTop_ciSup hm ⟨R F ω, by rintro _ ⟨n, rfl⟩; exact hb n⟩
  have h := integral_tendsto_of_tendsto_of_monotone
    (fun n => (intrinsicScalarIntegrable_iff μ e he0 he1 mass hmass (f n)).mp (hf n))
    ((intrinsicScalarIntegrable_iff μ e he0 he1 mass hmass F).mp hFI) hmonotone hlimit
  have hvalues : (fun n => intrinsicScalarIntegral μ e he0 he1 mass (f n)) =
      (fun n => ∫ ω, R (f n) ω ∂μ) :=
    funext fun n => intrinsicScalarIntegral_eq_integral μ e he0 he1 mass hmass (f n) (hf n)
  rw [hvalues, intrinsicScalarIntegral_eq_integral μ e he0 he1 mass hmass F hFI]
  exact h

end

noncomputable section

variable {C : Type*} [BooleanAlgebra C]
  (cSup : (ℕ → C) → C) (hcSup : ∀ c, IsLUB (range c) (cSup c))
  (m : BooleanSigmaMeasureData C cSup)

local notation "μ" => booleanStoneMeasure cSup hcSup m
local notation "e" => booleanStoneEventOrderIso cSup hcSup m
local notation "he0" => booleanStoneEventOrderIso_bot cSup hcSup m
local notation "he1" => booleanStoneEventOrderIso_top cSup hcSup m

/-- The canonical measure/representations and compatibility are CONSTRUCTED
from original sigma mass; original order and LUB are the only limit data. -/
theorem booleanStoneScalarPositiveIntegral_monotone_isLUB
    (f : ℕ → IntrinsicRationalScalar C ⊥ ⊤) (F : IntrinsicRationalScalar C ⊥ ⊤)
    (hmono : Monotone f) (hF : IsLUB (range f) F) :
    booleanStoneScalarPositiveIntegral cSup hcSup m F =
      ⨆ n, booleanStoneScalarPositiveIntegral cSup hcSup m (f n) :=
  intrinsicScalarPositiveIntegral_monotone_isLUB μ e he0 he1 m.mass
    (fun a => (booleanStoneEventOrderIso_mass cSup hcSup m a).symm) f F hmono hF

theorem booleanStoneScalarIntegral_tendsto_of_monotone_isLUB
    (f : ℕ → IntrinsicRationalScalar C ⊥ ⊤) (F : IntrinsicRationalScalar C ⊥ ⊤)
    (hmono : Monotone f) (hF : IsLUB (range f) F)
    (hf : ∀ n, booleanStoneScalarIntegrable cSup hcSup m (f n))
    (hFI : booleanStoneScalarIntegrable cSup hcSup m F) :
    Tendsto (fun n => booleanStoneScalarIntegral cSup hcSup m (f n)) atTop
      (𝓝 (booleanStoneScalarIntegral cSup hcSup m F)) :=
  intrinsicScalarIntegral_tendsto_of_monotone_isLUB μ e he0 he1 m.mass
    (fun a => (booleanStoneEventOrderIso_mass cSup hcSup m a).symm) f F hmono hF hf hFI

end
end ConditionalKernelsNondividing
