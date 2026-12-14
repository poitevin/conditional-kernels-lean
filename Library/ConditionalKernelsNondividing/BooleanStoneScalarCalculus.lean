import ConditionalKernelsNondividing.BooleanStoneEventRepresentation
import ConditionalKernelsNondividing.IntrinsicDistributionIntegral

/-! General scalar representation and finite Borel calculus, with the
event space, measure and event isomorphism CONSTRUCTED from intrinsic
sigma Boolean mass. No measure-space representation is an input. -/

namespace ConditionalKernelsNondividing

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {C : Type*} [BooleanAlgebra C]
  (cSup : (ℕ → C) → C) (hcSup : ∀ c, IsLUB (range c) (cSup c))
  (m : BooleanSigmaMeasureData C cSup)

local notation "μ" => booleanStoneMeasure cSup hcSup m
local notation "e" => booleanStoneEventOrderIso cSup hcSup m
local notation "hzero" => booleanStoneEventOrderIso_bot cSup hcSup m
local notation "hone" => booleanStoneEventOrderIso_top cSup hcSup m

/-- ALL intrinsic scalars are represented, in their ORIGINAL order,
by measurable finite-real classes in an INTERNALLY constructed space. -/
def booleanStoneScalarOrderIso :
    IntrinsicRationalScalar C ⊥ ⊤ ≃o (BooleanStonePoint C →ₘ[μ] ℝ) :=
  intrinsicScalarRepresentation μ e hzero hone

/-- Joint Borel evaluation exists for every finite intrinsic tuple. -/
def booleanStoneBorelEvaluation {n : ℕ}
    (f : Fin n → IntrinsicRationalScalar C ⊥ ⊤) :
    SigmaBooleanEvaluation (Fin n → ℝ) C cSup :=
  intrinsicBorelEvaluation μ e hzero hone cSup hcSup f

theorem booleanStoneBorelEvaluation_coordinateCut {n : ℕ}
    (f : Fin n → IntrinsicRationalScalar C ⊥ ⊤) (i : Fin n) (r : ℚ) :
    (booleanStoneBorelEvaluation cSup hcSup m f).value
      ((fun z : Fin n → ℝ => z i) ⁻¹' Ioi (r : ℝ))
      ((measurable_pi_apply i) measurableSet_Ioi) = (f i).cut r :=
  intrinsicBorelEvaluation_coordinateCut μ e hzero hone cSup hcSup f i r

/-- The constructed evaluation is UNIQUE from the original coordinate
cuts, among ALL sigma-Boolean evaluations in C. -/
theorem booleanStoneBorelEvaluation_unique {n : ℕ}
    (f : Fin n → IntrinsicRationalScalar C ⊥ ⊤)
    (beta : SigmaBooleanEvaluation (Fin n → ℝ) C cSup)
    (hcut : ∀ (i : Fin n) (r : ℚ), beta.value
      ((fun z : Fin n → ℝ => z i) ⁻¹' Ioi (r : ℝ))
      ((measurable_pi_apply i) measurableSet_Ioi) = (f i).cut r)
    {s : Set (Fin n → ℝ)} (hs : MeasurableSet s) :
    beta.value s hs = (booleanStoneBorelEvaluation cSup hcSup m f).value s hs := by
  apply beta.value_eq_of_coordinateRatUpperCuts _ _ hs
  intro i r
  exact (hcut i r).trans (booleanStoneBorelEvaluation_coordinateCut cSup hcSup m f i r).symm

/-- Arbitrary finite-valued Borel operations on intrinsic scalars,
with no supplied scalar or event representation. -/
def booleanStoneBorelApply {n : ℕ}
    (f : Fin n → IntrinsicRationalScalar C ⊥ ⊤)
    (H : (Fin n → ℝ) → ℝ) (hH : Measurable H) : IntrinsicRationalScalar C ⊥ ⊤ :=
  intrinsicBorelApply μ e hzero hone f H hH

theorem booleanStoneBorelApply_cut {n : ℕ}
    (f : Fin n → IntrinsicRationalScalar C ⊥ ⊤)
    (H : (Fin n → ℝ) → ℝ) (hH : Measurable H) (r : ℚ) :
    (booleanStoneBorelApply cSup hcSup m f H hH).cut r =
      (booleanStoneBorelEvaluation cSup hcSup m f).value
        (H ⁻¹' Ioi (r : ℝ)) (hH measurableSet_Ioi) :=
  intrinsicBorelApply_cut μ e hzero hone cSup hcSup f H hH r

theorem booleanStoneBorelApply_comp {n k : ℕ}
    (f : Fin n → IntrinsicRationalScalar C ⊥ ⊤)
    (H : Fin k → (Fin n → ℝ) → ℝ) (hH : ∀ i, Measurable (H i))
    (G : (Fin k → ℝ) → ℝ) (hG : Measurable G) :
    booleanStoneBorelApply cSup hcSup m
      (fun i => booleanStoneBorelApply cSup hcSup m f (H i) (hH i)) G hG =
    booleanStoneBorelApply cSup hcSup m f (fun z => G (fun i => H i z))
      (hG.comp (measurable_pi_iff.mpr hH)) :=
  intrinsicBorelApply_comp μ e hzero hone f H hH G hG

/-- The literal intrinsic positive distribution integral is the native
positive integral of the constructed scalar, INCLUDING infinite values. -/
theorem booleanStoneScalar_positiveIntegral
    (f : IntrinsicRationalScalar C ⊥ ⊤) :
    intrinsicPositiveIntegral m.mass (intrinsicRealScalar μ e hzero hone f) =
      ∫⁻ χ, ENNReal.ofReal (booleanStoneScalarOrderIso cSup hcSup m f χ) ∂μ :=
  intrinsicPositiveIntegral_eq_lintegral μ e hzero hone m.mass
    (fun a => (booleanStoneEventOrderIso_mass cSup hcSup m a).symm) f

/-- Every finite Borel positive integral has its pointwise value in
the constructed representation, without integrability hypotheses. -/
theorem booleanStoneBorel_positiveIntegral {n : ℕ}
    (f : Fin n → IntrinsicRationalScalar C ⊥ ⊤)
    (H : (Fin n → ℝ) → ℝ) (hH : Measurable H) :
    intrinsicPositiveIntegral m.mass
      (intrinsicRealScalar μ e hzero hone (booleanStoneBorelApply cSup hcSup m f H hH)) =
      ∫⁻ χ, ENNReal.ofReal
        (H (fun i => booleanStoneScalarOrderIso cSup hcSup m (f i) χ)) ∂μ :=
  intrinsicBorelPositiveIntegral_eq_lintegral μ e hzero hone m.mass
    (fun a => (booleanStoneEventOrderIso_mass cSup hcSup m a).symm) f H hH

end
end ConditionalKernelsNondividing
