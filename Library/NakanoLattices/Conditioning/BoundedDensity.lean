import NakanoLattices.MeasureAlgebras.BooleanEventDistribution

/-! Bounded Radon–Nikodym densities for charges on the original Boolean algebra. -/

namespace NakanoLattices

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joinSeq" => fun a : ℕ → C => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "Mass" => BooleanSigmaMeasureData C joinSeq
local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤
local notation "const" => booleanScalarConst joinSeq joinLUB

/-- A nonnegative countably additive charge dominated by a bounded multiple
of a finite Boolean measure has a density on that same algebra. Adding the
base measure allows the Hahn construction even if the charge vanishes on
nonzero events. -/
theorem exists_booleanBoundedDensity (μ : Mass) (hμ : μ.mass ⊤ ≠ ∞)
    (charge : C → ℝ≥0∞) (hzero : charge ⊥ = 0)
    (hadd : ∀ u : ℕ → C, (Pairwise fun i j => Disjoint (u i) (u j)) →
      charge (⨆ n, u n) = ∑' n, charge (u n))
    (M : ℝ≥0) (hdom : ∀ a, charge a ≤ (M : ℝ≥0∞) * μ.mass a) :
    ∃ f : Scalar, const 0 ≤ f ∧ f ≤ const (M : ℝ) ∧
      ∀ a, booleanWeightedEventMass joinSeq joinLUB μ f a = charge a := by
  have hfinite (a : C) : charge a ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (booleanMass_ne_top μ hμ a))
      (hdom a)
  let ν : Mass := {
    mass := fun a => charge a + μ.mass a
    mass_eq_zero_iff := fun a => by
      rw [add_eq_zero, μ.mass_eq_zero_iff]
      exact ⟨And.right, fun h => ⟨h ▸ hzero, h⟩⟩
    mass_disjointSup := fun u hu => by
      rw [hadd u hu, μ.mass_disjointSup u hu, ENNReal.tsum_add] }
  have hν : ν.mass ⊤ ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hfinite _, hμ⟩
  have hlo (a : C) : 1 * (μ.mass a).toReal ≤ (ν.mass a).toReal := by
    change 1 * (μ.mass a).toReal ≤ (charge a + μ.mass a).toReal
    rw [one_mul, ENNReal.toReal_add (hfinite a) (booleanMass_ne_top μ hμ a)]
    exact le_add_of_nonneg_left ENNReal.toReal_nonneg
  have hhi (a : C) : (ν.mass a).toReal ≤ ((M : ℝ) + 1) * (μ.mass a).toReal := by
    have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (booleanMass_ne_top μ hμ a)) (hdom a)
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal] at h
    change (charge a + μ.mass a).toReal ≤ _
    rw [ENNReal.toReal_add (hfinite a) (booleanMass_ne_top μ hμ a), add_mul, one_mul]
    exact add_le_add_left h _
  let d := booleanDensity ν μ hν hμ hlo hhi
  let β := booleanScalarEvaluation joinSeq joinLUB d
  let I := Icc (1 : ℝ) ((M : ℝ) + 1)
  have hI : β.value I measurableSet_Icc = ⊤ := booleanDensity_value_Icc ν μ hν hμ hlo hhi
  let shift : ℝ → ℝ := fun x => x - 1
  have hs : Measurable shift := measurable_id.sub measurable_const
  let f := (coordinateScalar β joinLUB shift hs).toRational
  have hbad {A : Set ℝ} (hA : MeasurableSet A) (hsub : A ⊆ Iᶜ) : β.value A hA = ⊥ := by
    apply le_antisymm _ bot_le
    have hle := coordinateValue_mono joinSeq joinLUB β hA measurableSet_Icc.compl hsub
    rwa [β.map_compl I measurableSet_Icc, hI, compl_top] at hle
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [booleanScalarConst_coordinate joinSeq joinLUB β 0]
    apply (coordinateScalar_le_iff joinSeq joinLUB β _ _ measurable_const hs).mpr
    exact hbad (measurableSet_lt hs measurable_const) fun x hx hmem =>
      (show x - 1 < 0 from hx).not_ge (sub_nonneg.mpr hmem.1)
  · rw [booleanScalarConst_coordinate joinSeq joinLUB β (M : ℝ)]
    apply (coordinateScalar_le_iff joinSeq joinLUB β _ _ hs measurable_const).mpr
    exact hbad (measurableSet_lt measurable_const hs) fun x hx hmem =>
      (show (M : ℝ) < x - 1 from hx).not_ge (sub_le_iff_le_add.mpr hmem.2)
  · intro a
    let ρ := coordinateEventDistribution β μ a
    have hd : (coordinateScalar β joinLUB id measurable_id).toRational = d :=
      IntrinsicRationalScalar.ext (booleanScalarEvaluation_cut joinSeq joinLUB d)
    have hdint : (∫⁻ x, ENNReal.ofReal x ∂ρ) = charge a + μ.mass a := by
      change (∫⁻ x, ENNReal.ofReal (id x) ∂coordinateEventDistribution β μ a) = _
      rw [← booleanPositiveIntegral_on_coordinate β μ a id measurable_id, hd]
      exact booleanDensity_integral ν μ hν hμ hlo hhi a
    have hshift : (∫⁻ x, ENNReal.ofReal x ∂ρ) =
        (∫⁻ x, ENNReal.ofReal (shift x) ∂ρ) + μ.mass a := by
      calc
        _ = ∫⁻ x, ENNReal.ofReal (shift x) + 1 ∂ρ := by
          apply lintegral_congr_ae
          filter_upwards [ae_mem_coordinateEventDistribution β μ measurableSet_Icc
            (show a ≤ β.value I measurableSet_Icc by rw [hI]; exact le_top)] with x hx
          have hx' : 0 ≤ shift x := sub_nonneg.mpr hx.1
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add hx' zero_le_one]
          simp [shift]
        _ = _ := by
          rw [lintegral_add_left hs.ennreal_ofReal, lintegral_const, one_mul,
            coordinateEventDistribution_univ]
    unfold booleanWeightedEventMass
    rw [booleanPositiveIntegral_on_coordinate β μ a shift hs]
    exact (ENNReal.add_left_inj (booleanMass_ne_top μ hμ a)).mp (hshift.symm.trans hdint)

end
end NakanoLattices
