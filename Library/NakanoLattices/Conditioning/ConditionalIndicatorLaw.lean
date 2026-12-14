import NakanoLattices.Conditioning.ConditionalMinimalLaw
import Mathlib.MeasureTheory.Measure.Dirac

/-! The two-point law of an indicator on an original event and its
conditional probabilities on atoms. -/

namespace NakanoLattices

open MeasureTheory Set
open scoped ENNReal

noncomputable section
set_option autoImplicit false

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joinSeq" => fun a : ℕ → C => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "χ" => booleanScalarIndicator joinSeq joinLUB

/-- An indicator has only the values zero and one. Its original event law
assigns the corresponding intersections as the masses of the two points. -/
theorem booleanIndicatorEventDistribution
    (μ : BooleanSigmaMeasureData C joinSeq) (hμ : μ.mass ⊤ ≠ ∞) (a c : C) :
    coordinateEventDistribution (booleanScalarEvaluation joinSeq joinLUB (χ a)) μ c =
      μ.mass (c ⊓ aᶜ) • Measure.dirac (0 : ℝ) + μ.mass (c ⊓ a) • Measure.dirac (1 : ℝ) := by
  let β := booleanScalarEvaluation joinSeq joinLUB (χ a)
  letI := isFiniteMeasure_coordinateEventDistribution β μ hμ c
  apply realMeasure_eq_of_rational_Iic
  intro r
  have hval : β.value (Iic (r : ℝ)) measurableSet_Iic = ((χ a).cut r)ᶜ := by
    simpa only [compl_Ioi, booleanScalarEvaluation_cut, β] using
      β.map_compl (Ioi (r : ℝ)) measurableSet_Ioi
  have hmass : μ.mass (c ⊓ aᶜ) + μ.mass (c ⊓ a) = μ.mass c := by
    have hd : Disjoint (c ⊓ aᶜ) (c ⊓ a) :=
      (disjoint_compl_left : Disjoint aᶜ a).mono inf_le_right inf_le_right
    rw [← booleanMeasureMass_sup_of_disjoint joinSeq joinLUB μ hd,
      ← inf_sup_left, compl_sup_eq_top, inf_top_eq]
  change coordinateEventDistribution β μ c (Iic (r : ℝ)) = _
  rw [coordinateEventDistribution_apply β μ c measurableSet_Iic, hval,
    booleanScalarIndicator_cut, Measure.add_apply]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Iic,
    Set.indicator_apply, Pi.one_apply, Set.mem_Iic]
  have h0 : ((r : ℝ) < 0) ↔ r < 0 := by norm_cast
  have h1 : ((r : ℝ) < 1) ↔ r < 1 := by norm_cast
  by_cases hr0 : r < 0
  · have hr1 : r < 1 := hr0.trans zero_lt_one
    simp [(μ.mass_eq_zero_iff ⊥).mpr rfl, hr0, not_le.mpr (h0.mpr hr0), not_le.mpr (h1.mpr hr1)]
  by_cases hr1 : r < 1
  · simp [hr0, hr1, le_of_not_gt (mt h0.mp hr0), not_le.mpr (h1.mpr hr1)]
  · simp [hr0, hr1, le_of_not_gt (mt h0.mp hr0), le_of_not_gt (mt h1.mp hr1), hmass]

/-- The probability law on an event is the normalized pair of its zero and one masses. -/
theorem booleanIndicator_normalizedEventDistribution
    (μ : BooleanSigmaMeasureData C joinSeq) (hμ : μ.mass ⊤ ≠ ∞) (a c : C) :
    (μ.mass c)⁻¹ • coordinateEventDistribution (booleanScalarEvaluation joinSeq joinLUB (χ a)) μ c =
      ((μ.mass c)⁻¹ * μ.mass (c ⊓ aᶜ)) • Measure.dirac (0 : ℝ) +
        ((μ.mass c)⁻¹ * μ.mass (c ⊓ a)) • Measure.dirac (1 : ℝ) := by
  rw [booleanIndicatorEventDistribution μ hμ, smul_add, smul_smul, smul_smul]

/-- The normalized law on a nonzero original event is Bernoulli with parameter
equal to the fraction of that event where the indicator is one. -/
theorem booleanIndicator_normalizedEventDistribution_eq_bernoulli
    (μ : BooleanSigmaMeasureData C joinSeq) (hμ : μ.mass ⊤ ≠ ∞) (a c : C)
    (hc : c ≠ ⊥) (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hp : (μ.mass (c ⊓ a)).toReal / (μ.mass c).toReal = p) :
    (μ.mass c)⁻¹ • coordinateEventDistribution (booleanScalarEvaluation joinSeq joinLUB (χ a)) μ c =
      ENNReal.ofReal (1 - p) • Measure.dirac (0 : ℝ) + ENNReal.ofReal p • Measure.dirac (1 : ℝ) := by
  let m := μ.mass c
  let b₀ := μ.mass (c ⊓ aᶜ)
  let b₁ := μ.mass (c ⊓ a)
  have hne : m ≠ 0 := (μ.mass_eq_zero_iff c).not.mpr hc
  have hfin := booleanMass_ne_top μ hμ c
  have hfin₀ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hne) (booleanMass_ne_top μ hμ (c ⊓ aᶜ))
  have hfin₁ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hne) (booleanMass_ne_top μ hμ (c ⊓ a))
  have hsum : b₀ + b₁ = m := by
    have hd : Disjoint (c ⊓ aᶜ) (c ⊓ a) :=
      (disjoint_compl_left : Disjoint aᶜ a).mono inf_le_right inf_le_right
    change μ.mass (c ⊓ aᶜ) + μ.mass (c ⊓ a) = μ.mass c
    rw [← booleanMeasureMass_sup_of_disjoint joinSeq joinLUB μ hd,
      ← inf_sup_left, compl_sup_eq_top, inf_top_eq]
  have hm : m⁻¹ * b₀ + m⁻¹ * b₁ = 1 := by
    rw [← mul_add, hsum, ENNReal.inv_mul_cancel hne hfin]
  have hr : (m⁻¹ * b₁).toReal = p := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, mul_comm, ← div_eq_mul_inv]
    exact hp
  have hl : (m⁻¹ * b₀).toReal = 1 - p := by
    have he := congrArg ENNReal.toReal hm
    rw [ENNReal.toReal_add hfin₀ hfin₁, ENNReal.toReal_one, hr] at he
    linarith
  have he₀ := (ENNReal.toReal_eq_toReal_iff' hfin₀ ENNReal.ofReal_ne_top).mp
    (hl.trans (ENNReal.toReal_ofReal (sub_nonneg.mpr hp₁)).symm)
  have he₁ := (ENNReal.toReal_eq_toReal_iff' hfin₁ ENNReal.ofReal_ne_top).mp
    (hr.trans (ENNReal.toReal_ofReal hp₀).symm)
  rw [booleanIndicator_normalizedEventDistribution μ hμ]
  change (m⁻¹ * b₀) • _ + (m⁻¹ * b₁) • _ = _
  rw [he₀, he₁]

/-- On a conditioning atom, the cut of the indicator's conditional probability is
the atom itself precisely below the fraction occupied by the event. -/
theorem booleanEventProbability_cut_on_atom
    (μ : BooleanSigmaMeasureData C joinSeq) (hμ : μ.mass ⊤ ≠ ∞)
    (H : BooleanSubalgebra C) (hH : IsCountableSupClosed joinSeq H) (a : C) (c : H)
    (hc : IsAtom c) (q : ℚ) :
    (c : C) ⊓ (booleanEventProbability μ hμ H hH a).cut q =
      if (q : ℝ) < (μ.mass ((c : C) ⊓ a)).toReal / (μ.mass c).toReal then (c : C) else ⊥ := by
  have hs := booleanEventProbability_spec μ hμ H hH a
  rw [booleanScalar_cut_on_conditioningAtom μ hμ H c hc _ 1 hs.1 hs.2.1,
    booleanEventProbability_eventIntegral μ hμ H hH a c c.2, booleanScalarConst_cut]
  split_ifs <;> simp

end
end NakanoLattices
