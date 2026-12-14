import NakanoLattices.Conditioning.ConditionalDistribution

/-! Conditional distributions on atoms of the original conditioning algebra. -/

namespace NakanoLattices

open Filter MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joinSeq" => fun a : ℕ → C => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤
local notation "constS" => booleanScalarConst joinSeq joinLUB

variable (μ : BooleanSigmaMeasureData C (fun a : ℕ → C => ⨆ n, a n))
  (hμ : μ.mass ⊤ ≠ ∞) (H : BooleanSubalgebra C)

include hμ in
/-- A bounded conditioning-measurable scalar is constant on a conditioning
atom, with value its integral divided by the event mass. -/
theorem booleanScalar_cut_on_conditioningAtom (a : H) (ha : IsAtom a)
    (f : Scalar) (M : ℝ≥0) (hf : BooleanScalarBoundedBy M f)
    (hfH : ∀ q, f.cut q ∈ H) (q : ℚ) :
    (a : C) ⊓ f.cut q = (a : C) ⊓
      (constS (booleanSignedEventIntegral μ f a / (μ.mass a).toReal)).cut q := by
  let β := booleanScalarEvaluation joinSeq joinLUB f
  let ρ := coordinateEventDistribution β μ (a : C)
  have hpos : μ.mass (a : C) ≠ 0 := by
    intro h
    exact ha.ne_bot (Subtype.ext ((μ.mass_eq_zero_iff _).mp h))
  have hρ : ρ ≠ 0 := by
    intro h
    apply hpos
    rw [← coordinateEventDistribution_univ β μ (a : C), ← show ρ univ = _ from rfl, h]
    simp
  letI := ae_neBot.mpr hρ
  have hcut (r : ℚ) : β.value (Ioi (r : ℝ)) measurableSet_Ioi = f.cut r :=
    booleanScalarEvaluation_cut joinSeq joinLUB f r
  have hsplit (r : ℚ) : (a : C) ⊓ f.cut r = ⊥ ∨ (a : C) ⊓ f.cut r = a := by
    let b : H := ⟨(a : C) ⊓ f.cut r, H.inf_mem a.2 (hfH r)⟩
    have hb : b ≤ a := inf_le_left
    rcases ha.le_iff.mp hb with h | h
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (congrArg Subtype.val h)
  have hzero (r : ℚ) (hr : ¬ (a : C) ≤ f.cut r) : (a : C) ⊓ f.cut r = ⊥ :=
    (hsplit r).resolve_right (fun h => hr (h.symm ▸ inf_le_right))
  have hdet (r : ℚ) : ∀ᵐ x ∂ρ, ((r : ℝ) < x ↔ (a : C) ≤ f.cut r) := by
    by_cases hr : (a : C) ≤ f.cut r
    · have hle : (a : C) ≤ β.value (Ioi (r : ℝ)) measurableSet_Ioi := (hcut r).symm ▸ hr
      exact (ae_mem_coordinateEventDistribution β μ measurableSet_Ioi hle).mono
        (fun _ hx => iff_of_true hx hr)
    · have hle : (a : C) ≤ β.value (Ioi (r : ℝ))ᶜ measurableSet_Ioi.compl := by
        rw [β.map_compl _ measurableSet_Ioi, hcut]
        exact disjoint_compl_right_iff.mp (by
          apply disjoint_iff_inf_le.mpr
          rw [compl_compl, hzero r hr])
      exact (ae_mem_coordinateEventDistribution β μ measurableSet_Ioi.compl hle).mono
        (fun _ hx => iff_of_false hx hr)
  have hall : ∀ᵐ x ∂ρ, ∀ r : ℚ, ((r : ℝ) < x ↔ (a : C) ≤ f.cut r) := ae_all_iff.mpr hdet
  obtain ⟨x, hx⟩ := hall.exists
  have hconst : (id : ℝ → ℝ) =ᵐ[ρ] fun _ => x := by
    filter_upwards [hall] with y hy
    apply le_antisymm
    · by_contra! h
      obtain ⟨r, hxr, hry⟩ := exists_rat_btwn h
      exact hxr.not_gt ((hx r).mpr ((hy r).mp hry))
    · by_contra! h
      obtain ⟨r, hyr, hrx⟩ := exists_rat_btwn h
      exact hyr.not_gt ((hy r).mpr ((hx r).mp hrx))
  have he : (coordinateScalar β joinLUB id measurable_id).toRational = f :=
    IntrinsicRationalScalar.ext hcut
  have hI := eventCoordinate_integrable μ hμ β (a : C) measurable_id (he.symm ▸ hf)
  have hmean : booleanSignedEventIntegral μ f a / (μ.mass a).toReal = x := by
    have hmass := ENNReal.toReal_ne_zero.mpr ⟨hpos, booleanMass_ne_top μ hμ (a : C)⟩
    rw [← he, booleanSignedEventIntegral_coordinate β μ _ _ _ hI, integral_congr_ae hconst,
      integral_const, Measure.real_def, coordinateEventDistribution_univ, smul_eq_mul, mul_comm]
    exact mul_div_cancel_right₀ x hmass
  rw [hmean, booleanScalarConst_cut]
  by_cases hq : (q : ℝ) < x
  · rw [if_pos hq, inf_top_eq, inf_eq_left.mpr ((hx q).mp hq)]
  · rw [if_neg hq, inf_bot_eq, hzero q (fun h => hq ((hx q).mpr h))]

variable {ι : Type*} [Countable ι] (z : ι → IntrinsicRationalScalar C ⊥ ⊤)

local notation "β" => intrinsicJointBorel joinSeq joinLUB z

/-- Normalize the tuple's Borel value distribution on the given original
event. For a nonzero event in a finite measure algebra this is a probability. -/
def normalizedCoordinateEventDistribution (a : C) : Measure (ι → ℝ) :=
  (μ.mass a)⁻¹ • coordinateEventDistribution β μ a

theorem normalizedCoordinateEventDistribution_apply {a : C} {D : Set (ι → ℝ)}
    (hD : MeasurableSet D) :
    normalizedCoordinateEventDistribution μ z a D = (μ.mass a)⁻¹ * μ.mass (a ⊓ (β).value D hD) := by
  rw [normalizedCoordinateEventDistribution, Measure.smul_apply,
    coordinateEventDistribution_apply β μ a hD, smul_eq_mul]

include hμ in
theorem isProbabilityMeasure_normalizedCoordinateEventDistribution
    (a : C) (ha : a ≠ ⊥) : IsProbabilityMeasure (normalizedCoordinateEventDistribution μ z a) := by
  constructor
  rw [normalizedCoordinateEventDistribution_apply μ z MeasurableSet.univ, (β).map_univ, inf_top_eq]
  exact ENNReal.inv_mul_cancel ((μ.mass_eq_zero_iff a).not.mpr ha) (booleanMass_ne_top μ hμ a)

/-- On an atom, the conditional scalar of every bounded Borel test equals
the integral of that test against the normalized value law of the atom. -/
theorem booleanConditionalLaw_cut_on_atom (hH : IsCountableSupClosed joinSeq H)
    (a : H) (ha : IsAtom a) (L : (ι → ℝ) → ℝ) (hL : Measurable L)
    (M : ℝ≥0) (hM : ∀ x, |L x| ≤ (M : ℝ)) (q : ℚ) :
    (a : C) ⊓ (booleanConditionalLaw z μ hμ H hH L hL M hM).cut q =
      (a : C) ⊓ (constS (∫ x, L x ∂normalizedCoordinateEventDistribution μ z a)).cut q := by
  obtain ⟨hb, hcuts⟩ := booleanConditionalLaw_bounded z μ hμ H hH L hL M hM
  rw [booleanScalar_cut_on_conditioningAtom μ hμ H a ha _ M hb hcuts q,
    booleanConditionalLaw_eventIntegral z μ hμ H hH L hL M hM a a.2,
    normalizedCoordinateEventDistribution, integral_smul_measure, ENNReal.toReal_inv,
    smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- The constant conditional probability on an atom is the intersection mass
divided by the mass of that original atom. -/
theorem booleanConditionalLawIndicator_cut_on_atom (hH : IsCountableSupClosed joinSeq H)
    (a : H) (ha : IsAtom a) (D : Set (ι → ℝ)) (hD : MeasurableSet D) (q : ℚ) :
    (a : C) ⊓ (booleanConditionalLawIndicator z μ hμ H hH D hD).cut q =
      (a : C) ⊓ (constS ((μ.mass ((a : C) ⊓ (β).value D hD)).toReal / (μ.mass a).toReal)).cut q := by
  have hb : BooleanScalarBoundedBy 1 (booleanConditionalLawIndicator z μ hμ H hH D hD) ∧
      ∀ r, (booleanConditionalLawIndicator z μ hμ H hH D hD).cut r ∈ H :=
    booleanConditionalLaw_bounded z μ hμ H hH _ _ _ _
  rw [booleanScalar_cut_on_conditioningAtom μ hμ H a ha _ 1 hb.1 hb.2 q,
    booleanConditionalLawIndicator_eventIntegral z μ hμ H hH a a.2 D hD]

end
end NakanoLattices
