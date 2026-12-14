import NakanoLattices.Conditioning.ConditionalExpectationDensity
import NakanoLattices.Conditioning.ConditionalScaleSupport
import NakanoLattices.ConditionalLaws.RelativeConditionalExpectation
import NakanoLattices.Stability.WeightedCoordinates

/-! The density on the original overlap of two weighted supports (Proposition 8.2). -/

namespace NakanoLattices.BooleanNakanoSpace

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section
set_option autoImplicit false

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joins" => fun f : ℕ → C => ⨆ n, f n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤
local notation "σ" => booleanScalarSupport joins joinLUB
local notation "power" => booleanNakanoPower joins joinLUB
local notation "divS" => booleanScalarDiv joins joinLUB
local instance anchorOverlapIdeal (d : C) : CompleteBooleanAlgebra (Iic d) :=
  principalIdealCompleteBooleanAlgebra d

variable {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}
  (a b : BooleanNakanoSpace μ p) {d : C}

local notation "relJoins" => fun f : ℕ → Iic d => ⨆ n, f n
local notation "Rel" => IntrinsicRationalScalar (Iic d) ⊥ ⊤

/-- Restrict the anchor measure to an event below its support. The mass of
an event is still the modular of the corresponding original component. -/
def anchorWeightOn (hd : d ≤ σ a.scalar) : BooleanSigmaMeasureData (Iic d) relJoins where
  mass := (weightOn a hd).mass
  mass_eq_zero_iff := (weightOn a hd).mass_eq_zero_iff
  mass_disjointSup := by
    intro f hf
    rw [isLUB_iSup.unique (principalIdealCountableSup_isLUB joins joinLUB d f)]
    exact (weightOn a hd).mass_disjointSup f hf

theorem anchorWeightOn_mass (hd : d ≤ σ a.scalar) (c : Iic d) :
    (anchorWeightOn a hd).mass c =
      (conditionalScaleSupportMeasure a).mass ⟨c.1, c.2.trans hd⟩ := rfl

theorem anchorWeightOn_finite (hd : d ≤ σ a.scalar) : (anchorWeightOn a hd).mass ⊤ ≠ ∞ := by
  rw [anchorWeightOn_mass]
  exact booleanMass_ne_top _ (conditionalScaleSupportMeasure_finite a) _

/-- The change of anchor density on the original relative algebra. Its
absolute power agrees with the positive power for positive anchors. -/
def anchorRatioDensity (d : C) : IntrinsicRationalScalar (Iic d) ⊥ ⊤ :=
  booleanScalarRestrict d (power (divS b.scalar a.scalar) p.scalar)

theorem anchorRatioDensity_cut_zero (ha : d ≤ σ a.scalar) (hb : d ≤ σ b.scalar) :
    (anchorRatioDensity a b d).cut 0 = ⊤ := by
  apply Subtype.ext
  rw [anchorRatioDensity, booleanScalarRestrict_cut, booleanNakanoPower_cut_zero]
  let z : Fin 2 → Scalar := ![a.scalar, b.scalar]
  let β := intrinsicJointBorel joins joinLUB z
  let A : (Fin 2 → ℝ) → ℝ := Function.eval 0
  let B : (Fin 2 → ℝ) → ℝ := Function.eval 1
  have hA : Measurable A := measurable_pi_apply 0
  have hB : Measurable B := measurable_pi_apply 1
  have ea : (coordinateScalar β joinLUB A hA).toRational = a.scalar := jointCoordinate_eq z 0
  have eb : (coordinateScalar β joinLUB B hB).toRational = b.scalar := jointCoordinate_eq z 1
  have hs : σ (divS b.scalar a.scalar) = σ a.scalar ⊓ σ b.scalar := by
    rw [← ea, ← eb, booleanScalarDiv_coordinate, booleanScalarSupport_coordinate,
      booleanScalarSupport_coordinate, booleanScalarSupport_coordinate, ← β.map_inter joinLUB]
    congr 1
    ext x
    simp only [mem_setOf_eq, mem_inter_iff, ne_eq]
    rw [div_eq_zero_iff]
    tauto
  rw [hs, inf_eq_left.mpr (le_inf ha hb)]
  rfl

/-- The density is the variable power of the ratio and exponent restricted
to the overlap. -/
theorem anchorRatioDensity_eq_power (d : C) :
    anchorRatioDensity a b d =
      booleanNakanoPower (fun f : ℕ → Iic d => ⨆ n, f n) joinLUB
        (booleanScalarRestrict d (divS b.scalar a.scalar)) (booleanScalarRestrict d p.scalar) := by
  unfold anchorRatioDensity booleanNakanoPower
  rw [booleanScalarRestrict_jointBorelApply]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem anchorRatioDensity_cut_mem (ha : d ≤ σ a.scalar) (H : BooleanSubalgebra (Iic d))
    (hH : IsCountableSupClosed relJoins H)
    (ht : ∀ q, (booleanScalarRestrict d (divS b.scalar a.scalar)).cut q ∈ H)
    (hp : ∀ q, (booleanScalarRestrict d p.scalar).cut q ∈ H) (q : ℚ) :
    (anchorRatioDensity a b d).cut q ∈ H := by
  rw [anchorRatioDensity_eq_power, booleanNakanoPower, intrinsicJointBorelApply_cut]
  apply conditioning_jointBorelValue_mem (anchorWeightOn a ha) (anchorWeightOn_finite a ha) H hH
  intro i r
  fin_cases i
  · exact ht r
  · exact hp r

/-- On the overlap, division by the new anchor is division of the old
ratio by the anchor quotient. The identity also holds where the new
anchor vanishes, with Lean's totalized scalar division. -/
theorem restrictedRatio_changeAnchor (ha : d ≤ σ a.scalar) (u : BooleanNakanoSpace μ p) :
    booleanScalarRestrict d (divS u.scalar b.scalar) =
      booleanScalarDiv relJoins joinLUB (booleanScalarRestrict d (divS u.scalar a.scalar))
        (booleanScalarRestrict d (divS b.scalar a.scalar)) := by
  let z : Fin 3 → Scalar := ![a.scalar, b.scalar, u.scalar]
  let β := intrinsicJointBorel joins joinLUB z
  let γ := relativeEventEvaluation d β
  let η := booleanRestrictMeasure d μ
  let A : (Fin 3 → ℝ) → ℝ := Function.eval 0
  let B : (Fin 3 → ℝ) → ℝ := Function.eval 1
  let U : (Fin 3 → ℝ) → ℝ := Function.eval 2
  have hA : Measurable A := measurable_pi_apply 0
  have hB : Measurable B := measurable_pi_apply 1
  have hU : Measurable U := measurable_pi_apply 2
  have ea : (coordinateScalar β joinLUB A hA).toRational = a.scalar := jointCoordinate_eq z 0
  have erA : (coordinateScalar γ joinLUB A hA).toRational = booleanScalarRestrict d a.scalar :=
    (relativeEventEvaluation_scalar d β A hA).trans (congrArg (booleanScalarRestrict d) ea)
  have erB : (coordinateScalar γ joinLUB B hB).toRational = booleanScalarRestrict d b.scalar :=
    (relativeEventEvaluation_scalar d β B hB).trans (congrArg (booleanScalarRestrict d) (jointCoordinate_eq z 1))
  have erU : (coordinateScalar γ joinLUB U hU).toRational = booleanScalarRestrict d u.scalar :=
    (relativeEventEvaluation_scalar d β U hU).trans (congrArg (booleanScalarRestrict d) (jointCoordinate_eq z 2))
  have hD : MeasurableSet (A ⁻¹' ({0} : Set ℝ)ᶜ) := hA (measurableSet_singleton 0).compl
  have htop : γ.value (A ⁻¹' ({0} : Set ℝ)ᶜ) hD = ⊤ := by
    apply Subtype.ext
    change d ⊓ β.value {x | A x ≠ 0} (hA (measurableSet_singleton 0).compl) = d
    rw [← booleanScalarSupport_coordinate joins joinLUB β A hA]
    change d ⊓ σ (coordinateScalar β joinLUB A hA).toRational = d
    rw [ea, inf_eq_left.mpr ha]
  have hpoint : (fun x => U x / B x) =ᵐ[coordinateEventDistribution γ η ⊤]
      fun x => (U x / A x) / (B x / A x) :=
    (ae_mem_coordinateEventDistribution γ η hD htop.ge).mono fun x hx =>
      (div_div_div_cancel_right₀ hx (U x) (B x)).symm
  simp only [booleanScalarRestrict_div, ← erA, ← erB, ← erU, booleanScalarDiv_coordinate]
  exact le_antisymm (coordinateScalar_le_of_ae η γ _ _ hpoint.le)
    (coordinateScalar_le_of_ae η γ _ _ hpoint.symm.le)

/-- The weighted law of a coordinate on a support event has density given
by the anchor power against the original coordinate law on that event. -/
theorem anchorWeightOn_coordinateLaw {Y : Type*} [MeasurableSpace Y]
    (β : SigmaBooleanEvaluation Y C joins) (ha : d ≤ σ a.scalar) (c : Iic d)
    (F : Y → ℝ) (hF : Measurable F)
    (hpow : (coordinateScalar β joinLUB F hF).toRational = power a.scalar p.scalar) :
    coordinateEventDistribution (relativeEventEvaluation d β) (anchorWeightOn a ha) c =
      (coordinateEventDistribution β μ c.1).withDensity (fun y => ENNReal.ofReal (F y)) := by
  ext D hD
  rw [coordinateEventDistribution_apply _ _ _ hD, withDensity_apply _ hD]
  change booleanWeightedEventMass joins joinLUB μ (power a.scalar p.scalar)
      (c.1 ⊓ (d ⊓ β.value D hD)) = _
  rw [← inf_assoc, inf_eq_left.mpr c.2, ← hpow, booleanWeightedEventMass,
    booleanPositiveIntegral_on_coordinate, ← coordinateEventDistribution_restrict μ β c.1 hD]

set_option maxHeartbeats 900000 in
/-- On every original event of the overlap, the new anchor mass is the
integral of the ratio density against the old anchor measure. -/
theorem anchorWeightOn_eq_weighted (ha : d ≤ σ a.scalar) (hb : d ≤ σ b.scalar) :
    booleanWeightedMeasureDataFull (anchorWeightOn a ha) (anchorRatioDensity a b d)
      (anchorRatioDensity_cut_zero a b ha hb) = anchorWeightOn b hb := by
  let z : Fin 3 → Scalar := ![a.scalar, b.scalar, p.scalar]
  let β := intrinsicJointBorel joins joinLUB z
  let γ := relativeEventEvaluation d β
  let A : (Fin 3 → ℝ) → ℝ := Function.eval 0
  let B : (Fin 3 → ℝ) → ℝ := Function.eval 1
  let P : (Fin 3 → ℝ) → ℝ := Function.eval 2
  have hA : Measurable A := measurable_pi_apply 0
  have hB : Measurable B := measurable_pi_apply 1
  have hP : Measurable P := measurable_pi_apply 2
  have ea : (coordinateScalar β joinLUB A hA).toRational = a.scalar := jointCoordinate_eq z 0
  have eb : (coordinateScalar β joinLUB B hB).toRational = b.scalar := jointCoordinate_eq z 1
  have ep : (coordinateScalar β joinLUB P hP).toRational = p.scalar := jointCoordinate_eq z 2
  let W (x : Fin 3 → ℝ) := |A x| ^ max 1 (P x)
  let V (x : Fin 3 → ℝ) := |B x| ^ max 1 (P x)
  let G (x : Fin 3 → ℝ) := |B x / A x| ^ max 1 (P x)
  have hW : Measurable W := hA.abs.pow (measurable_const.max hP)
  have hV : Measurable V := hB.abs.pow (measurable_const.max hP)
  have hG : Measurable G := (hB.div hA).abs.pow (measurable_const.max hP)
  have ew : (coordinateScalar β joinLUB W hW).toRational = power a.scalar p.scalar := by
    rw [← ea, ← ep, booleanNakanoPower_coordinate]
  have ev : (coordinateScalar β joinLUB V hV).toRational = power b.scalar p.scalar := by
    rw [← eb, ← ep, booleanNakanoPower_coordinate]
  have eg : (coordinateScalar γ joinLUB G hG).toRational = anchorRatioDensity a b d := by
    have he : (coordinateScalar β joinLUB G hG).toRational = power (divS b.scalar a.scalar) p.scalar := by
      rw [← ea, ← eb, ← ep, booleanScalarDiv_coordinate, booleanNakanoPower_coordinate]
    rw [anchorRatioDensity, ← he]
    rfl
  have hmass (c : Iic d) :
      (booleanWeightedMeasureDataFull (anchorWeightOn a ha) (anchorRatioDensity a b d)
        (anchorRatioDensity_cut_zero a b ha hb)).mass c = (anchorWeightOn b hb).mass c := by
    let ρ := coordinateEventDistribution β μ c.1
    have hs : β.value (A ⁻¹' ({0} : Set ℝ)ᶜ) (hA (measurableSet_singleton 0).compl) = σ a.scalar := by
      rw [← ea, booleanScalarSupport_coordinate]
      rfl
    have hne : ∀ᵐ x ∂ρ, A x ≠ 0 :=
      ae_mem_coordinateEventDistribution β μ (hA (measurableSet_singleton 0).compl)
        (hs.symm ▸ c.2.trans ha)
    change booleanWeightedEventMass relJoins joinLUB (anchorWeightOn a ha) (anchorRatioDensity a b d) c =
      booleanWeightedEventMass joins joinLUB μ (power b.scalar p.scalar) c.1
    rw [← eg, ← ev, booleanWeightedEventMass, booleanPositiveIntegral_on_coordinate,
      anchorWeightOn_coordinateLaw a β ha c W hW ew,
      lintegral_withDensity_eq_lintegral_mul _ hW.ennreal_ofReal hG.ennreal_ofReal,
      booleanWeightedEventMass, booleanPositiveIntegral_on_coordinate]
    apply lintegral_congr_ae
    filter_upwards [hne] with x hx
    change ENNReal.ofReal (W x) * ENNReal.ofReal (G x) = ENNReal.ofReal (V x)
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg (A x)) (max 1 (P x)))]
    congr 1
    dsimp only [W, G, V]
    rw [← Real.mul_rpow (abs_nonneg (A x)) (abs_nonneg (B x / A x)),
      ← abs_mul, mul_comm (A x), div_mul_cancel₀ _ hx]
  generalize h₀ : booleanWeightedMeasureDataFull (anchorWeightOn a ha) (anchorRatioDensity a b d)
    (anchorRatioDensity_cut_zero a b ha hb) = m₀ at hmass ⊢
  generalize h₁ : anchorWeightOn b hb = m₁ at hmass ⊢
  cases m₀
  cases m₁
  cases funext hmass
  rfl

theorem anchorRatioDensity_integrable (ha : d ≤ σ a.scalar) (hb : d ≤ σ b.scalar) :
    booleanPositiveIntegral relJoins joinLUB (anchorWeightOn a ha) (anchorRatioDensity a b d) ≠ ∞ := by
  rw [← booleanWeightedMeasureDataFull_top _ _ (anchorRatioDensity_cut_zero a b ha hb),
    anchorWeightOn_eq_weighted a b ha hb]
  exact anchorWeightOn_finite b hb

/-- Bounded expectations on the original overlap are unchanged when the
ratio density is measurable over the conditioning algebra. -/
theorem booleanConditionalExpectation_changeAnchor (ha : d ≤ σ a.scalar) (hb : d ≤ σ b.scalar)
    (H : BooleanSubalgebra (Iic d)) (hH : IsCountableSupClosed relJoins H)
    (hg : ∀ q, (anchorRatioDensity a b d).cut q ∈ H)
    (f : Rel) (M : ℝ≥0) (hf : BooleanScalarBoundedBy M f) :
    booleanConditionalExpectation (anchorWeightOn b hb) (anchorWeightOn_finite b hb) H hH f M hf =
      booleanConditionalExpectation (anchorWeightOn a ha) (anchorWeightOn_finite a ha) H hH f M hf := by
  have he := booleanConditionalExpectation_withDensity (anchorWeightOn a ha) (anchorWeightOn_finite a ha)
    H hH (anchorRatioDensity a b d) (anchorRatioDensity_cut_zero a b ha hb)
    (anchorRatioDensity_integrable a b ha hb) hg f M hf
  simpa only [anchorWeightOn_eq_weighted a b ha hb] using he

end
end NakanoLattices.BooleanNakanoSpace
