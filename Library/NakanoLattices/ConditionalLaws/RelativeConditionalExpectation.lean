import NakanoLattices.Conditioning.ConditionalDistribution
import NakanoFoundations.CompleteSubalgebra
import NakanoLattices.MeasureAlgebras.BooleanScalarProducts
import NakanoLattices.MeasureAlgebras.BooleanScalarRestriction

/-! Conditional expectations and Borel tests restricted to an original conditioning event. -/

namespace NakanoLattices

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section
set_option autoImplicit false

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joins" => fun f : ℕ → C => ⨆ n, f n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "Mass" => BooleanSigmaMeasureData C joins
local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤
local instance relativeConditionalIdeal (d : C) : CompleteBooleanAlgebra (Iic d) :=
  principalIdealCompleteBooleanAlgebra d

variable (d : C)

local notation "relJoins" => fun f : ℕ → Iic d => ⨆ n, f n
local notation "Rel" => IntrinsicRationalScalar (Iic d) ⊥ ⊤

/-- Restriction keeps the mass of each original event below `d`. -/
def booleanRestrictMeasure (μ : Mass) : BooleanSigmaMeasureData (Iic d) relJoins where
  mass c := μ.mass c.1
  mass_eq_zero_iff c := (μ.mass_eq_zero_iff c.1).trans
    ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  mass_disjointSup f hf := by
    rw [Set.Iic.coe_iSup]
    exact μ.mass_disjointSup (fun n => (f n).1) fun i j hij =>
      disjoint_iff.mpr (congrArg Subtype.val (disjoint_iff.mp (hf hij)))

theorem booleanRestrictMeasure_finite (μ : Mass) (hμ : μ.mass ⊤ ≠ ∞) :
    (booleanRestrictMeasure d μ).mass ⊤ ≠ ∞ :=
  booleanMass_ne_top μ hμ d

/-- Intersect the Borel events with `d` and use the actual joins of the
complete relative algebra. -/
def relativeEventEvaluation {Y : Type*} [MeasurableSpace Y] (β : SigmaBooleanEvaluation Y C joins) :
    SigmaBooleanEvaluation Y (Iic d) relJoins where
  value := (booleanEvaluationRestrict joins joinLUB d β).value
  map_empty := (booleanEvaluationRestrict joins joinLUB d β).map_empty
  map_compl := (booleanEvaluationRestrict joins joinLUB d β).map_compl
  map_iUnion D hD := ((booleanEvaluationRestrict joins joinLUB d β).map_iUnion D hD).trans
    ((principalIdealCountableSup_isLUB joins joinLUB d _).unique isLUB_iSup)

theorem relativeEventEvaluation_scalar {Y : Type*} [MeasurableSpace Y]
    (β : SigmaBooleanEvaluation Y C joins) (F : Y → ℝ) (hF : Measurable F) :
    (coordinateScalar (relativeEventEvaluation d β) joinLUB F hF).toRational =
      booleanScalarRestrict d (coordinateScalar β joinLUB F hF).toRational := by
  apply IntrinsicRationalScalar.ext
  intro q
  rfl

theorem coordinateEventDistribution_restrictBoolean {Y : Type*} [MeasurableSpace Y]
    (β : SigmaBooleanEvaluation Y C joins) (μ : Mass) (c : Iic d) :
    coordinateEventDistribution (relativeEventEvaluation d β) (booleanRestrictMeasure d μ) c =
      coordinateEventDistribution β μ c.1 := by
  ext D hD
  rw [coordinateEventDistribution_apply _ _ c hD, coordinateEventDistribution_apply _ _ c.1 hD]
  change μ.mass (c.1 ⊓ (d ⊓ β.value D hD)) = μ.mass (c.1 ⊓ β.value D hD)
  rw [← inf_assoc, inf_eq_left.mpr c.2]

theorem booleanScalarRestrict_const (r : ℝ) :
    booleanScalarRestrict d (booleanScalarConst joins joinLUB r) =
      booleanScalarConst relJoins joinLUB r := by
  apply IntrinsicRationalScalar.ext
  intro q
  apply Subtype.ext
  rw [booleanScalarRestrict_cut, booleanScalarConst_cut, booleanScalarConst_cut]
  split <;> simp

theorem booleanScalarBoundedBy_restrict {f : Scalar} {M : ℝ≥0} (hf : BooleanScalarBoundedBy M f) :
    BooleanScalarBoundedBy M (booleanScalarRestrict d f) := by
  obtain ⟨hlo, hhi⟩ := hf
  have hmono := booleanScalarRestrict_monotone d
  exact ⟨by simpa only [booleanScalarRestrict_const] using hmono hlo,
    by simpa only [booleanScalarRestrict_const] using hmono hhi⟩

/-- Integrating a bounded scalar on a relative event agrees with the
integral on that same event in the original algebra. -/
theorem booleanSignedEventIntegral_restrictBoolean (μ : Mass) (hμ : μ.mass ⊤ ≠ ∞)
    (f : Scalar) (M : ℝ≥0) (hf : BooleanScalarBoundedBy M f) (c : Iic d) :
    booleanSignedEventIntegral (booleanRestrictMeasure d μ) (booleanScalarRestrict d f) c =
      booleanSignedEventIntegral μ f c.1 := by
  let β := booleanScalarEvaluation joins joinLUB f
  let γ := relativeEventEvaluation d β
  let ν := booleanRestrictMeasure d μ
  have ec : (coordinateScalar β joinLUB id measurable_id).toRational = f :=
    IntrinsicRationalScalar.ext (booleanScalarEvaluation_cut joins joinLUB f)
  have er : (coordinateScalar γ joinLUB id measurable_id).toRational = booleanScalarRestrict d f :=
    (relativeEventEvaluation_scalar d β id measurable_id).trans (congrArg (booleanScalarRestrict d) ec)
  have hi := eventCoordinate_integrable μ hμ β c.1 measurable_id (ec.symm ▸ hf)
  have hj := eventCoordinate_integrable ν (booleanRestrictMeasure_finite d μ hμ) γ c measurable_id
    (er.symm ▸ booleanScalarBoundedBy_restrict d hf)
  rw [← er, ← ec, booleanSignedEventIntegral_coordinate γ ν c id measurable_id hj,
    booleanSignedEventIntegral_coordinate β μ c.1 id measurable_id hi,
    coordinateEventDistribution_restrictBoolean d β μ c]

/-- A conditioning event's relative algebra has exactly the conditioning
events below it. -/
def conditioningOnEvent (H : BooleanSubalgebra C) (hd : d ∈ H) : BooleanSubalgebra (Iic d) where
  carrier := {c | c.1 ∈ H}
  supClosed' := fun _ h₁ _ h₂ => H.sup_mem h₁ h₂
  infClosed' := fun _ h₁ _ h₂ => H.inf_mem h₁ h₂
  compl_mem' := fun h => H.inf_mem hd (H.compl_mem h)
  bot_mem' := H.bot_mem

theorem conditioningOnEvent_countablyClosed (H : BooleanSubalgebra C)
    (hH : IsCountableSupClosed joins H) (hd : d ∈ H) :
    IsCountableSupClosed relJoins (conditioningOnEvent d H hd) := by
  intro f hf
  change ((⨆ n, f n : Iic d) : C) ∈ H
  rw [Set.Iic.coe_iSup]
  exact hH (fun n => (f n).1) hf

variable (μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)) (hμ : μ.mass ⊤ ≠ ∞)
  (H : BooleanSubalgebra C) (hH : IsCountableSupClosed (fun f : ℕ → C => ⨆ n, f n) H) (hd : d ∈ H)

local notation "ν" => booleanRestrictMeasure d μ
local notation "hν" => booleanRestrictMeasure_finite d μ hμ
local notation "H₀" => conditioningOnEvent d H hd
local notation "hH₀" => conditioningOnEvent_countablyClosed d H hH hd

/-- The restriction of a bounded conditional expectation satisfies the
defining integral tests on the original relative algebra. -/
theorem booleanConditionalExpectation_restrict (f : Scalar) (M : ℝ≥0) (hf : BooleanScalarBoundedBy M f) :
    booleanScalarRestrict d (booleanConditionalExpectation μ hμ H hH f M hf) =
      booleanConditionalExpectation ν hν H₀ hH₀ (booleanScalarRestrict d f) M
        (booleanScalarBoundedBy_restrict d hf) := by
  let g := booleanConditionalExpectation μ hμ H hH f M hf
  have hs := booleanConditionalExpectation_spec μ hμ H hH f M hf
  have ht := booleanConditionalExpectation_spec ν hν H₀ hH₀ (booleanScalarRestrict d f) M
    (booleanScalarBoundedBy_restrict d hf)
  refine booleanConditionalExpectation_unique ν hν (booleanScalarBoundedBy_restrict d hs.1) ht.1
    ⟨fun q => ?_, fun c hc => ?_⟩ ht.2
  · change (((booleanScalarRestrict d g).cut q : Iic d) : C) ∈ H
    rw [booleanScalarRestrict_cut]
    exact H.inf_mem hd (hs.2.1 q)
  · rw [booleanSignedEventIntegral_restrictBoolean d μ hμ g M hs.1 c,
      booleanSignedEventIntegral_restrictBoolean d μ hμ f M hf c]
    exact hs.2.2 c.1 hc

theorem intrinsicJointBorel_restrict {ι : Type*} [Countable ι] (z : ι → Scalar) :
    intrinsicJointBorel relJoins joinLUB (fun i => booleanScalarRestrict d (z i)) =
      relativeEventEvaluation d (intrinsicJointBorel joins joinLUB z) := by
  let β := intrinsicJointBorel joins joinLUB z
  let γ := relativeEventEvaluation d β
  have hc (i : ι) : (coordinateScalar γ joinLUB (Function.eval i)
      (measurable_pi_apply i)).toRational = booleanScalarRestrict d (z i) :=
    (relativeEventEvaluation_scalar d β _ _).trans (congrArg (booleanScalarRestrict d) (jointCoordinate_eq z i))
  simpa only [hc] using intrinsicJointBorel_reconstruct relJoins joinLUB γ

/-- Evaluating a Borel test and restricting commute on the original cuts. -/
theorem booleanScalarRestrict_jointBorelApply {ι : Type*} [Countable ι] (z : ι → Scalar)
    (L : (ι → ℝ) → ℝ) (hL : Measurable L) :
    booleanScalarRestrict d (intrinsicJointBorelApply joins joinLUB z L hL) =
      intrinsicJointBorelApply relJoins joinLUB (fun i => booleanScalarRestrict d (z i)) L hL := by
  unfold intrinsicJointBorelApply
  rw [intrinsicJointBorel_restrict d z, relativeEventEvaluation_scalar]

theorem booleanScalarRestrict_div (f g : Scalar) :
    booleanScalarRestrict d (booleanScalarDiv joins joinLUB f g) =
      booleanScalarDiv relJoins joinLUB (booleanScalarRestrict d f) (booleanScalarRestrict d g) := by
  unfold booleanScalarDiv
  rw [booleanScalarRestrict_jointBorelApply]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Restriction commutes with bounded Borel tests of a tuple and its
conditional law. -/
theorem booleanConditionalLaw_restrict {ι : Type*} [Countable ι] (z : ι → Scalar)
    (L : (ι → ℝ) → ℝ) (hL : Measurable L) (M : ℝ≥0) (hM : ∀ x, |L x| ≤ (M : ℝ)) :
    booleanScalarRestrict d (booleanConditionalLaw z μ hμ H hH L hL M hM) =
      booleanConditionalLaw (fun i => booleanScalarRestrict d (z i)) ν hν H₀ hH₀ L hL M hM := by
  let β := intrinsicJointBorel joins joinLUB z
  let f := (coordinateScalar β joinLUB L hL).toRational
  have hb := coordinate_boundedBy_of_pointwise β L hL M hM
  have he : booleanScalarRestrict d f =
      (coordinateScalar (intrinsicJointBorel relJoins joinLUB (fun i => booleanScalarRestrict d (z i)))
        joinLUB L hL).toRational :=
    booleanScalarRestrict_jointBorelApply d z L hL
  unfold booleanConditionalLaw
  exact (booleanConditionalExpectation_restrict d μ hμ H hH hd f M hb).trans
    (conditionalExpectation_eq_of_input_eq ν hν H₀ hH₀ he _ _)

local notation "constS" => booleanScalarConst joins joinLUB

/-- On a constant tuple, the conditional law sends every test to its value
at that tuple. -/
theorem booleanConditionalLaw_eq_const_of_constTuple
    (μ : BooleanSigmaMeasureData C joins) (hμ : μ.mass ⊤ ≠ ∞)
    (H : BooleanSubalgebra C) (hH : IsCountableSupClosed joins H)
    {ι : Type*} [Countable ι] (z : ι → Scalar) (v : ι → ℝ) (hz : ∀ i, z i = constS (v i))
    (L : (ι → ℝ) → ℝ) (hL : Measurable L) (M : ℝ≥0) (hM : ∀ x, |L x| ≤ (M : ℝ)) :
    booleanConditionalLaw z μ hμ H hH L hL M hM = constS (L v) := by
  let β := booleanScalarEvaluation joins joinLUB (constS 0)
  let k (i : ι) (_ : ℝ) := v i
  have hk (i : ι) : Measurable (k i) := measurable_const
  have ht : (fun i => (coordinateScalar β joinLUB (k i) (hk i)).toRational) = z := by
    funext i
    exact (booleanScalarConst_coordinate joins joinLUB β (v i)).symm.trans (hz i).symm
  have he : intrinsicJointBorelApply joins joinLUB z L hL = constS (L v) := by
    rw [← ht, intrinsicJointBorelApply_of_coordinate]
    exact (booleanScalarConst_coordinate joins joinLUB β (L v)).symm
  let γ := intrinsicJointBorel joins joinLUB z
  have hr : (coordinateScalar γ joinLUB (fun _ => L v) measurable_const).toRational = constS (L v) :=
    (booleanScalarConst_coordinate joins joinLUB γ (L v)).symm
  have hexp := conditionalExpectation_eq_of_input_eq μ hμ H hH (he.trans hr.symm)
    (coordinate_boundedBy_of_pointwise γ L hL M hM)
    (coordinate_boundedBy_of_pointwise γ (fun _ => L v) measurable_const M (fun _ => hM v))
  exact hexp.trans (booleanConditionalLaw_const z μ hμ H hH (L v) M (hM v))

end
end NakanoLattices
