import NakanoLattices.ParameterBands.RelativeProductAssembly
import NakanoLattices.ParameterBands.SupportTransport

/-! The induced event embeddings of the assembled relative-product model. -/

namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing GurarijBanachLattice MeasureTheory RelativeGridCompletion Set

open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

universe u

variable {C : Type u} [CompleteBooleanAlgebra C]
  {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}
  (a : BooleanNakanoSpace μ p)

local notation "joins" => fun f : ℕ → _ => ⨆ n, f n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "χ" => booleanScalarIndicator joins joinLUB
local notation "σ" => booleanScalarSupport joins joinLUB
local notation "e" => σ a.scalar
local notation "X" => BooleanNakanoSpace μ p
local notation "m" => conditionalScaleSupportMeasure a
local notation "hm" => conditionalScaleSupportMeasure_finite a
local instance relativeProductComponentsIdeal {E : Type*} [CompleteBooleanAlgebra E] (d : E) :
    CompleteBooleanAlgebra (Iic d) := principalIdealCompleteBooleanAlgebra d

set_option maxHeartbeats 1000000 in
/-- An anchor component has the indicator of its event as its ratio. -/
theorem supportRatio_anchorComponent (b : Iic e) :
    supportRatio a (eventProjection b.1 a) = χ b := by
  let f : Fin 2 → IntrinsicRationalScalar C ⊥ ⊤ := ![a.scalar, χ b.1]
  let β := intrinsicJointBorel joins joinLUB f
  let γ := supportEvaluation a β
  let A : (Fin 2 → ℝ) → ℝ := Function.eval 0
  let F : (Fin 2 → ℝ) → ℝ := Function.eval 1
  have hA : Measurable A := measurable_pi_apply 0
  have hF : Measurable F := measurable_pi_apply 1
  have eA : (coordinateScalar β joinLUB A hA).toRational = a.scalar := jointCoordinate_eq f 0
  have eF : (coordinateScalar β joinLUB F hF).toRational = χ b.1 := jointCoordinate_eq f 1
  let E := F ⁻¹' Ioi (0 : ℝ)
  have hE : MeasurableSet E := hF measurableSet_Ioi
  have eE : β.value E hE = b.1 := by
    have h := congrArg (fun f : IntrinsicRationalScalar C ⊥ ⊤ => f.cut 0) eF
    change β.value (F ⁻¹' Ioi ((0 : ℚ) : ℝ)) (hF measurableSet_Ioi) = (χ b.1).cut 0 at h
    simpa only [Rat.cast_zero, booleanScalarIndicator_cut,
      if_neg (lt_irrefl (0 : ℚ)), if_pos (by norm_num : (0 : ℚ) < 1)] using h
  have eg : (coordinateScalar β joinLUB (E.indicator A) (hA.indicator hE)).toRational =
      (eventProjection b.1 a).scalar := by
    rw [scalar_eventProjection, ← eE, ← eA, booleanScalarOnEvent_coordinate]
  let D := {z | A z ≠ 0}
  have hD : MeasurableSet D := hA (measurableSet_singleton (0 : ℝ)).compl
  have eD : γ.value D hD = ⊤ := by
    apply Subtype.ext
    change e ⊓ β.value D hD = e
    rw [← booleanScalarSupport_coordinate joins joinLUB β A hA]
    change e ⊓ σ (coordinateScalar β joinLUB A hA).toRational = e
    rw [eA, inf_idem]
  have hγ : γ.value E hE = b := by
    apply Subtype.ext
    change e ⊓ β.value E hE = b.1
    rw [eE, inf_eq_right.mpr b.2]
  have hratio : (fun z => E.indicator A z / A z) =ᵐ[coordinateEventDistribution γ m ⊤]
      E.indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [ae_mem_coordinateEventDistribution γ m hD eD.ge] with z hz
    by_cases he : z ∈ E
    · rw [indicator_of_mem he, indicator_of_mem he, div_self hz]
    · simp [he]
  rw [supportRatio_coordinate a β A _ hA (hA.indicator hE) _ eA eg]
  have hi := booleanScalarOnEvent_coordinate (hcSup := joinLUB) γ E hE
    (fun _ => (1 : ℝ)) measurable_const
  have hc : (coordinateScalar γ joinLUB (fun _ => (1 : ℝ)) measurable_const).toRational =
      booleanScalarConst joins joinLUB 1 :=
    (booleanScalarConst_coordinate joins joinLUB γ 1).symm
  change booleanScalarOnEvent (hcSup := joinLUB) (γ.value E hE)
    (coordinateScalar γ joinLUB (fun _ => (1 : ℝ)) measurable_const).toRational =
      (coordinateScalar γ joinLUB (E.indicator (fun _ => (1 : ℝ)))
        (measurable_const.indicator hE)).toRational at hi
  rw [hγ, hc] at hi
  have hmask : booleanScalarOnEvent (hcSup := joinLUB) b (booleanScalarConst joins joinLUB 1) = χ b := by
    apply IntrinsicRationalScalar.ext
    intro r
    rw [booleanScalarOnEvent_cut, booleanScalarConst_cut, booleanScalarIndicator_cut]
    by_cases hr : r < 0
    · have hr' : (r : ℝ) < 1 := (Rat.cast_lt_zero.mpr hr).trans zero_lt_one
      simp [hr, hr']
    · have hcast : (r : ℝ) < 1 ↔ r < 1 := by exact_mod_cast (Iff.rfl : r < 1 ↔ r < 1)
      by_cases hr' : r < 1 <;> simp [hr, hr', hcast]
  rw [← hmask, hi]
  exact le_antisymm
    (coordinateScalar_le_of_ae m γ _ _ hratio.le)
    (coordinateScalar_le_of_ae m γ _ _ hratio.symm.le)

variable (H : BooleanSubalgebra (Iic (booleanScalarSupport (fun f : ℕ → C => ⨆ n, f n)
    (fun _ => isLUB_iSup) a.scalar)))
  (hH : IsCountableSupClosed (fun f => ⨆ n : ℕ, f n) H)

local notation "P" => RelativeGridCompletion m hm H hH
local notation "D" => relativeProductSummand a H hH
local notation "B" => (∀ i : Bool, D i)
local notation "χJ" => booleanScalarIndicator
  (booleanProductSup (fun i : Bool => fun f : ℕ → D i => ⨆ n, f n))
  (isLUB_booleanProductSup (fun _ _ => isLUB_iSup))

/-- Regard an event of the weighted-support product as an event in the first summand. -/
def relativeProductFirstEvent (b : P) : B
  | false => b
  | true => ⊥

/-- The assembled map takes each original anchor component to the indicator
of the corresponding copied event in the relative-product summand. -/
theorem relativeProductVector_component
    (hP : ∀ r : ℚ, (conditionalScaleSupportExponent a).cut r ∈ H) (k : Bool) (b : Iic e) :
    (relativeProductVector a H hH hP k (eventProjection b.1 a)).scalar =
      χJ (relativeProductFirstEvent a H hH (supportProductEventCopy a H hH k b)) := by
  have hz : restrictVector eᶜ (eventProjection b.1 a) = 0 := by
    apply restrictVector_eq_zero_of_inf_support
    rw [support_eventProjection, inf_eq_left.mpr b.2]
    exact le_bot_iff.mp ((inf_le_inf_left _ b.2).trans_eq compl_inf_eq_bot)
  apply IntrinsicRationalScalar.ext
  intro r
  rw [booleanScalarIndicator_cut]
  funext i
  cases i
  · change (supportProductRatioVector a H hH hP k (eventProjection b.1 a)).scalar.cut r = _
    change (supportProductScalarCopy a H hH k (supportRatio a (eventProjection b.1 a))).cut r = _
    rw [supportRatio_anchorComponent, supportProductScalarCopy, intrinsicScalarMap_cut,
      booleanScalarIndicator_cut]
    split_ifs <;> simp [relativeProductFirstEvent] <;> rfl
  · change (restrictVector eᶜ (eventProjection b.1 a)).scalar.cut r = _
    rw [hz, scalar_zero, booleanScalarConst_cut]
    split_ifs <;> simp_all [relativeProductFirstEvent, Rat.cast_lt_zero] <;> rfl

/-- The common anchor is the indicator of the whole first summand. -/
theorem relativeProductVector_anchor_scalar
    (hP : ∀ r : ℚ, (conditionalScaleSupportExponent a).cut r ∈ H) (k : Bool) :
    (relativeProductVector a H hH hP k a).scalar = χJ (relativeProductFirstEvent a H hH ⊤) := by
  have h := relativeProductVector_component a H hH hP k (⊤ : Iic e)
  have hproj : eventProjection e a = a := (eventProjection_eq_self_iff _ _).mpr le_rfl
  change (relativeProductVector a H hH hP k (eventProjection e a)).scalar =
    χJ (relativeProductFirstEvent a H hH (supportProductEventCopy a H hH k ⊤)) at h
  rwa [hproj, map_top] at h

local notation "productJoins" => booleanProductSup (fun i : Bool => fun f : ℕ → D i => ⨆ n, f n)
local notation "productJoinLUB" => isLUB_booleanProductSup (fun _ _ => isLUB_iSup)
local notation "mass" => relativeProductModelMeasure a H hH
local notation "exponent" => relativeProductModelExponent a H hH

/-- Projection of the common anchor onto a first-summand event is its indicator. -/
theorem projection_relativeProductAnchor_scalar
    (hP : ∀ r : ℚ, (conditionalScaleSupportExponent a).cut r ∈ H)
    (k : Bool) (z : P) :
    (eventProjection (relativeProductFirstEvent a H hH z)
      (relativeProductVector a H hH hP k a)).scalar = χJ (relativeProductFirstEvent a H hH z) := by
  have hz : relativeProductFirstEvent a H hH z ≤ relativeProductFirstEvent a H hH ⊤ := by
    intro i
    cases i
    · exact le_top
    · exact le_rfl
  rw [scalar_eventProjection, relativeProductVector_anchor_scalar]
  apply IntrinsicRationalScalar.ext
  intro r
  rw [booleanScalarOnEvent_cut, booleanScalarIndicator_cut, booleanScalarIndicator_cut]
  by_cases hr : r < 0
  · simp only [hr, if_true, inf_top_eq, sup_compl_eq_top]
  · by_cases hr' : r < 1
    · simp only [hr, hr', if_false, if_true, sup_bot_eq, inf_eq_left.mpr hz]
    · simp only [hr, hr', if_false, inf_bot_eq, sup_bot_eq]

/-- The Chapter 6 event embedding is the map induced by the assembled
lattice embedding, as witnessed by its action on each anchor component. -/
theorem relativeProductEmbedding_supportEvent
    (hP : ∀ r : ℚ, (conditionalScaleSupportExponent a).cut r ∈ H)
    (ha : 0 ≤ a) (k : Bool) (b : Iic e) :
    relativeProductEmbedding a H hH hP ha k (eventProjection b.1 a) =
      eventProjection (relativeProductFirstEvent a H hH (supportProductEventCopy a H hH k b))
        (relativeProductEmbedding a H hH hP ha k a) := by
  apply ext
  exact (relativeProductVector_component a H hH hP k b).trans
    (projection_relativeProductAnchor_scalar a H hH hP k (supportProductEventCopy a H hH k b)).symm

/-- The weight of the common image of the anchor is the Chapter 6 product
measure on every event in the first summand. -/
theorem relativeProductAnchor_weight
    (hP : ∀ r : ℚ, (conditionalScaleSupportExponent a).cut r ∈ H)
    (k : Bool) (z : P) :
    booleanWeightedEventMass productJoins productJoinLUB mass
      (booleanNakanoPower productJoins productJoinLUB (relativeProductVector a H hH hP k a).scalar
        (exponent).scalar) (relativeProductFirstEvent a H hH z) =
      (sigmaMeasure m hm H hH).mass z := by
  rw [← modular_eventProjection, cutModular, projection_relativeProductAnchor_scalar,
    booleanNakanoModular_indicator]
  change (∑' i, (relativeProductSummandMeasure a H hH i).mass (relativeProductFirstEvent a H hH z i)) =
    (sigmaMeasure m hm H hH).mass z
  rw [tsum_fintype, Fintype.sum_bool]
  change (BooleanMeasureAction.relativeMeasure μ eᶜ).mass ⊥ + (sigmaMeasure m hm H hH).mass z = _
  rw [((BooleanMeasureAction.relativeMeasure μ eᶜ).mass_eq_zero_iff ⊥).mpr rfl, zero_add]

end
end NakanoLattices.BooleanNakanoSpace
