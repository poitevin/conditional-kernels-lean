import ConditionalKernelsPaper.WeightedCoordinates
import ConditionalKernelsPaper.Model
import NakanoLattices.MeasureAlgebras.CoordinateNakanoSeparability

/-! Realize the coordinates of the weighted example in the product model
and in a saturated elementary extension, as in §5. -/
namespace NakanoLattices.WeightedProduct

open ConditionalKernelsNondividing MeasureTheory Set BooleanNakanoSpace
  ContinuousLogic GurarijBanachLattice Nakano.ContinuousLogic
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000

variable (K : CompactNakanoRange)
abbrev Events := MeasureAlgebra (original K)
local instance completeEvents : CompleteBooleanAlgebra (Events K) := coordinateModelBooleanAlgebra (original K)
local instance booleanEvents : BooleanAlgebra (Events K) := (completeEvents K).toBooleanAlgebra
local instance latticeEvents : Lattice (Events K) := (booleanEvents K).toLattice
local notation "β" => canonicalCoordinate (original K)
local notation "j" => coordinateModelCountableSup (original K)
local notation "lub" => coordinateModelCountableSup_isLUB (original K)
local notation "mass" => coordinateModelMeasureData (original K)
local notation "p₀" => (coordinateScalar (β) lub (exponentValue K) (measurable_exponentValue K)).toRational
local notation "f₀" => (coordinateScalar (β) lub (anchor K) (measurable_anchor K)).toRational
local notation "eval" => booleanScalarEvaluation j lub

private theorem full_of_contains {U : Set ℝ} (hU : MeasurableSet U) (h : K.values ⊆ U) :
    (eval p₀).value U hU = ⊤ := by
  rw [booleanScalarEvaluation_coordinate]
  change (β).value (exponentValue K ⁻¹' U) (measurable_exponentValue K hU) = ⊤
  have he : exponentValue K ⁻¹' U = univ := eq_univ_of_forall fun z => h z.1.1.2
  rw [← (β).map_univ]; congr 1

def exponent : BooleanNakanoExponent j lub where
  scalar := p₀
  lower := K.lower
  upper := K.upper
  one_le_lower := K.one_le K.isLeast_lower.1
  lower_le_upper := K.isGreatest_upper.2 K.isLeast_lower.1
  full := full_of_contains K measurableSet_Icc fun _ hx =>
    ⟨K.isLeast_lower.2 hx, K.isGreatest_upper.2 hx⟩

theorem exponent_full : (eval (exponent K).scalar).value K.values K.compact.measurableSet = ⊤ :=
  full_of_contains K _ Subset.rfl

theorem exponent_range : K.values ⊆ sigmaBooleanEssentialRange (eval (exponent K).scalar) K.values := by
  have hcoe : MeasurePreserving (Subtype.val : K.values → ℝ) (MetricImaginaries.BinaryProduct.ρ K)
      ((MetricImaginaries.BinaryProduct.ρ K).map Subtype.val) := ⟨measurable_subtype_coe, rfl⟩
  have hπ : MeasurePreserving (exponentValue K) (original K)
      ((MetricImaginaries.BinaryProduct.ρ K).map Subtype.val) :=
    hcoe.comp (measurePreserving_fst.comp measurePreserving_fst)
  intro x hx
  refine ⟨hx, fun ε hε hz => ?_⟩
  change (eval p₀).value (Metric.ball x ε) measurableSet_ball = ⊥ at hz
  rw [booleanScalarEvaluation_coordinate] at hz
  have h := ((mass).mass_eq_zero_iff _).mpr hz
  change MeasureAlgebra.mass (original K) (MeasureAlgebra.ofSet (original K)
    (exponentValue K ⁻¹' Metric.ball x ε) (measurable_exponentValue K measurableSet_ball)) = 0 at h
  rw [MeasureAlgebra.mass_ofSet, hπ.measure_preimage measurableSet_ball.nullMeasurableSet,
    Measure.map_apply measurable_subtype_coe measurableSet_ball] at h
  exact (MetricImaginaries.BinaryProduct.positive_open K
    (Metric.isOpen_ball.preimage continuous_subtype_val) ⟨⟨x,hx⟩,Metric.mem_ball_self hε⟩).ne' h

abbrev LatticeSpace := BooleanNakanoSpace mass (exponent K)

theorem anchor_modular : booleanNakanoModular j lub mass f₀ p₀ = 1 := by
  rw [booleanNakanoModular_coordinate, canonicalCoordinate_distribution]
  have h := congrArg (fun ρ : Measure (Space K) => ρ univ) (change_of_weight K)
  rw [show (fun ρ : Measure (Space K) => ρ univ) (weighted K) = 1 from measure_univ] at h
  simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using h

def a : LatticeSpace K := ⟨f₀, (anchor_modular K).trans_lt ENNReal.one_lt_top⟩

theorem a_nonneg : 0 ≤ a K := by
  apply scalar_le_iff.mp
  rw [scalar_zero, booleanScalarConst_coordinate j lub (β)]
  exact coordinateScalar_le_of_le j lub (β) _ _ _ (measurable_anchor K) (anchor_nonneg K)

def coordinates : Coordinates K (a K) (exponent_full K) :=
  coordinatesOfProduct (a K) (exponent_full K) (β) (canonicalCoordinate_distribution _) rfl rfl

/-- Only the null face x=0 is lost on passing to the support. -/
theorem anchor_full_support : booleanScalarSupport j lub (a K).scalar = ⊤ := by
  have hπ : MeasurePreserving (fun z : Space K => z.1.2) (original K) volume :=
    measurePreserving_snd.comp measurePreserving_fst
  have hx : ∀ᵐ z ∂original K, z.1.2 ≠ 0 := by
    rw [ae_iff]
    have h := hπ.measure_preimage (measurableSet_singleton (0 : unitInterval)).nullMeasurableSet
    simpa using h
  change booleanScalarSupport j lub f₀ = ⊤
  rw [booleanScalarSupport_coordinate, ← (β).map_univ]
  apply (MeasureAlgebra.ofSet_eq_iff (original K)
    (measurable_anchor K (measurableSet_singleton (0:ℝ)).compl) MeasurableSet.univ).mpr
  filter_upwards [hx] with z hz
  have hp : 0 < (z.1.2 : ℝ) := lt_of_le_of_ne z.1.2.2.1 (fun he => hz (Subtype.ext he.symm))
  have ha : 0 < anchor K z := Real.rpow_pos_of_pos (by positivity) _
  exact propext (iff_of_true ha.ne' (mem_univ z))

/-- The mass-at-one test for any component on this support recovers the
original event, with no change of the numerator outside the support. -/
theorem ratio_event (b : Events K) :
    ((supportRatio (a K) (eventProjection b (a K))).cut 0).1 = b := by
  letI (s : Events K) : CompleteBooleanAlgebra (Iic s) := principalIdealCompleteBooleanAlgebra s
  let c : Iic (booleanScalarSupport j lub (a K).scalar) :=
    ⟨b, show b ≤ _ from (anchor_full_support K).symm ▸ (le_top : b ≤ ⊤)⟩
  have he := supportRatio_anchorComponent (a K) c
  change ((supportRatio (a K) (eventProjection c.1 (a K))).cut 0).1 = c.1
  rw [he, booleanScalarIndicator_cut]
  norm_num

private theorem finite_mass : (mass).mass ⊤ ≠ ∞ := MeasureAlgebra.mass_ne_top (original K) _

local notation "Pr" => booleanEventProbability mass (finite_mass K) (qAlgebra (β))
  (coordinateEventAlgebra_countableSupClosed _)

/-- With the original product probability, conditioning on q gives
different masses on the active region. -/
theorem ordinary_probabilities (c : ℝ) (hc : c < K.upper) :
    let d := region (β) c
    let u := d ⊓ xEvent (β) xHalf
    let v := d ⊓ yEvent (β) yHalf
    Pr u = bernoulliMass d (1 / Real.sqrt 2) ∧
    Pr v = bernoulliMass d (1/2) ∧ Pr u ≠ Pr v := by
  intro d u v
  have hβ := canonicalCoordinate_distribution (original K)
  have hd : d ∈ qAlgebra (β) := region_mem _ _
  have hx : Pr (xEvent (β) xHalf) = booleanScalarConst j lub (xHalf : ℝ) := by
    apply paper_constant_probability _ _ _ _ _ xHalf.2.1 xHalf.2.2
    intro z hz
    rw [← unitInterval.volume_Iic]
    exact x_factor _ (K := K) (ξ := volume) hβ xHalf z hz
  have hy : Pr (yEvent (β) yHalf) = booleanScalarConst j lub (yHalf : ℝ) :=
    paper_constant_probability _ _ _ _ _ yHalf.2.1 yHalf.2.2
      (fun z hz => y_factor _ (K := K) (ξ := volume) hβ yHalf z (q_le_qx _ hz))
  have hu : Pr u = bernoulliMass d (xHalf : ℝ) := by
    unfold u bernoulliMass
    rw [booleanEventProbability_inf_of_mem _ _ _ _ _ _ hd, hx]
  have hv : Pr v = bernoulliMass d (yHalf : ℝ) := by
    unfold v bernoulliMass
    rw [booleanEventProbability_inf_of_mem _ _ _ _ _ _ hd, hy]
  refine ⟨hu, hv, fun he => ?_⟩
  have hne : d ≠ ⊥ := region_ne_bot _ (ξ := volume) hβ c hc
  exact paper_weighted_threshold.2.2.ne
    (bernoulliMass_injective hne yHalf.2.1 xHalf.2.1 (hv.symm.trans (he.symm.trans hu)))

variable {L : LanguageParameters} (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
local notation "M" => originalBallStructure (m := mass) (p := exponent K) L hK

theorem models : (atomlessCompactRangeTheory L K).Models (M).toPrestructure := by
  have hπ : MeasurePreserving (Prod.snd : Space K → unitInterval) (original K) volume :=
    measurePreserving_snd
  have hμ := isAtomlessMeasure_of_measurePreserving hπ isAtomlessMeasure_unitInterval_volume
  have hbot : (⊥ : Events K) = @Bot.bot _ (MeasureAlgebra.instBooleanAlgebra (original K)).toBot :=
    (β).map_empty.symm.trans (MeasureAlgebra.ofSet_empty _)
  refine paper_boolean_model (p := exponent K) (μ := mass) hK K rfl (exponent_full K) (exponent_range K) ?_ ?_
  · exact fun b hb => ⟨b, le_rfl, hb, (MeasureAlgebra.mass_ne_top (original K) b).lt_top⟩
  · intro b hb
    rw [hbot] at hb ⊢
    exact measureAlgebra_exists_between hμ b hb

theorem separable : TopologicalSpace.SeparableSpace (LatticeSpace K) :=
  (⟨exponent K, exponentValue K, measurable_exponentValue K, rfl, fun z =>
    ⟨K.isLeast_lower.2 z.1.1.2, K.isGreatest_upper.2 z.1.1.2⟩⟩ :
    FiniteCoordinateExponent (original K)).cutSpace_separable

theorem exists_embedding {N : Structure.{0,0,0,0} (nakanoSignature L)}
    [∀ r, CompleteSpace (N.Carrier r)] {κ : Cardinal.{0}}
    (hN : (atomlessCompactRangeTheory L K).Models N.toPrestructure)
    (hsat : IsSaturated N.toPrestructure κ) (hκ : Cardinal.aleph0 < κ) :
    Nonempty (ElementaryEmbedding (M).toPrestructure N.toPrestructure) :=
  separable_model_embedding hK (models K hK) (separable K) hN hsat hκ

include hK in
/-- A normalized positive anchor with the product coordinates exists in the
saturated model. Its coordinates come from the elementary embedding above. -/
theorem exists_coordinates {C : Type} [CompleteBooleanAlgebra C]
    {ν : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
    {q : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}
    (hq : (2 : ℝ≥0∞) ^ q.upper ≤ L.k₀)
    (hN : (atomlessCompactRangeTheory L K).Models
      (originalBallStructure (m := ν) L hq).toPrestructure)
    (hfull : (booleanScalarEvaluation (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup) q.scalar).value
      K.values K.compact.measurableSet = ⊤)
    {κ : Cardinal.{0}} (hsat : IsSaturated (originalBallStructure (m := ν) L hq).toPrestructure κ)
    (hκ : Cardinal.aleph0 < κ) :
    ∃ b : ClosedBall (BooleanNakanoSpace ν q) 1, 0 ≤ b.1 ∧ cutModular b.1 = 1 ∧
      Nonempty (Coordinates K b.1 hfull) := by
  letI (r : BallRadius) : CompleteSpace ((originalBallStructure (m := ν) L hq).Carrier r) := by
    change CompleteSpace (ClosedBall (BooleanNakanoSpace ν q) r)
    exact (isClosed_le continuous_norm continuous_const).completeSpace_coe
  obtain ⟨e⟩ := exists_embedding K hK (N := originalBallStructure (m := ν) L hq) hN hsat hκ
  let J := originalIsometry e
  have hJ : ∀ x, cutModular (J x) = cutModular x :=
    modular_latticeIsometryOfModularBallEmbedding _ _ _ _ _ _ _
      (fun y => y.finite_modular.ne) (fun y => y.finite_modular.ne)
  have hm : cutModular (J (a K)) = 1 := (hJ _).trans (anchor_modular K)
  have hb := (norm_le_one_iff_modular_le_one (J (a K))).mpr hm.le
  refine ⟨⟨J (a K), by simpa using hb⟩, ?_, hm, ⟨(coordinates K).map J (a_nonneg K) hJ hfull⟩⟩
  exact J.map_zero.symm.le.trans (J.toLatticeLinearMap.monotone (a_nonneg K))

end
end NakanoLattices.WeightedProduct
