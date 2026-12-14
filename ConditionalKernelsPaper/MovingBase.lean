import ConditionalKernelsPaper.WeightedModel
import NakanoLattices.ParameterBands.NormalizedLebesgueProduct

/-! The fixed elementary submodel in the moving-threshold example of §9.
The first factor is the pair (q,x), so the x-coordinate supplies atomlessness
even when the exponent range is a singleton. -/
namespace NakanoLattices.WeightedProduct
open BooleanNakanoSpace ConditionalKernelsNondividing ContinuousLogic
  GurarijBanachLattice MeasureTheory Nakano.ContinuousLogic Set
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000

variable (K : CompactNakanoRange)
local notation "Z" => K.values × unitInterval
def marginal : Measure Z := (MetricImaginaries.BinaryProduct.ρ K).prod volume
instance marginal_probability : IsProbabilityMeasure (marginal K) := by unfold marginal; infer_instance
local notation "η" => marginal K
local notation "ρ" => original K
local notation "β" => canonicalCoordinate ρ
local notation "j" => coordinateModelCountableSup ρ
local notation "lub" => coordinateModelCountableSup_isLUB ρ
local notation "marginalMass" => coordinateModelMeasureData η
local notation "n" => coordinateModelMeasureData ρ
local instance baseEvents : CompleteBooleanAlgebra (MeasureAlgebra η) := coordinateModelBooleanAlgebra η
local instance baseBoolean : BooleanAlgebra (MeasureAlgebra η) := (baseEvents K).toBooleanAlgebra
local instance baseLattice : CompleteLattice (MeasureAlgebra η) := (baseEvents K).toCompleteLattice
local instance prodEvents : CompleteBooleanAlgebra (Events K) := coordinateModelBooleanAlgebra ρ
local instance prodBoolean : BooleanAlgebra (Events K) := (prodEvents K).toBooleanAlgebra
local instance prodLattice : CompleteLattice (Events K) := (prodEvents K).toCompleteLattice
local instance movingIdeal {C : Type} [CompleteBooleanAlgebra C] (s : C) :
    CompleteBooleanAlgebra (Iic s) := principalIdealCompleteBooleanAlgebra s

private def qCoord (z : Z) : Icc K.lower K.upper :=
  ⟨z.1, K.isLeast_lower.2 z.1.2, K.isGreatest_upper.2 z.1.2⟩

abbrev baseExponent := NormalizedLebesgueProduct.exponent η K.enclosingInterval
  (qCoord K) ((measurable_subtype_coe.comp measurable_fst).subtype_mk)
local notation "p₀" => baseExponent K
local notation "p₁" => exponent K
local notation "X" => BooleanNakanoSpace marginalMass p₀
local notation "Y" => LatticeSpace K
private theorem marginal_eq : firstMarginal (original K) = marginal K :=
  (measurePreserving_fst (μ := marginal K) (ν := (volume : Measure unitInterval))).map_eq
local notation "i" => firstCoordinateEventHom ρ η (marginal_eq K)
local notation "hi" => firstCoordinateEventHom_leftOrdContinuous ρ η (marginal_eq K)
local notation "hm" => firstCoordinateEventHom_mass ρ η (marginal_eq K)

private theorem exponent_map : intrinsicScalarMap (i) (hi) (p₀).scalar = (p₁).scalar :=
  firstCoordinateEventHom_scalar ρ η (marginal_eq K) (fun z => (z.1 : ℝ))
    (measurable_subtype_coe.comp measurable_fst)

def qxInclusion : LatticeLinearIsometry X Y :=
  latticeIsometryOfMeasurePreserving (i) (hi) (hm) (exponent_map K)

theorem qx_modular (x : X) : cutModular (qxInclusion K x) = cutModular x :=
  latticeIsometryOfMeasurePreserving_modular _ _ _ _ x

def qxModel : Set Y := range (qxInclusion K)

variable {L : LanguageParameters} (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
local notation "B" => originalBallStructure (m := marginalMass) (p := p₀) L hK
local notation "N" => originalBallStructure (m := n) (p := p₁) L hK

theorem marginal_models : (atomlessCompactRangeTheory L K).Models (B).toPrestructure := by
  have hπ : MeasurePreserving (Prod.snd : Z → unitInterval) (marginal K) volume :=
    measurePreserving_snd
  have ha := isAtomlessMeasure_of_measurePreserving hπ isAtomlessMeasure_unitInterval_volume
  have hb : (⊥ : MeasureAlgebra η) =
      @Bot.bot _ (MeasureAlgebra.instBooleanAlgebra η).toBot :=
    (canonicalCoordinate η).map_empty.symm.trans (MeasureAlgebra.ofSet_empty _)
  refine paper_boolean_model (p := p₀) (μ := marginalMass) hK K rfl ?_ ?_ ?_ ?_
  · let q : Z → ℝ := fun z => z.1
    have hq : Measurable q := measurable_subtype_coe.comp measurable_fst
    change (booleanScalarEvaluation (coordinateModelCountableSup η) (coordinateModelCountableSup_isLUB η)
      (coordinateScalar (canonicalCoordinate η) (coordinateModelCountableSup_isLUB η) q hq).toRational).value
      K.values K.compact.measurableSet = ⊤
    rw [booleanScalarEvaluation_coordinate]
    have he : q ⁻¹' K.values = univ := eq_univ_of_forall fun z => z.1.2
    change (canonicalCoordinate η).value (q ⁻¹' K.values) (hq K.compact.measurableSet) = ⊤
    simpa only [he] using (canonicalCoordinate η).map_univ
  · intro z hz
    refine ⟨hz, fun ε hε hzero => (exponent_range K hz).2 ε hε ?_⟩
    rw [← exponent_map, intrinsicScalarMap_booleanValue _ _ (coordinateModelCountableSup_isLUB η) lub, hzero]
    exact (i).map_bot'
  · exact fun b h => ⟨b, le_rfl, h, (MeasureAlgebra.mass_ne_top (marginal K) b).lt_top⟩
  · intro b h
    rw [hb] at h ⊢
    exact measureAlgebra_exists_between ha b h

/-- The modular-preserving inclusion of the (q,x)-model is elementary. -/
def qxElementary : ElementaryEmbedding (B).toPrestructure (N).toPrestructure :=
  let f := modularBallEmbedding (cutModular (m := marginalMass) (p := p₀)) (cutModular (m := n) (p := p₁))
    (cutModular_toReal_le_modularBound L hK) (cutModular_toReal_le_modularBound L hK)
    (abs_cutModular_toReal_sub_le_on_ball L hK) (abs_cutModular_toReal_sub_le_on_ball L hK)
    (qxInclusion K) (qx_modular K)
  ⟨f, atomlessCompact_embedding_isElementary (marginal_models K hK) (models K hK) f⟩

theorem qx_elementary_range (r : BallRadius) :
    range (qxElementary K hK r) = ballParametersOfVectors (qxModel K) r := by
  apply Set.ext
  intro y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.1, rfl⟩
  · rintro ⟨x,hx⟩
    exact ⟨⟨x, by rw [← (qxInclusion K).norm_map x, hx]; exact y.2⟩, Subtype.ext hx⟩

/-- Membership means exactly that there is a representative independent of y. -/
theorem mem_qxModel (x : Y) : x ∈ qxModel K ↔
    ∃ (g : Z → ℝ) (hg : Measurable g), x.scalar =
      (coordinateModelScalar ρ (g ∘ Prod.fst) (hg.comp measurable_fst)).toRational := by
  constructor
  · rintro ⟨u,rfl⟩
    obtain ⟨g,hg,he⟩ := exists_coordinateModelScalar_toRational_eq η u.scalar
    refine ⟨g,hg,?_⟩
    rw [qxInclusion, latticeIsometryOfMeasurePreserving_scalar, ← he, firstCoordinateEventHom_scalar]
  · rintro ⟨g,hg,he⟩
    let f := (coordinateModelScalar η g hg).toRational
    have hx : intrinsicScalarMap (i) (hi) f = x.scalar :=
      (firstCoordinateEventHom_scalar ρ η (marginal_eq K) g hg).trans he.symm
    have hfin := intrinsicScalarMap_booleanNakanoModular _ _ (coordinateModelCountableSup_isLUB η) lub (i) (hi) (marginalMass) (n) (hm) f (p₀).scalar
    rw [hx, exponent_map] at hfin
    exact ⟨⟨f,hfin.symm.trans_lt x.finite_modular⟩, BooleanNakanoSpace.ext hx⟩

local notation "γ" => (coordinates K).γ
local notation "H" => supportRatioAlgebra (qxModel K) (a K)
local notation "supp" => booleanScalarSupport j lub (a K).scalar

private def baseAnchor (z : Z) : ℝ := (2 * (z.2 : ℝ)) ^ ((z.1 : ℝ)⁻¹)
private theorem baseAnchor_measurable : Measurable (baseAnchor K) := by unfold baseAnchor; fun_prop

theorem anchor_mem_qx : a K ∈ qxModel K :=
  (mem_qxModel K _).mpr ⟨baseAnchor K, baseAnchor_measurable K, rfl⟩

private theorem cylinder_component {D : Set Z} (hD : MeasurableSet D) :
    eventProjection ((γ).value (Prod.fst ⁻¹' D) (measurable_fst hD)).1 (a K) ∈ qxModel K := by
  apply (mem_qxModel K _).mpr
  refine ⟨D.indicator (baseAnchor K), (baseAnchor_measurable K).indicator hD, ?_⟩
  change (eventProjection (supp ⊓ (β).value (Prod.fst ⁻¹' D) (measurable_fst hD)) (a K)).scalar = _
  rw [anchor_full_support, top_inf_eq, scalar_eventProjection]
  change booleanScalarOnEvent (hcSup := lub) _ (coordinateModelScalar ρ (anchor K)
    (measurable_anchor K)).toRational = _
  exact booleanScalarOnEvent_coordinate (hcSup := lub) (β) _ (measurable_fst hD) (anchor K)
    (measurable_anchor K)

/-- The conditioning events on the weighted support are exactly the
cylinders over the first two coordinates. -/
theorem qx_conditioning : H = qxAlgebra γ := by
  apply le_antisymm
  · have hq := (coordinates K).singleton_algebra.le.trans (q_le_qx _)
    apply booleanSigmaClosure_le (coordinateEventAlgebra_countableSupClosed _)
    rintro _ (⟨r,rfl⟩ | ⟨x,hx,r,rfl⟩)
    · exact hq (subset_booleanSigmaClosure (Or.inl (mem_range_self r)))
    obtain ⟨g,hg,he⟩ := (mem_qxModel K x).mp hx
    rw [supportRatio_coordinate (a K) (β) (anchor K) (g ∘ Prod.fst)
      (measurable_anchor K) (hg.comp measurable_fst) x rfl he.symm]
    exact ⟨(fun z => g z / baseAnchor K z) ⁻¹' Ioi (r : ℝ),
      (hg.div (baseAnchor_measurable K)) measurableSet_Ioi, rfl⟩
  · rintro _ ⟨D,hD,rfl⟩
    let b := (γ).value (Prod.fst ⁻¹' D) (measurable_fst hD)
    have hc : (supportRatio (a K) (eventProjection b.1 (a K))).cut 0 ∈ H :=
      subset_booleanSigmaClosure (Or.inr ⟨_, cylinder_component K hD, 0, rfl⟩)
    rw [supportRatio_anchorComponent, booleanScalarIndicator_cut] at hc
    simpa using hc

end
end NakanoLattices.WeightedProduct
