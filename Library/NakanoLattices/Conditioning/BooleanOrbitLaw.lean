import NakanoLattices.Conditioning.BooleanHaarAverage
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Prod

/-! Orbit measures of equivariant Borel coordinates on the original Boolean algebra. -/

namespace NakanoLattices.BooleanMeasureAction

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

set_option autoImplicit false

variable {C G X : Type*} [CompleteBooleanAlgebra C] [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace X] [MulAction G X] [MeasurableSMul G X]

local notation "joinSeq" => fun a : ℕ → C => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "ρ" => compactGroupHaar G
local notation "fixed[" a "]" => booleanFixedAlgebra (BooleanMeasureAction.event a)
local notation "eval[" β "," f "," hf "]" => IntrinsicRealScalar.toRational (coordinateScalar β joinLUB f hf)

private theorem compactGroupHaar_unique [T2Space G] (μ : Measure G)
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] : μ = ρ := by
  letI : Measure.IsHaarMeasure ρ := by unfold compactGroupHaar; infer_instance
  have he := Measure.isMulInvariant_eq_smul_of_compactSpace μ ρ
  have h₁ : ((Measure.haarScalarFactor μ ρ : ℝ≥0) : ℝ≥0∞) = 1 := by
    have hu := congrArg (fun ν : Measure G => ν univ) he
    simpa only [Measure.coe_nnreal_smul_apply, measure_univ, mul_one]
      using hu.symm
  ext s hs
  rw [he, Measure.coe_nnreal_smul_apply, h₁, one_mul]

instance compactGroupHaar_isMulRightInvariant [T2Space G] : Measure.IsMulRightInvariant ρ where
  map_mul_right_eq_self g := by
    let μ := Measure.map (· * g) ρ
    letI : IsProbabilityMeasure μ :=
      ⟨by simp [μ, Measure.map_apply (measurable_mul_const g) MeasurableSet.univ]⟩
    letI : μ.IsMulLeftInvariant := isMulLeftInvariant_map_mul_right g
    exact compactGroupHaar_unique μ

/-- Equivariance on original Boolean Borel values. -/
def CoordinateEquivariant {m : BooleanSigmaMeasureData C joinSeq}
    (act : BooleanMeasureAction G C m) (β : SigmaBooleanEvaluation X C joinSeq) : Prop :=
  ∀ (g : G) (D : Set X) (hD : MeasurableSet D),
    act.event g (β.value D hD) =
      β.value ((fun x : X => g⁻¹ • x) ⁻¹' D) (measurable_const_smul _ hD)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
/-- Equivariance transports every rational cut of a real Borel test. -/
theorem coordinateEquivariant_test {m : BooleanSigmaMeasureData C joinSeq}
    (act : BooleanMeasureAction G C m) (β : SigmaBooleanEvaluation X C joinSeq)
    (he : act.CoordinateEquivariant β) (g : G) (f : X → ℝ) (hf : Measurable f) :
    intrinsicScalarOrderIsoOfBooleanIso (act.event g) eval[β,f,hf] =
      eval[β,(fun x => f (g⁻¹ • x)),(hf.comp (measurable_const_smul g⁻¹))] := by
  apply IntrinsicRationalScalar.ext
  intro q
  simp only [intrinsicScalarOrderIsoOfBooleanIso_cut, IntrinsicRealScalar.toRational,
    coordinateScalar_cut]
  exact he g _ (hf measurableSet_Ioi)

/-- The law of the orbit of a point under normalized Haar measure. -/
def orbitMeasure (x : X) : Measure X := Measure.map (fun g : G => g • x) ρ

instance orbitMeasure_isProbabilityMeasure (x : X) :
    IsProbabilityMeasure (orbitMeasure (G := G) x) :=
  ⟨by rw [orbitMeasure, Measure.map_apply (measurable_smul_const x) MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

theorem orbitMeasure_smul [T2Space G] (g : G) (x : X) :
    orbitMeasure (G := G) (g • x) = orbitMeasure (G := G) x := by
  unfold orbitMeasure
  conv_rhs => rw [← map_mul_right_eq_self ρ g,
    Measure.map_map (measurable_smul_const x) (measurable_mul_const g)]
  simp only [Function.comp_def, mul_smul]

/-- The orbit average of a Borel test, as a function on the value space. -/
def orbitAverage (f : X → ℝ) (x : X) : ℝ := ∫ g : G, f (g • x) ∂ρ

theorem orbitAverage_eq_integral (f : X → ℝ) (hf : Measurable f) (x : X) :
    orbitAverage (G := G) f x = ∫ y, f y ∂orbitMeasure (G := G) x := by
  symm
  exact integral_map (measurable_smul_const x).aemeasurable hf.aestronglyMeasurable

omit [MeasurableSMul G X] in
theorem measurable_orbitAverage [MeasurableSMul₂ G X] (f : X → ℝ) (hf : Measurable f) :
    Measurable (orbitAverage (G := G) f) := by
  have h : Measurable (fun p : X × G => f (p.2 • p.1)) :=
    hf.comp (measurable_snd.smul measurable_fst)
  exact (h.stronglyMeasurable.integral_prod_right' (ν := ρ)).measurable

theorem orbitAverage_smul [T2Space G] (f : X → ℝ) (hf : Measurable f) (g : G) (x : X) :
    orbitAverage (G := G) f (g • x) = orbitAverage (G := G) f x := by
  rw [orbitAverage_eq_integral f hf, orbitAverage_eq_integral f hf, orbitMeasure_smul]

private theorem orbitAverage_bounded (f : X → ℝ) (hf : Measurable f)
    (M : ℝ≥0) (hM : ∀ x, |f x| ≤ M) (x : X) :
    |orbitAverage (G := G) f x| ≤ M := by
  rw [orbitAverage_eq_integral f hf]
  refine (abs_integral_le_integral_abs).trans ?_
  calc
    (∫ y, |f y| ∂orbitMeasure (G := G) x) ≤ ∫ _, (M : ℝ) ∂orbitMeasure (G := G) x :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
        (integrable_const _) (Filter.Eventually.of_forall hM)
    _ = M := by simp

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
/-- The value law restricted to an invariant original event is invariant under the action. -/
theorem coordinateEventDistribution_smul {m : BooleanSigmaMeasureData C joinSeq}
    (act : BooleanMeasureAction G C m) (β : SigmaBooleanEvaluation X C joinSeq)
    (he : act.CoordinateEquivariant β) (a : C) (ha : a ∈ fixed[act]) (g : G) :
    Measure.map (fun x : X => g • x) (coordinateEventDistribution β m a) =
      coordinateEventDistribution β m a := by
  ext D hD
  rw [Measure.map_apply (measurable_const_smul g) hD,
    coordinateEventDistribution_apply β m a (measurable_const_smul g hD),
    coordinateEventDistribution_apply β m a hD]
  have h := he g⁻¹ D hD
  simp only [inv_inv] at h
  rw [← h, ← ha g⁻¹, ← (act.event g⁻¹).map_inf, act.mass_event, ha g⁻¹]

/-- The orbit average evaluates to the conditional expectation on the fixed original algebra. -/
theorem conditionalExpectation_eq_orbitAverage [T2Space G] [MeasurableSMul₂ G X]
    {m : BooleanSigmaMeasureData C joinSeq} (act : BooleanMeasureAction G C m)
    (hm : m.mass ⊤ ≠ ∞) (β : SigmaBooleanEvaluation X C joinSeq)
    (he : act.CoordinateEquivariant β) (f : X → ℝ) (hf : Measurable f)
    (M : ℝ≥0) (hM : ∀ x, |f x| ≤ M) :
    booleanConditionalExpectation m hm (fixed[act]) (booleanFixedAlgebra_countableSupClosed act.event)
      eval[β,f,hf] M (coordinate_boundedBy_of_pointwise β f hf M hM) =
      eval[β,(orbitAverage (G := G) f),(measurable_orbitAverage f hf)] := by
  let F := orbitAverage (G := G) f
  have hF : Measurable F := measurable_orbitAverage f hf
  have hb := coordinate_boundedBy_of_pointwise β f hf M hM
  have hB := coordinate_boundedBy_of_pointwise β F hF M (orbitAverage_bounded f hf M hM)
  obtain ⟨hc, hs⟩ := booleanConditionalExpectation_spec m hm (fixed[act])
    (booleanFixedAlgebra_countableSupClosed act.event) eval[β,f,hf] M hb
  refine booleanConditionalExpectation_unique m hm hc hB hs ⟨?_, ?_⟩
  · intro q g
    change act.event g ((eval[β,F,hF]).cut q) = (eval[β,F,hF]).cut q
    simp only [IntrinsicRealScalar.toRational, coordinateScalar_cut]
    rw [he g _ (hF measurableSet_Ioi)]
    congr 1
    ext x
    simp only [mem_preimage]
    change F (g⁻¹ • x) ∈ Ioi (q : ℝ) ↔ F x ∈ Ioi (q : ℝ)
    dsimp only [F]
    rw [orbitAverage_smul f hf]
  · intro a ha
    let ν := coordinateEventDistribution β m a
    letI := isFiniteMeasure_coordinateEventDistribution β m hm a
    rw [booleanSignedEventIntegral_coordinate β m a F hF
      (eventCoordinate_integrable m hm β a hF hB),
      booleanSignedEventIntegral_coordinate β m a f hf
        (eventCoordinate_integrable m hm β a hf hb)]
    have hprod : Integrable (fun p : X × G => f (p.2 • p.1)) (ν.prod ρ) := by
      have hmeas := hf.comp (measurable_snd.smul measurable_fst : Measurable (fun p : X × G => p.2 • p.1))
      refine (integrable_const (M : ℝ)).mono' hmeas.aestronglyMeasurable ?_
      exact Filter.Eventually.of_forall fun p => (Real.norm_eq_abs _).trans_le (hM _)
    have hshift (g : G) : (∫ x, f (g • x) ∂ν) = ∫ x, f x ∂ν := by
      calc
        (∫ x, f (g • x) ∂ν) = ∫ x, f x ∂Measure.map (fun x : X => g • x) ν :=
          (integral_map (measurable_const_smul g).aemeasurable hf.aestronglyMeasurable).symm
        _ = ∫ x, f x ∂ν := by rw [coordinateEventDistribution_smul act β he a ha g]
    change (∫ x, ∫ g : G, f (g • x) ∂ρ ∂ν) = ∫ x, f x ∂ν
    rw [integral_integral_swap hprod]
    simp_rw [hshift]
    simp

end
end NakanoLattices.BooleanMeasureAction
