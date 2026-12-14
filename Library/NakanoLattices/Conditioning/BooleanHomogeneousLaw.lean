import NakanoLattices.Conditioning.BooleanContinuousEquivariance
import NakanoFoundations.CompleteSubalgebra
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Metrizable.Urysohn

/-! Conditional laws on a single orbit, including the original restriction to an
invariant event and the coset-space specialization. -/

namespace NakanoLattices.BooleanMeasureAction

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

noncomputable section

set_option autoImplicit false

variable {C G : Type*} [CompleteBooleanAlgebra C] [Group G]

local notation "joinSeq" => fun a : ℕ → C => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "fixed[" a "]" => booleanFixedAlgebra (BooleanMeasureAction.event a)
local notation "eval[" β "," f "," hf "]" => IntrinsicRealScalar.toRational (coordinateScalar β joinLUB f hf)

section Relative

local instance (D : C) : CompleteBooleanAlgebra (Iic D) := principalIdealCompleteBooleanAlgebra D

/-- Restriction of the original mass to the principal Boolean algebra below an event. -/
def relativeMeasure (m : BooleanSigmaMeasureData C joinSeq) (D : C) :
    BooleanSigmaMeasureData (Iic D) (fun a : ℕ → Iic D => ⨆ n, a n) where
  mass := (principalIdealSigmaMeasureData joinSeq joinLUB m D).mass
  mass_eq_zero_iff := (principalIdealSigmaMeasureData joinSeq joinLUB m D).mass_eq_zero_iff
  mass_disjointSup := by
    intro f hf
    rw [isLUB_iSup.unique (principalIdealCountableSup_isLUB joinSeq joinLUB D f)]
    exact (principalIdealSigmaMeasureData joinSeq joinLUB m D).mass_disjointSup f hf

private def relativeEventIso (e : C ≃o C) {D : C} (hD : e D = D) : Iic D ≃o Iic D where
  toFun a := ⟨e a, (e.monotone a.2).trans_eq hD⟩
  invFun a := ⟨e.symm a, by
    have hd : e.symm D = D := (e.symm_apply_eq).2 hD.symm
    exact (e.symm.monotone a.2).trans_eq hd⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a)
  right_inv a := Subtype.ext (e.apply_symm_apply a)
  map_rel_iff' := e.le_iff_le

/-- A Boolean measure action restricts to the same events below an invariant event. -/
def restrict {m : BooleanSigmaMeasureData C joinSeq} (act : BooleanMeasureAction G C m)
    {D : C} (hD : D ∈ fixed[act]) : BooleanMeasureAction G (Iic D) (relativeMeasure m D) where
  event g := relativeEventIso (act.event g) (hD g)
  event_one a := Subtype.ext (act.event_one a)
  event_mul g h a := Subtype.ext (act.event_mul g h a)
  mass_event g a := act.mass_event g a

@[simp] theorem restrict_mem_fixedAlgebra {m : BooleanSigmaMeasureData C joinSeq}
    (act : BooleanMeasureAction G C m) {D : C} (hD : D ∈ fixed[act]) (a : Iic D) :
    a ∈ fixed[act.restrict hD] ↔ (a : C) ∈ fixed[act] :=
  ⟨fun h g => congrArg Subtype.val (h g), fun h g => Subtype.ext (h g)⟩

end Relative

section Orbit

variable {X : Type*} [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X] [MulAction G X] [MeasurableSMul₂ G X]
  [MulAction.IsPretransitive G X]

/-- The original value law on any invariant event is its mass times the single orbit law. -/
theorem eventDistribution_eq_smul_orbitMeasure
    {m : BooleanSigmaMeasureData C joinSeq} (act : BooleanMeasureAction G C m)
    (hm : m.mass ⊤ ≠ ∞) (β : SigmaBooleanEvaluation X C joinSeq)
    (he : act.CoordinateEquivariant β) (x₀ : X) (c : C) (hc : c ∈ fixed[act]) :
    coordinateEventDistribution β m c = m.mass c • orbitMeasure (G := G) x₀ := by
  ext B hB
  let f : X → ℝ := B.indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator hB
  have hb (x : X) : |f x| ≤ (1 : ℝ≥0) := by by_cases hx : x ∈ B <;> simp [f, hx]
  let F := orbitAverage (G := G) f
  have hF : Measurable F := measurable_orbitAverage f hf
  have hconst (x : X) : F x = (orbitMeasure (G := G) x₀ B).toReal := by
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x₀ x
    change orbitAverage (G := G) f (g • x₀) = _
    rw [orbitAverage_eq_integral f hf, orbitMeasure_smul, integral_indicator hB]
    simp [Measure.real_def]
  have hbF (x : X) : |F x| ≤ (1 : ℝ≥0) := by
    rw [hconst, abs_of_nonneg ENNReal.toReal_nonneg, NNReal.coe_one]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := orbitMeasure (G := G) x₀) (s := B))
  have hf' := coordinate_boundedBy_of_pointwise β f hf 1 hb
  have hF' := coordinate_boundedBy_of_pointwise β F hF 1 hbF
  have ht := (booleanConditionalExpectation_spec m hm (fixed[act])
    (booleanFixedAlgebra_countableSupClosed act.event) eval[β,f,hf] 1 hf').2.2 c hc
  rw [conditionalExpectation_eq_orbitAverage act hm β he f hf 1 hb] at ht
  rw [booleanSignedEventIntegral_coordinate β m c F hF (eventCoordinate_integrable m hm β c hF hF'),
    booleanSignedEventIntegral_coordinate β m c f hf (eventCoordinate_integrable m hm β c hf hf')] at ht
  have hmass := booleanMass_ne_top m hm c
  apply (ENNReal.toReal_eq_toReal_iff' (by
    exact ne_top_of_le_ne_top hmass (by rw [← coordinateEventDistribution_univ β m c]; exact measure_mono (subset_univ B)))
    (by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_ne_top hmass (measure_ne_top _ _))).mp
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul]
  rw [show F = fun _ => (orbitMeasure (G := G) x₀ B).toReal from funext hconst, integral_const,
    measureReal_def, coordinateEventDistribution_univ, smul_eq_mul, integral_indicator hB,
    setIntegral_const, measureReal_def, smul_eq_mul, mul_one] at ht
  exact ht.symm

/-- After normalization, the single orbit law factors from the mass of each invariant event. -/
theorem normalizedEventDistribution_eq_smul_orbitMeasure
    {m : BooleanSigmaMeasureData C joinSeq} (act : BooleanMeasureAction G C m)
    (hm : m.mass ⊤ ≠ ∞) (β : SigmaBooleanEvaluation X C joinSeq)
    (he : act.CoordinateEquivariant β) (x₀ : X) (c : C) (hc : c ∈ fixed[act]) :
    (m.mass ⊤)⁻¹ • coordinateEventDistribution β m c =
      ((m.mass ⊤)⁻¹ * m.mass c) • orbitMeasure (G := G) x₀ := by
  rw [act.eventDistribution_eq_smul_orbitMeasure hm β he x₀ c hc, smul_smul]

end Orbit

section Cosets

variable [TopologicalSpace G] [IsTopologicalGroup G] [MetrizableSpace G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (H : Subgroup G) [IsClosed (H : Set G)]

local instance : MeasurableSpace (G ⧸ H) := borel (G ⧸ H)
local instance : BorelSpace (G ⧸ H) := ⟨rfl⟩
local instance (D : C) : CompleteBooleanAlgebra (Iic D) := principalIdealCompleteBooleanAlgebra D

/-- The orbit probability of the identity coset, equivalently Haar probability pushed to (G/H). -/
def homogeneousHaar : Measure (G ⧸ H) :=
  Measure.map (QuotientGroup.mk : G → G ⧸ H) (compactGroupHaar G)

omit [MetrizableSpace G] [IsClosed (H : Set G)] in
theorem homogeneousHaar_eq_orbitMeasure :
    homogeneousHaar H = orbitMeasure (G := G) (QuotientGroup.mk (1 : G) : G ⧸ H) := by
  rw [homogeneousHaar, orbitMeasure]
  congr 1
  funext g
  simp

/-- Proposition 6.21 on the original algebra below the nonzero invariant event.
The last equation gives both the normalized law and its factorization on every fixed event. -/
theorem homogeneousSpace_eventLaw
    {m : BooleanSigmaMeasureData C joinSeq} (act : BooleanMeasureAction G C m)
    (hm : m.mass ⊤ ≠ ∞) {D : C} (hD : D ∈ fixed[act]) (hD₀ : D ≠ ⊥)
    (β : SigmaBooleanEvaluation (G ⧸ H) (Iic D) (fun a : ℕ → Iic D => ⨆ n, a n))
    (h : ∀ (g : G) (f : C(G ⧸ H, ℝ)),
      intrinsicScalarOrderIsoOfBooleanIso ((act.restrict hD).event g) eval[β,f,(f.continuous.measurable)] =
        eval[β,(fun x => f (g⁻¹ • x)),(f.continuous.measurable.comp (measurable_const_smul g⁻¹))]) :
    (∀ (c : Iic D), (c : C) ∈ fixed[act] → ∀ (B : Set (G ⧸ H)) (hB : MeasurableSet B),
      m.mass ((c : C) ⊓ (β.value B hB : C)) = m.mass c * homogeneousHaar H B) ∧
    (m.mass D)⁻¹ • coordinateEventDistribution β (relativeMeasure m D) ⊤ = homogeneousHaar H ∧
    (∀ (c : Iic D), (c : C) ∈ fixed[act] →
      (m.mass D)⁻¹ • coordinateEventDistribution β (relativeMeasure m D) c =
        ((m.mass D)⁻¹ * m.mass c) • homogeneousHaar H) := by
  let x₀ : G ⧸ H := QuotientGroup.mk 1
  have hm' : (relativeMeasure m D).mass ⊤ ≠ ∞ := booleanMass_ne_top m hm D
  have he := coordinateEquivariant_of_continuous_tests (act.restrict hD) hm' β h
  refine ⟨?_, ?_, ?_⟩
  · intro c hc B hB
    have h := (act.restrict hD).eventDistribution_eq_smul_orbitMeasure hm' β he x₀ c
      ((act.restrict_mem_fixedAlgebra hD c).mpr hc)
    have hp := congrArg (fun law : Measure (G ⧸ H) => law B) h
    change coordinateEventDistribution β (relativeMeasure m D) c B =
      ((relativeMeasure m D).mass c • orbitMeasure (G := G) x₀) B at hp
    rw [coordinateEventDistribution_apply β _ c hB, Measure.smul_apply, smul_eq_mul,
      ← homogeneousHaar_eq_orbitMeasure H] at hp
    exact hp
  · have ht := (act.restrict hD).normalizedEventDistribution_eq_smul_orbitMeasure hm' β he x₀ ⊤
      (fixed[act.restrict hD]).top_mem
    change (m.mass D)⁻¹ • coordinateEventDistribution β (relativeMeasure m D) ⊤ =
      ((m.mass D)⁻¹ * m.mass D) • orbitMeasure (G := G) x₀ at ht
    rw [ENNReal.inv_mul_cancel ((m.mass_eq_zero_iff D).not.mpr hD₀) hm', one_smul,
      ← homogeneousHaar_eq_orbitMeasure H] at ht
    exact ht
  · intro c hc
    rw [homogeneousHaar_eq_orbitMeasure H]
    exact (act.restrict hD).normalizedEventDistribution_eq_smul_orbitMeasure hm' β he x₀ c
      ((act.restrict_mem_fixedAlgebra hD c).mpr hc)

end Cosets
end
end NakanoLattices.BooleanMeasureAction
