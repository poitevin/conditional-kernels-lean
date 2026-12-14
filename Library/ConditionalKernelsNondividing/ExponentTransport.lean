import ConditionalKernelsNondividing.AnchorComponentTransport
import ConditionalKernelsNondividing.ModularComponentMatching

/-! Exponent transport along modular-preserving Nakano embeddings. -/

namespace ConditionalKernelsNondividing

open Filter GurarijBanachLattice MeasureTheory Nakano.Analysis ProbabilityTheory Set
open scoped ENNReal

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}

/-- Modular preservation determines the entire exponent distribution under
the modular measure of each vector. -/
theorem map_modularMeasure_exponent_eq_of_isometry
    (J : LatticeLinearIsometry (p.Space μ) (q.Space ν))
    (hmod : ∀ f, q.modular ν (J f).1 = p.modular μ f.1) (f : p.Space μ) :
    (q.modularMeasure ν (J f) : Measure Y).map q = (p.modularMeasure μ f : Measure Ω).map p := by
  apply map_modularMeasure_exponent_eq_of_pos_smul_modular_eq
  intro c _hc
  rw [← J.map_smul, hmod]

private theorem ae_vanishes_off_of_ae_modularMeasure (f : q.Space ν) {s : Set Y}
    (hs : ∀ᵐ y ∂(q.modularMeasure ν f : Measure Y), y ∈ s) :
    ∀ᵐ y ∂ν, y ∉ s → f.1 y = 0 := by
  rw [q.modularMeasure_toMeasure,
    ae_withDensity_iff (variablePower_measurable q.measurable_toFun f.1.measurable q.one_le)] at hs
  filter_upwards [hs] with y hy hout
  by_contra hf
  have hd : variablePower q f.1 y ≠ 0 :=
    (ENNReal.rpow_pos_of_nonneg (ENNReal.ofReal_pos.mpr (abs_pos.mpr hf)) (q.nonneg y)).ne'
  exact hout (hy hd)

private theorem ae_map_ae_modularMeasure_exponentPreimage
    (J : LatticeLinearIsometry (p.Space μ) (q.Space ν))
    (hmod : ∀ f, q.modular ν (J f).1 = p.modular μ f.1)
    (a : p.Space μ) {s : Set ℝ} (hs : MeasurableSet s) :
    ∀ᵐ y ∂(q.modularMeasure ν (J (Exponent.Space.indicatorPart p a (p ⁻¹' s)
      (p.measurable_toFun hs))) : Measure Y), q y ∈ s := by
  let f := Exponent.Space.indicatorPart p a (p ⁻¹' s) (p.measurable_toFun hs)
  apply (ae_map_iff q.measurable_toFun.aemeasurable hs).mp
  rw [map_modularMeasure_exponent_eq_of_isometry J hmod f]
  apply (ae_map_iff p.measurable_toFun.aemeasurable hs).mpr
  change ∀ᵐ ω ∂(p.modularMeasure μ f : Measure Ω), ω ∈ p ⁻¹' s
  dsimp only [f]
  rw [modularMeasure_indicatorPart]
  exact ae_restrict_mem (p.measurable_toFun hs)

/-- A modular-preserving lattice embedding transports the part of an
anchor in any Borel exponent event to the same exponent event of its
image anchor. -/
theorem map_indicatorPart_exponentPreimage
    (J : LatticeLinearIsometry (p.Space μ) (q.Space ν))
    (hmod : ∀ f, q.modular ν (J f).1 = p.modular μ f.1)
    (a : p.Space μ) {s : Set ℝ} (hs : MeasurableSet s) :
    J (Exponent.Space.indicatorPart p a (p ⁻¹' s) (p.measurable_toFun hs)) =
      Exponent.Space.indicatorPart q (J a) (q ⁻¹' s) (q.measurable_toFun hs) := by
  let c := Exponent.Space.indicatorPart p a (p ⁻¹' s) (p.measurable_toFun hs)
  let d := Exponent.Space.indicatorPart p a (p ⁻¹' sᶜ) (p.measurable_toFun hs.compl)
  have hsum : J c + J d = J a := by
    rw [← J.map_add]
    exact congrArg (fun x : p.Space μ => J x)
      (Exponent.Space.indicatorPart_add_compl p a (p ⁻¹' s) (p.measurable_toFun hs))
  have hsumAE : (fun y => (J c).1 y + (J d).1 y) =ᵐ[ν] ((J a).1 : Y → ℝ) := by
    have h := AEEqFun.coeFn_add (J c).1 (J d).1
    have heq : (J c).1 + (J d).1 = (J a).1 := congrArg Subtype.val hsum
    rw [heq] at h
    exact h.symm
  have hc : ∀ᵐ y ∂ν, q y ∉ s → (J c).1 y = 0 :=
    ae_vanishes_off_of_ae_modularMeasure _ (ae_map_ae_modularMeasure_exponentPreimage J hmod a hs)
  have hd : ∀ᵐ y ∂ν, q y ∉ sᶜ → (J d).1 y = 0 :=
    ae_vanishes_off_of_ae_modularMeasure _ (ae_map_ae_modularMeasure_exponentPreimage J hmod a hs.compl)
  apply Subtype.ext
  apply AEEqFun.ext
  change ((J c).1 : Y → ℝ) =ᵐ[ν] (aeIndicator (q ⁻¹' s) (q.measurable_toFun hs) (J a).1 : Y → ℝ)
  filter_upwards [hc, hd, hsumAE, aeIndicator_coeFn (q ⁻¹' s) (q.measurable_toFun hs) (J a).1]
    with y hcy hdy hsy hiy
  rw [hiy]
  by_cases hy : q y ∈ s
  · rw [indicator_of_mem (show y ∈ q ⁻¹' s from hy)]
    rw [hdy (fun h => h hy), add_zero] at hsy
    exact hsy
  · rw [indicator_of_notMem (show y ∉ q ⁻¹' s from hy)]
    exact hcy hy

/-- Closed upper exponent cuts transport along arbitrary modular-preserving
Nakano embeddings. -/
theorem map_anchorExponentCut_eq_of_modular
    (J : LatticeLinearIsometry (p.Space μ) (q.Space ν))
    (hmod : ∀ f, q.modular ν (J f).1 = p.modular μ f.1)
    (a : p.Space μ) (r : ℝ) :
    J (anchorExponentCut a r) = anchorExponentCut (J a) r :=
  map_indicatorPart_exponentPreimage J hmod a (s := Ici r) measurableSet_Ici

/-- The joint observable consisting of the exponent and the anchored
ratios of a tuple. -/
noncomputable def exponentAndAnchoredRatios {n : ℕ} (a : p.Space μ) (u : Fin n → p.Space μ)
    (ω : Ω) : ℝ × (Fin n → ℝ) :=
  (p ω, anchoredRatios a u ω)

theorem measurable_exponentAndAnchoredRatios {n : ℕ} (a : p.Space μ) (u : Fin n → p.Space μ) :
    Measurable (exponentAndAnchoredRatios a u) :=
  p.measurable_toFun.prodMk (measurable_anchoredRatios a u)

/-- Exponent and ratio transport together transport every Borel event of
their joint observable. -/
theorem le_anchorEventTransport_exponentAndAnchoredRatios
    (J : LatticeLinearIsometry (p.Space μ) (q.Space ν))
    (hmod : ∀ f, q.modular ν (J f).1 = p.modular μ f.1)
    (a : p.Space μ) (ha : 0 ≤ a) {n : ℕ} (u : Fin n → p.Space μ) :
    (inferInstance : MeasurableSpace (ℝ × (Fin n → ℝ))) ≤
      anchorEventTransport J a ha (measurable_exponentAndAnchoredRatios a u)
        (measurable_exponentAndAnchoredRatios (J a) (J ∘ u)) := by
  let t := anchorEventTransport J a ha (measurable_exponentAndAnchoredRatios a u)
    (measurable_exponentAndAnchoredRatios (J a) (J ∘ u))
  have hfst : @Measurable (ℝ × (Fin n → ℝ)) ℝ t _ Prod.fst := by
    intro s hs
    exact ⟨measurable_fst hs, map_indicatorPart_exponentPreimage J hmod a hs⟩
  have hsnd : @Measurable (ℝ × (Fin n → ℝ)) (Fin n → ℝ) t _ Prod.snd := by
    intro s hs
    exact ⟨measurable_snd hs, map_anchorPart_ratioPreimage_between J a ha u hs⟩
  have hid : @Measurable (ℝ × (Fin n → ℝ)) (ℝ × (Fin n → ℝ)) t
      (MeasurableSpace.prod inferInstance inferInstance) id :=
    hfst.prodMk hsnd
  intro s hs
  exact hid hs

/-- On each transported source event, the joint weighted law of the
exponent and the anchored tuple ratios is unchanged. -/
theorem map_restrict_exponentAndAnchoredRatios_eq_of_isometry
    (J : LatticeLinearIsometry (p.Space μ) (q.Space ν))
    (hmod : ∀ f, q.modular ν (J f).1 = p.modular μ f.1)
    (a : p.Space μ) (ha : 0 ≤ a) {n : ℕ} (u : Fin n → p.Space μ)
    (c : Set Ω) (hc : MeasurableSet c) :
    ((anchorMeasure ν q (J a).1).restrict (anchorComponentImage J a c hc)).map
        (exponentAndAnchoredRatios (J a) (J ∘ u)) =
      ((anchorMeasure μ p a.1).restrict c).map (exponentAndAnchoredRatios a u) :=
  map_restrict_eq_of_anchorEventTransport J hmod a ha (measurable_exponentAndAnchoredRatios a u)
    (measurable_exponentAndAnchoredRatios (J a) (J ∘ u))
    (le_anchorEventTransport_exponentAndAnchoredRatios J hmod a ha u) c hc

end ConditionalKernelsNondividing
