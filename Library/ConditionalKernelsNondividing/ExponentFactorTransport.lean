import ConditionalKernelsNondividing.ExponentTransport
import ConditionalKernelsNondividing.PositiveGenerator

/-! Exponent-only coefficients commute with arbitrary modular-preserving
lattice embeddings. The joint exponent/ratio law transports their measurable
graph, and principal-band support handles the zero anchor. -/

namespace ConditionalKernelsNondividing

open Filter GurarijBanachLattice MeasureTheory Nakano.Analysis Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}

/-- An embedding preserving the modular preserves the full joint law of
the exponent and the normalized tuple under the anchor weights. -/
theorem map_exponentAndAnchoredRatios_eq_of_isometry
    (J : LatticeLinearIsometry (p.Space μ) (q.Space ν))
    (hmod : ∀ f, q.modular ν (J f).1 = p.modular μ f.1)
    (a : p.Space μ) (ha : 0 ≤ a) {n : ℕ} (u : Fin n → p.Space μ) :
    (anchorMeasure ν q (J a).1).map (exponentAndAnchoredRatios (J a) (J ∘ u)) =
      (anchorMeasure μ p a.1).map (exponentAndAnchoredRatios a u) := by
  ext s hs
  rw [Measure.map_apply (measurable_exponentAndAnchoredRatios (J a) (J ∘ u)) hs,
    Measure.map_apply (measurable_exponentAndAnchoredRatios a u) hs]
  obtain ⟨_, hmap⟩ := le_anchorEventTransport_exponentAndAnchoredRatios J hmod a ha u s hs
  have h := hmod (Exponent.Space.indicatorPart p a
    (exponentAndAnchoredRatios a u ⁻¹' s) (measurable_exponentAndAnchoredRatios a u hs))
  rw [hmap, Exponent.Space.coe_indicatorPart, Exponent.Space.coe_indicatorPart,
    q.modular_indicatorPart, p.modular_indicatorPart] at h
  exact h

/-- An exponent-only measurable factor on a nonnegative anchor is preserved
by every modular-preserving lattice embedding. No surjectivity, finiteness,
atomlessness, language or model assumptions are used. -/
theorem ae_exponentFactor_of_modularEmbedding
    (J : LatticeLinearIsometry (p.Space μ) (q.Space ν))
    (hmod : ∀ f, q.modular ν (J f).1 = p.modular μ f.1)
    (a f : p.Space μ) (ha : 0 ≤ a) (h : ℝ → ℝ) (hh : Measurable h)
    (hf : (f.1 : Ω → ℝ) =ᵐ[μ] fun x => a.1 x * h (p x)) :
    ((J f).1 : Y → ℝ) =ᵐ[ν] fun y => (J a).1 y * h (q y) := by
  let u : Fin 1 → p.Space μ := fun _ => f
  let G : Set (ℝ × (Fin 1 → ℝ)) := {z | z.2 0 = h z.1}
  have hG : MeasurableSet G := measurableSet_eq_fun
    ((measurable_pi_apply (0 : Fin 1)).comp measurable_snd) (hh.comp measurable_fst)
  have hsource : ∀ᵐ x ∂anchorMeasure μ p a.1, exponentAndAnchoredRatios a u x ∈ G := by
    have hAC := withDensity_absolutelyContinuous μ (variablePower p a.1)
    filter_upwards [hAC.ae_eq hf, ae_anchorWeight_pos a ha] with x hfx hax
    change f.1 x / a.1 x = h (p x)
    rw [hfx, mul_div_cancel_left₀ _ hax.ne']
  have htarget : ∀ᵐ y ∂anchorMeasure ν q (J a).1,
      exponentAndAnchoredRatios (J a) (J ∘ u) y ∈ G := by
    apply (ae_map_iff (measurable_exponentAndAnchoredRatios (J a) (J ∘ u)).aemeasurable hG).mp
    rw [map_exponentAndAnchoredRatios_eq_of_isometry J hmod a ha u]
    exact (ae_map_iff (measurable_exponentAndAnchoredRatios a u).aemeasurable hG).mpr hsource
  have hweighted := (ae_withDensity_iff
    (variablePower_measurable q.measurable_toFun (J a).1.measurable q.one_le)).mp htarget
  have hband : f ∈ principalBand a := mem_principalBand_iff_ae_vanishes.mpr (by
    filter_upwards [hf] with x hfx hz
    rw [hfx, hz, zero_mul])
  have hvanish := mem_principalBand_iff_ae_vanishes.mp (map_mem_principalBand J ha hband)
  filter_upwards [hweighted, hvanish] with y hy hv
  by_cases hz : (J a).1 y = 0
  · rw [hv hz, hz, zero_mul]
  · have hpos : 0 < variablePower q (J a).1 y :=
      ENNReal.rpow_pos_of_nonneg (ENNReal.ofReal_pos.mpr (abs_pos.mpr hz)) (q.nonneg y)
    have hr : (J f).1 y / (J a).1 y = h (q y) := hy hpos.ne'
    simpa only [mul_comm] using (div_eq_iff hz).mp hr

/-- The same measurable interval coefficient is retained when both
exponents lie in a prescribed interval. -/
theorem ae_intervalExponentFactor_of_modularEmbedding
    (J : LatticeLinearIsometry (p.Space μ) (q.Space ν))
    (hmod : ∀ f, q.modular ν (J f).1 = p.modular μ f.1)
    (K : WeightedDefect.ExponentInterval) (hpK : K.Contains p) (hqK : K.Contains q)
    (a f : p.Space μ) (ha : 0 ≤ a) (h : ↥(Icc K.lower K.upper) → ℝ) (hh : Measurable h)
    (hf : (f.1 : Ω → ℝ) =ᵐ[μ] fun x => a.1 x * h (exponentCoordinate K p hpK x)) :
    ((J f).1 : Y → ℝ) =ᵐ[ν]
      fun y => (J a).1 y * h (exponentCoordinate K q hqK y) := by
  let H : ℝ → ℝ := h ∘ Set.projIcc K.lower K.upper K.lower_le_upper
  have hH : Measurable H := hh.comp continuous_projIcc.measurable
  have hpeq (x : Ω) : H (p x) = h (exponentCoordinate K p hpK x) := by
    dsimp only [H, Function.comp_apply]
    apply congrArg h
    apply Subtype.ext
    change max K.lower (min K.upper (p x)) = p x
    rw [min_eq_right ((p.le_upper x).trans hpK.2), max_eq_right (hpK.1.trans (p.lower_le x))]
  have hqeq (y : Y) : H (q y) = h (exponentCoordinate K q hqK y) := by
    dsimp only [H, Function.comp_apply]
    apply congrArg h
    apply Subtype.ext
    change max K.lower (min K.upper (q y)) = q y
    rw [min_eq_right ((q.le_upper y).trans hqK.2), max_eq_right (hqK.1.trans (q.lower_le y))]
  have hsource : (f.1 : Ω → ℝ) =ᵐ[μ] fun x => a.1 x * H (p x) := by
    simpa only [hpeq] using hf
  simpa only [hqeq] using ae_exponentFactor_of_modularEmbedding J hmod a f ha H hH hsource

end

end ConditionalKernelsNondividing
