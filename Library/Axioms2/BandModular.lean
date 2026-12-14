import Axioms2.ModularDerivative
import Nakano.Analysis.FiniteModular
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! Extension of the indicator modular identity to all vectors in the band. -/

namespace Axioms2

open Set Filter MeasureTheory GurarijBanachLattice Nakano.Analysis
open scoped ENNReal Topology BigOperators

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [RealBanachLattice E] {u : E} (R : BandRepresentation E u)

local instance bandModularMeasurable : MeasurableSpace R.carrier := R.measurable

section SimpleVectors

variable (f : SimpleFunc R.carrier ℝ)

private def simplePiece (c : ℝ) : E :=
  c • R.indicator (f.measurableSet_fiber c)

omit [RealBanachLattice E] in
private theorem ae_map_simplePiece (c : ℝ) :
    (R.map (simplePiece R f c) : R.carrier → ℝ) =ᵐ[R.measure]
      (f ⁻¹' {c}).indicator (fun _ => c) := by
  unfold simplePiece
  rw [R.map.map_smul]
  filter_upwards [Lp.coeFn_smul c (R.map (R.indicator (f.measurableSet_fiber c))),
    R.ae_map_indicator (f.measurableSet_fiber c)] with ω hs hI
  rw [hs, Pi.smul_apply, hI]
  by_cases h : ω ∈ f ⁻¹' {c} <;> simp [h, smul_eq_mul]

omit [RealBanachLattice E] in
private theorem ae_map_sum_simplePiece (s : Finset ℝ) :
    (R.map (∑ c ∈ s, simplePiece R f c) : R.carrier → ℝ) =ᵐ[R.measure]
      fun ω => ∑ c ∈ s, (f ⁻¹' {c}).indicator (fun _ => c) ω := by
  have hp : ∀ᵐ ω ∂ R.measure, ∀ c : s,
      (R.map (simplePiece R f c) : R.carrier → ℝ) ω = (f ⁻¹' {↑c}).indicator (fun _ => ↑c) ω :=
    ae_all_iff.mpr fun c => ae_map_simplePiece R f c
  filter_upwards [R.ae_map_finset_sum s (simplePiece R f), hp] with ω hs hω
  rw [hs]
  exact Finset.sum_congr rfl fun c hc => hω ⟨c, hc⟩

private def simpleVector : E :=
  ∑ c ∈ f.range, simplePiece R f c

omit [RealBanachLattice E] in
private theorem ae_map_simpleVector :
    (R.map (simpleVector R f) : R.carrier → ℝ) =ᵐ[R.measure] f := by
  classical
  filter_upwards [ae_map_sum_simplePiece R f f.range] with ω hω
  change (R.map (∑ c ∈ f.range, simplePiece R f c) : R.carrier → ℝ) ω = f ω
  rw [hω]
  rw [Finset.sum_eq_single_of_mem (f ω) (f.mem_range_self ω)]
  · simp
  · intro c _ hc
    have hn : ω ∉ f ⁻¹' {c} := fun hm => hc (mem_singleton_iff.mp hm).symm
    exact indicator_of_notMem hn _

private theorem simplePiece_disjoint_sum (c : ℝ) {s : Finset ℝ} (hc : c ∉ s) :
    |simplePiece R f c| ⊓ |∑ v ∈ s, simplePiece R f v| = 0 := by
  let x := R.map (simplePiece R f c)
  let y := R.map (∑ v ∈ s, simplePiece R f v)
  apply R.injective
  rw [R.map.map_inf, R.map.map_latticeAbs, R.map.map_latticeAbs, R.map.map_zero]
  change (|x| ⊓ |y| : Lp ℝ 1 R.measure) = 0
  apply Lp.ext
  filter_upwards [Lp.coeFn_inf |x| |y|, Lp.coeFn_abs x, Lp.coeFn_abs y,
    ae_map_simplePiece R f c, ae_map_sum_simplePiece R f s, Lp.coeFn_zero ℝ 1 R.measure]
    with ω hxy hx hy hxc hys hzero
  rw [hxy, hzero]
  change min ((|x| : Lp ℝ 1 R.measure) ω) ((|y| : Lp ℝ 1 R.measure) ω) = 0
  rw [hx, hy]
  change (x : R.carrier → ℝ) ω = _ at hxc
  change (y : R.carrier → ℝ) ω = _ at hys
  rw [hxc, hys]
  by_cases h : f ω = c
  · have hz : ∑ v ∈ s, (f ⁻¹' {v}).indicator (fun _ => v) ω = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      apply indicator_of_notMem
      intro he
      exact hc ((h.symm.trans (mem_singleton_iff.mp he)) ▸ hv)
    rw [hz, abs_zero, min_eq_right (abs_nonneg _)]
  · have hn : ω ∉ f ⁻¹' {c} := fun he => h (mem_singleton_iff.mp he)
    rw [indicator_of_notMem hn, abs_zero, min_eq_left (abs_nonneg _)]

variable {r s : ℝ} (Θ : ScalingModular E r s) (ν : Measure R.carrier) (p : Exponent R.carrier)

private theorem value_simpleVector_eq_integral (hf : ∀ ω, 0 ≤ f ω)
    (hmoment : ∀ {a : Set R.carrier} (ha : MeasurableSet a) (c : ℝ), 0 ≤ c →
      ENNReal.ofReal (Θ.value (c • R.indicator ha)) =
        ∫⁻ ω in a, ENNReal.ofReal c ^ p ω ∂ ν) :
    ENNReal.ofReal (Θ.value (simpleVector R f)) = modular ν p f := by
  classical
  have hv (t : Finset ℝ) : Θ.value (∑ c ∈ t, simplePiece R f c) =
      ∑ c ∈ t, Θ.value (simplePiece R f c) := by
    induction t using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (Θ.eq_zero_iff 0).mpr rfl
    | insert c t hc ih =>
      rw [Finset.sum_insert hc, Finset.sum_insert hc, Θ.disjoint_add (simplePiece_disjoint_sum R f c hc), ih]
  have hcover : (⋃ c ∈ f.range, f ⁻¹' {c}) = univ :=
    eq_univ_of_forall fun ω => mem_iUnion.mpr ⟨f ω, mem_iUnion.mpr ⟨f.mem_range_self ω, rfl⟩⟩
  have hdisj : Set.PairwiseDisjoint (↑f.range) (fun c => f ⁻¹' {c}) := by
    intro c _ d _ hcd
    exact disjoint_left.mpr fun ω hc hd => hcd ((mem_singleton_iff.mp hc).symm.trans (mem_singleton_iff.mp hd))
  unfold simpleVector modular
  rw [hv, ENNReal.ofReal_sum_of_nonneg (fun c _ => Θ.nonneg _), ← setLIntegral_univ, ← hcover,
    lintegral_biUnion_finset hdisj (fun c _ => f.measurableSet_fiber c)]
  apply Finset.sum_congr rfl
  intro c hc
  obtain ⟨ω, hω⟩ := SimpleFunc.mem_range.mp hc
  rw [simplePiece, hmoment (f.measurableSet_fiber c) c (hω ▸ hf ω)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := ν) (f.measurableSet_fiber c)] with ω hω
  have he : f ω = c := mem_singleton_iff.mp hω
  simp [variablePower, he, abs_of_nonneg (he ▸ hf ω)]

end SimpleVectors

section Approximation

variable {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ}

private def nonnegSimpleApprox (f : Ω → ℝ) (n : ℕ) : SimpleFunc Ω ℝ :=
  (SimpleFunc.eapprox (ENNReal.ofReal ∘ f) n).map ENNReal.toReal

private theorem nonnegSimpleApprox_nonneg (n : ℕ) (ω : Ω) :
    0 ≤ nonnegSimpleApprox f n ω := ENNReal.toReal_nonneg

private theorem monotone_nonnegSimpleApprox (ω : Ω) : Monotone fun n => nonnegSimpleApprox f n ω :=
  fun _ _ hnm => ENNReal.toReal_mono (SimpleFunc.eapprox_lt_top _ _ _).ne
    (SimpleFunc.monotone_eapprox _ hnm ω)

private theorem tendsto_nonnegSimpleApprox (hf : Measurable f) (hf₀ : ∀ ω, 0 ≤ f ω) (ω : Ω) :
    Tendsto (fun n => nonnegSimpleApprox f n ω) atTop (𝓝 (f ω)) := by
  have h := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp
    (SimpleFunc.tendsto_eapprox (ENNReal.measurable_ofReal.comp hf) ω)
  simpa only [Function.comp_apply, ENNReal.toReal_ofReal (hf₀ ω)] using h

end Approximation

variable {r s : ℝ} (Θ : ScalingModular E r s) (hE : DisjointSequencesAreNormNull E)
  (ν : Measure R.carrier) (hν : ν ≪ R.measure) (p : Exponent R.carrier)
  (hmoment : ∀ {a : Set R.carrier} (ha : MeasurableSet a) (c : ℝ), 0 ≤ c →
    ENNReal.ofReal (Θ.value (c • R.indicator ha)) =
      ∫⁻ ω in a, ENNReal.ofReal c ^ p ω ∂ ν)

include hE hν hmoment in
private theorem band_modular_nonnegative {x : E} (hx : 0 ≤ x) :
    ENNReal.ofReal (Θ.value x) = modular ν p (R.map x : R.carrier → ℝ) := by
  let f (ω : R.carrier) := max 0 ((R.map x : R.carrier → ℝ) ω)
  have hf : Measurable f := measurable_const.max (Lp.stronglyMeasurable (R.map x)).measurable
  have hf₀ (ω : R.carrier) : 0 ≤ f ω := le_max_left _ _
  have hfx : f =ᵐ[R.measure] (R.map x : R.carrier → ℝ) := by
    have h := (Lp.coeFn_nonneg (R.map x)).mpr (by simpa using R.map.monotone hx)
    filter_upwards [h] with ω hω
    exact max_eq_right hω
  let a := nonnegSimpleApprox f
  let y (n : ℕ) := simpleVector R (a n)
  have ha (n : ℕ) : (R.map (y n) : R.carrier → ℝ) =ᵐ[R.measure] a n :=
    ae_map_simpleVector R (a n)
  have hlim (ω : R.carrier) : Tendsto (fun n => a n ω) atTop (𝓝 (f ω)) :=
    tendsto_nonnegSimpleApprox hf hf₀ ω
  have hm : Monotone y := by
    intro n m hnm
    apply R.map_le_iff.mp
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [ha n, ha m] with ω hn hm'
    rw [hn, hm']
    exact monotone_nonnegSimpleApprox ω hnm
  have hyx (n : ℕ) : y n ≤ x := by
    apply R.map_le_iff.mp
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [ha n, hfx] with ω hn hω
    rw [hn, ← hω]
    exact ge_of_tendsto (hlim ω) (eventually_atTop.mpr ⟨n, fun _ hnm => monotone_nonnegSimpleApprox ω hnm⟩)
  have hlub : IsLUB (range y) x := by
    constructor
    · rintro _ ⟨n, rfl⟩
      exact hyx n
    · intro b hb
      apply R.map_le_iff.mp
      apply (Lp.coeFn_le _ _).mp
      have hle (n : ℕ) : ∀ᵐ ω ∂ R.measure, a n ω ≤ (R.map b : R.carrier → ℝ) ω := by
        have h := (Lp.coeFn_le _ _).mpr (R.map.monotone (hb ⟨n, rfl⟩))
        filter_upwards [ha n, h] with ω hω hc
        exact hω ▸ hc
      filter_upwards [ae_all_iff.mpr hle, hfx] with ω hω he
      rw [← he]
      exact le_of_tendsto' (hlim ω) hω
  obtain ⟨v, hv⟩ := tendsto_of_monotone_bddAbove hE hm ⟨x, hyx⟩
  have hy : Tendsto y atTop (𝓝 x) := (isLUB_of_tendsto_atTop hm hv).unique hlub ▸ hv
  have hsource := ENNReal.tendsto_ofReal ((Θ.continuous.tendsto x).comp hy)
  have htarget : Tendsto (fun n => modular ν p (a n)) atTop (𝓝 (modular ν p f)) := by
    apply lintegral_tendsto_of_tendsto_of_monotone
    · exact fun n => (variablePower_measurable p.measurable_toFun (a n).measurable p.one_le).aemeasurable
    · exact Eventually.of_forall fun ω n m hnm =>
        variablePower_mono p (a n) (a m) ω (p.nonneg ω) (by
          rw [abs_of_nonneg (nonnegSimpleApprox_nonneg n ω),
            abs_of_nonneg (nonnegSimpleApprox_nonneg m ω)]
          exact monotone_nonnegSimpleApprox ω hnm)
    · exact Eventually.of_forall fun ω =>
        (ENNReal.continuous_rpow_const.continuousAt.tendsto.comp
          (ENNReal.tendsto_ofReal (hlim ω).abs))
  rw [← modular_congr_ae (ae_eq_refl p) (hν.ae_eq hfx)]
  exact tendsto_nhds_unique hsource (htarget.congr fun n =>
    (value_simpleVector_eq_integral R (a n) Θ ν p (nonnegSimpleApprox_nonneg n) hmoment).symm)

include hE hν hmoment in
/-- The finite modular on the band agrees with the extended integral
modular of its coordinates, including for signed vectors. -/
theorem band_modular_eq (x : E) :
    ENNReal.ofReal (Θ.value x) = modular ν p (R.map x : R.carrier → ℝ) := by
  have hm : Θ.value x = Θ.value |x| := by
    have he : abs (abs x) = abs x := abs_of_nonneg (abs_nonneg _)
    exact le_antisymm (Θ.monotone_abs he.ge) (Θ.monotone_abs he.le)
  have habs : (R.map |x| : R.carrier → ℝ) =ᵐ[ν] fun ω => |(R.map x : R.carrier → ℝ) ω| := by
    rw [R.map.map_latticeAbs]
    exact hν.ae_eq (Lp.coeFn_abs (R.map x))
  rw [hm, band_modular_nonnegative R Θ hE ν hν p hmoment (abs_nonneg x),
    modular_congr_ae (ae_eq_refl p) habs]
  exact modular_abs ν p _

end
end Axioms2
