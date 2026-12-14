import Axioms2.SigmaNakano
import Axioms2.BandNakano

/-! Assembly of the Nakano coordinates and the finite-support density argument. -/

namespace Axioms2

open GurarijBanachLattice MeasureTheory Nakano.Analysis Filter
open scoped ENNReal Topology

noncomputable section

universe u w

/-- A global Nakano representation with a strictly localizable measure and
the original modular. -/
structure GlobalNakanoRepresentation (E : Type u) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Lattice E] (θ : E → ℝ) (lower upper : ℝ) where
  carrier : Type w
  measurable : MeasurableSpace carrier
  measure : @Measure carrier measurable
  localization : StrictLocalization.{u, w} measure
  exponent : @Exponent carrier measurable
  lower_eq : exponent.lower = lower
  upper_eq : exponent.upper = upper
  map : letI := measurable; LatticeLinearIsometry E (exponent.Space measure)
  surjective : Function.Surjective map
  modular_eq : ∀ x, exponent.modular measure (map x).1 = ENNReal.ofReal (θ x)

namespace SigmaMeasure

variable {ι : Type u} {Ω : ι → Type w} [∀ i, MeasurableSpace (Ω i)]
  (μ : ∀ i, Measure (Ω i)) (p : Exponent (Sigma Ω))
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]

variable (coordinates : ∀ i, E →ₗ[ℝ] (Ω i →ₘ[μ i] ℝ))
  (θ : E → ℝ)
  (hmod : ∀ x, p.modular (measure μ) (glue μ (fun i => coordinates i x)) =
    ENNReal.ofReal (θ x))

include hmod in
private def gluedLinearMap : E →ₗ[ℝ] p.Space (measure μ) :=
  ((glueLinear μ).comp (LinearMap.pi coordinates)).codRestrict
    (p.finiteModularSubmodule (measure μ)) fun x => by
      change p.modular (measure μ) (glue μ (fun i => coordinates i x)) < ∞
      rw [hmod]
      exact ENNReal.ofReal_lt_top

include hmod in
/-- The unit-ball identity upgrades the glued linear coordinates to an
isometry. Preservation of absolute value is checked on the fibers. -/
def gluedIsometry (hunit : ∀ x, ‖x‖ ≤ 1 ↔ θ x ≤ 1)
    (habs : ∀ i x, coordinates i |x| = |coordinates i x|) :
    LatticeLinearIsometry E (p.Space (measure μ)) where
  toLinearIsometry :=
    { toLinearMap := gluedLinearMap μ p coordinates θ hmod
      norm_map' := norm_map_of_unitBall_iff _ (fun y => by
        rw [Exponent.Space.norm_eq_luxemburgGauge, p.luxemburgGauge_le_one_iff_modular_le_one]
        change p.modular (measure μ) (glue μ (fun i => coordinates i y)) ≤ 1 ↔ _
        rw [hmod, ENNReal.ofReal_le_one, ← hunit]) }
  map_latticeAbs' x := by
    apply Subtype.ext
    change glue μ (fun i => coordinates i |x|) =
      (|(gluedLinearMap μ p coordinates θ hmod x).1| : Sigma Ω →ₘ[measure μ] ℝ)
    simp_rw [habs]
    exact glue_abs μ _

include hmod in
theorem gluedIsometry_coe (hunit : ∀ x, ‖x‖ ≤ 1 ↔ θ x ≤ 1)
    (habs : ∀ i x, coordinates i |x| = |coordinates i x|) (x : E) :
    (gluedIsometry μ p coordinates θ hmod hunit habs x).1 =
      glue μ (fun i => coordinates i x) :=
  rfl

variable {q : ∀ i, Exponent (Ω i)} (hp : ∀ i ω, p ⟨i, ω⟩ = q i ω)

include hp in
theorem fiber_memFinite (g : p.Space (measure μ)) (i : ι) :
    (q i).MemFinite (μ i) (fiber μ i g.1) := by
  have h := g.property
  change p.modular (measure μ) g.1 < ∞ at h
  rw [modular_eq_tsum μ hp] at h
  exact (ENNReal.le_tsum i).trans_lt h

omit [Lattice E] in
include hp in
open scoped Classical in
/-- An isometry from a complete space onto all finite-support coordinates
has full range, by the vanishing modular of the omitted fibers. -/
theorem surjective_of_finite_support [CompleteSpace E] (J : E →ₗᵢ[ℝ] p.Space (measure μ))
    (hfinite : ∀ (g : p.Space (measure μ)) (s : Finset ι), ∃ x : E, ∀ i,
      fiber μ i (J x).1 = if i ∈ s then fiber μ i g.1 else 0) :
    Function.Surjective J := by
  classical
  have hdense : DenseRange J := by
    refine Metric.denseRange_iff.mpr fun g ε hε => ?_
    let c : ℝ := ε / 2
    have hc : 0 < c := half_pos hε
    let g' : p.Space (measure μ) := c⁻¹ • g
    let a (i : ι) := (q i).modular (μ i) (fiber μ i g'.1)
    have ha : (∑' i, a i) ≠ ∞ := by
      rw [← modular_eq_tsum μ hp]
      exact ne_of_lt g'.property
    obtain ⟨s, hs⟩ := ((tendsto_order.mp (ENNReal.tendsto_tsum_compl_atTop_zero ha)).2
      1 zero_lt_one).exists
    obtain ⟨x, hx⟩ := hfinite g' s
    have herror : p.modular (measure μ) (g' - J x).1 ≤ 1 := by
      rw [modular_eq_tsum μ hp]
      have hterm (i : ι) :
          (q i).modular (μ i) (fiber μ i (g' - J x).1) =
            (sᶜ : Set ι).indicator a i := by
        change (q i).modular (μ i) (fiberLinear μ i (g'.1 - (J x).1)) = _
        rw [map_sub]
        change (q i).modular (μ i) (fiber μ i g'.1 - fiber μ i (J x).1) = _
        rw [hx]
        by_cases hi : i ∈ s
        · simp [hi, Exponent.modular_zero]
        · simp [hi, a]
      simp_rw [hterm]
      rw [← tsum_subtype]
      exact hs.le
    have hn : ‖g' - J x‖ ≤ 1 := by
      rw [Exponent.Space.norm_eq_luxemburgGauge, p.luxemburgGauge_le_one_iff_modular_le_one]
      exact herror
    refine ⟨c • x, ?_⟩
    rw [dist_eq_norm, map_smul]
    have hscaled : c • g' = g := by simp [g', smul_smul, hc.ne']
    nth_rw 1 [← hscaled]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc.le]
    exact (mul_le_of_le_one_right hc.le hn).trans_lt (half_lt_self hε)
  intro g
  have hrange := J.isometry.isClosedEmbedding.isClosed_range
  simpa only [hrange.closure_eq] using hdense g

end SigmaMeasure

end
end Axioms2
