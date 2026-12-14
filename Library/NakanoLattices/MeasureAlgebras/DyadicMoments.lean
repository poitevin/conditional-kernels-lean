import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! Dyadic moments of finite Borel measures on compact sets of real exponents. -/

namespace NakanoLattices

open MeasureTheory Set
open scoped Topology

noncomputable section

variable {K : Set ℝ}

private def dyadicCoordinate (K : Set ℝ) : C(K, ℝ) :=
  ⟨fun q => (2 : ℝ) ^ (q : ℝ),
    (Real.continuous_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).comp continuous_subtype_val⟩

private theorem dyadicCoordinate_injective (K : Set ℝ) :
    Function.Injective (dyadicCoordinate K) := by
  apply StrictMono.injective
  intro x y hxy
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hxy

private theorem dyadicPolynomial_apply (P : Polynomial ℝ) (q : K) :
    Polynomial.aeval (dyadicCoordinate K) P q = P.eval ((2 : ℝ) ^ (q : ℝ)) := by
  exact (Polynomial.aeval_algHom_apply (ContinuousMap.evalAlgHom ℝ ℝ q)
    (dyadicCoordinate K) P).symm

private theorem dense_coordinatePolynomials [CompactSpace K] (u : C(K, ℝ))
    (hu : Function.Injective u) :
    Dense (Set.range (Polynomial.aeval u : Polynomial ℝ →ₐ[ℝ] C(K, ℝ))) := by
  let A := Algebra.adjoin ℝ ({u} : Set C(K, ℝ))
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    exact ⟨u, ⟨u, Algebra.subset_adjoin (Set.mem_singleton _), rfl⟩, fun h => hxy (hu h)⟩
  have htop := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hrange : (A : Set C(K, ℝ)) =
      Set.range (Polynomial.aeval u : Polynomial ℝ →ₐ[ℝ] C(K, ℝ)) := by
    rw [show A = (Polynomial.aeval u : Polynomial ℝ →ₐ[ℝ] C(K, ℝ)).range
      from Algebra.adjoin_singleton_eq_range_aeval ℝ u]
    rfl
  rw [← hrange]
  intro H
  change H ∈ A.topologicalClosure
  simp [htop]

private theorem dense_dyadicPolynomials [CompactSpace K] :
    Dense (Set.range (Polynomial.aeval (dyadicCoordinate K) : Polynomial ℝ →ₐ[ℝ] C(K, ℝ))) :=
  dense_coordinatePolynomials _ (dyadicCoordinate_injective K)

/-- Polynomials in the coordinate `q ↦ 2^q` uniformly approximate every
continuous real function on a compact set of exponents. -/
theorem exists_dyadicPolynomial_approx [CompactSpace K] (H : C(K, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Polynomial ℝ, ∀ q : K, |H q - P.eval ((2 : ℝ) ^ (q : ℝ))| < ε := by
  obtain ⟨_, ⟨P, rfl⟩, hP⟩ :=
    Metric.mem_closure_iff.mp (dense_dyadicPolynomials H) ε hε
  refine ⟨P, fun q => ?_⟩
  rw [← dyadicPolynomial_apply P q]
  change ‖(H - Polynomial.aeval (dyadicCoordinate K) P) q‖ < ε
  exact ((H - Polynomial.aeval (dyadicCoordinate K) P).norm_coe_le_norm q).trans_lt
    (by simpa only [dist_eq_norm] using hP)

private def integrateContinuousMap [CompactSpace K] (μ : Measure K) [IsFiniteMeasure μ] :
    C(K, ℝ) →L[ℝ] ℝ :=
  L1.integralCLM.comp (ContinuousMap.toLp 1 μ ℝ)

private theorem integrateContinuousMap_apply [CompactSpace K] (μ : Measure K) [IsFiniteMeasure μ]
    (H : C(K, ℝ)) : integrateContinuousMap μ H = ∫ q, H q ∂μ := by
  change L1.integralCLM (ContinuousMap.toLp 1 μ ℝ H) = _
  rw [← L1.integral_eq, L1.integral_eq_integral]
  exact integral_congr_ae (ContinuousMap.coeFn_toLp (𝕜 := ℝ) μ H)

private theorem dyadicCoordinate_pow (j : ℕ) (q : K) :
    (dyadicCoordinate K ^ j) q = (2 : ℝ) ^ ((j : ℝ) * (q : ℝ)) := by
  change ((2 : ℝ) ^ (q : ℝ)) ^ j = _
  rw [mul_comm, Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]

/-- Integration of a polynomial in `2^q` is the corresponding linear combination of moments. -/
theorem integral_dyadicPolynomial [CompactSpace K] (μ : Measure K) [IsFiniteMeasure μ]
    (P : Polynomial ℝ) :
    (∫ q : K, P.eval ((2 : ℝ) ^ (q : ℝ)) ∂μ) =
      ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j *
        ∫ q : K, (2 : ℝ) ^ ((j : ℝ) * (q : ℝ)) ∂μ := by
  simp_rw [← dyadicPolynomial_apply P]
  rw [← integrateContinuousMap_apply, Polynomial.aeval_eq_sum_range, map_sum]
  simp only [map_smul, smul_eq_mul, integrateContinuousMap_apply, dyadicCoordinate_pow]

/-- A uniform error in the polynomial approximation contributes at most
that error times the total mass to the integral. -/
theorem integral_dyadicPolynomial_error_le [CompactSpace K] (μ : Measure K) [IsFiniteMeasure μ]
    (H : C(K, ℝ)) (P : Polynomial ℝ) {ε : ℝ}
    (hP : ∀ q : K, |H q - P.eval ((2 : ℝ) ^ (q : ℝ))| ≤ ε) :
    |(∫ q, H q ∂μ) -
        ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j *
          ∫ q : K, (2 : ℝ) ^ ((j : ℝ) * (q : ℝ)) ∂μ| ≤ ε * (μ univ).toReal := by
  let V : C(K, ℝ) := Polynomial.aeval (dyadicCoordinate K) P
  have hV (q : K) : V q = P.eval ((2 : ℝ) ^ (q : ℝ)) := dyadicPolynomial_apply P q
  rw [← integral_dyadicPolynomial μ P]
  simp_rw [← hV]
  rw [← integrateContinuousMap_apply μ H, ← integrateContinuousMap_apply μ V,
    ← map_sub, integrateContinuousMap_apply]
  exact norm_integral_le_of_norm_le_const (f := fun q : K => (H - V) q) (C := ε)
    (ae_of_all μ (by simpa only [Real.norm_eq_abs, ContinuousMap.sub_apply, hV] using hP))

/-- The powers of a continuous injective real coordinate determine a finite
Borel measure on a compact set. -/
private theorem measure_eq_of_coordinateMoments_eq [CompactSpace K] {μ ν : Measure K}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (u : C(K, ℝ)) (hu : Function.Injective u)
    (h : ∀ j : ℕ, (∫ q : K, (u q) ^ j ∂μ) = ∫ q : K, (u q) ^ j ∂ν) :
    μ = ν := by
  have hpow (j : ℕ) : integrateContinuousMap μ (u ^ j) = integrateContinuousMap ν (u ^ j) := by
    simpa only [integrateContinuousMap_apply, ContinuousMap.pow_apply] using h j
  have hclosed : IsClosed {H : C(K, ℝ) | integrateContinuousMap μ H = integrateContinuousMap ν H} :=
    isClosed_eq (integrateContinuousMap μ).continuous (integrateContinuousMap ν).continuous
  have hpoly : Set.range (Polynomial.aeval u : Polynomial ℝ →ₐ[ℝ] C(K, ℝ)) ⊆
      {H : C(K, ℝ) | integrateContinuousMap μ H = integrateContinuousMap ν H} := by
    rintro _ ⟨P, rfl⟩
    simp only [mem_setOf_eq, Polynomial.aeval_eq_sum_range, map_sum, map_smul, hpow]
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hf := closure_minimal hpoly hclosed (dense_coordinatePolynomials u hu f.toContinuousMap)
  simpa only [mem_setOf_eq, integrateContinuousMap_apply] using hf

/-- The moments `∫ b^(j*q) dμ(q)` at all nonnegative integers determine a
finite Borel measure for any positive base distinct from one. -/
theorem measure_eq_of_rpowMoments_eq [CompactSpace K] {μ ν : Measure K}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {b : ℝ} (hb : 0 < b) (hb₁ : b ≠ 1)
    (h : ∀ j : ℕ, (∫ q : K, b ^ ((j : ℝ) * (q : ℝ)) ∂μ) =
      ∫ q : K, b ^ ((j : ℝ) * (q : ℝ)) ∂ν) :
    μ = ν := by
  let u : C(K, ℝ) := ⟨fun q => b ^ (q : ℝ),
    (Real.continuous_const_rpow hb.ne').comp continuous_subtype_val⟩
  have hu : Function.Injective u := fun _ _ heq =>
    Subtype.ext ((Real.rpow_right_inj hb hb₁).mp heq)
  apply measure_eq_of_coordinateMoments_eq u hu
  intro j
  change (∫ q : K, (b ^ (q : ℝ)) ^ j ∂μ) = ∫ q : K, (b ^ (q : ℝ)) ^ j ∂ν
  simpa only [mul_comm (j : ℝ), Real.rpow_mul_natCast hb.le] using h j

/-- The moments `∫ 2^(j*q) dμ(q)` at all nonnegative integers determine a
finite Borel measure on a compact set of real exponents. -/
theorem measure_eq_of_dyadicMoments_eq [CompactSpace K] {μ ν : Measure K}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ j : ℕ, (∫ q : K, (2 : ℝ) ^ ((j : ℝ) * (q : ℝ)) ∂μ) =
      ∫ q : K, (2 : ℝ) ^ ((j : ℝ) * (q : ℝ)) ∂ν) :
    μ = ν :=
  measure_eq_of_rpowMoments_eq (by norm_num) (by norm_num) h

end
end NakanoLattices
