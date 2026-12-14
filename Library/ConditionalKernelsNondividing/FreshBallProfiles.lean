import ConditionalKernelsNondividing.ModularMeasureSupport
import ConditionalKernelsNondividing.SaturatedFreshProfiles

/-! Exact fresh positive exponent-law copies preserve every original
many-ball object radius, by normalization and rescaling. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic MeasureTheory Nakano.Analysis Nakano.ContinuousLogic Set
open GurarijBanachLattice

universe u v

variable {Ω : Type u} {Y : Type v} [MeasurableSpace Ω] [MeasurableSpace Y]
  {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}
  {parameters : LanguageParameters} {κ : Cardinal.{u}}

theorem exists_positive_matching_exponentLaw_disjoint_ball_of_isSaturated
    {ι : Type*} [Fintype ι]
    (hp : parameters.Compatible p) (D : Axioms2.StrictLocalization μ)
    (hμ : IsAtomlessMeasure μ) {K : Set ℝ} (hessential : p.HasEssentialRange μ K)
    (hsat : IsSaturated (standardNakanoStructure parameters p μ hp).toPrestructure κ)
    (hκ : 1 < κ) (f : ι → p.Space μ) {R : BallRadius} (z : ClosedBall (q.Space ν) R)
    (hsupport : ∀ᵐ y ∂(q.modularMeasure ν z.1 : Measure Y), q y ∈ closure K) :
    ∃ w : ClosedBall (p.Space μ) R, 0 ≤ w.1 ∧ ‖w.1‖ = ‖z.1‖ ∧
      (p.modularMeasure μ w.1 : Measure Ω).map p =
        (q.modularMeasure ν z.1 : Measure Y).map q ∧
      ∀ i, |f i| ⊓ |w.1| = 0 := by
  let c : ℝ := ((R : ℕ) : ℝ)
  have hc : 0 < c := by
    dsimp only [c]
    exact_mod_cast R.pos
  let z₀ : q.Space ν := c⁻¹ • z.1
  have hzbound : ‖z₀‖ ≤ 1 := by
    rw [show z₀ = c⁻¹ • z.1 from rfl, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
    exact (inv_mul_le_one₀ hc).mpr z.property
  have hzsupport : ∀ᵐ y ∂(q.modularMeasure ν z₀ : Measure Y), q y ∈ closure K :=
    (modularMeasure_smul_absolutelyContinuous_of_pos z.1 (inv_pos.mpr hc)).ae_le hsupport
  obtain ⟨w₀, hwpos, hwnorm, hwlaw, hwdisj⟩ :=
    exists_positive_matching_exponentLaw_disjoint_of_isSaturated hp D hμ hessential hsat hκ f
      (⟨z₀, by simpa using hzbound⟩ : ClosedBall (q.Space ν) 1) hzsupport
  have hzrecover : c • z₀ = z.1 := by
    dsimp only [z₀]
    rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  have hnorm : ‖c • w₀.1‖ = ‖z.1‖ := by
    calc
      ‖c • w₀.1‖ = ‖c‖ * ‖w₀.1‖ := norm_smul _ _
      _ = ‖c‖ * ‖z₀‖ := congrArg (fun a => ‖c‖ * a) hwnorm
      _ = ‖c • z₀‖ := (norm_smul _ _).symm
      _ = ‖z.1‖ := congrArg norm hzrecover
  let w : ClosedBall (p.Space μ) R := ⟨c • w₀.1, hnorm.le.trans z.property⟩
  refine ⟨w, smul_nonneg hc.le hwpos, hnorm, ?_, ?_⟩
  · apply map_modularMeasure_exponent_eq_of_pos_smul_modular_eq
    intro d hd
    change p.modular μ (d • (c • w₀.1) : p.Space μ).1 = q.modular ν (d • z.1 : q.Space ν).1
    calc
      _ = p.modular μ ((d * c) • w₀.1 : p.Space μ).1 := by rw [smul_smul]
      _ = q.modular ν ((d * c) • z₀ : q.Space ν).1 :=
        pos_smul_modular_eq_of_map_modularMeasure_exponent_eq hwlaw (d * c) (mul_pos hd hc)
      _ = q.modular ν (d • (c • z₀) : q.Space ν).1 :=
        congrArg (fun a : q.Space ν => q.modular ν a.1) (smul_smul d c z₀).symm
      _ = _ := congrArg (fun a : q.Space ν => q.modular ν (d • a : q.Space ν).1) hzrecover
  · intro i
    have h : LatticeDisjoint |f i| w₀.1 := by
      simpa only [LatticeDisjoint, abs_abs] using hwdisj i
    simpa only [w, LatticeDisjoint, one_smul, abs_abs] using
      LatticeDisjoint.smul (abs_nonneg (f i)) hwpos h 1 c

end ConditionalKernelsNondividing
