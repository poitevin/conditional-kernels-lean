import Axioms2.BandModular
import Nakano.Analysis.LuxemburgLattice

/-! The Luxemburg isometry associated with a band modular identity, and
surjectivity by bounded truncation in the target space. -/

namespace Axioms2

open Set Filter MeasureTheory GurarijBanachLattice Nakano.Analysis
open scoped ENNReal Topology

noncomputable section

/-- A linear map that preserves and reflects the closed unit ball preserves the norm. -/
theorem norm_map_of_unitBall_iff {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (J : E →ₗ[ℝ] F) (hunit : ∀ x, ‖J x‖ ≤ 1 ↔ ‖x‖ ≤ 1) (x : E) :
    ‖J x‖ = ‖x‖ := by
  have hscale (c : ℝ) (hc : 0 < c) : ‖J x‖ ≤ c ↔ ‖x‖ ≤ c := by
    simpa only [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc),
      inv_mul_le_one₀ hc] using hunit (c⁻¹ • x)
  apply le_antisymm <;> apply le_of_forall_pos_le_add
  · intro ε hε
    exact (hscale _ (add_pos_of_nonneg_of_pos (norm_nonneg _) hε)).mpr
      (le_add_of_nonneg_right hε.le)
  · intro ε hε
    exact (hscale _ (add_pos_of_nonneg_of_pos (norm_nonneg _) hε)).mp
      (le_add_of_nonneg_right hε.le)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  {u : E} (R : BandRepresentation E u)

local instance bandNakanoMeasurable : MeasurableSpace R.carrier := R.measurable

variable (ν : Measure R.carrier)

private def bandAECoordinate (x : E) : R.carrier →ₘ[ν] ℝ :=
  AEEqFun.mk (R.map x : R.carrier → ℝ)
    (Lp.stronglyMeasurable (R.map x)).aestronglyMeasurable

private theorem ae_bandAECoordinate (x : E) :
    (bandAECoordinate R ν x : R.carrier → ℝ) =ᵐ[ν] (R.map x : R.carrier → ℝ) :=
  AEEqFun.coeFn_mk _ _

variable (hν : ν ≪ R.measure)

private def bandAEMap : E →ₗ[ℝ] (R.carrier →ₘ[ν] ℝ) where
  toFun := bandAECoordinate R ν
  map_add' x y := by
    have h := ae_bandAECoordinate R ν (x + y)
    rw [R.map.map_add] at h
    apply AEEqFun.ext
    filter_upwards [h, ae_bandAECoordinate R ν x, ae_bandAECoordinate R ν y,
      hν.ae_eq (Lp.coeFn_add (R.map x) (R.map y)),
      AEEqFun.coeFn_add (bandAECoordinate R ν x) (bandAECoordinate R ν y)]
      with ω hxy hx hy h₁ h₂
    rw [hxy, h₁, h₂, Pi.add_apply, Pi.add_apply, hx, hy]
  map_smul' c x := by
    have h := ae_bandAECoordinate R ν (c • x)
    rw [R.map.map_smul] at h
    apply AEEqFun.ext
    filter_upwards [h, ae_bandAECoordinate R ν x, hν.ae_eq (Lp.coeFn_smul c (R.map x)),
      AEEqFun.coeFn_smul c (bandAECoordinate R ν x)] with ω hcx hx h₁ h₂
    change (bandAECoordinate R ν (c • x) : R.carrier → ℝ) ω =
      ((c • bandAECoordinate R ν x : R.carrier →ₘ[ν] ℝ) : R.carrier → ℝ) ω
    rw [hcx, h₁, h₂, Pi.smul_apply, Pi.smul_apply, hx]

variable (p : Exponent R.carrier) (θ : E → ℝ)
  (hmod : ∀ x, ENNReal.ofReal (θ x) = modular ν p (R.map x : R.carrier → ℝ))
  (hunit : ∀ x, ‖x‖ ≤ 1 ↔ θ x ≤ 1)

include hmod in
private theorem bandAECoordinate_modular (x : E) :
    p.modular ν (bandAECoordinate R ν x) = ENNReal.ofReal (θ x) :=
  (modular_congr_ae (ae_eq_refl p) (ae_bandAECoordinate R ν x)).trans (hmod x).symm

private def bandNakanoLinearMap : E →ₗ[ℝ] p.Space ν :=
  (bandAEMap R ν hν).codRestrict (p.finiteModularSubmodule ν) fun x => by
    change p.modular ν (bandAECoordinate R ν x) < ∞
    rw [bandAECoordinate_modular R ν p θ hmod]
    exact ENNReal.ofReal_lt_top

/-- The coordinate map into the Luxemburg space is a lattice-linear
isometry once the modular and closed unit-ball identities are known. -/
def bandNakanoIsometry : LatticeLinearIsometry E (p.Space ν) where
  toLinearIsometry :=
    { toLinearMap := bandNakanoLinearMap R ν hν p θ hmod
      norm_map' := norm_map_of_unitBall_iff _ (fun y => by
        rw [Exponent.Space.norm_eq_luxemburgGauge, p.luxemburgGauge_le_one_iff_modular_le_one]
        change p.modular ν (bandAECoordinate R ν y) ≤ 1 ↔ _
        rw [bandAECoordinate_modular R ν p θ hmod, ENNReal.ofReal_le_one, ← hunit]) }
  map_latticeAbs' := by
    intro x
    apply Subtype.ext
    change bandAECoordinate R ν |x| = (|bandAECoordinate R ν x| : R.carrier →ₘ[ν] ℝ)
    have h := ae_bandAECoordinate R ν |x|
    rw [R.map.map_latticeAbs] at h
    apply AEEqFun.ext
    filter_upwards [h, ae_bandAECoordinate R ν x,
      hν.ae_eq (Lp.coeFn_abs (R.map x)), AEEqFun.coeFn_abs (bandAECoordinate R ν x)]
      with ω h₁ hx h₂ h₃
    rw [h₁, h₂, h₃, hx]

local notation "J" => bandNakanoIsometry R ν hν p θ hmod hunit

theorem ae_bandNakanoIsometry (x : E) :
    ((J x).1 : R.carrier → ℝ) =ᵐ[ν] (R.map x : R.carrier → ℝ) :=
  ae_bandAECoordinate R ν x

theorem bandNakanoIsometry_modular (x : E) :
    p.modular ν (J x).1 = ENNReal.ofReal (θ x) :=
  bandAECoordinate_modular R ν p θ hmod x

/-- Solidity and the image of the unit put every bounded measurable
function in the coordinates, up to almost-everywhere equality. -/
private theorem exists_coordinate_of_bounded {f : R.carrier → ℝ} (hf : Measurable f)
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ ω, |f ω| ≤ b) :
    ∃ x : E, (R.map x : R.carrier → ℝ) =ᵐ[R.measure] f := by
  letI := R.finite
  have hm : MemLp f 1 R.measure := MemLp.of_bound hf.aestronglyMeasurable b
    (Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using h ω)
  let g := hm.toLp f
  have hg : |g| ≤ |R.map (b • u)| := by
    apply (Lp.coeFn_le _ _).mp
    rw [R.map.map_smul]
    filter_upwards [Lp.coeFn_abs g, Lp.coeFn_abs (b • R.map u),
      hm.coeFn_toLp, Lp.coeFn_smul b (R.map u), R.map_unit]
      with ω hg hbu hgf hs hu
    rw [hg, hbu, hgf, hs, Pi.smul_apply, hu, smul_eq_mul, mul_one, abs_of_nonneg hb]
    exact h ω
  obtain ⟨x, hx⟩ := R.solid (b • u) g hg
  exact ⟨x, hx ▸ hm.coeFn_toLp⟩

private theorem abs_clip_le (b x : ℝ) (hb : 0 ≤ b) :
    |min b (max (-b) x)| ≤ b :=
  abs_le.mpr ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩

private theorem abs_sub_clip_le (b x : ℝ) (hb : 0 ≤ b) :
    |x - min b (max (-b) x)| ≤ |x| := by
  by_cases hl : x ≤ -b
  · rw [max_eq_left hl, min_eq_right (by linarith : -b ≤ b),
      abs_of_nonpos (sub_nonpos.mpr hl), abs_of_nonpos (by linarith : x ≤ 0)]
    linarith
  · rw [max_eq_right (le_of_not_ge hl)]
    by_cases hu : x ≤ b
    · rw [min_eq_right hu, sub_self, abs_zero]
      exact abs_nonneg _
    · have hu' := le_of_not_ge hu
      rw [min_eq_left hu', abs_of_nonneg (sub_nonneg.mpr hu'), abs_of_nonneg (hb.trans hu')]
      linarith

/-- Bounded truncations of any finite-modular target vector are in the
range of the coordinate map and approach that vector in Luxemburg norm.
Completeness of the source then gives surjectivity. -/
theorem bandNakanoIsometry_surjective [CompleteSpace E] : Function.Surjective J := by
  classical
  intro g
  let G := (g.1 : R.carrier → ℝ)
  let f (n : ℕ) (ω : R.carrier) := min (n : ℝ) (max (-(n : ℝ)) (G ω))
  have hfm (n : ℕ) : Measurable (f n) :=
    measurable_const.min (measurable_const.max g.1.measurable)
  choose x hx using fun n : ℕ =>
    exists_coordinate_of_bounded R (hfm n) (Nat.cast_nonneg n)
      (fun ω => abs_clip_le n (G ω) (Nat.cast_nonneg n))
  have hcoord (n : ℕ) : ((J (x n)).1 : R.carrier → ℝ) =ᵐ[ν] f n :=
    (ae_bandNakanoIsometry R ν hν p θ hmod hunit (x n)).trans (hν.ae_eq (hx n))
  have ht : Tendsto (fun n => J (x n)) atTop (𝓝 g) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let c := ε / 2
    have hc : 0 < c := half_pos hε
    let F (n : ℕ) (ω : R.carrier) := c⁻¹ * (G ω - f n ω)
    let H (ω : R.carrier) := c⁻¹ * G ω
    have hFm (n : ℕ) : Measurable (F n) := measurable_const.mul (g.1.measurable.sub (hfm n))
    have hfin : modular ν p H ≠ ∞ := by
      have h := p.memFinite_smul g.property c⁻¹
      have he : ((c⁻¹ • g.1 : R.carrier →ₘ[ν] ℝ) : R.carrier → ℝ) =ᵐ[ν] H :=
        AEEqFun.coeFn_smul c⁻¹ g.1
      change p.modular ν (c⁻¹ • g.1) < ∞ at h
      rw [Exponent.modular, modular_congr_ae (ae_eq_refl p) he] at h
      exact h.ne
    have hdom (n : ℕ) (ω : R.carrier) : variablePower p (F n) ω ≤ variablePower p H ω := by
      apply variablePower_mono p _ _ ω (p.nonneg ω)
      change |c⁻¹ * (G ω - f n ω)| ≤ |c⁻¹ * G ω|
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_sub_clip_le n (G ω) (Nat.cast_nonneg n)) (abs_nonneg _)
    have hlim : Tendsto (fun n => modular ν p (F n)) atTop (𝓝 0) := by
      have h := tendsto_lintegral_of_dominated_convergence (μ := ν)
        (f := fun _ => 0) (variablePower p H)
        (fun n => variablePower_measurable p.measurable_toFun (hFm n) p.one_le)
        (fun n => Eventually.of_forall (hdom n)) hfin ?_
      · simpa only [lintegral_zero] using h
      · exact Eventually.of_forall fun ω => by
          obtain ⟨k, hk⟩ := exists_nat_gt |G ω|
          apply tendsto_const_nhds.congr'
          apply eventually_atTop.mpr
          refine ⟨k, fun n hn => ?_⟩
          have habs : |G ω| ≤ (n : ℝ) := hk.le.trans (by exact_mod_cast hn)
          have hclip : f n ω = G ω := by
            change min (n : ℝ) (max (-(n : ℝ)) (G ω)) = G ω
            rw [max_eq_right (abs_le.mp habs).1, min_eq_right (abs_le.mp habs).2]
          simp [F, hclip, variablePower, ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le (p.one_le ω))]
    have hbound := hlim.eventually (Iio_mem_nhds (show (0 : ℝ≥0∞) < 1 from zero_lt_one))
    filter_upwards [hbound] with n hn
    let z : p.Space ν := c⁻¹ • (g - J (x n))
    have hz : (z.1 : R.carrier → ℝ) =ᵐ[ν] F n := by
      filter_upwards [AEEqFun.coeFn_smul c⁻¹ (g.1 - (J (x n)).1),
        AEEqFun.coeFn_sub g.1 (J (x n)).1, hcoord n] with ω hs hsub hfn
      change ((c⁻¹ • (g.1 - (J (x n)).1) : R.carrier →ₘ[ν] ℝ) : R.carrier → ℝ) ω = F n ω
      rw [hs, Pi.smul_apply, smul_eq_mul, hsub, Pi.sub_apply, hfn]
    have hmod' : p.modular ν z.1 ≤ 1 :=
      (modular_congr_ae (ae_eq_refl p) hz).trans_le hn.le
    have hnorm : ‖z‖ ≤ 1 := (p.luxemburgGauge_le_one_iff_modular_le_one ν z).mpr hmod'
    change ‖c⁻¹ • (g - J (x n))‖ ≤ 1 at hnorm
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc), inv_mul_le_one₀ hc] at hnorm
    rw [dist_eq_norm, norm_sub_rev]
    exact hnorm.trans_lt (half_lt_self hε)
  have hclosed : IsClosed (range (J : E → p.Space ν)) :=
    (J).toLinearIsometry.isometry.isClosedEmbedding.isClosed_range
  exact hclosed.mem_of_tendsto ht (Eventually.of_forall fun n => ⟨x n, rfl⟩)

/-- A full Nakano representation in the same coordinates as the given
principal-band function-space representation. -/
structure BandNakanoRepresentation (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] (u : E) (θ : E → ℝ) where
  coordinates : BandRepresentation E u
  measure : @Measure coordinates.carrier coordinates.measurable
  finite : IsFiniteMeasure measure
  absolutelyContinuous : measure ≪ coordinates.measure
  control_absolutelyContinuous : coordinates.measure ≪ measure
  exponent : @Exponent coordinates.carrier coordinates.measurable
  map : letI := coordinates.measurable; LatticeLinearIsometry E (exponent.Space measure)
  surjective : Function.Surjective map
  modular_eq : ∀ x, exponent.modular measure (map x).1 = ENNReal.ofReal (θ x)
  coordinate_ae : ∀ x,
    ((map x).1 : coordinates.carrier → ℝ) =ᵐ[measure] (coordinates.map x : coordinates.carrier → ℝ)

end
end Axioms2
