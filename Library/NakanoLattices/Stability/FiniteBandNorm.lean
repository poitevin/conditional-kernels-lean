import NakanoLattices.MeasureAlgebras.BooleanNakanoEventPieces
import NakanoLattices.Stability.FiniteBandLuxemburg

/-! The power sum and Luxemburg norm on a finite partition into exponent bands (§5.4). -/

namespace NakanoLattices.BooleanNakanoSpace

open Function MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {C : Type*} [BooleanAlgebra C] {cSup : (ℕ → C) → C}
  {hcSup : ∀ u, IsLUB (range u) (cSup u)} {m : BooleanSigmaMeasureData C cSup}
  {p : BooleanNakanoExponent cSup hcSup}

local notation "X" => BooleanNakanoSpace m p
local notation "Θ" => cutModular (m := m) (p := p)

/-- The original Boolean event on which the exponent has the given value. -/
def exponentLevel (p : BooleanNakanoExponent cSup hcSup) (d : ℝ) : C :=
  (booleanScalarEvaluation cSup hcSup p.scalar).value {d} (measurableSet_singleton d)

private theorem modular_smul_of_support_le_exponentLevel (x : X) {d : ℝ}
    (hx : booleanScalarSupport cSup hcSup x.scalar ≤ exponentLevel p d) {t : ℝ} (ht : 0 < t) :
    Θ (t • x) = ENNReal.ofReal (t ^ d) * Θ x := by
  have h₁ : Icc p.lower p.upper ⊆ Ici 1 := fun _ h => p.one_le_lower.trans h.1
  have hd := ae_mem_of_support_le_exponentEvent cSup hcSup m x.scalar p.scalar measurableSet_Icc
    p.full (measurableSet_singleton d) hx
  rw [cutModular, scalar_smul, booleanNakanoModular_smul_eq_lintegral cSup hcSup m x.scalar p.scalar
    measurableSet_Icc h₁ p.full ht]
  calc
    _ = ∫⁻ _ : Icc p.lower p.upper, ENNReal.ofReal (t ^ d)
        ∂booleanExponentDistribution cSup hcSup m x.scalar p.scalar (Icc p.lower p.upper) := by
      apply lintegral_congr_ae
      filter_upwards [hd] with q hq
      rw [show (q : ℝ) = d from hq]
    _ = _ := by
      rw [lintegral_const, booleanExponentDistribution_univ cSup hcSup m _ _ measurableSet_Icc h₁ p.full]

/-- On a constant-exponent support the modular is the norm to that exponent. -/
theorem modular_eq_norm_rpow_of_support_le_exponentLevel (x : X) {d : ℝ} (hd : 1 ≤ d)
    (hx : booleanScalarSupport cSup hcSup x.scalar ≤ exponentLevel p d) :
    Θ x = ENNReal.ofReal (‖x‖ ^ d) := by
  by_cases hx₀ : x = 0
  · simp [hx₀, cutModular, booleanNakanoModular_zero, Real.zero_rpow (zero_lt_one.trans_le hd).ne']
  have hn := norm_pos_iff.mpr hx₀
  let u := ‖x‖⁻¹ • x
  have hsupport : booleanScalarSupport cSup hcSup u.scalar ≤ exponentLevel p d := by
    dsimp [u]
    rw [booleanScalarSupport_smul_of_ne_zero cSup hcSup (inv_ne_zero hn.ne')]
    exact hx
  have hu : Θ u = 1 := by
    apply (booleanNakanoLuxemburgGauge_normalizes cSup hcSup m p.scalar p.one_le_lower
      p.lower_le_upper p.full x.scalar x.finite_modular (fun h => hx₀ (ext h))).2
  have hscale : ‖x‖ • u = x := by
    dsimp [u]
    rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have h := modular_smul_of_support_le_exponentLevel u hsupport hn
  simpa only [hscale, hu, mul_one] using h

/-- The modular on any finite Boolean partition is the sum of the projected modulars. -/
theorem modular_eq_sum_eventProjections {ι : Type*} [Fintype ι] (x : X) (events : ι → C)
    (hdis : Pairwise (Disjoint on events)) (hcover : Finset.univ.sup events = ⊤) :
    Θ x = ∑ i, Θ (eventProjection (events i) x) := by
  let w := booleanNakanoPower cSup hcSup x.scalar p.scalar
  have htotal : Θ x = booleanWeightedEventMass cSup hcSup m w ⊤ := by
    rw [booleanWeightedEventMass_eq_lintegral]
    simp only [top_inf_eq]
    rfl
  rw [htotal]
  simp only [modular_eventProjection, booleanWeightedEventMass_eq_lintegral]
  let b (t : ℝ) := (booleanScalarReal cSup hcSup w).cut t
  have hparts (t : ℝ) :
      m.mass (⊤ ⊓ b t) = ∑ i, m.mass (events i ⊓ b t) := calc
    _ = m.mass (Finset.univ.sup events ⊓ b t) := congrArg (fun e => m.mass (e ⊓ b t)) hcover.symm
    _ = _ := by
      rw [Finset.sup_inf_distrib_right, booleanMeasureMass_finset_sup cSup hcSup]
      exact fun i j hij => (hdis hij).mono inf_le_left inf_le_left
  change (∫⁻ t in Ioi (0 : ℝ), m.mass (⊤ ⊓ b t)) =
    ∑ i, ∫⁻ t in Ioi (0 : ℝ), m.mass (events i ⊓ b t)
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), ∑ i, m.mass (events i ⊓ b t) := lintegral_congr hparts
    _ = _ := by
      apply lintegral_finset_sum'
      intro i _
      apply Measurable.aemeasurable
      apply Antitone.measurable
      intro s t hst
      exact booleanMeasureMass_mono cSup hcSup m
        (inf_le_inf_left _ ((booleanScalarReal cSup hcSup w).antitone_cut hst))

/-- A finite partition of the original algebra into constant-exponent bands. -/
structure FiniteExponentBands (p : BooleanNakanoExponent cSup hcSup) (ι : Type*) [Fintype ι] where
  event : ι → C
  exponent : ι → ℝ
  one_le : ∀ i, 1 ≤ exponent i
  disjoint : Pairwise (Disjoint on event)
  cover : Finset.univ.sup event = ⊤
  constant_on : ∀ i, event i ≤ exponentLevel p (exponent i)

namespace FiniteExponentBands

variable {ι : Type*} [Fintype ι]

/-- The exponent level events themselves are disjoint and give the canonical bands
when their finite join is one. Bottom events are allowed. -/
def ofLevels (exponent : ι → ℝ) (hd : ∀ i, 1 ≤ exponent i) (hinj : Function.Injective exponent)
    (hcover : Finset.univ.sup (fun i => exponentLevel p (exponent i)) = ⊤) :
    FiniteExponentBands p ι where
  event i := exponentLevel p (exponent i)
  exponent := exponent
  one_le := hd
  disjoint := by
    intro i j hij
    apply disjoint_iff.mpr
    unfold exponentLevel
    rw [← (booleanScalarEvaluation cSup hcSup p.scalar).map_inter hcSup]
    have he : ({exponent i} : Set ℝ) ∩ {exponent j} = ∅ :=
      Set.disjoint_iff_inter_eq_empty.mp (disjoint_singleton.mpr (hinj.ne hij))
    simp [he, SigmaBooleanEvaluation.map_empty]
  cover := hcover
  constant_on _ := le_rfl

variable (bands : FiniteExponentBands p ι)

/-- The vector modular is the finite power sum of its band norms. -/
theorem modular_eq_sum (x : X) :
    Θ x = ∑ i, ENNReal.ofReal (‖eventProjection (bands.event i) x‖ ^ bands.exponent i) := by
  rw [modular_eq_sum_eventProjections x bands.event bands.disjoint bands.cover]
  apply Finset.sum_congr rfl
  intro i _
  exact modular_eq_norm_rpow_of_support_le_exponentLevel _ (bands.one_le i)
    ((support_eventProjection (bands.event i) x).trans_le (inf_le_left.trans (bands.constant_on i)))

/-- The real version of the power sum for the named modular predicate. -/
theorem realModular_eq_sum (x : X) :
    (Θ x).toReal = ∑ i, ‖eventProjection (bands.event i) x‖ ^ bands.exponent i := by
  rw [bands.modular_eq_sum x, ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
  simp only [ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)]

private theorem norm_scaledProjection (x : X) (i : ι) {δ : ℝ} (hδ : 0 < δ) :
    ‖eventProjection (bands.event i) (δ⁻¹ • x)‖ = ‖eventProjection (bands.event i) x‖ / δ := by
  rw [eventProjection_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le), div_eq_inv_mul]

/-- Admissible divisors are exactly those for the finite power sum. -/
theorem norm_le_iff_sum (x : X) {δ : ℝ} (hδ : 0 < δ) :
    ‖x‖ ≤ δ ↔ (∑ i, (‖eventProjection (bands.event i) x‖ / δ) ^ bands.exponent i) ≤ 1 := by
  rw [norm_le_iff_modular_inv_smul_le_one x hδ]
  have h := bands.realModular_eq_sum (δ⁻¹ • x)
  simp only [bands.norm_scaledProjection x _ hδ] at h
  rw [← h, ← ENNReal.toReal_one, ENNReal.toReal_le_toReal (finite_modular _).ne ENNReal.one_ne_top]

/-- The literal finite Luxemburg infimum in the manuscript. -/
theorem norm_eq_inf (x : X) :
    ‖x‖ = sInf {δ : ℝ | 0 < δ ∧
      (∑ i, (‖eventProjection (bands.event i) x‖ / δ) ^ bands.exponent i) ≤ 1} := by
  rw [norm_eq_gauge, booleanNakanoLuxemburgGauge]
  congr 1
  ext δ
  by_cases hδ : 0 < δ
  · simp only [mem_setOf_eq, hδ, true_and]
    exact (norm_le_iff_modular_inv_smul_le_one x hδ).symm.trans (bands.norm_le_iff_sum x hδ)
  · simp [hδ]

theorem norm_eq_finiteBandLuxemburgNorm (x : X) :
    ‖x‖ = finiteBandLuxemburgNorm bands.exponent (fun i => ‖eventProjection (bands.event i) x‖) := by
  simp only [finiteBandLuxemburgNorm, abs_of_nonneg (norm_nonneg _)]
  exact bands.norm_eq_inf x

end FiniteExponentBands
end
end NakanoLattices.BooleanNakanoSpace
