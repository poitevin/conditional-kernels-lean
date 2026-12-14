import NakanoLattices.MeasureAlgebras.BooleanNakanoCompleteness
import NakanoLattices.MeasureAlgebras.RationalCutsQuotient
import NakanoFoundations.EssentialRange

namespace NakanoLattices

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option autoImplicit false

variable {C : Type*} [BooleanAlgebra C] {cSup : (ℕ → C) → C}
  {hcSup : ∀ a, IsLUB (range a) (cSup a)}
  {m : BooleanSigmaMeasureData C cSup} {p : BooleanNakanoExponent cSup hcSup}
local notation "Θ" => booleanNakanoModular cSup hcSup m
local notation "eval" => booleanScalarEvaluation cSup hcSup

/-- Proposition 2.2. The completeness instance is constructed by convergence
of absolutely summable series of cut scalars. -/
theorem paper_complete : CompleteSpace (BooleanNakanoSpace m p) := inferInstance

private theorem coordinate_eval {Z : Type*} [MeasurableSpace Z]
    (β : SigmaBooleanEvaluation Z C cSup) (g : Z → ℝ) (hg : Measurable g) :
    eval (coordinateScalar β hcSup g hg).toRational = β.comap g hg := by
  apply SigmaBooleanEvaluation.eq_of_values cSup
  funext A hA
  apply SigmaBooleanEvaluation.value_eq_of_ratUpperCuts
  intro q
  rw [booleanScalarEvaluation_cut]
  rfl

/-- Equation (finite-cuts), including thresholds strictly between zero and one. -/
theorem paper_finite_cuts (v : BooleanNakanoSpace m p) {t : ℝ} (ht : 0 < t) :
    m.mass ((eval v.scalar).value {z | t < |z|} (measurableSet_lt measurable_const measurable_id.abs)) ≤
      Θ v.scalar p.scalar / ENNReal.ofReal (min (t ^ p.lower) (t ^ p.upper)) ∧
    Θ v.scalar p.scalar / ENNReal.ofReal (min (t ^ p.lower) (t ^ p.upper)) < ∞ := by
  have ht' := ENNReal.ofReal_pos.mpr
    (lt_min (Real.rpow_pos_of_pos ht p.lower) (Real.rpow_pos_of_pos ht p.upper))
  refine ⟨(ENNReal.le_div_iff_mul_le (Or.inl ht'.ne') (Or.inl ENNReal.ofReal_ne_top)).mpr ?_,
    ENNReal.div_lt_top v.finite_modular.ne ht'.ne'⟩
  let f := v.scalar
  let u : Fin 2 → IntrinsicRationalScalar C ⊥ ⊤ := ![f, p.scalar]
  let β := intrinsicJointBorel cSup hcSup u
  let x : (Fin 2 → ℝ) → ℝ := Function.eval 0
  let q : (Fin 2 → ℝ) → ℝ := Function.eval 1
  have hx : Measurable x := measurable_pi_apply 0
  have hq : Measurable q := measurable_pi_apply 1
  have hfx : (coordinateScalar β hcSup x hx).toRational = f :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut cSup hcSup u 0)
  have hpq : (coordinateScalar β hcSup q hq).toRational = p.scalar :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut cSup hcSup u 1)
  let A := {z | t < |x z|}
  let D := q ⁻¹' Icc p.lower p.upper
  have hA : MeasurableSet A := measurableSet_lt measurable_const hx.abs
  have hD : MeasurableSet D := hq measurableSet_Icc
  have hfull : β.value D hD = ⊤ := by
    let γ := β.comap q hq
    have he := γ.value_eq_of_ratUpperCuts (booleanScalarEvaluation cSup hcSup p.scalar)
      (fun r => (intrinsicJointBorel_coordinateCut cSup hcSup u 1 r).trans
        (booleanScalarEvaluation_cut cSup hcSup p.scalar r).symm) (measurableSet_Icc (a := p.lower) (b := p.upper))
    exact he.trans p.full
  have hmass : coordinateDistribution β hcSup m (A ∩ D) =
      m.mass ((eval f).value {z | t < |z|} (measurableSet_lt measurable_const measurable_id.abs)) := by
    rw [coordinateDistribution_apply _ hcSup m (hA.inter hD), β.map_inter hcSup A D hA hD, hfull,
      inf_top_eq, ← hfx, coordinate_eval]
    rfl
  change m.mass ((eval f).value _ _) * _ ≤ Θ f p.scalar
  rw [← hmass, mul_comm, ← lintegral_indicator_const (hA.inter hD), ← hfx, ← hpq,
    booleanNakanoModular_coordinate]
  apply lintegral_mono
  intro z
  by_cases hz : z ∈ A ∩ D
  · rw [indicator_of_mem hz]
    have hzx : t < |x z| := hz.1
    have hzq : q z ∈ Icc p.lower p.upper := hz.2
    dsimp only
    rw [max_eq_right (p.one_le_lower.trans hzq.1)]
    apply ENNReal.ofReal_le_ofReal
    refine le_trans ?_ (Real.rpow_le_rpow ht.le hzx.le (zero_le_one.trans (p.one_le_lower.trans hzq.1)))
    rcases le_total 1 t with h | h
    · exact (min_le_left _ _).trans (Real.rpow_le_rpow_of_exponent_le h hzq.1)
    · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_exponent_ge ht h hzq.2)
  · rw [indicator_of_notMem hz]
    exact zero_le _

theorem paper_sigmaFinite_support (v : BooleanNakanoSpace m p) :
    ∃ b : {q : ℚ // 0 < q} → C, (∀ q, m.mass (b q) < ∞) ∧
      IsLUB (range b) (booleanScalarSupport cSup hcSup v.scalar) := by
  let s (q : {q : ℚ // 0 < q}) := {z : ℝ | (q.1 : ℝ) < |z|}
  have hs (q) : MeasurableSet (s q) := measurableSet_lt measurable_const measurable_id.abs
  refine ⟨fun q => (eval v.scalar).value (s q) (hs q), ?_, ?_⟩
  · intro q
    have h := paper_finite_cuts v (t := (q.1 : ℝ)) (by exact_mod_cast q.2)
    exact h.1.trans_lt h.2
  · have he : (⋃ q, s q) = {z : ℝ | z ≠ 0} := by
      ext z
      rw [mem_iUnion, mem_setOf_eq, ← abs_pos]
      constructor
      · rintro ⟨q, hq⟩
        exact lt_trans (by exact_mod_cast q.2 : (0 : ℝ) < q.1) hq
      · intro hz
        obtain ⟨q, h, ht⟩ := exists_rat_btwn hz
        exact ⟨⟨q, by exact_mod_cast h⟩, ht⟩
    letI : Nonempty {q : ℚ // 0 < q} := ⟨⟨1, one_pos⟩⟩
    have h := coordinate_isLUB_iUnion (eval v.scalar) hcSup s hs
    have hv : (eval v.scalar).value (⋃ q, s q) (MeasurableSet.iUnion hs) =
        booleanScalarSupport cSup hcSup v.scalar := by
      unfold booleanScalarSupport
      congr 1
    rwa [hv] at h

variable {Z : Type*} [MeasurableSpace Z] (β : SigmaBooleanEvaluation Z C cSup)
  (ν : Measure Z) (hν : ∀ A, ∀ hA : MeasurableSet A, m.mass (β.value A hA) = ν A)
local notation "cutOf" => fun g hg => IntrinsicRealScalar.toRational (coordinateScalar β hcSup g hg)

include hν

/-- Order in the quotient of a supplied space, including equality modulo null sets. -/
theorem paper_cut_order (f g : Z → ℝ) (hf : Measurable f) (hg : Measurable g) :
    cutOf f hf ≤ cutOf g hg ↔ f ≤ᵐ[ν] g := by
  rw [coordinateScalar_le_iff, ← m.mass_eq_zero_iff, hν, Filter.EventuallyLE, ae_iff]
  simp only [not_le]

theorem paper_essential_range (g : Z → ℝ) (hg : Measurable g) (K : Set ℝ) :
    sigmaBooleanEssentialRange (eval (cutOf g hg)) K =
      {q | q ∈ K ∧ ∀ ε : ℝ, 0 < ε → ν (g ⁻¹' Metric.ball q ε) ≠ 0} := by
  rw [coordinate_eval]
  ext q
  simp only [sigmaBooleanEssentialRange, mem_setOf_eq, ne_eq, ← m.mass_eq_zero_iff,
    SigmaBooleanEvaluation.comap, hν]

theorem paper_modular (f g : Z → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hg₁ : ∀ᵐ z ∂ν, 1 ≤ g z) :
    Θ (cutOf f hf) (cutOf g hg) = ∫⁻ z, ENNReal.ofReal (|f z| ^ g z) ∂ν := by
  have he : coordinateDistribution β hcSup m = ν := by
    ext A hA
    rw [coordinateDistribution_apply _ hcSup m hA, hν]
  rw [booleanNakanoModular_coordinate, he]
  apply lintegral_congr_ae
  filter_upwards [hg₁] with z hz
  rw [max_eq_right hz]

/-- Lifting the rational cuts gives an actual representative of each vector.
Finiteness of its variable-power integral follows from the same comparison. -/
theorem paper_quotient_onto
    (hβ : ∀ b : C, ∃ A : Set Z, ∃ hA : MeasurableSet A, β.value A hA = b)
    (g : Z → ℝ) (hg : Measurable g) (hg₁ : ∀ᵐ z ∂ν, 1 ≤ g z)
    (hp : cutOf g hg = p.scalar) (v : BooleanNakanoSpace m p) :
    ∃ f : Z → ℝ, ∃ hf : Measurable f, cutOf f hf = v.scalar ∧
      (∫⁻ z, ENNReal.ofReal (|f z| ^ g z) ∂ν) < ∞ := by
  obtain ⟨f,hf,h⟩ := exists_measurable_of_rationalCuts_quotient hcSup β hβ v.scalar
  have he : cutOf f hf = v.scalar := IntrinsicRationalScalar.ext h
  refine ⟨f,hf,he,?_⟩
  rw [← paper_modular β ν hν f g hf hg hg₁, he, hp]
  exact v.finite_modular

theorem paper_gauge (f g : Z → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hg₁ : ∀ᵐ z ∂ν, 1 ≤ g z) :
    booleanNakanoLuxemburgGauge cSup hcSup m (cutOf f hf) (cutOf g hg) =
      sInf {t : ℝ | 0 < t ∧ (∫⁻ z, ENNReal.ofReal (|f z / t| ^ g z) ∂ν) ≤ 1} := by
  unfold booleanNakanoLuxemburgGauge
  congr 1
  ext t
  simp only [mem_setOf_eq, booleanScalarSmul_coordinate,
    paper_modular β ν hν _ g _ hg hg₁, div_eq_inv_mul]

end
end NakanoLattices
