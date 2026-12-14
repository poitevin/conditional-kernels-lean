import ConditionalKernelsNondividing.ConstantExponentFibers
import Axioms2.BandNakano
import Mathlib.MeasureTheory.Function.LpOrder

/-! The actual constant-exponent Nakano space is the classical real Lp
space, by an unchanged-representative linear isometric equivalence. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Nakano.Analysis
open scoped ENNReal

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (t : ℝ) (ht : 1 ≤ t)

/-- The classical Lp seminorm is the constant modular to the reciprocal
power, on the exact original real a.e. representative. -/
theorem eLpNorm_eq_constantModular_rpow (f : Ω →ₘ[μ] ℝ) :
    eLpNorm f (ENNReal.ofReal t) μ =
      (constantNakanoExponent Ω t ht).modular μ f ^ (1 / t) := by
  have htpos : 0 < t := zero_lt_one.trans_le ht
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal
    (ne_of_gt (ENNReal.ofReal_pos.mpr htpos)) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal htpos.le]
  simp only [Real.enorm_eq_ofReal_abs]
  rfl

/-- Finite constant modular is exactly finite classical Lp seminorm. -/
theorem memFinite_constant_iff_eLpNorm_lt_top (f : Ω →ₘ[μ] ℝ) :
    (constantNakanoExponent Ω t ht).MemFinite μ f ↔ eLpNorm f (ENNReal.ofReal t) μ < ∞ := by
  have htpos : 0 < t := zero_lt_one.trans_le ht
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
    (ne_of_gt (ENNReal.ofReal_pos.mpr htpos)) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal htpos.le]
  simp only [Real.enorm_eq_ofReal_abs]
  rfl

/-- For a real a.e. quotient, finite constant modular is exactly the
usual Mathlib MemLp condition on its chosen representative. -/
theorem memFinite_constant_iff_memLp (f : Ω →ₘ[μ] ℝ) :
    (constantNakanoExponent Ω t ht).MemFinite μ f ↔ MemLp (f : Ω → ℝ) (ENNReal.ofReal t) μ :=
  ⟨fun h => ⟨f.aestronglyMeasurable, (memFinite_constant_iff_eLpNorm_lt_top t ht f).mp h⟩,
    fun h => (memFinite_constant_iff_eLpNorm_lt_top t ht f).mpr h.2⟩

/-- The same real a.e. quotient gives a linear equivalence with Mathlib
Lp; no measurable representative is replaced in either direction. -/
def constantExponentLpLinearEquiv :
    (constantNakanoExponent Ω t ht).Space μ ≃ₗ[ℝ] Lp ℝ (ENNReal.ofReal t) μ where
  toFun f := ⟨f.1, (memFinite_constant_iff_eLpNorm_lt_top t ht f.1).mp f.property⟩
  invFun g := ⟨g.1, (memFinite_constant_iff_eLpNorm_lt_top t ht g.1).mpr g.property⟩
  left_inv _f := Subtype.ext rfl
  right_inv _g := Subtype.ext rfl
  map_add' _f _g := Subtype.ext rfl
  map_smul' _c _f := Subtype.ext rfl

@[simp]
theorem constantExponentLpLinearEquiv_val
    (f : (constantNakanoExponent Ω t ht).Space μ) :
    (constantExponentLpLinearEquiv t ht f).1 = f.1 := rfl

/-- The same equivalence preserves and reflects the actual lattice order. -/
def constantExponentLpOrderIso :
    (constantNakanoExponent Ω t ht).Space μ ≃o Lp ℝ (ENNReal.ofReal t) μ where
  toEquiv := (constantExponentLpLinearEquiv t ht).toEquiv
  map_rel_iff' := Iff.rfl

@[simp]
theorem constantExponentLpLinearEquiv_abs
    (f : (constantNakanoExponent Ω t ht).Space μ) :
    constantExponentLpLinearEquiv t ht |f| = |constantExponentLpLinearEquiv t ht f| :=
  Subtype.ext rfl

/-- The classical Lp and Luxemburg closed unit balls coincide. -/
theorem constantExponentLpLinearEquiv_norm_le_one_iff
    (f : (constantNakanoExponent Ω t ht).Space μ) :
    ‖constantExponentLpLinearEquiv t ht f‖ ≤ 1 ↔ ‖f‖ ≤ 1 := by
  have htpos : 0 < t := zero_lt_one.trans_le ht
  calc
    _ ↔ eLpNorm (constantExponentLpLinearEquiv t ht f) (ENNReal.ofReal t) μ ≤ 1 := by
      rw [Lp.norm_def]
      simpa only [ENNReal.toReal_one] using
        (ENNReal.toReal_le_toReal
          (Lp.eLpNorm_ne_top (constantExponentLpLinearEquiv t ht f)) ENNReal.one_ne_top)
    _ ↔ eLpNorm f.1 (ENNReal.ofReal t) μ ≤ 1 := Iff.rfl
    _ ↔ (constantNakanoExponent Ω t ht).modular μ f.1 ^ (1 / t) ≤ 1 := by
      rw [eLpNorm_eq_constantModular_rpow t ht]
    _ ↔ (constantNakanoExponent Ω t ht).modular μ f.1 ≤ 1 := by
      simpa only [ENNReal.one_rpow] using
        (ENNReal.rpow_le_rpow_iff (x := (constantNakanoExponent Ω t ht).modular μ f.1)
          (y := 1) (one_div_pos.mpr htpos))
    _ ↔ ‖f‖ ≤ 1 := ((constantNakanoExponent Ω t ht).luxemburgGauge_le_one_iff_modular_le_one μ f).symm

/-- The actual classical Lp norm equals the Luxemburg norm on every
constant exponent at least one, on arbitrary ambient measures. -/
def constantExponentLpEquiv :
    letI : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal t) :=
      ⟨by simpa using ENNReal.ofReal_le_ofReal ht⟩
    (constantNakanoExponent Ω t ht).Space μ ≃ₗᵢ[ℝ] Lp ℝ (ENNReal.ofReal t) μ := by
  letI : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal t) :=
    ⟨by simpa using ENNReal.ofReal_le_ofReal ht⟩
  exact { constantExponentLpLinearEquiv t ht with
    norm_map' := Axioms2.norm_map_of_unitBall_iff
      (constantExponentLpLinearEquiv t ht).toLinearMap
      (constantExponentLpLinearEquiv_norm_le_one_iff t ht) }

@[simp]
theorem constantExponentLpEquiv_val
    (f : (constantNakanoExponent Ω t ht).Space μ) :
    (constantExponentLpEquiv t ht f).1 = f.1 := rfl

/-- The constant Luxemburg norm is the reciprocal-power modular
formula, with the finite ENNReal value converted to a real norm. -/
theorem norm_constantExponent_eq_modular_rpow
    (f : (constantNakanoExponent Ω t ht).Space μ) :
    ‖f‖ = ((constantNakanoExponent Ω t ht).modular μ f.1 ^ (1 / t)).toReal := by
  letI : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal t) :=
    ⟨by simpa using ENNReal.ofReal_le_ofReal ht⟩
  calc
    _ = ‖constantExponentLpEquiv t ht f‖ := (LinearIsometryEquiv.norm_map _ _).symm
    _ = _ := by
      rw [Lp.norm_def]
      change (eLpNorm f.1 (ENNReal.ofReal t) μ).toReal = _
      rw [eLpNorm_eq_constantModular_rpow t ht]

/-- Each restricted exponent level fiber is an actual classical Lp
space, by composition of the two unchanged-representative isometries. -/
def exponentFiberLpEquiv (p : Exponent Ω) :
    letI : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal t) :=
      ⟨by simpa using ENNReal.ofReal_le_ofReal ht⟩
    p.Space (μ.restrict {ω | p ω = t}) ≃ₗᵢ[ℝ]
      Lp ℝ (ENNReal.ofReal t) (μ.restrict {ω | p ω = t}) := by
  letI : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal t) :=
    ⟨by simpa using ENNReal.ofReal_le_ofReal ht⟩
  exact (exponentFiberEquiv p t ht).trans (constantExponentLpEquiv t ht)

@[simp]
theorem exponentFiberLpEquiv_val (p : Exponent Ω)
    (f : p.Space (μ.restrict {ω | p ω = t})) :
    (exponentFiberLpEquiv t ht p f).1 = f.1 := rfl

end
end ConditionalKernelsNondividing
