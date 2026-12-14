import ConditionalKernelsPaper.Scalar
import NakanoLattices.ParameterBands.NormalizedLebesgueProduct

/-! The constant-exponent model at the end of §9. The two named vectors
are the classes of the constant one and the identity in Mathlib's real Lp. -/
namespace NakanoLattices.IntervalLp

open BooleanNakanoSpace ConditionalKernelsNondividing ContinuousLogic
  MeasureTheory Nakano.Analysis Nakano.ContinuousLogic Set
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000

local notation "ρ" => (volume : Measure unitInterval)
local notation "β" => canonicalCoordinate ρ
local notation "j" => coordinateModelCountableSup ρ
local notation "lub" => coordinateModelCountableSup_isLUB ρ
local notation "mass" => coordinateModelMeasureData ρ
local notation "cut" => fun g hg => (coordinateModelScalar ρ g hg).toRational
local instance events : CompleteBooleanAlgebra (MeasureAlgebra ρ) := coordinateModelBooleanAlgebra ρ
local instance booleanEvents : BooleanAlgebra (MeasureAlgebra ρ) := events.toBooleanAlgebra

variable {p₀ : ℝ} (hp₀ : 1 ≤ p₀)

abbrev interval : WeightedDefect.ExponentInterval := ⟨p₀, p₀, hp₀, le_rfl⟩
abbrev exponent := NormalizedLebesgueProduct.exponent ρ (interval hp₀)
  (fun _ => ⟨p₀, le_rfl, le_rfl⟩) measurable_const
abbrev Space := BooleanNakanoSpace mass (exponent hp₀)

local notation "X" => Space hp₀
local notation "Y" => Lp ℝ (ENNReal.ofReal p₀) ρ
local notation "Q" => constantNakanoExponent unitInterval p₀ hp₀

/-- The whole interval has exponent p₀. Atomlessness comes from Lebesgue measure. -/
theorem models {L : LanguageParameters} (hL : (2 : ℝ≥0∞) ^ p₀ ≤ L.k₀) :
    (atomlessCompactRangeTheory L (intervalRange (interval hp₀))).Models
      (originalBallStructure (m := mass) (p := exponent hp₀) L hL).toPrestructure := by
  apply NormalizedLebesgueProduct.coordinateStructure_models ρ (interval hp₀)
    (fun _ => ⟨p₀, le_rfl, le_rfl⟩) measurable_const L hL isAtomlessMeasure_unitInterval_volume
  intro t ht ε hε
  have ht' : t = p₀ := le_antisymm ht.2 ht.1
  subst t
  have h : (fun _ : unitInterval => p₀) ⁻¹' Metric.ball p₀ ε = univ :=
    eq_univ_of_forall fun _ => Metric.mem_ball_self hε
  change ρ ((fun _ : unitInterval => p₀) ⁻¹' Metric.ball p₀ ε) ≠ 0
  rw [h, measure_univ]
  exact one_ne_zero

private theorem same_cuts {f g : unitInterval → ℝ} (hf : Measurable f) (hg : Measurable g)
    (h : f =ᵐ[ρ] g) : cut f hf = cut g hg := by
  apply le_antisymm
  · exact (paper_cut_order (m := mass) (hcSup := lub) (β) ρ (MeasureAlgebra.mass_ofSet ρ)
      f g hf hg).mpr h.le
  · exact (paper_cut_order (m := mass) (hcSup := lub) (β) ρ (MeasureAlgebra.mass_ofSet ρ)
      g f hg hf).mpr h.symm.le

private theorem power_integral (f : unitInterval → ℝ) (hf : Measurable f) :
    booleanNakanoModular j lub mass (cut f hf) (exponent hp₀).scalar =
      ∫⁻ z, ENNReal.ofReal |f z| ^ p₀ ∂ρ := by
  simp only [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (zero_le_one.trans hp₀)]
  exact paper_modular (m := mass) (hcSup := lub) (β) ρ (MeasureAlgebra.mass_ofSet ρ)
    f (fun _ => p₀) hf measurable_const (Filter.Eventually.of_forall fun _ => hp₀)

private def toCuts : Y →ₗ[ℝ] X where
  toFun f := ⟨cut f.1 f.1.measurable, by
    rw [power_integral]
    exact (memFinite_constant_iff_eLpNorm_lt_top p₀ hp₀ f.1).mpr f.2⟩
  map_add' f g := by
    apply BooleanNakanoSpace.ext
    change cut (f + g).1 (f + g).1.measurable =
      booleanScalarAdd j lub (cut f.1 f.1.measurable) (cut g.1 g.1.measurable)
    rw [booleanScalarAdd_coordinate]
    exact same_cuts _ _ (Lp.coeFn_add f g)
  map_smul' c f := by
    apply BooleanNakanoSpace.ext
    change cut (c • f).1 (c • f).1.measurable = booleanScalarSmul j lub c (cut f.1 f.1.measurable)
    rw [booleanScalarSmul_coordinate]
    exact same_cuts _ _ (Lp.coeFn_smul c f)

private theorem onto : Function.Surjective (toCuts hp₀) := by
  intro x
  obtain ⟨f, hf, he⟩ := exists_coordinateModelScalar_toRational_eq ρ x.scalar
  have hfin : (Q).MemFinite ρ (AEEqFun.mk f hf.aestronglyMeasurable) := by
    rw [Exponent.MemFinite, Exponent.modular_mk]
    change (∫⁻ z, ENNReal.ofReal |f z| ^ p₀ ∂ρ) < ∞
    rw [← power_integral hp₀ f hf]
    dsimp only
    rw [he]
    exact x.finite_modular
  let g : Y := ⟨_, (memFinite_constant_iff_eLpNorm_lt_top p₀ hp₀ _).mp hfin⟩
  exact ⟨g, BooleanNakanoSpace.ext ((same_cuts g.1.measurable hf
    (AEEqFun.coeFn_mk f hf.aestronglyMeasurable)).trans he)⟩

/-- Sending an Lp class to its rational cuts is a surjective linear isometry. -/
def lpEquiv :
    letI : Fact (1 ≤ ENNReal.ofReal p₀) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp₀⟩
    Y ≃ₗᵢ[ℝ] X := by
  letI : Fact (1 ≤ ENNReal.ofReal p₀) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp₀⟩
  have hunit (f : Y) : ‖toCuts hp₀ f‖ ≤ 1 ↔ ‖f‖ ≤ 1 := by
    let g := (constantExponentLpLinearEquiv (μ := ρ) p₀ hp₀).symm f
    rw [norm_le_one_iff_modular_le_one]
    change booleanNakanoModular j lub mass (cut f.1 f.1.measurable) (exponent hp₀).scalar ≤ 1 ↔ _
    rw [power_integral]
    exact ((Q).luxemburgGauge_le_one_iff_modular_le_one ρ g).symm.trans
      (constantExponentLpLinearEquiv_norm_le_one_iff p₀ hp₀ g).symm
  exact LinearIsometryEquiv.ofSurjective
    (⟨toCuts hp₀, Axioms2.norm_map_of_unitBall_iff (toCuts hp₀) hunit⟩ : Y →ₗᵢ[ℝ] X) (onto hp₀)

theorem lpEquiv_abs (f : Y) : lpEquiv hp₀ |f| = |lpEquiv hp₀ f| := by
  apply BooleanNakanoSpace.ext
  rw [scalar_abs]
  change cut |f|.1 |f|.1.measurable = booleanScalarAbs j lub (cut f.1 f.1.measurable)
  rw [booleanScalarAbs_coordinate]
  exact same_cuts _ _ (Lp.coeFn_abs f)

/-- The modular predicate on the Boolean side has its usual Lp value. -/
theorem lpEquiv_modular (f : Y) :
    cutModular (lpEquiv hp₀ f) = ∫⁻ z, ENNReal.ofReal |f z| ^ p₀ ∂ρ :=
  power_integral hp₀ f.1 f.1.measurable

def oneLp (p₀ : ℝ) : Lp ℝ (ENNReal.ofReal p₀) ρ := (memLp_const 1).toLp _
def timeLp (p₀ : ℝ) : Lp ℝ (ENNReal.ofReal p₀) ρ :=
  (MemLp.of_bound measurable_subtype_coe.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun z : unitInterval => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg z.2.1] using z.2.2)).toLp _

abbrev unitVector := lpEquiv hp₀ (oneLp p₀)
abbrev timeVector := lpEquiv hp₀ (timeLp p₀)

theorem unit_scalar : (unitVector hp₀).scalar = cut (fun _ => 1) measurable_const :=
  same_cuts (oneLp p₀).1.measurable _ (MemLp.coeFn_toLp _)

theorem time_scalar : (timeVector hp₀).scalar = cut (Subtype.val : unitInterval → ℝ) measurable_subtype_coe :=
  same_cuts (timeLp p₀).1.measurable _ (MemLp.coeFn_toLp _)

end
end NakanoLattices.IntervalLp
