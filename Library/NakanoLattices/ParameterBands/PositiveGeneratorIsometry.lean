import NakanoLattices.ParameterBands.PositiveGeneratorExponent
import NakanoLattices.ParameterBands.SupportRatioTransport

/-! The original exponent-coordinate lattice inside the monster (Proposition 7.17). -/

namespace NakanoLattices

open ConditionalKernelsNondividing ContinuousLogic GurarijBanachLattice MeasureTheory
  Nakano.Analysis Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

universe u

/-- The identity exponent on the Borel value space of a compact Nakano range. -/
def compactCoordinateExponent (K : CompactNakanoRange) : Exponent K.values where
  lower := K.lower
  upper := K.upper
  one_le_lower := K.one_le K.isLeast_lower.1
  lower_le_upper := K.isLeast_lower.2 K.isGreatest_upper.1
  toFun := Subtype.val
  measurable_toFun := measurable_subtype_coe
  lower_le q := K.isLeast_lower.2 q.2
  le_upper q := K.isGreatest_upper.2 q.2

namespace BooleanNakanoSpace

variable {C : Type u} [CompleteBooleanAlgebra C]
  {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}

local notation "joins" => fun f : ℕ → _ => ⨆ n, f n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "X" => BooleanNakanoSpace μ p
local notation "σ" => fun x : X => booleanScalarSupport joins joinLUB x.scalar
local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤
local notation "eval" => booleanScalarEvaluation joins joinLUB
local instance generatorIsometryIdeal (e : C) : CompleteBooleanAlgebra (Iic e) :=
  principalIdealCompleteBooleanAlgebra e

set_option maxHeartbeats 1000000 in
/-- Dividing by the anchor recovers the relative scalar used to construct
an anchor multiple. -/
theorem supportRatio_eq_of_scalar_eq_fromSupportScalar (a x : X)
    (f : IntrinsicRationalScalar (Iic (σ a)) ⊥ ⊤) (hx : x.scalar = fromSupportScalar a f) :
    supportRatio a x = f := by
  let F := intrinsicScalarZeroExtend (σ a) f
  let u : Fin 2 → Scalar := ![a.scalar, F]
  let β := intrinsicJointBorel joins joinLUB u
  let γ := supportEvaluation a β
  let A : (Fin 2 → ℝ) → ℝ := Function.eval 0
  let G : (Fin 2 → ℝ) → ℝ := Function.eval 1
  have hA : Measurable A := measurable_pi_apply 0
  have hG : Measurable G := measurable_pi_apply 1
  have ea : (coordinateScalar β joinLUB A hA).toRational = a.scalar := jointCoordinate_eq u 0
  have eF : (coordinateScalar β joinLUB G hG).toRational = F := jointCoordinate_eq u 1
  have ex : (coordinateScalar β joinLUB (fun z => A z * G z) (hA.mul hG)).toRational = x.scalar := by
    refine (booleanScalarMul_coordinate joins joinLUB β A G hA hG).symm.trans ?_
    change booleanScalarMul joins joinLUB (coordinateScalar β joinLUB A hA).toRational
      (coordinateScalar β joinLUB G hG).toRational = x.scalar
    rw [ea, eF, hx]
    rfl
  have ef : (coordinateScalar γ joinLUB G hG).toRational = f := by
    rw [← supportEvaluation_scalar, eF]
    exact booleanScalarRestrict_zeroExtend _ f
  let E : Set (Fin 2 → ℝ) := {z | A z ≠ 0}
  have hE : MeasurableSet E := hA (measurableSet_singleton (0 : ℝ)).compl
  have he : β.value E hE = σ a := by
    have h := booleanScalarSupport_coordinate joins joinLUB β A hA
    change booleanScalarSupport joins joinLUB (coordinateScalar β joinLUB A hA).toRational =
      β.value E hE at h
    rw [ea] at h
    exact h.symm
  have hef : γ.value E hE = ⊤ := by
    apply Subtype.ext
    change σ a ⊓ β.value E hE = σ a
    rw [he, inf_idem]
  have hcancel : (fun z => A z * G z / A z) =ᵐ[coordinateEventDistribution γ
      (conditionalScaleSupportMeasure a) ⊤] G :=
    (ae_mem_coordinateEventDistribution γ (conditionalScaleSupportMeasure a) hE hef.ge).mono
      (fun z hz => by
        change A z ≠ 0 at hz
        exact mul_div_cancel_left₀ (G z) hz)
  rw [supportRatio_coordinate a β A _ hA (hA.mul hG) x ea ex, ← ef]
  exact le_antisymm
    (coordinateScalar_le_of_ae (conditionalScaleSupportMeasure a) γ ((hA.mul hG).div hA) hG hcancel.le)
    (coordinateScalar_le_of_ae (conditionalScaleSupportMeasure a) γ hG ((hA.mul hG).div hA) hcancel.symm.le)

variable (a : BooleanNakanoSpace μ p) {K : CompactNakanoRange}
  (hfull : (booleanScalarEvaluation (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)
    p.scalar).value K.values K.compact.measurableSet = ⊤)

local notation "hKval" => K.compact.measurableSet
local notation "β" => positiveGeneratorExponentCoordinate a hKval hfull
local notation "law" => booleanExponentDistribution joins joinLUB μ a.scalar p.scalar K.values
local notation "Q" => compactCoordinateExponent K
local notation "Y" => (Q).Space law
local notation "Θ" => cutModular (m := μ) (p := p)
local notation "ea" => σ a

private theorem modular_exponentCoordinate_eq (g : K.values → ℝ) (hg : Measurable g) :
    booleanNakanoModular joins joinLUB μ
      (fromSupportScalar a (coordinateScalar (β) joinLUB g hg).toRational) p.scalar =
        Nakano.Analysis.modular law Q g := by
  rw [positiveGeneratorExponentFunction_modular a hKval hfull K.one_le g hg]
  apply lintegral_congr
  intro q
  exact (ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (g q)) ((Q).nonneg q)).symm

/-- Multiply the exponent evaluation of a Nakano function by the anchor,
with zero extension off the original support. -/
def positiveGeneratorVector (g : Y) : X :=
  ⟨fromSupportScalar a (coordinateScalar (β) joinLUB (g.1 : K.values → ℝ) g.1.measurable).toRational,
    (modular_exponentCoordinate_eq a hfull _ g.1.measurable).trans_lt g.2⟩

theorem positiveGeneratorVector_modular (g : Y) :
    Θ (positiveGeneratorVector a hfull g) = (Q).modular law g.1 :=
  modular_exponentCoordinate_eq a hfull _ g.1.measurable

theorem positiveGeneratorVector_ratio (g : Y) :
    supportRatio a (positiveGeneratorVector a hfull g) =
      (coordinateScalar (β) joinLUB (g.1 : K.values → ℝ) g.1.measurable).toRational :=
  supportRatio_eq_of_scalar_eq_fromSupportScalar a _ _ rfl

theorem positiveGeneratorVector_support_le (g : Y) : σ (positiveGeneratorVector a hfull g) ≤ ea :=
  (fromSupportScalar_spec a _).1.trans_le
    (booleanScalarSupport joins joinLUB (coordinateScalar (β) joinLUB
      (g.1 : K.values → ℝ) g.1.measurable).toRational).2

private theorem eq_of_supported_ratio_eq {x y : X} (hx : σ x ≤ ea) (hy : σ y ≤ ea)
    (hxy : supportRatio a x = supportRatio a y) : x = y := by
  have he := principalProjection_eq_of_supportRatio_eq a x y hxy
  rwa [(eventProjection_eq_self_iff _ _).mpr hx, (eventProjection_eq_self_iff _ _).mpr hy] at he

set_option maxHeartbeats 1000000 in
private theorem positiveGeneratorVector_add (g f : Y) :
    positiveGeneratorVector a hfull (g + f) =
      positiveGeneratorVector a hfull g + positiveGeneratorVector a hfull f := by
  apply eq_of_supported_ratio_eq a (positiveGeneratorVector_support_le a hfull _)
  · apply (eventProjection_eq_self_iff _ _).mp
    rw [eventProjection_add,
      (eventProjection_eq_self_iff _ _).mpr (positiveGeneratorVector_support_le a hfull g),
      (eventProjection_eq_self_iff _ _).mpr (positiveGeneratorVector_support_le a hfull f)]
  · rw [supportRatio_add, positiveGeneratorVector_ratio, positiveGeneratorVector_ratio,
      positiveGeneratorVector_ratio, booleanScalarAdd_coordinate]
    exact (positiveGeneratorExponentFunction_eq_iff a hKval hfull _ _).mpr
      (AEEqFun.coeFn_add g.1 f.1)

set_option maxHeartbeats 1000000 in
private theorem positiveGeneratorVector_smul (t : ℝ) (f : Y) :
    positiveGeneratorVector a hfull (t • f) = t • positiveGeneratorVector a hfull f := by
  apply eq_of_supported_ratio_eq a (positiveGeneratorVector_support_le a hfull _)
  · apply (eventProjection_eq_self_iff _ _).mp
    rw [eventProjection_smul,
      (eventProjection_eq_self_iff _ _).mpr (positiveGeneratorVector_support_le a hfull f)]
  · rw [supportRatio_smul, positiveGeneratorVector_ratio, positiveGeneratorVector_ratio,
      booleanScalarSmul_coordinate]
    exact (positiveGeneratorExponentFunction_eq_iff a hKval hfull _ _).mpr (AEEqFun.coeFn_smul t f.1)

set_option maxHeartbeats 1000000 in
private theorem positiveGeneratorVector_abs (ha : 0 ≤ a) (f : Y) :
    positiveGeneratorVector a hfull |f| = |positiveGeneratorVector a hfull f| := by
  apply eq_of_supported_ratio_eq a (positiveGeneratorVector_support_le a hfull _)
  · apply (eventProjection_eq_self_iff _ _).mp
    rw [eventProjection_abs,
      (eventProjection_eq_self_iff _ _).mpr (positiveGeneratorVector_support_le a hfull f)]
  · rw [supportRatio_abs a ha, positiveGeneratorVector_ratio, positiveGeneratorVector_ratio,
      booleanScalarAbs_coordinate]
    exact (positiveGeneratorExponentFunction_eq_iff a hKval hfull _ _).mpr (AEEqFun.coeFn_abs f.1)

private theorem positiveGeneratorVector_norm (g : Y) :
    ‖positiveGeneratorVector a hfull g‖ = ‖g‖ := by
  refine eq_of_nonneg_of_smul_eq_mul_of_le_one_iff
    (fun f : Y => ‖positiveGeneratorVector a hfull f‖) (fun f : Y => ‖f‖)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) ?_ ?_ ?_ g
  · intro t ht f
    dsimp only
    rw [positiveGeneratorVector_smul, norm_smul, Real.norm_of_nonneg ht]
  · intro t ht f
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg ht]
  · intro f
    dsimp only
    rw [norm_le_one_iff_modular_le_one]
    change Θ (positiveGeneratorVector a hfull f) ≤ 1 ↔ _
    rw [positiveGeneratorVector_modular, Exponent.Space.norm_eq_luxemburgGauge,
      Exponent.luxemburgGauge_le_one_iff_modular_le_one]

/-- The exponent-coordinate map is a modular-preserving lattice-linear isometry. -/
def positiveGeneratorIsometry (ha : 0 ≤ a) : LatticeLinearIsometry Y X where
  toLinearIsometry :=
    { toLinearMap :=
        { toFun := positiveGeneratorVector a hfull
          map_add' := positiveGeneratorVector_add a hfull
          map_smul' := positiveGeneratorVector_smul a hfull }
      norm_map' := positiveGeneratorVector_norm a hfull }
  map_latticeAbs' := positiveGeneratorVector_abs a hfull ha

theorem positiveGeneratorIsometry_modular (ha : 0 ≤ a) (g : Y) :
    Θ (positiveGeneratorIsometry a hfull ha g) = (Q).modular law g.1 :=
  positiveGeneratorVector_modular a hfull g

variable {L : LanguageParameters} (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)
  (A : ∀ r, Set (ClosedBall (BooleanNakanoSpace μ p) r))

local notation "M" => originalBallStructure (m := μ) L hp
local notation "P" => (M).toPrestructure
local notation "hb" => cutModular_toReal_le_modularBound (m := μ) L hp
local notation "hd" => abs_cutModular_toReal_sub_le_on_ball (m := μ) L hp
local notation "S" => realBallParameters A
local notation "D" => realDefinableClosure («Θ» := Θ) (hbound := hb) (hdiff := hd) A

set_option maxHeartbeats 1100000 in
/-- The range of the exponent-coordinate isometry is the real definable
closure of the single named vector. -/
theorem range_positiveGeneratorIsometry_eq_realDefinableClosure
    (ha : 0 ≤ a) (hsingle : S = {a})
    (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    (hM : (atomlessCompactRangeTheory L K).Models P)
    {κ : Cardinal.{u}} (hsat : IsSaturated P κ) (hhom : IsStronglyHomogeneous M κ)
    (hκ : Cardinal.aleph0 < κ) (hA : Cardinal.mk (Σ r, LiftedSubsetNames M A r) < κ) :
    range (positiveGeneratorIsometry a hfull ha) = D := by
  have hgen : a ∈ ClosedBanachSublattice.generated S :=
    ClosedBanachSublattice.subset_generated S (hsingle.symm ▸ mem_singleton a)
  have htrace : restrictBooleanSubalgebra (anchorSupport_le_parameterSupport hgen)
        (parameterRatioAlgebra S hKval) = supportRatioAlgebra ({a} : Set X) a :=
    (parameterRatioAlgebra_restrictions S hKval hfull a hgen ha).1.trans
      (congrArg (fun T => supportRatioAlgebra T a) hsingle)
  have hsupp : parameterSupport S = ea := by
    rw [hsingle]
    apply le_antisymm (iSup_le ?_) (support_le_parameterSupport (mem_singleton a))
    intro b
    rw [mem_singleton_iff.mp b.2]
  apply le_antisymm
  · rintro _ ⟨f, rfl⟩
    change positiveGeneratorVector a hfull f ∈ D
    apply realDefinableClosure_of_measurable_supportRatio hp hsat hhom hκ.le A hA hKval hfull
      a _ ha hgen ((mem_principalBand_iff_support_le a _).mpr (positiveGeneratorVector_support_le a hfull f))
    intro r
    rw [htrace, positiveGeneratorVector_ratio]
    apply (mem_supportRatioAlgebra_singleton_iff_exponentEvent a hKval hfull _).mpr
    exact ⟨_, f.1.measurable measurableSet_Ioi, rfl⟩
  · intro x hx
    have hxSupp : σ x ≤ ea := hsupp ▸ mem_eventBand_iff.mp
      (realDefinableClosure_subset_parameterBand hp hK hM hsat hκ A hhom hA hx)
    have hc (r : ℚ) : (supportRatio a x).cut r ∈ supportRatioAlgebra ({a} : Set X) a := by
      rw [← htrace]
      exact supportRatio_cut_mem_of_realDefinableClosure hp A hK hM hfull hsat hhom hκ hA
        a ha hgen x hx r
    obtain ⟨g, hg, hcoord⟩ := exists_exponentFunction_of_singleton_ratioCuts a hKval hfull _ hc
    have hmod : (Q).modular law (AEEqFun.mk g hg.aestronglyMeasurable) = Θ x := by
      rw [Exponent.modular_mk, ← modular_exponentCoordinate_eq a hfull g hg, hcoord,
        fromSupportScalar_supportRatio, (eventProjection_eq_self_iff _ _).mpr hxSupp]
    let f : Y := ⟨AEEqFun.mk g hg.aestronglyMeasurable, hmod.trans_lt x.finite_modular⟩
    refine ⟨f, ?_⟩
    change positiveGeneratorVector a hfull f = x
    apply eq_of_supported_ratio_eq a (positiveGeneratorVector_support_le a hfull f) hxSupp
    rw [positiveGeneratorVector_ratio, ← hcoord]
    exact (positiveGeneratorExponentFunction_eq_iff a hKval hfull _ _).mpr
      (AEEqFun.coeFn_mk g hg.aestronglyMeasurable)

end BooleanNakanoSpace
end
end NakanoLattices
