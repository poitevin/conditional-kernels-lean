import Axioms2.ModelBandNakano
import Axioms2.ModelDefectPartitions
import NakanoLattices.Reconstruction.OrderBandDefect
import NakanoLattices.Reconstruction.OrderBandPartition
import NakanoLattices.MeasureAlgebras.BooleanDensityIntegral
import NakanoLattices.Reconstruction.OrderBandDerivative
import NakanoLattices.Reconstruction.PrincipalBand

/-! The derivative characterization and modular of a principal band of a
complete model of the five reconstruction families. -/

namespace NakanoLattices

open Axioms2 ConditionalKernelsNondividing Filter GurarijBanachLattice MeasureTheory Set
open ContinuousLogic Nakano.ContinuousLogic Nakano.ContinuousLogic.NakanoTheory BanachLatticeTheory
open scoped ENNReal Topology

noncomputable section

universe v

def intervalRange (I : WeightedDefect.ExponentInterval) : CompactNakanoRange where
  values := Icc I.lower I.upper
  compact := isCompact_Icc
  nonempty := ⟨I.lower, le_rfl, I.lower_le_upper⟩
  one_le := fun _ h => I.one_le_lower.trans h.1

variable {L : LanguageParameters} {I : WeightedDefect.ExponentInterval}
  {M : Structure.{0, 0, 0, v} (nakanoSignature L)}
  (hM : Theory.Models (reconstructionTheory L I) M.toPrestructure)
  [∀ n, CompleteSpace (M.Carrier n)]

local notation "E" => ClosedBallModel.CompletedSeparatedDirectedPoint (modelReduct hM)

local instance : RealBanachLattice E where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

local instance : ConditionallyCompleteLattice E := modelConditionallyCompleteLattice hM

local instance modelBandSpaceBanachLattice {u : E} {hu : 0 ≤ u} :
    RealBanachLattice (principalBandSublattice u hu).Space :=
  (principalBandSublattice u hu).spaceRealBanachLattice

variable (u : ClosedBallModel.CompletedSeparatedDirectedPoint (modelReduct hM)) (hu : 0 ≤ u)
include hM u hu

set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 800000

local notation "U" => (principalBandSublattice u hu).Space
local notation "R" => modelPrincipalBandNakanoRepresentation hM u hu
local notation "Θ" => modelPrincipalBandScalingModular hM u hu
local notation "hb" => principalBand_disjointSequences_normNull (model_disjointSequences_normNull hM) hu
local notation "hr" => le_trans (zero_le_one : (0 : ℝ) ≤ 1) I.one_le_lower
local notation "ν" => (R).measure
local notation "Ω" => (R).coordinates.carrier
local instance : MeasurableSpace Ω := (R).coordinates.measurable
local instance : IsFiniteMeasure ν := (R).finite
local notation "D" => indicatorDerivativeMeasure (R).coordinates Θ hb hr I.lower_le_upper
local notation "S" => fun A => MeasureAlgebra.representative ν ((R).bandEventIso A)

private theorem principalBand_exponent_mem (x : Ω) : (R).exponent x ∈ (intervalRange I).values :=
  ⟨(R).exponent.lower_le x, (R).exponent.le_upper x⟩

/-- The recovered Nakano data on the original bands of the model principal band. -/
def modelBandData : BooleanNakanoData (intervalRange I) :=
  (R).bandData (intervalRange I) (principalBand_exponent_mem hM u hu)

theorem modelBandData_mass (A : BandEvents U) :
    (modelBandData hM u hu).measure.mass A =
      ENNReal.ofReal (modelModular hM ((R).bandIndicator A).1) := rfl

/-- The right derivative at zero of the scaled-modular profile of an original event. -/
def modelBandDerivative (A : BandEvents U) : ℝ := by
  exact exponentialProfileRightDeriv Θ ((R).bandIndicator A)

theorem modelBand_hasRightDeriv (A : BandEvents U) :
    HasDerivWithinAt (fun t => modelModular hM (Real.exp t • (R).bandIndicator A).1)
      (modelBandDerivative hM u hu A) (Ioi 0) 0 :=
  hasRightDeriv_exponentialProfile Θ ((R).bandIndicator_nonneg A)

theorem modelBandDerivative_bounds (A : BandEvents U) :
    I.lower * ((R).bandMass A).toReal ≤ modelBandDerivative hM u hu A ∧
      modelBandDerivative hM u hu A ≤ I.upper * ((R).bandMass A).toReal := by
  rw [Axioms2.BandNakanoRepresentation.bandMass,
    ENNReal.toReal_ofReal (modelModular_nonneg hM _)]
  exact exponentialProfileRightDeriv_bounds Θ I.lower_le_upper ((R).bandIndicator_nonneg A)

private theorem modelBandDerivative_measureReal (A : BandEvents U) :
    (D).real (S A).1 = modelBandDerivative hM u hu A :=
  indicatorDerivativeMeasure_real (R).coordinates Θ hb hr I.lower_le_upper (S A).2

/-- The represented integral on an event is the right derivative of its original indicator. -/
theorem modelBandDerivative_eq_setIntegral (A : BandEvents U) :
    modelBandDerivative hM u hu A = ∫ x in (S A).1, (R).exponent x ∂ν :=
  (modelBandDerivative_measureReal hM u hu A).symm.trans
    (integral_indicatorExponent (R).coordinates Θ hb hr I.lower_le_upper (S A).1).symm

/-- On every original band the derivative is the integral of the recovered exponent. -/
theorem modelBandDerivative_eq_integral (A : BandEvents U) :
    modelBandDerivative hM u hu A = (R).bandIntegralOn A (modelBandData hM u hu).exponent := by
  change modelBandDerivative hM u hu A = (R).bandIntegralOn A (R).bandExponent
  rw [(R).bandIntegralOn_exponent]
  exact modelBandDerivative_eq_setIntegral hM u hu A

theorem modelBandExponent_unique (f : (modelBandData hM u hu).Scalar)
    (hf : Integrable ((R).bandScalarRepresentation f : Ω → ℝ) ν)
    (h : ∀ A, (R).bandIntegralOn A f = modelBandDerivative hM u hu A) :
    f = (modelBandData hM u hu).exponent :=
  (R).bandExponent_unique f hf fun A => (h A).trans (modelBandDerivative_eq_integral hM u hu A)

/-- On a band of positive mass, the normalized logarithmic profile has
right derivative equal to the average exponent. -/
theorem modelBand_normalizedLogProfile (A : BandEvents U) (hA : (R).bandMass A ≠ 0) :
    let G := fun t => Real.log (modelModular hM (Real.exp t • (R).bandIndicator A).1) -
      Real.log ((R).bandMass A).toReal
    ConvexOn ℝ univ G ∧ HasDerivWithinAt G
      ((R).bandIntegralOn A (modelBandData hM u hu).exponent / ((R).bandMass A).toReal) (Ioi 0) 0 := by
  have hval : modelModular hM ((R).bandIndicator A).1 ≠ 0 := by
    intro h
    exact hA (by simp [Axioms2.BandNakanoRepresentation.bandMass, h])
  have hmass : ((R).bandMass A).toReal = modelModular hM ((R).bandIndicator A).1 :=
    ENNReal.toReal_ofReal (modelModular_nonneg hM _)
  have hx : ((R).bandIndicator A).1 ≠ 0 := fun h => hval ((modelModular_eq_zero_iff hM _).mpr h)
  refine ⟨?_, ?_⟩
  · exact (modelLogProfile_convex hM ((R).bandIndicator_nonneg A) hx).sub
      (concaveOn_const _ convex_univ)
  · rw [← modelBandDerivative_eq_integral hM u hu A, hmass]
    exact normalizedLogProfile_hasRightDeriv Θ ((R).bandIndicator_nonneg A) hval

/-- The indicator moment identity on every original band at every real log scale. -/
theorem modelBand_indicatorMoment (A : BandEvents U) (t : ℝ) :
    modelModular hM (Real.exp t • (R).bandIndicator A).1 =
      (R).bandIntegralOn A ((R).bandExponentExp t) := by
  rw [(R).bandIntegralOn_exponentExp]
  exact model_indicator_moment hM u hu (S A).2 t

/-- The full isometry onto the intrinsic Nakano lattice of the original band algebra. -/
def modelBandIsometry :
    (principalBandSublattice u hu).Space ≃ₗᵢ[ℝ] (modelBandData hM u hu).Space :=
  (R).bandIsometry (intervalRange I) (principalBand_exponent_mem hM u hu)

theorem modelBandIsometry_modular (x : U) :
    (modelBandData hM u hu).modular (modelBandIsometry hM u hu x).1
      (modelBandData hM u hu).exponent = ENNReal.ofReal (modelModular hM x.1) :=
  (R).bandIsometry_modular (intervalRange I) (principalBand_exponent_mem hM u hu) x

theorem modelBandIsometry_modular_toReal (x : U) :
    ((modelBandData hM u hu).modular (modelBandIsometry hM u hu x).1
      (modelBandData hM u hu).exponent).toReal = modelModular hM x.1 := by
  rw [modelBandIsometry_modular, ENNReal.toReal_ofReal (modelModular_nonneg hM _)]

/-- The lattice order of the principal band is the order of the intrinsic Nakano scalars. -/
def modelBandOrderIso :
    (principalBandSublattice u hu).Space ≃o (modelBandData hM u hu).Space :=
  (R).bandOrderIso (intervalRange I) (principalBand_exponent_mem hM u hu)

section OrderCoordinates

local instance : ConditionallyCompleteLattice U := conditionallyCompleteLatticeOfDisjointSequences hb

theorem modelBandUnit_weak (y : U) (hy : LatticeDisjoint y (principalBandUnit u hu)) : y = 0 := by
  have hymem : y.1 ∈ principalBand u := by
    rw [← principalBandSublattice_coe hu]
    exact y.2
  exact Subtype.ext (eq_zero_of_mem_principalBand_of_disjoint hymem (congrArg Subtype.val hy))

/-- Order coordinates for the model's principal band before recovering a measure. -/
def modelOrderBandCoordinates (x : U) :
    IntrinsicRationalScalar (BandEvents U) BandEvents.zeroBand BandEvents.wholeBand :=
  BandEvents.orderCoordinates (principalBandUnit u hu) hu (modelBandUnit_weak hM u hu) x

/-- The complete Boolean algebra of the original principal band's order-closed ideals. -/
@[implicit_reducible]
def modelOrderBandAlgebra : CompleteBooleanAlgebra (BandEvents U) :=
  BandEvents.orderCompleteBooleanAlgebra

/-- The arbitrary join computed through the existing interface is the
double disjoint complement of the union of the original bands. -/
theorem modelBand_sSup_eq_order (bands : Set (BandEvents U)) :
    letI := (R).bandBooleanAlgebra
    sSup bands = BandEvents.joinBands bands := by
  letI := (R).bandBooleanAlgebra
  exact (isLUB_sSup bands).unique (BandEvents.isLUB_joinBands bands)

/-- The existing reconstruction and the order construction have identical rational cuts. -/
theorem modelBandCoordinates_cut_eq_order (x : U) (q : ℚ) : letI := (R).bandBooleanAlgebra
    ((R).bandCoordinates x).cut q = (modelOrderBandCoordinates hM u hu x).cut q :=
  (R).bandCoordinates_cut_eq_upperCut x q

/-- The component of the weak unit obtained by the order projection onto an original band. -/
def modelOrderBandIndicator (A : BandEvents U) : U :=
  A.positiveProjection (principalBandUnit u hu)

theorem modelBandIndicator_eq_order (A : BandEvents U) :
    (R).bandIndicator A = modelOrderBandIndicator hM u hu A :=
  (R).bandIndicator_eq_positiveProjection A hu

/-- The measure on the original principal-band algebra, whose additivity
uses order continuity of the original model and continuity of its modular. -/
def modelOrderBandMeasureData :
    letI := modelOrderBandAlgebra hM u hu
    BooleanSigmaMeasureData (BandEvents U) (fun a => ⨆ n : ℕ, a n) :=
  BandEvents.orderBandMeasureData (u := principalBandUnit u hu) hu
    (Θ).toIndicatorModular (modelBandUnit_weak hM u hu) hb

theorem modelOrderBandMeasureData_mass (A : BandEvents U) :
    letI := modelOrderBandAlgebra hM u hu
    (modelOrderBandMeasureData hM u hu).mass A =
      ENNReal.ofReal (modelModular hM (modelOrderBandIndicator hM u hu A).1) := rfl

/-- The recovered mass is the modular of the indicator constructed from the order. -/
theorem modelBandData_mass_eq_orderIndicator (A : BandEvents U) :
    (modelBandData hM u hu).measure.mass A =
      ENNReal.ofReal (modelModular hM (modelOrderBandIndicator hM u hu A).1) := by
  rw [modelBandData_mass, modelBandIndicator_eq_order]

/-- Both measure interfaces assign the same mass to each original band. -/
theorem modelBandData_mass_eq_orderMeasure (A : BandEvents U) :
    letI := modelOrderBandAlgebra hM u hu
    (modelBandData hM u hu).measure.mass A =
      (modelOrderBandMeasureData hM u hu).mass A := by
  letI := modelOrderBandAlgebra hM u hu
  rw [modelBandData_mass_eq_orderIndicator, modelOrderBandMeasureData_mass]


/-- The right derivative at zero on the order-defined indicator of a band. -/
def modelOrderBandDerivative (A : BandEvents U) : ℝ :=
  BandEvents.orderIndicatorDerivative (Θ) (principalBandUnit u hu) A

theorem modelOrderBand_hasRightDeriv (A : BandEvents U) :
    HasDerivWithinAt (fun t => modelModular hM (Real.exp t • modelOrderBandIndicator hM u hu A).1)
      (modelOrderBandDerivative hM u hu A) (Ioi 0) 0 :=
  BandEvents.orderIndicator_hasRightDeriv (Θ) hu A

theorem modelBandDerivative_eq_order (A : BandEvents U) :
    modelBandDerivative hM u hu A = modelOrderBandDerivative hM u hu A := by
  change exponentialProfileRightDeriv (Θ) ((R).bandIndicator A) =
    exponentialProfileRightDeriv (Θ) (modelOrderBandIndicator hM u hu A)
  rw [modelBandIndicator_eq_order]

/-- Countable additivity on the band algebra constructed from the original order. -/
theorem modelOrderBandDerivative_countablyAdditive (a : ℕ → BandEvents U) :
    letI := modelOrderBandAlgebra hM u hu
    Pairwise (fun i j => Disjoint (a i) (a j)) →
      HasSum (fun i => modelOrderBandDerivative hM u hu (a i))
        (modelOrderBandDerivative hM u hu (⨆ i, a i)) :=
  BandEvents.orderIndicatorDerivative_hasSum (Θ) hu hr I.lower_le_upper hb a

/-- The real derivatives, embedded into the nonnegative extended reals,
define the second finite measure on the original principal-band algebra. -/
def modelOrderBandDerivativeData :
    letI := modelOrderBandAlgebra hM u hu
    BooleanSigmaMeasureData (BandEvents U) (fun a => ⨆ n : ℕ, a n) :=
  BandEvents.orderBandDerivativeMeasure (Θ) hu (zero_lt_one.trans_le I.one_le_lower)
    I.lower_le_upper (modelBandUnit_weak hM u hu) hb

theorem modelOrderBandDerivativeData_mass (A : BandEvents U) :
    letI := modelOrderBandAlgebra hM u hu
    (modelOrderBandDerivativeData hM u hu).mass A =
      ENNReal.ofReal (modelOrderBandDerivative hM u hu A) := rfl

theorem modelOrderBandDerivativeData_bounds (A : BandEvents U) :
    letI := modelOrderBandAlgebra hM u hu
    ENNReal.ofReal I.lower * (modelOrderBandMeasureData hM u hu).mass A ≤
      (modelOrderBandDerivativeData hM u hu).mass A ∧
    (modelOrderBandDerivativeData hM u hu).mass A ≤
      ENNReal.ofReal I.upper * (modelOrderBandMeasureData hM u hu).mass A :=
  BandEvents.orderBandDerivativeMeasure_bounds (Θ) hu (zero_lt_one.trans_le I.one_le_lower)
    I.lower_le_upper (modelBandUnit_weak hM u hu) hb A


private theorem modelOrderBandMeasureData_finite :
    letI := modelOrderBandAlgebra hM u hu
    (modelOrderBandMeasureData hM u hu).mass ⊤ ≠ ∞ := by
  letI := modelOrderBandAlgebra hM u hu
  rw [modelOrderBandMeasureData_mass]
  exact ENNReal.ofReal_ne_top

private theorem modelOrderBandDerivativeData_finite :
    letI := modelOrderBandAlgebra hM u hu
    (modelOrderBandDerivativeData hM u hu).mass ⊤ ≠ ∞ := by
  letI := modelOrderBandAlgebra hM u hu
  rw [modelOrderBandDerivativeData_mass]
  exact ENNReal.ofReal_ne_top

private theorem modelOrderBandDerivativeData_toReal_bounds (A : BandEvents U) :
    letI := modelOrderBandAlgebra hM u hu
    I.lower * ((modelOrderBandMeasureData hM u hu).mass A).toReal ≤
      ((modelOrderBandDerivativeData hM u hu).mass A).toReal ∧
    ((modelOrderBandDerivativeData hM u hu).mass A).toReal ≤
      I.upper * ((modelOrderBandMeasureData hM u hu).mass A).toReal := by
  letI := modelOrderBandAlgebra hM u hu
  have h := modelOrderBandDerivativeData_bounds hM u hu A
  have hμ := booleanMass_ne_top (modelOrderBandDerivativeData hM u hu)
    (modelOrderBandDerivativeData_finite hM u hu) A
  have hν := booleanMass_ne_top (modelOrderBandMeasureData hM u hu)
    (modelOrderBandMeasureData_finite hM u hu) A
  exact ⟨by simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr] using
      ENNReal.toReal_mono hμ h.1,
    by simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal ((hr).trans I.lower_le_upper)] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hν) h.2⟩

/-- The exponent constructed from the value and derivative measures on the
original Boolean algebra of the principal band. -/
def modelOrderBandExponent :
    letI := modelOrderBandAlgebra hM u hu
    IntrinsicRationalScalar (BandEvents U) ⊥ ⊤ :=
  letI := modelOrderBandAlgebra hM u hu
  booleanDensity (modelOrderBandDerivativeData hM u hu) (modelOrderBandMeasureData hM u hu)
    (modelOrderBandDerivativeData_finite hM u hu) (modelOrderBandMeasureData_finite hM u hu)
    (fun A => (modelOrderBandDerivativeData_toReal_bounds hM u hu A).1)
    (fun A => (modelOrderBandDerivativeData_toReal_bounds hM u hu A).2)

theorem modelOrderBandExponent_value_Icc :
    letI := modelOrderBandAlgebra hM u hu
    (booleanScalarEvaluation (fun a => ⨆ n : ℕ, a n) (fun _ => isLUB_iSup)
      (modelOrderBandExponent hM u hu)).value (Icc I.lower I.upper) measurableSet_Icc = ⊤ := by
  letI := modelOrderBandAlgebra hM u hu
  exact booleanDensity_value_Icc _ _ _ _ _ _

/-- Integrating the recovered exponent on an original band gives its derivative mass. -/
theorem modelOrderBandExponent_integral (A : BandEvents U) :
    letI := modelOrderBandAlgebra hM u hu
    booleanPositiveIntegral (fun a => ⨆ n : ℕ, a n) (fun _ => isLUB_iSup)
      (modelOrderBandMeasureData hM u hu)
      (booleanPositivePartOn A (modelOrderBandExponent hM u hu)) =
        (modelOrderBandDerivativeData hM u hu).mass A := by
  letI := modelOrderBandAlgebra hM u hu
  exact booleanDensity_integral _ _ _ _ _ _ A

theorem modelOrderBandDerivative_eq_integral (A : BandEvents U) :
    letI := modelOrderBandAlgebra hM u hu
    modelOrderBandDerivative hM u hu A =
      (booleanPositiveIntegral (fun a => ⨆ n : ℕ, a n) (fun _ => isLUB_iSup)
        (modelOrderBandMeasureData hM u hu)
        (booleanPositivePartOn A (modelOrderBandExponent hM u hu))).toReal := by
  letI := modelOrderBandAlgebra hM u hu
  rw [modelOrderBandExponent_integral, modelOrderBandDerivativeData_mass, ENNReal.toReal_ofReal]
  exact BandEvents.orderIndicatorDerivative_nonneg Θ hu hr I.lower_le_upper A

theorem modelOrderBandExponent_unique :
    letI := modelOrderBandAlgebra hM u hu
    ∀ f : IntrinsicRationalScalar (BandEvents U) ⊥ ⊤,
      (∀ q : ℚ, q < 0 → f.cut q = ⊤) →
      (∀ A, booleanPositiveIntegral (fun a => ⨆ n : ℕ, a n) (fun _ => isLUB_iSup)
        (modelOrderBandMeasureData hM u hu) (booleanPositivePartOn A f) =
          (modelOrderBandDerivativeData hM u hu).mass A) →
      f = modelOrderBandExponent hM u hu := by
  letI := modelOrderBandAlgebra hM u hu
  intro f hf h
  apply booleanPositivePartOn_unique (modelOrderBandMeasureData hM u hu)
    (modelOrderBandMeasureData_finite hM u hu) hf
  · intro q hq
    have hq' : (q : ℝ) < I.lower := (by exact_mod_cast hq : (q : ℝ) < 0).trans_le hr
    exact booleanDensityCut_eq_top _ _ _ _
      (fun A => (modelOrderBandDerivativeData_toReal_bounds hM u hu A).1) hq'
  · intro A
    exact (h A).trans (modelOrderBandExponent_integral hM u hu A).symm

/-- The derivative of the normalized log profile is the mean of the
recovered exponent, on a positive-mass original band. -/
theorem modelOrderBand_normalizedLogProfile (A : BandEvents U) :
    letI := modelOrderBandAlgebra hM u hu
    let mass := ((modelOrderBandMeasureData hM u hu).mass A).toReal
    let G := fun t => Real.log (modelModular hM (Real.exp t • (modelOrderBandIndicator hM u hu A).1))
      - Real.log mass
    0 < mass → ConvexOn ℝ univ G ∧ HasDerivWithinAt G
      ((booleanPositiveIntegral (fun a => ⨆ n : ℕ, a n) (fun _ => isLUB_iSup)
        (modelOrderBandMeasureData hM u hu)
        (booleanPositivePartOn A (modelOrderBandExponent hM u hu))).toReal / mass) (Ioi 0) 0 := by
  letI := modelOrderBandAlgebra hM u hu
  have hmass : ((modelOrderBandMeasureData hM u hu).mass A).toReal =
      modelModular hM (modelOrderBandIndicator hM u hu A).1 := by
    rw [modelOrderBandMeasureData_mass, ENNReal.toReal_ofReal (modelModular_nonneg hM _)]
  dsimp only
  intro hm
  rw [hmass] at hm ⊢
  have hpos : 0 ≤ modelOrderBandIndicator hM u hu A :=
    (A.positiveProjection_spec (x := principalBandUnit u hu) (by exact hu)).2.1
  have hx : (modelOrderBandIndicator hM u hu A).1 ≠ 0 := fun h =>
    hm.ne' ((modelModular_eq_zero_iff hM _).mpr h)
  refine ⟨?_, ?_⟩
  · exact (modelLogProfile_convex hM hpos hx).sub (concaveOn_const _ convex_univ)
  · rw [← modelOrderBandDerivative_eq_integral hM u hu A]
    exact normalizedLogProfile_hasRightDeriv Θ hpos hm.ne'

/-- Compiled partition witnesses give exact original bands with arbitrarily
small total weighted logarithmic defect at every requested scale. -/
theorem modelOrderBand_exists_small_indicatorDefect_partition
    (A : BandEvents U) {count : ℕ} [Nonempty (Fin count)]
    (q : Fin count → ℚ) (hq : ∀ j, 0 < q j)
    (hinv : ∀ j, ∃ i, q i = (q j)⁻¹) {η : ℝ} (hη : 0 < η) :
    letI := modelOrderBandAlgebra hM u hu
    ∃ (m : ℕ) (p : Fin m → BandEvents U),
      Pairwise (fun i j => Disjoint (p i) (p j)) ∧ (⨆ i, p i) = A ∧
      ∀ j, (∑ i, BandEvents.weightedIndicatorLogDefect Θ (principalBandUnit u hu)
        (p i) (Real.log (q j : ℝ))) < η := by
  letI := modelOrderBandAlgebra hM u hu
  let f := modelOrderBandIndicator hM u hu A
  have hf : 0 ≤ f := (A.positiveProjection_spec (x := principalBandUnit u hu) (by exact hu)).2.1
  obtain ⟨ε₀, hε₀, hε₁⟩ := exists_rat_btwn hη
  let ε : PositiveRational := ⟨ε₀, by exact_mod_cast hε₀⟩
  obtain ⟨k, hk⟩ := exists_nat_gt ‖f.1‖
  let n : BallRadius := ⟨k + 1, Nat.succ_pos _⟩
  have hn : ‖f.1‖ ≤ ((n : ℕ) : ℝ) := hk.le.trans (by
    change (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ)
    exact_mod_cast Nat.le_succ k)
  obtain ⟨N, scales, hscales, hN⟩ := exists_partitionScaleFamily L I n q hq hinv ε
  let m := partitionPieceTail L I scales ε + 1
  let valid (p : Fin m → BandEvents U) := Pairwise (fun i j => Disjoint (p i) (p j)) ∧
    (⨆ i, p i) = A
  have h := model_exists_small_weightedDefect_of_correction hM f.1 (show 0 ≤ f.1 from hf)
    scales ε hε₁ hN hn (fun B => (modelOrderBandIndicator hM u hu B).1) valid
  obtain ⟨p, hp, hsmall⟩ := h (by
    intro e d hsum hclip hcomp
    exact principalBand_correction_of_ambient hu f hf (modelOrderBandIndicator hM u hu) valid
      (by
        intro y δ hy hcy hdy
        obtain ⟨p, hdis, hjoin, hclose⟩ :=
          BandEvents.exists_indicator_partition_of_decomposition (Nat.succ_pos _)
            (u := principalBandUnit u hu) (by exact hu) A y hy hcy hdy
        exact ⟨p, ⟨hdis, hjoin⟩, hclose⟩)
      e hsum hclip hcomp)
  refine ⟨m, p, hp.1, hp.2, fun j => lt_of_le_of_lt ?_ (hsmall j)⟩
  apply Finset.sum_le_sum
  intro i _
  rw [← congrFun hscales j]
  exact weightedExponentialLogDefect_le_semanticRaw I Θ (modelOrderBandIndicator hM u hu (p i))
    (scales.scale j) (scales.positive j)

/-- The manuscript's small-defect partition at a positive rational scale,
with its zero cells omitted. -/
theorem modelOrderBand_exists_small_indicatorDefect_finitePartition
    (A : BandEvents U) (scale : ℚ) (hscale : 0 < scale) {η : ℝ} (hη : 0 < η) :
    letI := modelOrderBandAlgebra hM u hu
    ∃ P : Finset (BandEvents U), (∀ B ∈ P, B ≠ ⊥) ∧
      (P : Set (BandEvents U)).Pairwise Disjoint ∧ P.sup id = A ∧
      (∑ B ∈ P, BandEvents.weightedIndicatorLogDefect Θ (principalBandUnit u hu)
        B (Real.log (scale : ℝ))) < η := by
  letI := modelOrderBandAlgebra hM u hu
  let q : Fin 2 → ℚ := ![scale, scale⁻¹]
  have hq (j : Fin 2) : 0 < q j := by
    fin_cases j
    · exact hscale
    · exact inv_pos.mpr hscale
  have hinv (j : Fin 2) : ∃ i, q i = (q j)⁻¹ := by
    fin_cases j
    · exact ⟨1, rfl⟩
    · exact ⟨0, (inv_inv scale).symm⟩
  obtain ⟨_, p, hp, hjoin, hsmall⟩ :=
    modelOrderBand_exists_small_indicatorDefect_partition hM u hu A q hq hinv hη
  obtain ⟨P, hnz, hdis, hP, hsum⟩ := BandEvents.exists_nonzero_partition_finset Θ
    (u := principalBandUnit u hu) (by exact hu) p hp (Real.log (scale : ℝ))
  exact ⟨P, hnz, hdis, hP.trans hjoin, hsum.trans_lt (hsmall 0)⟩

/-- Countable additivity in the existing interface follows from the same
order-defined band joins and right derivative. -/
theorem modelBandDerivative_countablyAdditive (a : ℕ → BandEvents U) :
    letI := (R).bandBooleanAlgebra
    Pairwise (fun i j => Disjoint (a i) (a j)) →
      HasSum (fun i => modelBandDerivative hM u hu (a i))
        (modelBandDerivative hM u hu (⨆ i, a i)) := by
  let old := (R).bandBooleanAlgebra
  let direct := modelOrderBandAlgebra hM u hu
  letI := old
  intro ha
  have hbot : (⊥ : BandEvents U) = BandEvents.zeroBand :=
    le_antisymm bot_le (BandEvents.zeroBand_le _)
  have hd : letI := direct; Pairwise (fun i j => Disjoint (a i) (a j)) := by
    letI := direct
    intro i j hij x hxi hxj
    have hx := ha hij hxi hxj
    change x ≤ (letI := old; (⊥ : BandEvents U)) at hx
    change x ≤ BandEvents.zeroBand
    rw [hbot] at hx
    exact hx
  have hjoin : (⨆ i, a i) = (letI := direct; ⨆ i, a i) :=
    modelBand_sSup_eq_order hM u hu (range a)
  rw [hjoin]
  simpa only [modelBandDerivative_eq_order] using
    modelOrderBandDerivative_countablyAdditive hM u hu a hd

end OrderCoordinates

end
end NakanoLattices
