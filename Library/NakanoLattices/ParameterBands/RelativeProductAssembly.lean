import NakanoLattices.MeasureAlgebras.ProductIntegral
import NakanoLattices.ParameterBands.RestrictedSummand
import NakanoLattices.ParameterBands.SupportRelativeProduct

/-! Assemble the anchored relative product with the original disjoint complement (Proposition 7.9). -/

namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing GurarijBanachLattice MeasureTheory RelativeGridCompletion Set
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

universe u

variable {C : Type u} [CompleteBooleanAlgebra C]

local notation "joins" => fun f : ℕ → _ => ⨆ n, f n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "unary" => booleanScalarEvaluation joins joinLUB
local notation "Scalar" E => IntrinsicRationalScalar E ⊥ ⊤
local instance relativeProductAssemblyIdeal (e : C) : CompleteBooleanAlgebra (Iic e) :=
  principalIdealCompleteBooleanAlgebra e

variable {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}
  (a : BooleanNakanoSpace μ p)

local notation "X" => BooleanNakanoSpace μ p
local notation "e" => booleanScalarSupport joins joinLUB a.scalar
local notation "m" => conditionalScaleSupportMeasure a
local notation "hm" => conditionalScaleSupportMeasure_finite a
local notation "p₀" => conditionalScaleSupportExponent a

variable (H : BooleanSubalgebra (Iic (booleanScalarSupport (fun f : ℕ → C => ⨆ n, f n)
    (fun _ => isLUB_iSup) a.scalar)))
  (hH : IsCountableSupClosed (fun f => ⨆ n : ℕ, f n) H)

local notation "P" => RelativeGridCompletion m hm H hH

/-- The first coordinate is the relative free product. The other is the
original Boolean algebra of the disjoint complement. -/
def relativeProductSummand (i : Bool) : Type u :=
  match i with
  | false => P
  | true => Iic eᶜ

instance relativeProductSummandCompleteBooleanAlgebra (i : Bool) :
    CompleteBooleanAlgebra (relativeProductSummand a H hH i) := by
  cases i
  · change CompleteBooleanAlgebra P
    infer_instance
  · exact principalIdealCompleteBooleanAlgebra eᶜ

local notation "D" => relativeProductSummand a H hH
local notation "B" => (∀ i : Bool, D i)
local notation "productJoins" => booleanProductSup (fun i : Bool => fun f : ℕ → D i => ⨆ n, f n)
local notation "productJoinLUB" => isLUB_booleanProductSup (fun _ _ => isLUB_iSup)

def relativeProductSummandMeasure (i : Bool) : BooleanSigmaMeasureData (D i) joins := by
  cases i
  · exact sigmaMeasure m hm H hH
  · exact BooleanMeasureAction.relativeMeasure μ eᶜ

def relativeProductSummandExponent (i : Bool) :
    BooleanNakanoExponent (fun f : ℕ → D i => ⨆ n, f n) joinLUB := by
  cases i
  · exact supportProductExponent a H hH
  · exact restrictedSummandExponent eᶜ p

local notation "ν" => relativeProductSummandMeasure a H hH
local notation "q" => relativeProductSummandExponent a H hH

/-- The disjoint sum of the finite product weight and the original complementary measure. -/
def relativeProductModelMeasure : BooleanSigmaMeasureData B productJoins :=
  booleanProductMeasure ν

/-- The assembled exponent combines the copied exponent and the original
complementary restriction, with the same interval bounds. -/
def relativeProductModelExponent :
    BooleanNakanoExponent productJoins productJoinLUB where
  scalar := booleanProductScalar (fun i => (q i).scalar)
  lower := p.lower
  upper := p.upper
  one_le_lower := p.one_le_lower
  lower_le_upper := p.lower_le_upper
  full := by
    ext i
    have h := booleanProductScalar_value (C := D) (fun _ _ => isLUB_iSup)
      (booleanProductScalar (fun i => (q i).scalar)) i (A := Icc p.lower p.upper) measurableSet_Icc
    rw [booleanProductScalarCoordinate_product] at h
    cases i
    · exact h.trans (supportProductExponent a H hH).full
    · exact h.trans (restrictedSummandExponent eᶜ p).full

local notation "mass" => relativeProductModelMeasure a H hH
local notation "exponent" => relativeProductModelExponent a H hH
local notation "Y" => BooleanNakanoSpace mass exponent

private theorem relativeProductVector_ext {x y : Y}
    (h : ∀ i, booleanProductScalarCoordinate (C := D) x.scalar i =
      booleanProductScalarCoordinate y.scalar i) : x = y := by
  apply ext
  apply IntrinsicRationalScalar.ext
  intro r
  funext i
  exact congrArg (fun f => f.cut r) (h i)

private def relativeProductScalarSummands (hP : ∀ r : ℚ, (conditionalScaleSupportExponent a).cut r ∈ H)
    (k : Bool) (x : X) (i : Bool) : Scalar (D i) :=
  match i with
  | false => (supportProductRatioVector a H hH hP k x).scalar
  | true => (restrictVector eᶜ x).scalar

variable (hP : ∀ r : ℚ, (conditionalScaleSupportExponent a).cut r ∈ H)


private theorem relativeProductScalar_modular (k : Bool) (x : X) :
    booleanNakanoModular productJoins productJoinLUB mass (booleanProductScalar (relativeProductScalarSummands a H hH hP k x))
      (exponent).scalar = cutModular x := by
  have h := booleanProductNakanoModular_eq_tsum (C := D) (fun _ _ => isLUB_iSup) ν
    (booleanProductScalar (relativeProductScalarSummands a H hH hP k x)) (booleanProductScalar (fun i => (q i).scalar))
  simp only [booleanProductScalarCoordinate_product, tsum_fintype, Fintype.sum_bool] at h
  change booleanNakanoModular productJoins productJoinLUB mass (booleanProductScalar (relativeProductScalarSummands a H hH hP k x))
    (exponent).scalar = cutModular (restrictVector eᶜ x) +
      cutModular (supportProductRatioVector a H hH hP k x) at h
  rw [h, add_comm, restrictVector_modular]
  exact (congrArg (· + cutModular (eventProjection eᶜ x))
    (supportProductRatio_modular a H hH hP k x)).trans (cutModular_split_eventCompl e x).symm

/-- The two original-algebra copies, assembled as a vector in the disjoint sum. -/
def relativeProductVector (k : Bool) (x : X) : Y :=
  ⟨booleanProductScalar (relativeProductScalarSummands a H hH hP k x), (relativeProductScalar_modular a H hH hP k x).trans_lt
    x.finite_modular⟩


theorem relativeProductVector_modular (k : Bool) (x : X) : cutModular (relativeProductVector a H hH hP k x) = cutModular x :=
  relativeProductScalar_modular a H hH hP k x

theorem relativeProductVector_smul (k : Bool) (t : ℝ) (x : X) : relativeProductVector a H hH hP k (t • x) = t • relativeProductVector a H hH hP k x := by
  apply relativeProductVector_ext a H hH
  intro i
  change booleanProductScalarCoordinate (booleanProductScalar (relativeProductScalarSummands a H hH hP k (t • x))) i =
    booleanProductScalarCoordinate (t • relativeProductVector a H hH hP k x).scalar i
  rw [booleanProductScalarCoordinate_product, scalar_smul,
    booleanProductScalarCoordinate_smul (fun _ _ => isLUB_iSup)]
  change relativeProductScalarSummands a H hH hP k (t • x) i =
    booleanScalarSmul joins joinLUB t (booleanProductScalarCoordinate (booleanProductScalar (relativeProductScalarSummands a H hH hP k x)) i)
  rw [booleanProductScalarCoordinate_product]
  cases i
  · exact congrArg scalar (supportProductRatioVector_smul a H hH hP k t x)
  · exact congrArg scalar (restrictVector_smul eᶜ t x)

theorem relativeProductVector_add (k : Bool) (x y : X) : relativeProductVector a H hH hP k (x + y) = relativeProductVector a H hH hP k x + relativeProductVector a H hH hP k y := by
  apply relativeProductVector_ext a H hH
  intro i
  change booleanProductScalarCoordinate (booleanProductScalar (relativeProductScalarSummands a H hH hP k (x + y))) i =
    booleanProductScalarCoordinate (relativeProductVector a H hH hP k x + relativeProductVector a H hH hP k y).scalar i
  rw [booleanProductScalarCoordinate_product, scalar_add,
    booleanProductScalarCoordinate_add (fun _ _ => isLUB_iSup)]
  change relativeProductScalarSummands a H hH hP k (x + y) i = booleanScalarAdd joins joinLUB
    (booleanProductScalarCoordinate (booleanProductScalar (relativeProductScalarSummands a H hH hP k x)) i)
    (booleanProductScalarCoordinate (booleanProductScalar (relativeProductScalarSummands a H hH hP k y)) i)
  rw [booleanProductScalarCoordinate_product, booleanProductScalarCoordinate_product]
  cases i
  · exact congrArg scalar (supportProductRatioVector_add a H hH hP k x y)
  · exact congrArg scalar (restrictVector_add eᶜ x y)

theorem relativeProductVector_abs (ha : 0 ≤ a) (k : Bool) (x : X) : relativeProductVector a H hH hP k |x| = |relativeProductVector a H hH hP k x| := by
  apply relativeProductVector_ext a H hH
  intro i
  change booleanProductScalarCoordinate (booleanProductScalar (relativeProductScalarSummands a H hH hP k |x|)) i =
    booleanProductScalarCoordinate |relativeProductVector a H hH hP k x|.scalar i
  rw [booleanProductScalarCoordinate_product, scalar_abs,
    booleanProductScalarCoordinate_abs (fun _ _ => isLUB_iSup)]
  change relativeProductScalarSummands a H hH hP k |x| i =
    booleanScalarAbs joins joinLUB (booleanProductScalarCoordinate (booleanProductScalar (relativeProductScalarSummands a H hH hP k x)) i)
  rw [booleanProductScalarCoordinate_product]
  cases i
  · exact (congrArg scalar (supportProductRatioVector_abs a H hH hP ha k x)).trans (scalar_abs _)
  · exact (congrArg scalar (restrictVector_abs eᶜ x)).trans (scalar_abs _)

theorem relativeProductVector_modular_smul (k : Bool) (t : ℝ) (x : X) :
    cutModular (t • relativeProductVector a H hH hP k x) = cutModular (t • x) := by
  rw [← relativeProductVector_smul, relativeProductVector_modular]

private theorem relativeProductVector_norm (k : Bool) (x : X) : ‖relativeProductVector a H hH hP k x‖ = ‖x‖ := by
  rw [norm_eq_gauge, norm_eq_gauge]
  unfold booleanNakanoLuxemburgGauge
  congr 1
  ext t
  change (0 < t ∧ cutModular (t⁻¹ • relativeProductVector a H hH hP k x) ≤ 1) ↔ (0 < t ∧ cutModular (t⁻¹ • x) ≤ 1)
  rw [relativeProductVector_modular_smul]

/-- The assembled maps are lattice-linear isometries by equality of the
original modular at every scale. -/
def relativeProductEmbedding (ha : 0 ≤ a) (k : Bool) : LatticeLinearIsometry X Y where
  toLinearIsometry :=
    { toFun := relativeProductVector a H hH hP k
      map_add' := relativeProductVector_add a H hH hP k
      map_smul' := relativeProductVector_smul a H hH hP k
      norm_map' := relativeProductVector_norm a H hH hP k }
  map_latticeAbs' := relativeProductVector_abs a H hH hP ha k

/-- The assembled copies coincide precisely when the ratio is measurable
over the conditioning algebra. Their complementary coordinates agree. -/
theorem relativeProductVectors_eq_iff (x : X) :
    relativeProductVector a H hH hP false x = relativeProductVector a H hH hP true x ↔ ∀ r, (supportRatio a x).cut r ∈ H := by
  rw [← supportProductRatioVectors_eq_iff a H hH hP x]
  constructor
  · intro h
    apply ext
    exact congrArg (fun y : Y => booleanProductScalarCoordinate y.scalar false) h
  · intro h
    apply relativeProductVector_ext a H hH
    intro i
    cases i
    · exact congrArg scalar h
    · rfl

/-- The anchor has the same image in the two assembled copies. -/
theorem relativeProductVectors_anchor_eq :
    relativeProductVector a H hH hP false a = relativeProductVector a H hH hP true a := by
  apply (relativeProductVectors_eq_iff a H hH hP a).mpr
  apply (supportProductRatioVectors_eq_iff a H hH hP a).mp
  apply ext
  rw [supportProductRatioVector_anchor, supportProductRatioVector_anchor]

/-- On the disjoint complement of the principal band the assembled copies agree. -/
theorem relativeProductVectors_eq_of_disjoint (x : X) (hx : LatticeDisjoint x a) :
    relativeProductVector a H hH hP false x = relativeProductVector a H hH hP true x := by
  have hx₀ : eventProjection e x = 0 := eventProjection_eq_zero_iff.mpr (by
    rw [inf_comm]
    exact (disjoint_iff_support x a).mp hx)
  have hz (k : Bool) : supportProductRatioVector a H hH hP k x = 0 := by
    have ht := supportProductRatio_modular a H hH hP k x
    rw [hx₀, cutModular, scalar_zero, booleanNakanoModular_zero] at ht
    apply ext
    rw [scalar_zero]
    exact (booleanNakanoModular_eq_zero_iff joins joinLUB (ν false)
      (q false).scalar (q false).one_le_lower (q false).full
      (supportProductRatioVector a H hH hP k x).scalar).mp ht
  apply (relativeProductVectors_eq_iff a H hH hP x).mpr
  exact (supportProductRatioVectors_eq_iff a H hH hP x).mp ((hz false).trans (hz true).symm)

end
end NakanoLattices.BooleanNakanoSpace
