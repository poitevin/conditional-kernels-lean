import NakanoLattices.Conditioning.RelativeProductAtomless
import NakanoLattices.Conditioning.RelativeProductCoincidence
import NakanoLattices.ParameterBands.RatioConvergence

/-! The weighted-support summand of the relative-product model (Proposition 7.9). -/

namespace NakanoLattices.BooleanNakanoSpace

open MeasureTheory RelativeGridCompletion Set

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

universe u

variable {C : Type u} [CompleteBooleanAlgebra C]

local notation "joins" => fun f : ℕ → _ => ⨆ n, f n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "unary" => booleanScalarEvaluation joins joinLUB
local instance supportRelativeProductIdeal (e : C) : CompleteBooleanAlgebra (Iic e) :=
  principalIdealCompleteBooleanAlgebra e

variable {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}
  (a : BooleanNakanoSpace μ p)

local notation "X" => BooleanNakanoSpace μ p
local notation "e" => booleanScalarSupport joins joinLUB a.scalar
local notation "A" => Iic e
local notation "m" => conditionalScaleSupportMeasure a
local notation "hm" => conditionalScaleSupportMeasure_finite a
local notation "p₀" => conditionalScaleSupportExponent a

/-- The ratio of a vector to itself is the constant one on its original support. -/
theorem supportRatio_anchor : supportRatio a a = booleanScalarConst joins joinLUB 1 := by
  let β := unary a.scalar
  let γ := supportEvaluation a β
  have he : (coordinateScalar β joinLUB id measurable_id).toRational = a.scalar :=
    IntrinsicRationalScalar.ext (booleanScalarEvaluation_cut joins joinLUB a.scalar)
  have hD : MeasurableSet ({0} : Set ℝ)ᶜ := (measurableSet_singleton _).compl
  have hfull : γ.value ({0} : Set ℝ)ᶜ hD = ⊤ := by
    apply Subtype.ext
    change e ⊓ e = e
    simp only [inf_idem]
  have hae : (fun z : ℝ => z / z) =ᵐ[coordinateEventDistribution γ m ⊤] (fun _ => 1) :=
    (ae_mem_coordinateEventDistribution γ m hD hfull.ge).mono (fun z hz => div_self hz)
  rw [supportRatio_coordinate a β id id measurable_id measurable_id a he he,
    booleanScalarConst_coordinate joins joinLUB γ]
  exact le_antisymm
    (coordinateScalar_le_of_ae m γ (measurable_id.div measurable_id) measurable_const hae.le)
    (coordinateScalar_le_of_ae m γ measurable_const (measurable_id.div measurable_id) hae.symm.le)

/-- Division on the original weighted support commutes with real scalar multiplication. -/
theorem supportRatio_smul (t : ℝ) (x : X) :
    supportRatio a (t • x) = booleanScalarSmul joins joinLUB t (supportRatio a x) := by
  let f : Fin 2 → IntrinsicRationalScalar C ⊥ ⊤ := ![a.scalar, x.scalar]
  let β := intrinsicJointBorel joins joinLUB f
  let Anchor : (Fin 2 → ℝ) → ℝ := Function.eval 0
  let U : (Fin 2 → ℝ) → ℝ := Function.eval 1
  have hA : Measurable Anchor := measurable_pi_apply 0
  have hU : Measurable U := measurable_pi_apply 1
  have eA : (coordinateScalar β joinLUB Anchor hA).toRational = a.scalar := jointCoordinate_eq f 0
  have eU : (coordinateScalar β joinLUB U hU).toRational = x.scalar := jointCoordinate_eq f 1
  have eT : (coordinateScalar β joinLUB (fun z => t * U z) (hU.const_mul t)).toRational =
      (t • x).scalar := by
    rw [scalar_smul, ← eU, booleanScalarSmul_coordinate]
  rw [supportRatio_coordinate a β Anchor _ hA (hU.const_mul t) _ eA eT,
    supportRatio_coordinate a β Anchor U hA hU x eA eU, booleanScalarSmul_coordinate]
  congr 2
  funext z
  exact mul_div_assoc t (U z) (Anchor z)

/-- Division on the original weighted support commutes with addition. -/
theorem supportRatio_add (x y : X) : supportRatio a (x + y) =
    booleanScalarAdd joins joinLUB (supportRatio a x) (supportRatio a y) := by
  let f : Fin 3 → IntrinsicRationalScalar C ⊥ ⊤ := ![a.scalar, x.scalar, y.scalar]
  let β := intrinsicJointBorel joins joinLUB f
  let Anchor : (Fin 3 → ℝ) → ℝ := Function.eval 0
  let U : (Fin 3 → ℝ) → ℝ := Function.eval 1
  let V : (Fin 3 → ℝ) → ℝ := Function.eval 2
  have hA : Measurable Anchor := measurable_pi_apply 0
  have hU : Measurable U := measurable_pi_apply 1
  have hV : Measurable V := measurable_pi_apply 2
  have eA : (coordinateScalar β joinLUB Anchor hA).toRational = a.scalar := jointCoordinate_eq f 0
  have eU : (coordinateScalar β joinLUB U hU).toRational = x.scalar := jointCoordinate_eq f 1
  have eV : (coordinateScalar β joinLUB V hV).toRational = y.scalar := jointCoordinate_eq f 2
  have eT : (coordinateScalar β joinLUB (fun z => U z + V z) (hU.add hV)).toRational =
      (x + y).scalar := by rw [scalar_add, ← eU, ← eV, booleanScalarAdd_coordinate]
  rw [supportRatio_coordinate a β Anchor _ hA (hU.add hV) _ eA eT,
    supportRatio_coordinate a β Anchor U hA hU x eA eU,
    supportRatio_coordinate a β Anchor V hA hV y eA eV, booleanScalarAdd_coordinate]
  congr 2
  funext z
  exact add_div (U z) (V z) (Anchor z)

/-- Division by a nonnegative anchor commutes with the lattice absolute value. -/
theorem supportRatio_abs (ha : 0 ≤ a) (x : X) : supportRatio a |x| =
    booleanScalarAbs joins joinLUB (supportRatio a x) := by
  let f : Fin 2 → IntrinsicRationalScalar C ⊥ ⊤ := ![a.scalar, x.scalar]
  let β := intrinsicJointBorel joins joinLUB f
  let Anchor (z : Fin 2 → ℝ) := |z 0|
  let U : (Fin 2 → ℝ) → ℝ := Function.eval 1
  have hA : Measurable Anchor := (measurable_pi_apply (0 : Fin 2)).abs
  have hU : Measurable U := measurable_pi_apply 1
  have eU : (coordinateScalar β joinLUB U hU).toRational = x.scalar := jointCoordinate_eq f 1
  have eA : (coordinateScalar β joinLUB Anchor hA).toRational = a.scalar := by
    have ha' : (coordinateScalar β joinLUB (Function.eval (0 : Fin 2)) (measurable_pi_apply 0)).toRational =
        a.scalar := jointCoordinate_eq f 0
    rw [← abs_of_nonneg ha, scalar_abs, ← ha', booleanScalarAbs_coordinate]
  have eV : (coordinateScalar β joinLUB (fun z => |U z|) hU.abs).toRational = |x|.scalar := by
    rw [scalar_abs, ← eU, booleanScalarAbs_coordinate]
  rw [supportRatio_coordinate a β Anchor _ hA hU.abs _ eA eV,
    supportRatio_coordinate a β Anchor U hA hU x eA eU, booleanScalarAbs_coordinate]
  congr 2
  funext z
  rw [abs_div, abs_of_nonneg (show 0 ≤ Anchor z from abs_nonneg _)]

variable (H : BooleanSubalgebra (Iic (booleanScalarSupport (fun f : ℕ → C => ⨆ n, f n)
    (fun _ => isLUB_iSup) a.scalar)))
  (hH : IsCountableSupClosed (fun f => ⨆ n : ℕ, f n) H)

local notation "P" => RelativeGridCompletion m hm H hH
local notation "n" => sigmaMeasure m hm H hH

/-- The two canonical support event embeddings, indexed by the chosen copy. -/
def supportProductEventCopy (i : Bool) : BoundedLatticeHom A P :=
  match i with
  | false => left m hm H hH
  | true => right m hm H hH

theorem supportProductEventCopy_leftOrdContinuous (i : Bool) :
    LeftOrdContinuous (supportProductEventCopy a H hH i) := by
  cases i
  · exact left_leftOrdContinuous m hm H hH
  · exact right_leftOrdContinuous m hm H hH

theorem supportProductEventCopy_mass (i : Bool) (b : A) :
    (n).mass (supportProductEventCopy a H hH i b) = (m).mass b := by
  cases i
  · exact left_mass m hm H hH b
  · exact right_mass m hm H hH b

/-- The two copies of a scalar apply the event embeddings to its rational cuts. -/
def supportProductScalarCopy (i : Bool) (f : IntrinsicRationalScalar A ⊥ ⊤) :
    IntrinsicRationalScalar P ⊥ ⊤ :=
  intrinsicScalarMap (supportProductEventCopy a H hH i)
    (supportProductEventCopy_leftOrdContinuous a H hH i) f

local notation "copy" => supportProductScalarCopy a H hH

theorem supportProductScalarCopies_eq_iff (f : IntrinsicRationalScalar A ⊥ ⊤) :
    copy false f = copy true f ↔ ∀ r, f.cut r ∈ H :=
  copies_eq_iff m hm H hH f

/-- The exponent on the product support is the first copy of the restricted exponent. -/
def supportProductExponent :
    BooleanNakanoExponent (fun f : ℕ → P => ⨆ k, f k) joinLUB where
  scalar := copy false p₀
  lower := p.lower
  upper := p.upper
  one_le_lower := p.one_le_lower
  lower_le_upper := p.lower_le_upper
  full := by
    change (unary (intrinsicScalarMap (supportProductEventCopy a H hH false)
      (supportProductEventCopy_leftOrdContinuous a H hH false) p₀)).value
        (Icc p.lower p.upper) measurableSet_Icc = ⊤
    rw [intrinsicScalarMap_booleanValue joins joins joinLUB joinLUB,
      conditionalScaleSupportExponent_full a, map_top]

/-- Conditioning on the restricted exponent makes its two copies coincide. -/
theorem supportProductExponent_eq_copy (hP : ∀ r, (p₀).cut r ∈ H) (i : Bool) :
    (supportProductExponent a H hH).scalar = copy i p₀ := by
  cases i
  · rfl
  · exact (supportProductScalarCopies_eq_iff a H hH p₀).mpr hP

/-- The product exponent events are the copied exponent events on the
original support, for either choice of copy. -/
theorem supportProductExponent_value (hP : ∀ r, (p₀).cut r ∈ H) (i : Bool)
    {U : Set ℝ} (hU : MeasurableSet U) :
    (unary (supportProductExponent a H hH).scalar).value U hU =
      supportProductEventCopy a H hH i ((unary p₀).value U hU) := by
  rw [supportProductExponent_eq_copy a H hH hP i]
  exact intrinsicScalarMap_booleanValue joins joins joinLUB joinLUB
    (supportProductEventCopy a H hH i) (supportProductEventCopy_leftOrdContinuous a H hH i) p₀ hU

/-- The weighted-support summand contributes exactly the modular of the
original principal-band projection. -/
theorem supportProductRatio_modular (hP : ∀ r, (p₀).cut r ∈ H) (i : Bool) (x : X) :
    booleanNakanoModular joins joinLUB n (copy i (supportRatio a x))
        (supportProductExponent a H hH).scalar = cutModular (eventProjection e x) := by
  rw [supportProductExponent_eq_copy a H hH hP i]
  exact (intrinsicScalarMap_booleanNakanoModular joins joins joinLUB joinLUB
    (supportProductEventCopy a H hH i) (supportProductEventCopy_leftOrdContinuous a H hH i)
    m n (supportProductEventCopy_mass a H hH i) (supportRatio a x) p₀).trans
      (supportRatio_modular_eq_projection a x)

/-- The ratio copy is a genuine finite-modular vector in the product summand. -/
def supportProductRatioVector (hP : ∀ r, (p₀).cut r ∈ H) (i : Bool) (x : X) :
    BooleanNakanoSpace n (supportProductExponent a H hH) :=
  ⟨copy i (supportRatio a x), (supportProductRatio_modular a H hH hP i x).trans_lt
    (eventProjection e x).finite_modular⟩

/-- Scaling either copy of a ratio agrees with taking the ratio of the scaled vector. -/
theorem supportProductRatioVector_smul (hP : ∀ r, (p₀).cut r ∈ H)
    (i : Bool) (t : ℝ) (x : X) :
    supportProductRatioVector a H hH hP i (t • x) = t • supportProductRatioVector a H hH hP i x := by
  apply ext
  change copy i (supportRatio a (t • x)) = (t • supportProductRatioVector a H hH hP i x).scalar
  rw [supportRatio_smul, scalar_smul]
  exact intrinsicScalarMap_jointBorelApply joins joins joinLUB joinLUB
    (supportProductEventCopy a H hH i) (supportProductEventCopy_leftOrdContinuous a H hH i)
    (fun _ : Fin 1 => supportRatio a x) (fun z => t * z 0)
    (measurable_const.mul (measurable_pi_apply (0 : Fin 1)))

theorem supportProductRatioVector_add (hP : ∀ r, (p₀).cut r ∈ H) (i : Bool) (x y : X) :
    supportProductRatioVector a H hH hP i (x + y) =
      supportProductRatioVector a H hH hP i x + supportProductRatioVector a H hH hP i y := by
  apply ext
  change copy i (supportRatio a (x + y)) =
    (supportProductRatioVector a H hH hP i x + supportProductRatioVector a H hH hP i y).scalar
  rw [supportRatio_add, scalar_add]
  exact intrinsicScalarMap_jointBorelApply_pair joins joins joinLUB joinLUB
    (supportProductEventCopy a H hH i) (supportProductEventCopy_leftOrdContinuous a H hH i)
    (supportRatio a x) (supportRatio a y) (fun z => z 0 + z 1)
    ((measurable_pi_apply (0 : Fin 2)).add (measurable_pi_apply (1 : Fin 2)))

theorem supportProductRatioVector_abs (hP : ∀ r, (p₀).cut r ∈ H) (ha : 0 ≤ a)
    (i : Bool) (x : X) :
    supportProductRatioVector a H hH hP i |x| = |supportProductRatioVector a H hH hP i x| := by
  apply ext
  change copy i (supportRatio a |x|) = |supportProductRatioVector a H hH hP i x|.scalar
  rw [supportRatio_abs a ha, scalar_abs]
  exact intrinsicScalarMap_jointBorelApply joins joins joinLUB joinLUB
    (supportProductEventCopy a H hH i) (supportProductEventCopy_leftOrdContinuous a H hH i)
    (fun _ : Fin 1 => supportRatio a x) (fun z => |z 0|) (measurable_pi_apply (0 : Fin 1)).abs

/-- The modular contribution from the support agrees at every real scale. -/
theorem supportProductRatioVector_modular_smul (hP : ∀ r, (p₀).cut r ∈ H)
    (i : Bool) (t : ℝ) (x : X) :
    cutModular (t • supportProductRatioVector a H hH hP i x) =
      cutModular (t • eventProjection e x) := by
  rw [← supportProductRatioVector_smul a H hH hP i t x, ← eventProjection_smul]
  exact supportProductRatio_modular a H hH hP i (t • x)

/-- Both copies send the anchor to the constant one. -/
theorem supportProductRatioVector_anchor (hP : ∀ r, (p₀).cut r ∈ H) (i : Bool) :
    (supportProductRatioVector a H hH hP i a).scalar = booleanScalarConst joins joinLUB 1 := by
  change copy i (supportRatio a a) = _
  rw [supportRatio_anchor]
  apply IntrinsicRationalScalar.ext
  intro r
  change (intrinsicScalarMap (supportProductEventCopy a H hH i)
    (supportProductEventCopy_leftOrdContinuous a H hH i)
    (booleanScalarConst joins joinLUB 1)).cut r = _
  rw [intrinsicScalarMap_cut, booleanScalarConst_cut, booleanScalarConst_cut]
  split <;> simp

/-- The two product-summand vectors agree precisely for a measurable source ratio. -/
theorem supportProductRatioVectors_eq_iff (hP : ∀ r, (p₀).cut r ∈ H) (x : X) :
    supportProductRatioVector a H hH hP false x = supportProductRatioVector a H hH hP true x ↔
      ∀ r, (supportRatio a x).cut r ∈ H := by
  rw [← (supportProductScalarCopies_eq_iff a H hH (supportRatio a x))]
  exact ⟨fun h => congrArg scalar h, fun h => ext h⟩

/-- Atomlessness of the original algebra passes to the weighted-support product. -/
theorem supportProduct_atomless (hsplit : ∀ b : C, b ≠ ⊥ → ∃ c, ⊥ < c ∧ c < b)
    (b : P) (hb : b ≠ ⊥) : ∃ c, ⊥ < c ∧ c < b := by
  apply exists_subevent_of_atomless m hm H hH _ hb
  intro d hd
  obtain ⟨c, hc₀, hcd⟩ := hsplit d.1 (fun h => hd (Subtype.ext h))
  exact ⟨⟨c, hcd.le.trans d.2⟩, hc₀, hcd⟩

end
end NakanoLattices.BooleanNakanoSpace
