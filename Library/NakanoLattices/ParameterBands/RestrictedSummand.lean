import NakanoLattices.Conditioning.BooleanHomogeneousLaw
import NakanoLattices.ParameterBands.RatioAlgebraRestriction
import NakanoLattices.Stability.FiniteBandNorm

/-! A Nakano summand restricted to an original Boolean event (Proposition 7.9). -/

namespace NakanoLattices.BooleanNakanoSpace

open MeasureTheory Set
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joins" => fun f : ℕ → _ => ⨆ n, f n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "unary" => booleanScalarEvaluation joins joinLUB
local instance restrictedSummandAlgebra (d : C) : CompleteBooleanAlgebra (Iic d) :=
  principalIdealCompleteBooleanAlgebra d

variable {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}

local notation "X" => BooleanNakanoSpace μ p

private def meetRestriction (d : C) : BoundedLatticeHom C (Iic d) :=
  (relativeEventRestriction (show d ≤ (⊤ : C) from le_top)).comp
    (booleanHomOfOrderIso (OrderIso.IicTop (α := C)).symm)

private theorem meetRestriction_leftOrdContinuous (d : C) :
    LeftOrdContinuous (meetRestriction d) := by
  have h : LeftOrdContinuous (relativeEventRestriction (show d ≤ (⊤ : C) from le_top)) := by
    intro S b hb
    rw [hb.unique (isLUB_sSup S), relativeEventRestriction_sSup]
    exact isLUB_sSup _
  exact h.comp (booleanHomOfOrderIso_continuous (OrderIso.IicTop (α := C)).symm)

local notation "j" => meetRestriction
local notation "hj" => meetRestriction_leftOrdContinuous

private theorem scalarRestrict_eq_map (d : C) (f : IntrinsicRationalScalar C ⊥ ⊤) :
    booleanScalarRestrict d f = intrinsicScalarMap (j d) (hj d) f := by
  apply IntrinsicRationalScalar.ext
  intro r
  apply Subtype.ext
  rw [booleanScalarRestrict_cut, intrinsicScalarMap_cut]
  rfl

/-- The original exponent restricted to an event, with the same bounding interval. -/
def restrictedSummandExponent (d : C) (p : BooleanNakanoExponent
    (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)) :
    BooleanNakanoExponent (fun f : ℕ → Iic d => ⨆ n, f n) joinLUB where
  scalar := booleanScalarRestrict d p.scalar
  lower := p.lower
  upper := p.upper
  one_le_lower := p.one_le_lower
  lower_le_upper := p.lower_le_upper
  full := by
    apply Subtype.ext
    rw [booleanScalarEvaluation_restrict_value joins joinLUB d p.scalar joins joinLUB
      measurableSet_Icc, p.full, inf_top_eq]
    rfl

variable (d : C)

local notation "ν" => BooleanMeasureAction.relativeMeasure μ d
local notation "q" => restrictedSummandExponent d p
local notation "Y" => BooleanNakanoSpace ν q

/-- The modular on a relative algebra is the modular of the original event projection. -/
theorem modular_scalarRestrict (x : X) :
    booleanNakanoModular joins joinLUB ν (booleanScalarRestrict d x.scalar) (q).scalar =
      cutModular (eventProjection d x) := by
  rw [modular_eventProjection, booleanWeightedEventMass_eq_lintegral]
  let f := booleanNakanoPower joins joinLUB x.scalar p.scalar
  change booleanPositiveIntegral joins joinLUB ν
      (booleanNakanoPower joins joinLUB (booleanScalarRestrict d x.scalar)
        (booleanScalarRestrict d p.scalar)) = _
  have hpow : booleanNakanoPower joins joinLUB (booleanScalarRestrict d x.scalar)
      (booleanScalarRestrict d p.scalar) = intrinsicScalarMap (j d) (hj d) f := by
    rw [scalarRestrict_eq_map, scalarRestrict_eq_map]
    exact (intrinsicScalarMap_jointBorelApply_pair joins joins joinLUB joinLUB
      (j d) (hj d) x.scalar p.scalar intrinsicVariablePowerGate
      continuous_intrinsicVariablePowerGate.measurable).symm
  rw [hpow]
  unfold booleanPositiveIntegral intrinsicPositiveIntegral
  apply lintegral_congr
  intro t
  rw [intrinsicScalarMap_booleanRealCut joins joins joinLUB joinLUB (j d) (hj d)]
  rfl

/-- Restrict any vector to the original event, keeping its finite modular. -/
def restrictVector (x : X) : Y :=
  ⟨booleanScalarRestrict d x.scalar, (modular_scalarRestrict d x).trans_lt
    (eventProjection d x).finite_modular⟩

theorem restrictVector_modular (x : X) :
    cutModular (restrictVector d x) = cutModular (eventProjection d x) :=
  modular_scalarRestrict d x

theorem restrictVector_smul (t : ℝ) (x : X) :
    restrictVector d (t • x) = t • restrictVector d x := by
  apply ext
  change booleanScalarRestrict d (t • x).scalar = (t • restrictVector d x).scalar
  rw [scalar_smul, scalar_smul]
  change booleanScalarRestrict d (booleanScalarSmul joins joinLUB t x.scalar) =
    booleanScalarSmul joins joinLUB t (booleanScalarRestrict d x.scalar)
  rw [scalarRestrict_eq_map, scalarRestrict_eq_map]
  exact intrinsicScalarMap_jointBorelApply joins joins joinLUB joinLUB (j d) (hj d)
    (fun _ : Fin 1 => x.scalar) (fun z => t * z 0)
    (measurable_const.mul (measurable_pi_apply (0 : Fin 1)))

theorem restrictVector_add (x y : X) :
    restrictVector d (x + y) = restrictVector d x + restrictVector d y := by
  apply ext
  change booleanScalarRestrict d (x + y).scalar = (restrictVector d x + restrictVector d y).scalar
  rw [scalar_add, scalar_add]
  change booleanScalarRestrict d (booleanScalarAdd joins joinLUB x.scalar y.scalar) =
    booleanScalarAdd joins joinLUB (booleanScalarRestrict d x.scalar) (booleanScalarRestrict d y.scalar)
  rw [scalarRestrict_eq_map, scalarRestrict_eq_map, scalarRestrict_eq_map]
  exact intrinsicScalarMap_jointBorelApply_pair joins joins joinLUB joinLUB (j d) (hj d)
    x.scalar y.scalar (fun z => z 0 + z 1)
    ((measurable_pi_apply (0 : Fin 2)).add (measurable_pi_apply (1 : Fin 2)))

theorem restrictVector_abs (x : X) : restrictVector d |x| = |restrictVector d x| := by
  apply ext
  change booleanScalarRestrict d |x|.scalar = |restrictVector d x|.scalar
  rw [scalar_abs, scalar_abs]
  change booleanScalarRestrict d (booleanScalarAbs joins joinLUB x.scalar) =
    booleanScalarAbs joins joinLUB (booleanScalarRestrict d x.scalar)
  rw [scalarRestrict_eq_map, scalarRestrict_eq_map]
  exact intrinsicScalarMap_jointBorelApply joins joins joinLUB joinLUB (j d) (hj d)
    (fun _ : Fin 1 => x.scalar) (fun z => |z 0|) (measurable_pi_apply (0 : Fin 1)).abs

theorem restrictVector_modular_smul (t : ℝ) (x : X) :
    cutModular (t • restrictVector d x) = cutModular (t • eventProjection d x) := by
  rw [← restrictVector_smul, restrictVector_modular, eventProjection_smul]

/-- A vector supported on a disjoint event restricts to zero. -/
theorem restrictVector_eq_zero_of_inf_support (x : X)
    (hx : d ⊓ booleanScalarSupport joins joinLUB x.scalar = ⊥) :
    restrictVector d x = 0 := by
  have he : eventProjection d x = 0 := eventProjection_eq_zero_iff.mpr hx
  have hm : cutModular (restrictVector d x) = 0 := by
    rw [restrictVector_modular, he, cutModular, scalar_zero, booleanNakanoModular_zero]
  apply ext
  rw [scalar_zero]
  exact (booleanNakanoModular_eq_zero_iff joins joinLUB ν (q).scalar (q).one_le_lower
    (q).full (restrictVector d x).scalar).mp hm

/-- The two complementary event projections split the original modular. -/
theorem cutModular_split_eventCompl (x : X) :
    cutModular x = cutModular (eventProjection d x) + cutModular (eventProjection dᶜ x) := by
  let events : Bool → C := fun i => if i then dᶜ else d
  have hdis : Pairwise (fun i k => Disjoint (events i) (events k)) := by
    intro i k hik
    cases i <;> cases k <;> simp_all [events, disjoint_iff]
  have hcover : Finset.univ.sup events = ⊤ := by
    rw [show (Finset.univ : Finset Bool) = {false, true} by decide, Finset.sup_insert,
      Finset.sup_singleton]
    exact sup_compl_eq_top
  rw [add_comm]
  simpa only [Fintype.sum_bool, events, Bool.false_eq_true, if_false, if_true] using
    modular_eq_sum_eventProjections x events hdis hcover

end
end NakanoLattices.BooleanNakanoSpace
