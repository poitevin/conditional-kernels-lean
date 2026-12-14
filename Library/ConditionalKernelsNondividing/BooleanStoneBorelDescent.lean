import ConditionalKernelsNondividing.IntrinsicBorelSubspaceCalculus

/-! The general Borel-descent theorem, including literal rational-box
uniqueness and subspace scalar existence/uniqueness, in the internally
constructed measure-space representation. -/

namespace ConditionalKernelsNondividing

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {C : Type*} [BooleanAlgebra C]
  (cSup : (ℕ → C) → C) (hcSup : ∀ c, IsLUB (range c) (cSup c))
  (m : BooleanSigmaMeasureData C cSup)

local notation "μ" => booleanStoneMeasure cSup hcSup m
local notation "e" => booleanStoneEventOrderIso cSup hcSup m
local notation "hzero" => booleanStoneEventOrderIso_bot cSup hcSup m
local notation "hone" => booleanStoneEventOrderIso_top cSup hcSup m

def booleanStoneUnaryBorelEvaluation (f : IntrinsicRationalScalar C ⊥ ⊤) :
    SigmaBooleanEvaluation ℝ C cSup :=
  intrinsicUnaryBorelEvaluation μ e hzero hone cSup hcSup f

def booleanStoneBorelSubspaceApply {n : ℕ}
    (f : Fin n → IntrinsicRationalScalar C ⊥ ⊤)
    (S : Set (Fin n → ℝ)) (hS : MeasurableSet S) (h : S → ℝ) (hh : Measurable h) :
    IntrinsicRationalScalar C ⊥ ⊤ :=
  intrinsicBorelSubspaceApply μ e hzero hone f S hS h hh

/-- Uniqueness from the EXACT rational-open-box finite-meet formula. -/
theorem booleanStoneBorelEvaluation_unique_boxes {n : ℕ}
    (f : Fin n → IntrinsicRationalScalar C ⊥ ⊤)
    (beta : SigmaBooleanEvaluation (Fin n → ℝ) C cSup)
    (hboxes : ∀ (a b : Fin n → ℚ), beta.value
      (Set.pi univ (fun i => Ioo (a i : ℝ) (b i : ℝ)))
      (MeasurableSet.univ_pi fun _ => measurableSet_Ioo) =
      Finset.univ.inf (fun i => (booleanStoneUnaryBorelEvaluation cSup hcSup m (f i)).value
        (Ioo (a i : ℝ) (b i : ℝ)) measurableSet_Ioo))
    {E : Set (Fin n → ℝ)} (hE : MeasurableSet E) :
    beta.value E hE = (booleanStoneBorelEvaluation cSup hcSup m f).value E hE := by
  apply beta.value_eq_of_rationalBoxes _ _ hE
  intro a b _
  exact (hboxes a b).trans (booleanStoneBorelEvaluation_rationalBox cSup hcSup m f a b).symm

/-- The literal source existence-and-uniqueness assertion, for every
Borel subspace function and ALL its Borel output cuts. -/
theorem booleanStoneBorelSubspace_existsUnique {n : ℕ}
    (f : Fin n → IntrinsicRationalScalar C ⊥ ⊤)
    (S : Set (Fin n → ℝ)) (hS : MeasurableSet S) (h : S → ℝ) (hh : Measurable h)
    (hfull : (booleanStoneBorelEvaluation cSup hcSup m f).value S hS = ⊤) :
    ∃! g : IntrinsicRationalScalar C ⊥ ⊤, ∀ (D : Set ℝ) (hD : MeasurableSet D),
      (booleanStoneUnaryBorelEvaluation cSup hcSup m g).value D hD =
      (booleanStoneBorelEvaluation cSup hcSup m f).value
        (((↑) : S → (Fin n → ℝ)) '' (h ⁻¹' D))
        (measurableSet_borelSubspacePreimage S hS h hh hD) := by
  refine ⟨booleanStoneBorelSubspaceApply cSup hcSup m f S hS h hh, ?_, ?_⟩
  · intro D hD
    exact intrinsicBorelSubspaceApply_borelCut μ e hzero hone cSup hcSup f S hS h hh hfull hD
  · intro g hg
    exact intrinsicBorelSubspaceApply_unique μ e hzero hone cSup hcSup f S hS h hh hfull g hg

theorem booleanStoneBorelSubspaceApply_comp {n k : ℕ}
    (f : Fin n → IntrinsicRationalScalar C ⊥ ⊤)
    (S : Set (Fin n → ℝ)) (hS : MeasurableSet S)
    (T : Set (Fin k → ℝ)) (hT : MeasurableSet T)
    (F : S → T) (hF : Measurable F) (G : T → ℝ) (hG : Measurable G)
    (hfull : (booleanStoneBorelEvaluation cSup hcSup m f).value S hS = ⊤) :
    booleanStoneBorelSubspaceApply cSup hcSup m
      (fun i => booleanStoneBorelSubspaceApply cSup hcSup m f S hS
        (fun z => (F z).val i) ((measurable_pi_apply i).comp (measurable_subtype_coe.comp hF)))
      T hT G hG =
    booleanStoneBorelSubspaceApply cSup hcSup m f S hS (fun z => G (F z)) (hG.comp hF) :=
  intrinsicBorelSubspaceApply_comp μ e hzero hone cSup hcSup f S hS T hT F hF G hG hfull

/-- The constructed scalar is actual pointwise subspace evaluation
modulo null events, using the explicitly measurable zero extension. -/
theorem booleanStoneBorelSubspaceApply_rep {n : ℕ}
    (f : Fin n → IntrinsicRationalScalar C ⊥ ⊤)
    (S : Set (Fin n → ℝ)) (hS : MeasurableSet S) (h : S → ℝ) (hh : Measurable h) :
    booleanStoneScalarOrderIso cSup hcSup m
      (booleanStoneBorelSubspaceApply cSup hcSup m f S hS h hh) =
    scalarBorelSubspaceApply (fun i => booleanStoneScalarOrderIso cSup hcSup m (f i)) S hS h hh :=
  (intrinsicScalarRepresentation μ e hzero hone).apply_symm_apply _

theorem booleanStoneBorelSubspaceApply_eq_extension {n : ℕ}
    (f : Fin n → IntrinsicRationalScalar C ⊥ ⊤)
    (S : Set (Fin n → ℝ)) (hS : MeasurableSet S) (h : S → ℝ) (hh : Measurable h)
    (hfull : (booleanStoneBorelEvaluation cSup hcSup m f).value S hS = ⊤)
    (H : (Fin n → ℝ) → ℝ) (hH : Measurable H) (hext : ∀ z : S, H z.1 = h z) :
    booleanStoneBorelSubspaceApply cSup hcSup m f S hS h hh =
      booleanStoneBorelApply cSup hcSup m f H hH :=
  intrinsicBorelSubspaceApply_eq_extension μ e hzero hone cSup hcSup f S hS h hh hfull H hH hext

/-- The subspace evaluation's positive integral, with infinite values
allowed, agrees with its pointwise representative. -/
theorem booleanStoneBorelSubspaceApply_positiveIntegral {n : ℕ}
    (f : Fin n → IntrinsicRationalScalar C ⊥ ⊤)
    (S : Set (Fin n → ℝ)) (hS : MeasurableSet S) (h : S → ℝ) (hh : Measurable h) :
    intrinsicPositiveIntegral m.mass
      (intrinsicRealScalar μ e hzero hone
        (booleanStoneBorelSubspaceApply cSup hcSup m f S hS h hh)) =
      ∫⁻ χ, ENNReal.ofReal (borelSubspaceExtend S h
        (fun i => booleanStoneScalarOrderIso cSup hcSup m (f i) χ)) ∂μ :=
  booleanStoneBorel_positiveIntegral cSup hcSup m f
    (borelSubspaceExtend S h) (measurable_borelSubspaceExtend hS h hh)

include cSup hcSup in
/-- The same intrinsic subspace scalar is obtained in EVERY other
event representation, with no correspondence of scalars assumed. -/
theorem booleanStoneBorelSubspaceApply_independent
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) (d : C ≃o MeasureAlgebra ν)
    (hd0 : d ⊥ = MeasureAlgebra.ofSet ν ∅ MeasurableSet.empty)
    (hd1 : d ⊤ = MeasureAlgebra.ofSet ν univ MeasurableSet.univ)
    {n : ℕ} (f : Fin n → IntrinsicRationalScalar C ⊥ ⊤)
    (S : Set (Fin n → ℝ)) (hS : MeasurableSet S) (h : S → ℝ) (hh : Measurable h) :
    booleanStoneBorelSubspaceApply cSup hcSup m f S hS h hh =
      intrinsicBorelSubspaceApply ν d hd0 hd1 f S hS h hh :=
  intrinsicBorelApply_independent μ ν e d hzero hone hd0 hd1 cSup hcSup f _ _

end
end ConditionalKernelsNondividing
