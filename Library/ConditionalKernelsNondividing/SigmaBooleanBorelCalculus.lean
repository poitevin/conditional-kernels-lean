import ConditionalKernelsNondividing.SigmaBooleanScalarAlgebra
import ConditionalKernelsNondividing.IntrinsicBorelBoxes

/-! Finite Borel calculus for arbitrary Boolean sigma algebras, on BOTH
original scalar carriers. No mass, event model or scalar representation
is supplied. Actual full-real cuts, box values, uniqueness, composition
and agreement with EVERY measure-space representation are derived. -/

namespace ConditionalKernelsNondividing

open MeasureTheory Set

noncomputable section

variable {C : Type*} [BooleanAlgebra C]
  (cSup : (ℕ → C) → C) (hcSup : ∀ f, IsLUB (range f) (cSup f))

local notation "S" => IntrinsicRationalScalar C ⊥ ⊤
local notation "T" => IntrinsicRealScalar C ⊥ ⊤
local notation "m" => sigmaBooleanAuxiliaryMeasureData cSup hcSup
local notation "μ" => sigmaBooleanScalarMeasure cSup hcSup
local notation "e" => sigmaBooleanScalarEventOrderIso cSup hcSup
local notation "h0" => booleanStoneEventOrderIso_bot cSup hcSup m
local notation "h1" => booleanStoneEventOrderIso_top cSup hcSup m

abbrev sigmaBooleanBorelEvaluation {n : ℕ} (f : Fin n → S) :=
  booleanStoneBorelEvaluation cSup hcSup m f

abbrev sigmaBooleanUnaryBorelEvaluation (f : S) :=
  intrinsicUnaryBorelEvaluation μ e h0 h1 cSup hcSup f

abbrev sigmaBooleanBorelApply {n : ℕ} (f : Fin n → S)
    (H : (Fin n → ℝ) → ℝ) (hH : Measurable H) :=
  booleanStoneBorelApply cSup hcSup m f H hH

theorem sigmaBooleanBorelEvaluation_coordinateCut {n : ℕ}
    (f : Fin n → S) (i : Fin n) (r : ℚ) :
    (sigmaBooleanBorelEvaluation cSup hcSup f).value
      ((fun z : Fin n → ℝ => z i) ⁻¹' Ioi (r : ℝ))
      ((measurable_pi_apply i) measurableSet_Ioi) = (f i).cut r :=
  booleanStoneBorelEvaluation_coordinateCut cSup hcSup m f i r

theorem sigmaBooleanBorelEvaluation_unique {n : ℕ}
    (f : Fin n → S) (beta : SigmaBooleanEvaluation (Fin n → ℝ) C cSup)
    (hcut : ∀ (i : Fin n) (r : ℚ), beta.value
      ((fun z : Fin n → ℝ => z i) ⁻¹' Ioi (r : ℝ))
      ((measurable_pi_apply i) measurableSet_Ioi) = (f i).cut r)
    {s : Set (Fin n → ℝ)} (hs : MeasurableSet s) :
    beta.value s hs = (sigmaBooleanBorelEvaluation cSup hcSup f).value s hs :=
  booleanStoneBorelEvaluation_unique cSup hcSup m f beta hcut hs

/-- Literal Borel boxes, including zero-dimensional tuples. -/
theorem sigmaBooleanBorelEvaluation_box {n : ℕ} (f : Fin n → S)
    (s : Fin n → Set ℝ) (hs : ∀ i, MeasurableSet (s i)) :
    (sigmaBooleanBorelEvaluation cSup hcSup f).value (Set.pi univ s)
      (MeasurableSet.univ_pi hs) = Finset.univ.inf (fun i =>
        (sigmaBooleanUnaryBorelEvaluation cSup hcSup (f i)).value (s i) (hs i)) :=
  intrinsicBorelEvaluation_box μ e h0 h1 cSup hcSup f s hs

theorem sigmaBooleanBorelApply_cut {n : ℕ} (f : Fin n → S)
    (H : (Fin n → ℝ) → ℝ) (hH : Measurable H) (r : ℚ) :
    (sigmaBooleanBorelApply cSup hcSup f H hH).cut r =
      (sigmaBooleanBorelEvaluation cSup hcSup f).value
        (H ⁻¹' Ioi (r : ℝ)) (hH measurableSet_Ioi) :=
  booleanStoneBorelApply_cut cSup hcSup m f H hH r

theorem sigmaBooleanBorelApply_comp {n k : ℕ} (f : Fin n → S)
    (H : Fin k → (Fin n → ℝ) → ℝ) (hH : ∀ i, Measurable (H i))
    (G : (Fin k → ℝ) → ℝ) (hG : Measurable G) :
    sigmaBooleanBorelApply cSup hcSup
      (fun i => sigmaBooleanBorelApply cSup hcSup f (H i) (hH i)) G hG =
    sigmaBooleanBorelApply cSup hcSup f (fun z => G (fun i => H i z))
      (hG.comp (measurable_pi_iff.mpr hH)) :=
  booleanStoneBorelApply_comp cSup hcSup m f H hH G hG

def sigmaBooleanRealBorelEvaluation {n : ℕ} (f : Fin n → T) :=
  sigmaBooleanBorelEvaluation cSup hcSup (fun i => (f i).toRational)

def sigmaBooleanRealBorelApply {n : ℕ} (f : Fin n → T)
    (H : (Fin n → ℝ) → ℝ) (hH : Measurable H) : T :=
  sigmaBooleanRealCutEquiv cSup hcSup
    (sigmaBooleanBorelApply cSup hcSup (fun i => (f i).toRational) H hH)

@[simp] theorem sigmaBooleanRealBorelApply_toRational {n : ℕ} (f : Fin n → T)
    (H : (Fin n → ℝ) → ℝ) (hH : Measurable H) :
    (sigmaBooleanRealBorelApply cSup hcSup f H hH).toRational =
      sigmaBooleanBorelApply cSup hcSup (fun i => (f i).toRational) H hH :=
  (sigmaBooleanRealCutEquiv cSup hcSup).symm_apply_apply _

/-- The ORIGINAL real cut at EVERY real threshold is the exact Borel
preimage value. This is stronger than a rational-cut comparison. -/
theorem sigmaBooleanRealBorelApply_cut {n : ℕ} (f : Fin n → T)
    (H : (Fin n → ℝ) → ℝ) (hH : Measurable H) (t : ℝ) :
    (sigmaBooleanRealBorelApply cSup hcSup f H hH).cut t =
      (sigmaBooleanRealBorelEvaluation cSup hcSup f).value
        (H ⁻¹' Ioi t) (hH measurableSet_Ioi) := by
  change (intrinsicUnaryBorelEvaluation μ e h0 h1 cSup hcSup
    (intrinsicBorelApply μ e h0 h1 (fun i => (f i).toRational) H hH)).value
      (Ioi t) measurableSet_Ioi = _
  exact intrinsicBorelApply_borelCut μ e h0 h1 cSup hcSup
    (fun i => (f i).toRational) H hH measurableSet_Ioi

theorem sigmaBooleanRealBorelEvaluation_coordinateCut {n : ℕ}
    (f : Fin n → T) (i : Fin n) (t : ℝ) :
    (sigmaBooleanRealBorelEvaluation cSup hcSup f).value
      ((fun z : Fin n → ℝ => z i) ⁻¹' Ioi t)
      ((measurable_pi_apply i) measurableSet_Ioi) = (f i).cut t := by
  have h := intrinsicBorelEvaluation_coordinate μ e h0 h1 cSup hcSup
    (fun j => (f j).toRational) i (s := Ioi t) measurableSet_Ioi
  change _ = (sigmaBooleanRealCutEquiv cSup hcSup (f i).toRational).cut t at h
  have hfi : sigmaBooleanRealCutEquiv cSup hcSup (f i).toRational = f i :=
    (sigmaBooleanRealCutEquiv cSup hcSup).apply_symm_apply (f i)
  rw [hfi] at h
  exact h

theorem sigmaBooleanRealBorelEvaluation_unique {n : ℕ}
    (f : Fin n → T) (beta : SigmaBooleanEvaluation (Fin n → ℝ) C cSup)
    (hcut : ∀ (i : Fin n) (r : ℚ), beta.value
      ((fun z : Fin n → ℝ => z i) ⁻¹' Ioi (r : ℝ))
      ((measurable_pi_apply i) measurableSet_Ioi) = (f i).cut (r : ℝ))
    {s : Set (Fin n → ℝ)} (hs : MeasurableSet s) :
    beta.value s hs = (sigmaBooleanRealBorelEvaluation cSup hcSup f).value s hs :=
  sigmaBooleanBorelEvaluation_unique cSup hcSup (fun i => (f i).toRational) beta hcut hs

theorem sigmaBooleanRealBorelEvaluation_box {n : ℕ} (f : Fin n → T)
    (s : Fin n → Set ℝ) (hs : ∀ i, MeasurableSet (s i)) :
    (sigmaBooleanRealBorelEvaluation cSup hcSup f).value (Set.pi univ s)
      (MeasurableSet.univ_pi hs) = Finset.univ.inf (fun i =>
        (sigmaBooleanUnaryBorelEvaluation cSup hcSup (f i).toRational).value (s i) (hs i)) :=
  sigmaBooleanBorelEvaluation_box cSup hcSup (fun i => (f i).toRational) s hs

theorem sigmaBooleanRealBorelApply_comp {n k : ℕ} (f : Fin n → T)
    (H : Fin k → (Fin n → ℝ) → ℝ) (hH : ∀ i, Measurable (H i))
    (G : (Fin k → ℝ) → ℝ) (hG : Measurable G) :
    sigmaBooleanRealBorelApply cSup hcSup
      (fun i => sigmaBooleanRealBorelApply cSup hcSup f (H i) (hH i)) G hG =
    sigmaBooleanRealBorelApply cSup hcSup f (fun z => G (fun i => H i z))
      (hG.comp (measurable_pi_iff.mpr hH)) := by
  apply IntrinsicRealScalar.toRational_injective
  simp only [sigmaBooleanRealBorelApply_toRational]
  exact sigmaBooleanBorelApply_comp cSup hcSup _ H hH G hG

variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
  (d : C ≃o MeasureAlgebra ν)
  (hd0 : d ⊥ = MeasureAlgebra.ofSet ν ∅ MeasurableSet.empty)
  (hd1 : d ⊤ = MeasureAlgebra.ofSet ν univ MeasurableSet.univ)

/-- The internally constructed Boolean value is the ACTUAL Borel
inverse-image class in EVERY other measure-space representation. -/
theorem sigmaBooleanBorelEvaluation_rep {n : ℕ} (f : Fin n → S)
    {s : Set (Fin n → ℝ)} (hs : MeasurableSet s) :
    d ((sigmaBooleanBorelEvaluation cSup hcSup f).value s hs) =
      MeasureAlgebra.ofSet ν
        ((fun ω i => intrinsicScalarRepresentation ν d hd0 hd1 (f i) ω) ⁻¹' s)
        ((measurable_pi_iff.mpr fun i =>
          (intrinsicScalarRepresentation ν d hd0 hd1 (f i)).measurable) hs) := by
  have h := intrinsicBorelEvaluation_independent μ ν e d h0 h1 hd0 hd1 cSup hcSup f hs
  change d ((intrinsicBorelEvaluation μ e h0 h1 cSup hcSup f).value s hs) = _
  rw [h]
  exact d.apply_symm_apply _

theorem sigmaBooleanBorelApply_rep {n : ℕ} (f : Fin n → S)
    (H : (Fin n → ℝ) → ℝ) (hH : Measurable H) :
    intrinsicScalarRepresentation ν d hd0 hd1 (sigmaBooleanBorelApply cSup hcSup f H hH) =
      scalarBorelApply (fun i => intrinsicScalarRepresentation ν d hd0 hd1 (f i)) H hH := by
  have h := intrinsicBorelApply_independent μ ν e d h0 h1 hd0 hd1 cSup hcSup f H hH
  change intrinsicScalarRepresentation ν d hd0 hd1 (intrinsicBorelApply μ e h0 h1 f H hH) = _
  rw [h]
  exact (intrinsicScalarRepresentation ν d hd0 hd1).apply_symm_apply _

theorem sigmaBooleanRealBorelApply_rep {n : ℕ} (f : Fin n → T)
    (H : (Fin n → ℝ) → ℝ) (hH : Measurable H) :
    intrinsicScalarRepresentation ν d hd0 hd1
      (sigmaBooleanRealBorelApply cSup hcSup f H hH).toRational =
      scalarBorelApply (fun i => intrinsicScalarRepresentation ν d hd0 hd1 (f i).toRational)
        H hH := by
  rw [sigmaBooleanRealBorelApply_toRational]
  exact sigmaBooleanBorelApply_rep cSup hcSup ν d hd0 hd1 _ H hH

theorem sigmaBooleanRealBorelEvaluation_rep {n : ℕ} (f : Fin n → T)
    {s : Set (Fin n → ℝ)} (hs : MeasurableSet s) :
    d ((sigmaBooleanRealBorelEvaluation cSup hcSup f).value s hs) =
      MeasureAlgebra.ofSet ν
        ((fun ω i => intrinsicScalarRepresentation ν d hd0 hd1 (f i).toRational ω) ⁻¹' s)
        ((measurable_pi_iff.mpr fun i =>
          (intrinsicScalarRepresentation ν d hd0 hd1 (f i).toRational).measurable) hs) :=
  sigmaBooleanBorelEvaluation_rep cSup hcSup ν d hd0 hd1 _ hs

end
end ConditionalKernelsNondividing
