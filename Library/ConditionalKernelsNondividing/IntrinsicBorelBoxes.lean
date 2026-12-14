import ConditionalKernelsNondividing.SigmaBooleanFiniteOperations
import ConditionalKernelsNondividing.BooleanStoneScalarCalculus

/-! The literal finite-box formula: joint Borel evaluation equals the
finite meet of ORIGINAL one-variable interval events. All measures are
allowed, and the general Stone construction supplies the event model. -/

namespace ConditionalKernelsNondividing

open MeasureTheory Set

noncomputable section

variable {Ω C : Type*} [MeasurableSpace Ω] [BooleanAlgebra C] (μ : Measure Ω)
  (e : C ≃o MeasureAlgebra μ)
  (he0 : e ⊥ = MeasureAlgebra.ofSet μ ∅ MeasurableSet.empty)
  (he1 : e ⊤ = MeasureAlgebra.ofSet μ univ MeasurableSet.univ)
  (cSup : (ℕ → C) → C) (hcSup : ∀ c, IsLUB (range c) (cSup c))

/-- The unary Borel cuts of the scalar itself. -/
def intrinsicUnaryBorelEvaluation (f : IntrinsicRationalScalar C ⊥ ⊤) :
    SigmaBooleanEvaluation ℝ C cSup :=
  (intrinsicBorelEvaluation μ e he0 he1 cSup hcSup (fun _ : Fin 1 => f)).comap
    (Function.eval 0) (measurable_pi_apply 0)

/-- A joint coordinate event is precisely the original scalar's unary
Borel cut, for EVERY Borel set, not merely rational upper intervals. -/
theorem intrinsicBorelEvaluation_coordinate {n : ℕ}
    (f : Fin n → IntrinsicRationalScalar C ⊥ ⊤) (i : Fin n)
    {s : Set ℝ} (hs : MeasurableSet s) :
    (intrinsicBorelEvaluation μ e he0 he1 cSup hcSup f).value
      ((fun z : Fin n → ℝ => z i) ⁻¹' s) ((measurable_pi_apply i) hs) =
    (intrinsicUnaryBorelEvaluation μ e he0 he1 cSup hcSup (f i)).value s hs := by
  apply ((intrinsicBorelEvaluation μ e he0 he1 cSup hcSup f).comap
    (Function.eval i) (measurable_pi_apply i)).value_eq_of_ratUpperCuts _ _ hs
  intro r
  exact (intrinsicBorelEvaluation_coordinateCut μ e he0 he1 cSup hcSup f i r).trans
    (intrinsicBorelEvaluation_coordinateCut μ e he0 he1 cSup hcSup
      (fun _ : Fin 1 => f i) 0 r).symm

/-- The ACTUAL box formula, including dimension zero. -/
theorem intrinsicBorelEvaluation_box {n : ℕ}
    (f : Fin n → IntrinsicRationalScalar C ⊥ ⊤)
    (s : Fin n → Set ℝ) (hs : ∀ i, MeasurableSet (s i)) :
    (intrinsicBorelEvaluation μ e he0 he1 cSup hcSup f).value
      (Set.pi univ s) (MeasurableSet.univ_pi hs) =
    Finset.univ.inf (fun i =>
      (intrinsicUnaryBorelEvaluation μ e he0 he1 cSup hcSup (f i)).value (s i) (hs i)) := by
  rw [SigmaBooleanEvaluation.map_pi hcSup _ s hs]
  apply congrArg (fun g : Fin n → C => Finset.univ.inf g)
  funext i
  exact intrinsicBorelEvaluation_coordinate μ e he0 he1 cSup hcSup f i (hs i)

/-- Borel output cuts of a finite Borel operation are EXACTLY the
joint beta preimage values, for EVERY measurable output set. -/
theorem intrinsicBorelApply_borelCut {n : ℕ}
    (f : Fin n → IntrinsicRationalScalar C ⊥ ⊤)
    (H : (Fin n → ℝ) → ℝ) (hH : Measurable H)
    {D : Set ℝ} (hD : MeasurableSet D) :
    (intrinsicUnaryBorelEvaluation μ e he0 he1 cSup hcSup
      (intrinsicBorelApply μ e he0 he1 f H hH)).value D hD =
    (intrinsicBorelEvaluation μ e he0 he1 cSup hcSup f).value (H ⁻¹' D) (hH hD) := by
  apply SigmaBooleanEvaluation.value_eq_of_ratUpperCuts
    (intrinsicUnaryBorelEvaluation μ e he0 he1 cSup hcSup
      (intrinsicBorelApply μ e he0 he1 f H hH))
    ((intrinsicBorelEvaluation μ e he0 he1 cSup hcSup f).comap H hH) _ hD
  intro r
  exact (intrinsicBorelEvaluation_coordinateCut μ e he0 he1 cSup hcSup
    (fun _ : Fin 1 => intrinsicBorelApply μ e he0 he1 f H hH) 0 r).trans
    (intrinsicBorelApply_cut μ e he0 he1 cSup hcSup f H hH r)

end

noncomputable section

variable {C : Type*} [BooleanAlgebra C]
  (cSup : (ℕ → C) → C) (hcSup : ∀ c, IsLUB (range c) (cSup c))
  (m : BooleanSigmaMeasureData C cSup)

/-- The exact rational-open-box clause in a GENERAL intrinsic measure
algebra, with the representation constructed internally. -/
theorem booleanStoneBorelEvaluation_rationalBox {n : ℕ}
    (f : Fin n → IntrinsicRationalScalar C ⊥ ⊤) (a b : Fin n → ℚ) :
    (booleanStoneBorelEvaluation cSup hcSup m f).value
      (Set.pi univ (fun i => Ioo (a i : ℝ) (b i : ℝ)))
      (MeasurableSet.univ_pi fun _ => measurableSet_Ioo) =
    Finset.univ.inf (fun i =>
      (intrinsicUnaryBorelEvaluation (booleanStoneMeasure cSup hcSup m)
        (booleanStoneEventOrderIso cSup hcSup m)
        (booleanStoneEventOrderIso_bot cSup hcSup m)
        (booleanStoneEventOrderIso_top cSup hcSup m) cSup hcSup (f i)).value
        (Ioo (a i : ℝ) (b i : ℝ)) measurableSet_Ioo) :=
  intrinsicBorelEvaluation_box (booleanStoneMeasure cSup hcSup m)
    (booleanStoneEventOrderIso cSup hcSup m)
    (booleanStoneEventOrderIso_bot cSup hcSup m)
    (booleanStoneEventOrderIso_top cSup hcSup m) cSup hcSup f _ (fun _ => measurableSet_Ioo)

end
end ConditionalKernelsNondividing
