import NakanoFoundations.EssentialRange
import ConditionalKernelsNondividing.BooleanStoneNakanoExponent
import Nakano.Analysis.EssentialRange

/-! Comparison of the intrinsic essential range with its values in event
representations and for the bounded Stone exponent. -/

namespace ConditionalKernelsNondividing

export NakanoLattices (sigmaBooleanEssentialRange)

open Filter MeasureTheory Set Nakano.Analysis Nakano.ContinuousLogic
open scoped ENNReal

noncomputable section

variable {Ω Y C : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [BooleanAlgebra C]
  {cSup : (ℕ → C) → C}

variable (μ : Measure Ω) (e : C ≃o MeasureAlgebra μ)
  (he0 : e ⊥ = MeasureAlgebra.ofSet μ ∅ MeasurableSet.empty)
  (he1 : e ⊤ = MeasureAlgebra.ofSet μ univ MeasurableSet.univ)
  (hcSup : ∀ c, IsLUB (range c) (cSup c))

include hcSup

theorem intrinsicUnaryBorelEvaluation_eq_bot_iff_null
    (p : IntrinsicRationalScalar C ⊥ ⊤) {S : Set ℝ} (hS : MeasurableSet S) :
    (intrinsicUnaryBorelEvaluation μ e he0 he1 cSup hcSup p).value S hS = ⊥ ↔
      μ ((intrinsicScalarRepresentation μ e he0 he1 p : Ω → ℝ) ⁻¹' S) = 0 := by
  let s := (intrinsicScalarRepresentation μ e he0 he1 p : Ω → ℝ) ⁻¹' S
  have hs : MeasurableSet s := (intrinsicScalarRepresentation μ e he0 he1 p).measurable hS
  have heq : (intrinsicUnaryBorelEvaluation μ e he0 he1 cSup hcSup p).value S hS = ⊥ ↔
      MeasureAlgebra.ofSet μ s hs = MeasureAlgebra.ofSet μ ∅ MeasurableSet.empty := by
    constructor
    · intro h
      have h' := congrArg e h
      change e (e.symm (MeasureAlgebra.ofSet μ s hs)) = e ⊥ at h'
      simpa only [e.apply_symm_apply, he0] using h'
    · intro h
      apply e.injective
      change e (e.symm (MeasureAlgebra.ofSet μ s hs)) = e ⊥
      rw [e.apply_symm_apply, he0, h]
  rw [heq, MeasureAlgebra.ofSet_eq_iff, ae_eq_empty]

theorem intrinsicScalarEssentialRange_eq_native
    (p : IntrinsicRationalScalar C ⊥ ⊤) (K : Set ℝ) :
    sigmaBooleanEssentialRange (intrinsicUnaryBorelEvaluation μ e he0 he1 cSup hcSup p) K =
      {t | t ∈ K ∧ ∀ ε : ℝ, 0 < ε →
        0 < μ ((intrinsicScalarRepresentation μ e he0 he1 p : Ω → ℝ) ⁻¹' Metric.ball t ε)} := by
  ext t
  apply and_congr_right
  intro _
  apply forall_congr'
  intro ε
  apply imp_congr_right
  intro _
  exact (not_congr (intrinsicUnaryBorelEvaluation_eq_bot_iff_null μ e he0 he1 hcSup p
    (S := Metric.ball t ε) measurableSet_ball)).trans bot_lt_iff_ne_bot.symm

theorem intrinsicUnaryBorelEvaluation_independent
    (ν : Measure Y) (d : C ≃o MeasureAlgebra ν)
    (hd0 : d ⊥ = MeasureAlgebra.ofSet ν ∅ MeasurableSet.empty)
    (hd1 : d ⊤ = MeasureAlgebra.ofSet ν univ MeasurableSet.univ)
    (p : IntrinsicRationalScalar C ⊥ ⊤) {S : Set ℝ} (hS : MeasurableSet S) :
    (intrinsicUnaryBorelEvaluation μ e he0 he1 cSup hcSup p).value S hS =
      (intrinsicUnaryBorelEvaluation ν d hd0 hd1 cSup hcSup p).value S hS :=
  intrinsicBorelEvaluation_independent μ ν e d he0 he1 hd0 hd1 cSup hcSup
    (fun _ : Fin 1 => p) ((measurable_pi_apply 0) hS)

theorem intrinsicScalarEssentialRange_independent
    (ν : Measure Y) (d : C ≃o MeasureAlgebra ν)
    (hd0 : d ⊥ = MeasureAlgebra.ofSet ν ∅ MeasurableSet.empty)
    (hd1 : d ⊤ = MeasureAlgebra.ofSet ν univ MeasurableSet.univ)
    (p : IntrinsicRationalScalar C ⊥ ⊤) (K : Set ℝ) :
    sigmaBooleanEssentialRange (intrinsicUnaryBorelEvaluation μ e he0 he1 cSup hcSup p) K =
      sigmaBooleanEssentialRange (intrinsicUnaryBorelEvaluation ν d hd0 hd1 cSup hcSup p) K := by
  ext t
  simp only [sigmaBooleanEssentialRange, mem_setOf_eq,
    intrinsicUnaryBorelEvaluation_independent μ e he0 he1 hcSup ν d hd0 hd1]

theorem booleanStoneExponent_essentialRange_eq
    (m : BooleanSigmaMeasureData C cSup) (K : WeightedDefect.ExponentInterval)
    (p : IntrinsicRationalScalar C ⊥ ⊤)
    (hK : (booleanStoneUnaryBorelEvaluation cSup hcSup m p).value
      (Icc K.lower K.upper) measurableSet_Icc = ⊤) :
    sigmaBooleanEssentialRange (booleanStoneUnaryBorelEvaluation cSup hcSup m p) (Icc K.lower K.upper) =
      {t | t ∈ Icc K.lower K.upper ∧ ∀ ε : ℝ, 0 < ε →
        0 < booleanStoneMeasure cSup hcSup m
          (booleanStoneExponent cSup hcSup m K p ⁻¹' Metric.ball t ε)} := by
  unfold booleanStoneUnaryBorelEvaluation
  rw [intrinsicScalarEssentialRange_eq_native]
  ext t
  apply and_congr_right
  intro _
  apply forall_congr'
  intro ε
  apply imp_congr_right
  intro _
  have heq := booleanStoneExponent_represents cSup hcSup m K p hK
  have hmeasure := measure_congr (heq.mono fun x hx =>
    congrArg (fun y : ℝ => y ∈ Metric.ball t ε) hx)
  exact Iff.of_eq (congrArg (fun z : ℝ≥0∞ => 0 < z) hmeasure)

end
end ConditionalKernelsNondividing
