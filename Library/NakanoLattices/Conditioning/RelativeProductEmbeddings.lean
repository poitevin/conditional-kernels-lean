import NakanoLattices.Conditioning.RelativeGridCoordinates
import NakanoLattices.MeasureAlgebras.FiniteBooleanJoins
import NakanoLattices.MeasureAlgebras.IntrinsicMeasureMetric

/-! The measure-preserving Boolean embeddings into the relative product. -/

namespace NakanoLattices.RelativeGridCompletion

open Filter Set
open scoped ENNReal symmDiff Topology

noncomputable section

variable {C : Type*} [CompleteBooleanAlgebra C]
  (μ : BooleanSigmaMeasureData C (fun a : ℕ → C => ⨆ n, a n)) (hμ : μ.mass ⊤ ≠ ∞)
  (H : BooleanSubalgebra C) (hH : IsCountableSupClosed (fun a : ℕ → C => ⨆ n, a n) H)

local notation "P" => RelativeGridCompletion μ hμ H hH
local notation "ν" => sigmaMeasure μ hμ H hH
local notation "joinSeq" => fun a : ℕ → C => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup

/-- The first copy of the original Boolean algebra. -/
def left : BoundedLatticeHom C P where
  toFun := leftEvent μ hμ H hH
  map_inf' := leftEvent_inf μ hμ H hH
  map_sup' a b := by
    rw [← compl_compl (a ⊔ b), compl_sup, leftEvent_compl, leftEvent_inf,
      leftEvent_compl, leftEvent_compl, compl_inf, compl_compl, compl_compl]
  map_bot' := by
    rw [← compl_top, leftEvent_compl, leftEvent_top, compl_top]
  map_top' := leftEvent_top μ hμ H hH

/-- The second copy of the original Boolean algebra. -/
def right : BoundedLatticeHom C P where
  toFun := rightEvent μ hμ H hH
  map_inf' := rightEvent_inf μ hμ H hH
  map_sup' a b := by
    rw [← compl_compl (a ⊔ b), compl_sup, rightEvent_compl, rightEvent_inf,
      rightEvent_compl, rightEvent_compl, compl_inf, compl_compl, compl_compl]
  map_bot' := by
    rw [← compl_top, rightEvent_compl, rightEvent_top, compl_top]
  map_top' := rightEvent_top μ hμ H hH

@[simp] theorem left_apply (a : C) : left μ hμ H hH a = leftEvent μ hμ H hH a := rfl

@[simp] theorem right_apply (a : C) : right μ hμ H hH a = rightEvent μ hμ H hH a := rfl

theorem left_mass (a : C) : (ν).mass (left μ hμ H hH a) = μ.mass a :=
  sigmaMeasure_mass_leftEvent μ hμ H hH a

theorem right_mass (a : C) : (ν).mass (right μ hμ H hH a) = μ.mass a :=
  sigmaMeasure_mass_rightEvent μ hμ H hH a

private theorem isometry_of_mass (j : BoundedLatticeHom C P)
    (hj : ∀ a, (ν).mass (j a) = μ.mass a) :
    letI := intrinsicMeasureMetric μ hμ
    Isometry j := by
  letI := intrinsicMeasureMetric μ hμ
  apply Isometry.of_dist_eq
  intro a b
  rw [dist_eq_mass_symmDiff, ← map_symmDiff' j, intrinsicMeasureMetric_dist μ hμ]
  exact ENNReal.toReal_ofReal (mass_nonneg μ hμ H hH _)
    |>.symm.trans (congrArg ENNReal.toReal (hj (a ∆ b)))

theorem left_injective : Function.Injective (left μ hμ H hH) := by
  letI := intrinsicMeasureMetric μ hμ
  exact (isometry_of_mass μ hμ H hH _ (left_mass μ hμ H hH)).injective

theorem right_injective : Function.Injective (right μ hμ H hH) := by
  letI := intrinsicMeasureMetric μ hμ
  exact (isometry_of_mass μ hμ H hH _ (right_mass μ hμ H hH)).injective

private theorem map_iSup_of_mass (j : BoundedLatticeHom C P)
    (hj : ∀ a, (ν).mass (j a) = μ.mass a) (a : ℕ → C) : j (⨆ n, a n) = ⨆ n, j (a n) := by
  letI := intrinsicMeasureMetric μ hμ
  let u : ℕ → C := partialSups a
  have hu : Monotone u := (partialSups a).monotone
  have h₀ := ((isometry_of_mass μ hμ H hH j hj).continuous.tendsto _).comp
    (intrinsicMeasureMetric_tendsto_iSup μ hμ u hu)
  have h₁ := tendsto_iSup_of_monotone μ hμ H hH (j ∘ u) ((OrderHomClass.monotone j).comp hu)
  have he := tendsto_nhds_unique h₀ h₁
  change j (⨆ n, partialSups a n) = (⨆ n, j (partialSups a n)) at he
  simpa only [← map_partialSups, iSup_partialSups_eq] using he

theorem left_iSup (a : ℕ → C) :
    left μ hμ H hH (⨆ n, a n) = ⨆ n, left μ hμ H hH (a n) :=
  map_iSup_of_mass μ hμ H hH _ (left_mass μ hμ H hH) a

theorem right_iSup (a : ℕ → C) :
    right μ hμ H hH (⨆ n, a n) = ⨆ n, right μ hμ H hH (a n) :=
  map_iSup_of_mass μ hμ H hH _ (right_mass μ hμ H hH) a

theorem left_leftOrdContinuous : LeftOrdContinuous (left μ hμ H hH) :=
  finiteBoolean_leftOrdContinuous joinSeq joinLUB μ hμ
    (fun a : ℕ → P => ⨆ n, a n) (fun _ => isLUB_iSup) _ (left_iSup μ hμ H hH)

theorem right_leftOrdContinuous : LeftOrdContinuous (right μ hμ H hH) :=
  finiteBoolean_leftOrdContinuous joinSeq joinLUB μ hμ
    (fun a : ℕ → P => ⨆ n, a n) (fun _ => isLUB_iSup) _ (right_iSup μ hμ H hH)

theorem left_eq_right_of_mem {a : C} (ha : a ∈ H) :
    left μ hμ H hH a = right μ hμ H hH a :=
  leftEvent_eq_rightEvent_of_mem μ hμ H hH ha

end

end NakanoLattices.RelativeGridCompletion
