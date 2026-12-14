import NakanoLattices.Conditioning.RelativeGridMetric
import Mathlib.Topology.MetricSpace.Completion

/-! Completion of the finite grids for the relative measure metric. -/

namespace NakanoLattices

open UniformSpace Set
open scoped ENNReal symmDiff

noncomputable section

variable {C : Type*} [CompleteBooleanAlgebra C]
  (μ : BooleanSigmaMeasureData C (fun a : ℕ → C => ⨆ n, a n)) (hμ : μ.mass ⊤ ≠ ∞)
  (H : BooleanSubalgebra C) (hH : IsCountableSupClosed (fun a : ℕ → C => ⨆ n, a n) H)

local notation "Grid" => RelativeGridPresentation C

/-- A grid presentation equipped with its specified relative pseudometric. -/
def MetricRelativeGrid (_μ : BooleanSigmaMeasureData C (fun a : ℕ → C => ⨆ n, a n))
    (_hμ : _μ.mass ⊤ ≠ ∞) (_H : BooleanSubalgebra C)
    (_hH : IsCountableSupClosed (fun a : ℕ → C => ⨆ n, a n) _H) : Type _ := Grid

local notation "MetricGrid" => MetricRelativeGrid μ hμ H hH

instance : PseudoMetricSpace MetricGrid := RelativeGridPresentation.pseudoMetric μ hμ H hH

/-- The metric completion of the relative grids. Completion identifies
grid presentations at zero distance. -/
def RelativeGridCompletion : Type _ := Completion MetricGrid

namespace RelativeGridCompletion

local notation "P" => RelativeGridCompletion μ hμ H hH

instance : MetricSpace P := inferInstanceAs (MetricSpace (Completion MetricGrid))

instance : CompleteSpace P := inferInstanceAs (CompleteSpace (Completion MetricGrid))

/-- The canonical map from finite presentations to their completion. -/
def ofGrid (a : Grid) : P := ((show MetricGrid from a) : Completion MetricGrid)

theorem denseRange_ofGrid : DenseRange (ofGrid μ hμ H hH) :=
  Completion.denseRange_coe (α := MetricGrid)

theorem dist_ofGrid (a b : Grid) :
    dist (ofGrid μ hμ H hH a) (ofGrid μ hμ H hH b) =
      RelativeGridPresentation.distance μ hμ H hH a b :=
  Completion.dist_eq (show MetricGrid from a) (show MetricGrid from b)

/-- Replacing a grid presentation by a refinement leaves its completed
event unchanged. -/
theorem ofGrid_refine (a : Grid) {P₀ Q₀ : Finpartition (⊤ : C)} (hP : P₀ ≤ a.left) (hQ : Q₀ ≤ a.right) :
    ofGrid μ hμ H hH a = ofGrid μ hμ H hH ⟨P₀, Q₀, relativeGridRefine hP hQ a.event⟩ := by
  let b : Grid := ⟨P₀, Q₀, relativeGridRefine hP hQ a.event⟩
  change ofGrid μ hμ H hH a = ofGrid μ hμ H hH b
  apply dist_eq_zero.mp
  rw [dist_ofGrid, RelativeGridPresentation.distance_eq_refinement μ hμ H hH a b P₀ Q₀ hP hQ le_rfl le_rfl]
  change booleanRelativeGridMass μ hμ H hH P₀ Q₀
    (relativeGridRefine hP hQ a.event ∆ relativeGridRefine le_rfl le_rfl (relativeGridRefine hP hQ a.event)) = 0
  simp only [relativeGridRefine_id, symmDiff_self]
  exact booleanRelativeGridMass_empty μ hμ H hH P₀ Q₀

/-- Extend the real-valued mass of finite grids to the completed carrier. -/
def mass : P → ℝ :=
  Completion.extension (show MetricGrid → ℝ from RelativeGridPresentation.mass μ hμ H hH)

theorem continuous_mass : Continuous (mass μ hμ H hH) := Completion.continuous_extension

@[simp] theorem mass_ofGrid (a : Grid) :
    mass μ hμ H hH (ofGrid μ hμ H hH a) = RelativeGridPresentation.mass μ hμ H hH a := by
  have hl : LipschitzWith 1 (show MetricGrid → ℝ from RelativeGridPresentation.mass μ hμ H hH) :=
    RelativeGridPresentation.lipschitz_mass μ hμ H hH
  exact Completion.extension_coe hl.uniformContinuous (show MetricGrid from a)

theorem mass_nonneg (a : P) : 0 ≤ mass μ hμ H hH a := by
  change 0 ≤ mass μ hμ H hH (show P from a)
  induction a using Completion.induction_on with
  | hp => exact isClosed_le continuous_const (continuous_mass μ hμ H hH)
  | ih a =>
    rw [show (a : Completion MetricGrid) = ofGrid μ hμ H hH a from rfl, mass_ofGrid]
    exact booleanRelativeGridMass_nonneg μ hμ H hH a.event

/-- Extend grid intersection to the metric completion. -/
def intersection : P → P → P :=
  Completion.map₂ (show MetricGrid → MetricGrid → MetricGrid from RelativeGridPresentation.intersection)

/-- Extend grid complement to the metric completion. -/
def complement : P → P :=
  Completion.map (show MetricGrid → MetricGrid from RelativeGridPresentation.complement)

@[simp] theorem intersection_ofGrid (a b : Grid) :
    intersection μ hμ H hH (ofGrid μ hμ H hH a) (ofGrid μ hμ H hH b) =
      ofGrid μ hμ H hH (RelativeGridPresentation.intersection a b) :=
  Completion.map₂_coe_coe (show MetricGrid from a) (show MetricGrid from b) _
    (RelativeGridPresentation.uniformContinuous_intersection μ hμ H hH)

@[simp] theorem complement_ofGrid (a : Grid) :
    complement μ hμ H hH (ofGrid μ hμ H hH a) =
      ofGrid μ hμ H hH (RelativeGridPresentation.complement a) :=
  Completion.map_coe (α := MetricGrid) (β := MetricGrid)
    (RelativeGridPresentation.uniformContinuous_complement μ hμ H hH) (show MetricGrid from a)

theorem continuous_complement : Continuous (complement μ hμ H hH) := Completion.continuous_map

/-- The complementary masses still sum to the prescribed mass of the
unit after taking the metric completion. -/
theorem mass_add_complement (a : P) :
    mass μ hμ H hH a + mass μ hμ H hH (complement μ hμ H hH a) = (μ.mass ⊤).toReal := by
  change mass μ hμ H hH (show P from a) + mass μ hμ H hH (complement μ hμ H hH a) = _
  induction a using Completion.induction_on with
  | hp =>
    exact isClosed_eq ((continuous_mass μ hμ H hH).add
      ((continuous_mass μ hμ H hH).comp (continuous_complement μ hμ H hH))) continuous_const
  | ih a =>
    rw [show (a : Completion MetricGrid) = ofGrid μ hμ H hH a from rfl, complement_ofGrid, mass_ofGrid, mass_ofGrid]
    exact booleanRelativeGridMass_add_compl μ hμ H hH a.event

end RelativeGridCompletion

end
end NakanoLattices
