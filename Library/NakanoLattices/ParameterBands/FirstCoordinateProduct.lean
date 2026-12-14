import NakanoLattices.MeasureAlgebras.FiniteBooleanJoins
import NakanoLattices.MeasureAlgebras.MarginalFactorization
import NakanoLattices.MeasureAlgebras.BooleanScalarTransport
import Mathlib.MeasureTheory.Measure.Prod

/-! The first-coordinate inclusion of an original product measure algebra. -/

namespace NakanoLattices

open ConditionalKernelsNondividing MeasureTheory Set

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

section Marginal

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
  (ρ : Measure (Z × W)) [SigmaFinite ρ] (μ : Measure Z) [SigmaFinite μ]
  (hμ : firstMarginal ρ = μ)

local instance marginalSourceComplete : CompleteBooleanAlgebra (MeasureAlgebra μ) :=
  coordinateModelBooleanAlgebra μ
local instance marginalTargetComplete : CompleteBooleanAlgebra (MeasureAlgebra ρ) :=
  coordinateModelBooleanAlgebra ρ
local instance marginalSourceBoolean : BooleanAlgebra (MeasureAlgebra μ) :=
  (coordinateModelBooleanAlgebra μ).toBooleanAlgebra
local instance marginalTargetBoolean : BooleanAlgebra (MeasureAlgebra ρ) :=
  (coordinateModelBooleanAlgebra ρ).toBooleanAlgebra

/-- First-coordinate event inclusion, written with its original marginal measure. -/
def firstCoordinateEventHom : BoundedLatticeHom (MeasureAlgebra μ) (MeasureAlgebra ρ) := by
  subst μ
  exact (firstCoordinateSubalgebra ρ).subtype.comp (firstMarginalOrderIso ρ)

@[simp] theorem firstCoordinateEventHom_ofSet (s : Set Z) (hs : MeasurableSet s) :
    firstCoordinateEventHom ρ μ hμ (MeasureAlgebra.ofSet μ s hs) =
      MeasureAlgebra.ofSet ρ (Prod.fst ⁻¹' s) (measurable_fst hs) := by
  subst μ
  exact firstMarginalOrderIso_ofSet ρ s hs

/-- The inclusion preserves original event masses. -/
theorem firstCoordinateEventHom_mass (a : MeasureAlgebra μ) :
    (coordinateModelMeasureData ρ).mass (firstCoordinateEventHom ρ μ hμ a) =
      (coordinateModelMeasureData μ).mass a := by
  subst μ
  exact firstMarginalOrderIso_mass ρ a

/-- On a finite marginal, the inclusion preserves all joins in the original product. -/
theorem firstCoordinateEventHom_leftOrdContinuous [IsFiniteMeasure μ] :
    LeftOrdContinuous (firstCoordinateEventHom ρ μ hμ) := by
  let j := firstCoordinateEventHom ρ μ hμ
  apply finiteBoolean_leftOrdContinuous (coordinateModelCountableSup μ)
    (coordinateModelCountableSup_isLUB μ) (coordinateModelMeasureData μ)
    (MeasureAlgebra.mass_ne_top μ ⊤) (coordinateModelCountableSup ρ)
    (coordinateModelCountableSup_isLUB ρ) j
  intro f
  choose s hs he using fun n => canonicalCoordinate_generates μ (f n)
  have hf : (fun n => (canonicalCoordinate μ).value (s n) (hs n)) = f := funext he
  rw [← hf, ← (canonicalCoordinate μ).map_iUnion s hs]
  change j (MeasureAlgebra.ofSet μ (⋃ n, s n) (MeasurableSet.iUnion hs)) = _
  rw [show j (MeasureAlgebra.ofSet μ (⋃ n, s n) (MeasurableSet.iUnion hs)) =
      (firstCoordinate ρ).value (⋃ n, s n) (MeasurableSet.iUnion hs) from
    firstCoordinateEventHom_ofSet ρ μ hμ _ _, (firstCoordinate ρ).map_iUnion s hs]
  congr 1
  funext n
  exact (firstCoordinateEventHom_ofSet ρ μ hμ (s n) (hs n)).symm

/-- Scalar pullback sends the rational cuts of every Borel function to the
cylinders given by the same function of the first coordinate. -/
theorem firstCoordinateEventHom_scalar [IsFiniteMeasure μ] (g : Z → ℝ) (hg : Measurable g) :
    intrinsicScalarMap (firstCoordinateEventHom ρ μ hμ)
      (firstCoordinateEventHom_leftOrdContinuous ρ μ hμ)
      (coordinateModelScalar μ g hg).toRational =
      (coordinateModelScalar ρ (g ∘ Prod.fst) (hg.comp measurable_fst)).toRational := by
  apply IntrinsicRationalScalar.ext
  intro r
  rw [intrinsicScalarMap_cut, IntrinsicRealScalar.toRational_cut, coordinateModelScalar_cut,
    IntrinsicRealScalar.toRational_cut, coordinateModelScalar_cut, firstCoordinateEventHom_ofSet]
  rfl

end Marginal

end
end NakanoLattices
