import Axioms2.ModelAtomless
import Axioms2.ModelExponentRange

/-! Sufficiency in `thm:direct-main`. -/

namespace Axioms2

open MeasureTheory Nakano.Analysis
open ContinuousLogic Nakano.ContinuousLogic Nakano.ContinuousLogic.NakanoTheory BanachLatticeTheory
open scoped ENNReal

universe v

variable {parameters : LanguageParameters} {interval : WeightedDefect.ExponentInterval}
  {M : Structure.{0, 0, 0, v} (nakanoSignature parameters)}
  (hM : Theory.Models (theory parameters interval) M.toPrestructure)
  [∀ n, CompleteSpace (M.Carrier n)]

local notation "hCore" => models_reconstructionTheory_of_models hM

/-- The integral modular agrees with the named modular on each original
source ball. -/
theorem modelGlobalNakano_modular_ball (n : BallRadius) (a : M.Carrier n) :
    let R := modelGlobalNakanoRepresentation hCore
    let x := (modelReduct hCore).ballToCompletedSeparatedDirectedPoint n a
    @Exponent.modular _ R.measurable R.exponent R.measure (R.map x).1 =
      ENNReal.ofReal (rawModularValue parameters M.toPrestructure n a) := by
  dsimp only
  rw [(modelGlobalNakanoRepresentation hCore).modular_eq, modelModular_ball]

/-- Every complete model of the scheduled theory is a modulared Banach lattice
isometric to an atomless Nakano space with the prescribed essential exponent
range. The representation carries its strict localization and modular identity. -/
theorem model_exists_atomlessNakanoRepresentation :
    ∃ R : GlobalNakanoRepresentation.{v, v}
        (ClosedBallModel.CompletedSeparatedDirectedPoint (modelReduct hCore))
        (modelModular hCore) interval.lower interval.upper,
      @IsAtomlessMeasure _ R.measurable R.measure ∧
        {t : ℝ | ∀ ε : ℝ, 0 < ε → 0 < R.measure (R.exponent ⁻¹' Metric.ball t ε)} =
          Set.Icc interval.lower interval.upper :=
  ⟨modelGlobalNakanoRepresentation hCore, modelGlobalNakano_atomless hM,
    modelGlobalNakano_essentialRange hM⟩

end Axioms2
