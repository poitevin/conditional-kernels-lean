import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! The variable power used to evaluate the modular on real coordinates. -/

namespace NakanoLattices
noncomputable section

/-- A global Borel gate agreeing with |x|^p on every exponent p>=1. -/
def intrinsicVariablePowerGate (z : Fin 2 → ℝ) : ℝ := |z 0| ^ max 1 (z 1)

theorem continuous_intrinsicVariablePowerGate : Continuous intrinsicVariablePowerGate := by
  apply Continuous.rpow (continuous_apply (0 : Fin 2)).abs
    (continuous_const.max (continuous_apply (1 : Fin 2)))
  intro z
  right
  exact zero_lt_one.trans_le (le_max_left _ _)

end
end NakanoLattices
