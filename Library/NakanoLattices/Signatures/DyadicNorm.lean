import NakanoLattices.MeasureAlgebras.BanachLattice
import ConditionalKernelsNondividing.DyadicModularNorm

/-! Recovering the original Luxemburg norm from dyadic modular sublevel tests. -/

namespace NakanoLattices.BooleanNakanoData

open ConditionalKernelsNondividing Set
open scoped ENNReal

noncomputable section

variable {K : CompactNakanoRange} (B : BooleanNakanoData K)

/-- The admissible positive dyadics for a vector of the original lattice. -/
def dyadicModularScales (f : B.Space) : Set ℝ≥0∞ :=
  ENNReal.ofReal '' {c : ℝ | IsPositiveDyadic c ∧ B.modular (c • f).1 B.exponent ≤ 1}

/-- The admissible supremum is the reciprocal norm on the original lattice. -/
theorem sSup_dyadicModularScales_eq_inv_norm (f : B.Space) :
    sSup (B.dyadicModularScales f) = (ENNReal.ofReal ‖f‖)⁻¹ :=
  sSup_positiveDyadic_sublevels (fun x : B.Space => B.modular x.1 B.exponent)
    B.norm_le_one_iff_modular_le_one f

/-- The positive dyadic supremum is inverted before taking its real value.
At the zero vector the supremum is infinite. -/
theorem norm_eq_inv_sSup_dyadicModularScales (f : B.Space) :
    ‖f‖ = ((sSup (B.dyadicModularScales f))⁻¹).toReal := by
  rw [B.sSup_dyadicModularScales_eq_inv_norm, inv_inv, ENNReal.toReal_ofReal (norm_nonneg f)]

theorem sSup_dyadicModularScales_zero :
    sSup (B.dyadicModularScales (0 : B.Space)) = ∞ := by
  rw [B.sSup_dyadicModularScales_eq_inv_norm, norm_zero, ENNReal.ofReal_zero, ENNReal.inv_zero]

end
end NakanoLattices.BooleanNakanoData
