import ConditionalKernelsNondividing.ExponentAEEqEquiv

/-! On an exponent level set, the restricted variable-exponent space is
linearly isometric to the corresponding constant-exponent Nakano space. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Nakano.Analysis Set
open scoped ENNReal

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The bounded constant exponent, including the endpoint one. -/
def constantNakanoExponent (Ω : Type*) [MeasurableSpace Ω] (t : ℝ) (ht : 1 ≤ t) :
    Exponent Ω where
  lower := t
  upper := t
  one_le_lower := ht
  lower_le_upper := le_rfl
  toFun := fun _ => t
  measurable_toFun := measurable_const
  lower_le := fun _ => le_rfl
  le_upper := fun _ => le_rfl

@[simp]
theorem constantNakanoExponent_apply (t : ℝ) (ht : 1 ≤ t) (ω : Ω) :
    constantNakanoExponent Ω t ht ω = t := rfl

/-- The level fibers are measurable for the original ambient measure. -/
theorem measurableSet_exponentFiber (p : Exponent Ω) (t : ℝ) :
    MeasurableSet {ω | p ω = t} :=
  measurableSet_eq_fun p.measurable_toFun measurable_const

/-- Under restriction to a level set, the exponent is equal almost
everywhere to that constant, even when the level set is null. -/
theorem exponent_ae_eq_constant_on_fiber (p : Exponent Ω) (t : ℝ) (ht : 1 ≤ t) :
    (p : Ω → ℝ) =ᵐ[μ.restrict {ω | p ω = t}] (constantNakanoExponent Ω t ht : Ω → ℝ) := by
  filter_upwards [ae_restrict_mem (measurableSet_exponentFiber p t)] with ω hω
  exact hω

/-- The actual restricted spaces are linearly isometric by the identity
on their real a.e. representatives. An identification with Mathlib Lp and
a full finite-band decomposition are separate obligations. -/
def exponentFiberEquiv (p : Exponent Ω) (t : ℝ) (ht : 1 ≤ t) :
    p.Space (μ.restrict {ω | p ω = t}) ≃ₗᵢ[ℝ]
      (constantNakanoExponent Ω t ht).Space (μ.restrict {ω | p ω = t}) :=
  exponentAEEqEquiv (exponent_ae_eq_constant_on_fiber p t ht)

@[simp]
theorem exponentFiberEquiv_val (p : Exponent Ω) (t : ℝ) (ht : 1 ≤ t)
    (f : p.Space (μ.restrict {ω | p ω = t})) : (exponentFiberEquiv p t ht f).1 = f.1 := rfl

/-- The constant-exponent modular is the usual real-power integral. -/
theorem modular_constantNakanoExponent (t : ℝ) (ht : 1 ≤ t) (f : Ω →ₘ[μ] ℝ) :
    (constantNakanoExponent Ω t ht).modular μ f = ∫⁻ ω, ENNReal.ofReal |f ω| ^ t ∂μ := rfl

end
end ConditionalKernelsNondividing
