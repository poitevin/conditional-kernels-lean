import ContinuousLogic.Syntax.Term
import Nakano.ContinuousLogic.StandardModel

/-! Pointwise real realizers for the existing many-ball Nakano terms. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic MeasureTheory Nakano.Analysis Nakano.ContinuousLogic

noncomputable section

/-- The underlying real operation of a many-ball function symbol. The ball
inclusions have identity as their underlying operation. -/
def realFunction {k : ℕ} {domain : Fin k → BallRadius} {r : BallRadius}
    (symbol : BanachLatticeFunction domain r) : (Fin k → ℝ) → ℝ := by
  cases symbol with
  | zero => exact fun _ => 0
  | inclusion => exact fun v => v 0
  | smul q => exact fun v => (q : ℝ) * v 0
  | add => exact fun v => v 0 + v 1
  | inf => exact fun v => v 0 ⊓ v 1
  | sup => exact fun v => v 0 ⊔ v 1
  | abs => exact fun v => |v 0|

private theorem continuous_realFunction {k : ℕ} {domain : Fin k → BallRadius}
    {r : BallRadius} (symbol : BanachLatticeFunction domain r) :
    Continuous (realFunction symbol) := by
  cases symbol with
  | zero => exact continuous_const
  | inclusion => exact continuous_apply 0
  | smul => exact continuous_const.mul (continuous_apply 0)
  | add => exact (continuous_apply 0).add (continuous_apply 1)
  | inf => exact (continuous_apply 0).inf (continuous_apply 1)
  | sup => exact (continuous_apply 0).sup (continuous_apply 1)
  | abs => exact (continuous_apply 0).abs

private theorem realFunction_smul {k : ℕ} {domain : Fin k → BallRadius}
    {r : BallRadius} (symbol : BanachLatticeFunction domain r)
    (v : Fin k → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    realFunction symbol (c • v) = c * realFunction symbol v := by
  cases symbol with
  | zero => exact (mul_zero c).symm
  | inclusion => rfl
  | smul q =>
    change (q : ℝ) * (c * v 0) = c * ((q : ℝ) * v 0)
    rw [mul_left_comm]
  | add => exact (mul_add c (v 0) (v 1)).symm
  | inf => exact (mul_inf₀ hc (v 0) (v 1)).symm
  | sup => exact (mul_sup₀ hc (v 0) (v 1)).symm
  | abs =>
    change |c * v 0| = c * |v 0|
    rw [abs_mul, abs_of_nonneg hc]

variable {parameters : LanguageParameters} {n : ℕ}
  {Γ : Context (nakanoSignature parameters) n} {r : BallRadius}

/-- Evaluate the typed term pointwise on a real vector with the same
coordinates, forgetting the ball bounds. -/
def termRealizer : {r : BallRadius} → Term (nakanoSignature parameters) Γ r → (Fin n → ℝ) → ℝ
  | _, .variable (.ofIndex i) => fun v => v i
  | _, .func symbol args => fun v => realFunction symbol (fun i => termRealizer (args i) v)

theorem continuous_termRealizer (t : Term (nakanoSignature parameters) Γ r) :
    Continuous (termRealizer t) := by
  refine Term.rec (motive := fun _ t => Continuous (termRealizer t)) ?_ ?_ t
  · intro _ v
    cases v with
    | ofIndex i => exact continuous_apply i
  · intro _ _ _ symbol args ih
    exact (continuous_realFunction symbol).comp (continuous_pi ih)

theorem termRealizer_smul (t : Term (nakanoSignature parameters) Γ r)
    (v : Fin n → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    termRealizer t (c • v) = c * termRealizer t v := by
  refine Term.rec
    (motive := fun _ t => termRealizer t (c • v) = c * termRealizer t v) ?_ ?_ t
  · intro _ var
    cases var
    rfl
  · intro _ _ _ symbol args ih
    change realFunction symbol (fun i => termRealizer (args i) (c • v)) =
      c * realFunction symbol (fun i => termRealizer (args i) v)
    simp_rw [ih]
    exact realFunction_smul symbol _ hc

section StandardModel

variable {Ω : Type*} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}

/-- Measurable representatives of the coordinates of a many-ball assignment. -/
def assignmentValues (a : Assignment (L := nakanoSignature parameters)
    (ClosedBall (p.Space μ)) Γ) (ω : Ω) (i : Fin n) : ℝ :=
  (a i).1.1 ω

theorem measurable_assignmentValues (a : Assignment (L := nakanoSignature parameters)
    (ClosedBall (p.Space μ)) Γ) : Measurable (assignmentValues a) :=
  measurable_pi_iff.mpr fun i => (a i).1.1.measurable

private theorem ae_standardFunctionInterpretation {k : ℕ} {domain : Fin k → BallRadius}
    (symbol : BanachLatticeFunction domain r)
    (a : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) domain) :
    (fun ω => (standardFunctionInterpretation symbol a).1.1 ω) =ᵐ[μ]
      fun ω => realFunction symbol (assignmentValues a ω) := by
  cases symbol with
  | zero =>
    change (fun ω => (0 : Ω →ₘ[μ] ℝ) ω) =ᵐ[μ] fun _ => 0
    exact AEEqFun.coeFn_zero
  | inclusion =>
    rfl
  | smul q =>
    exact AEEqFun.coeFn_smul (q : ℝ) (a 0).1.1
  | add =>
    exact AEEqFun.coeFn_add (a 0).1.1 (a 1).1.1
  | inf =>
    exact AEEqFun.coeFn_inf (a 0).1.1 (a 1).1.1
  | sup =>
    exact AEEqFun.coeFn_sup (a 0).1.1 (a 1).1.1
  | abs =>
    exact AEEqFun.coeFn_abs (a 0).1.1

/-- The realizer agrees almost everywhere with the term interpretation in
the canonical Nakano structure. -/
theorem ae_termRealizer (hparameters : parameters.Compatible p)
    (a : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ)
    (t : Term (nakanoSignature parameters) Γ r) :
    (fun ω => (t.realize (standardNakanoStructure parameters p μ hparameters).toPrestructure
      a).1.1 ω) =ᵐ[μ] fun ω => termRealizer t (assignmentValues a ω) := by
  let M := (standardNakanoStructure parameters p μ hparameters).toPrestructure
  refine Term.rec (motive := fun _ t => (fun ω => (t.realize M a).1.1 ω) =ᵐ[μ]
    fun ω => termRealizer t (assignmentValues a ω)) ?_ ?_ t
  · intro _ v
    cases v
    rfl
  · intro _ _ _ symbol args ih
    let arguments := fun i => (args i).realize M a
    refine (ae_standardFunctionInterpretation (parameters := parameters) symbol arguments).trans ?_
    filter_upwards [ae_all_iff.mpr ih] with ω hω
    change realFunction symbol (fun i => (arguments i).1.1 ω) =
      realFunction symbol (fun i => termRealizer (args i) (assignmentValues a ω))
    exact congrArg (realFunction symbol) (funext hω)

end StandardModel

end
end ConditionalKernelsNondividing
