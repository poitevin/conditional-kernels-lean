import ConditionalKernelsNondividing.QuantifierFreeModularLaws
import ContinuousLogic.UniversalTheory

/-! Actual many-ball formulas for a positive unit power profile
orthogonal to one fixed covering vector. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic MeasureTheory Nakano.Analysis Nakano.ContinuousLogic
open BanachLatticeTheory.ClosedBallModel (scalarRadius scalarRadius_bound)

noncomputable section

inductive PowerProfileTest where
  | norm
  | positivity
  | overlap
  | modular (q : ℚ) (hq : 0 < q)

abbrev ballPowerProfileContext (n R : BallRadius) : Fin 2 → BallRadius :=
  Fin.cons n (fun _ : Fin 1 => R)

abbrev powerProfileContext (R : BallRadius) : Fin 2 → BallRadius :=
  ballPowerProfileContext 1 R

/-- The object stays in its specified ball, while the fixed cover keeps its own
ball. The actual infimum output ball is twice the cover radius. -/
def ballPowerProfileFormula (parameters : LanguageParameters) (n R : BallRadius) (hn : n ≤ R)
    (test : PowerProfileTest) : Formula (nakanoSignature parameters) (ballPowerProfileContext n R) :=
  let obj : Term (nakanoSignature parameters) (ballPowerProfileContext n R) n := .variable (.ofIndex 0)
  let cover : Term (nakanoSignature parameters) (ballPowerProfileContext n R) R := .variable (.ofIndex 1)
  let incl : Term (nakanoSignature parameters) (ballPowerProfileContext n R) R :=
    .func (.inclusion hn) (fun _ => obj)
  let abCover : Term (nakanoSignature parameters) (ballPowerProfileContext n R) R :=
    .func (.abs R) (fun _ => cover)
  let abIncl : Term (nakanoSignature parameters) (ballPowerProfileContext n R) R :=
    .func (.abs R) (fun _ => incl)
  let overlapArgs : ∀ i : Fin 2,
      Term (nakanoSignature parameters) (ballPowerProfileContext n R) (![R, R] i) :=
    Fin.cons abCover (Fin.cons abIncl (fun i => Fin.elim0 i))
  match test with
  | .norm => .predicate (.norm n) (fun _ => obj)
  | .positivity => .distance (.func (.abs n) (fun _ => obj)) obj
  | .overlap => .predicate (.norm (R + R)) (fun _ =>
      .func (.inf R) overlapArgs)
  | .modular q _ => .predicate (.modular (scalarRadius q n)) (fun _ =>
      .func (.smul q n (scalarRadius q n) (scalarRadius_bound q n)) (fun _ => obj))

/-- The original unit-ball instance of the fixed-ball power profile. -/
def unitPowerProfileFormula (parameters : LanguageParameters) (R : BallRadius)
    (test : PowerProfileTest) : Formula (nakanoSignature parameters) (powerProfileContext R) :=
  ballPowerProfileFormula parameters 1 R R.pos test

theorem unitPowerProfileFormula_isQuantifierFree (parameters : LanguageParameters)
    (R : BallRadius) (test : PowerProfileTest) :
    (unitPowerProfileFormula parameters R test).IsQuantifierFree := by
  cases test with
  | norm => exact .predicate _ _
  | positivity => exact .distance _ _
  | overlap => exact .predicate _ _
  | modular => exact .predicate _ _

variable {Ω : Type*} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}
  {parameters : LanguageParameters} {R : BallRadius}

theorem unitPowerProfileFormula_norm_value (hp : parameters.Compatible p)
    (x : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) (powerProfileContext R)) :
    ((unitPowerProfileFormula parameters R .norm).realize
      (standardNakanoStructure parameters p μ hp).toPrestructure x : ℝ) = ‖(x 0).1‖ := by
  change ‖(x 0).1‖ / (((1 : BallRadius) : ℕ) : ℝ) = _
  norm_num

theorem unitPowerProfileFormula_modular_value (hp : parameters.Compatible p)
    (x : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) (powerProfileContext R))
    (q : ℚ) (hq : 0 < q) :
    ((unitPowerProfileFormula parameters R (.modular q hq)).realize
      (standardNakanoStructure parameters p μ hp).toPrestructure x : ℝ) =
      p.realModular μ ((q : ℝ) • (x 0).1) / (modularBound parameters (scalarRadius q 1) : ℝ) := rfl

theorem unitPowerProfileFormula_overlap_value (hp : parameters.Compatible p)
    (x : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) (powerProfileContext R)) :
    ((unitPowerProfileFormula parameters R .overlap).realize
      (standardNakanoStructure parameters p μ hp).toPrestructure x : ℝ) =
      ‖|(x 1).1| ⊓ |(x 0).1|‖ / (((R + R : BallRadius) : ℕ) : ℝ) := rfl

/-- The positivity distance vanishes exactly at nonnegative objects. -/
theorem unitPowerProfileFormula_positivity_eq_trueValue_iff (hp : parameters.Compatible p)
    (x : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) (powerProfileContext R)) :
    (unitPowerProfileFormula parameters R .positivity).realize
      (standardNakanoStructure parameters p μ hp).toPrestructure x = trueValue ↔ 0 ≤ (x 0).1 := by
  let M := (standardNakanoStructure parameters p μ hp).toPrestructure
  let obj : Term (nakanoSignature parameters) (powerProfileContext R) (1 : BallRadius) := .variable (.ofIndex 0)
  let ab : Term (nakanoSignature parameters) (powerProfileContext R) (1 : BallRadius) :=
    .func (.abs 1) (fun _ => obj)
  change normalizedDistance M (1 : BallRadius) (ab.realize M x) (x 0) = trueValue ↔ _
  rw [normalizedDistance_eq_trueValue_iff]
  constructor
  · intro h
    have heq := congrArg Subtype.val (eq_of_nndist_eq_zero h)
    change |(x 0).1| = (x 0).1 at heq
    rw [← heq]
    exact abs_nonneg _
  · intro h
    have heq : ab.realize M x = x 0 := Subtype.ext (abs_of_nonneg h)
    rw [heq, nndist_self]

end
end ConditionalKernelsNondividing
