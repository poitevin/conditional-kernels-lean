import ConditionalKernelsNondividing.RationalTermRealizers
import ConditionalKernelsNondividing.DisjointModularConvergence
import ConditionalKernelsNondividing.CoveringAnchor

/-!
Actual many-ball term evaluations on rational combinations of two
nonnegative disjoint vectors. The coefficients are obtained by rational
evaluation of the original typed term; assignment ball bounds stay explicit.
-/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter MeasureTheory Nakano.Analysis Nakano.ContinuousLogic

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}
  {parameters : LanguageParameters} {n : ℕ}
  {Γ : Context (nakanoSignature parameters) n} {r : BallRadius}

private theorem ae_nonneg_of_space_nonneg {u : p.Space μ} (hu : 0 ≤ u) :
    ∀ᵐ ω ∂μ, 0 ≤ u.1 ω := by
  filter_upwards [AEEqFun.coeFn_le.mpr (show (0 : Ω →ₘ[μ] ℝ) ≤ u.1 from hu),
    AEEqFun.coeFn_zero (α := Ω) (β := ℝ) (μ := μ)] with ω hω hz
  simpa only [hz, Pi.zero_apply] using hω

/-- A term on an actual bounded assignment made from two positive
disjoint vectors evaluates to the rational combination computed by the
term on the two coefficient arrays. No model-theoretic assumption is used. -/
theorem realize_term_of_disjoint_rat_assignments
    (hp : parameters.Compatible p)
    (x : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ)
    (u v : p.Space μ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hdis : |u| ⊓ |v| = 0)
    (c d : Fin n → ℚ)
    (hx : ∀ i, (x i).1 = (c i : ℝ) • u + (d i : ℝ) • v)
    (t : Term (nakanoSignature parameters) Γ r) :
    (t.realize (standardNakanoStructure parameters p μ hp).toPrestructure x).1 =
      (rationalTermRealizer t c : ℝ) • u + (rationalTermRealizer t d : ℝ) • v := by
  have hcoords (i : Fin n) : (fun ω => (x i).1.1 ω) =ᵐ[μ]
      fun ω => (c i : ℝ) * u.1 ω + (d i : ℝ) * v.1 ω := by
    rw [hx i]
    filter_upwards [AEEqFun.coeFn_add ((c i : ℝ) • u.1) ((d i : ℝ) • v.1),
      AEEqFun.coeFn_smul (c i : ℝ) u.1,
      AEEqFun.coeFn_smul (d i : ℝ) v.1] with ω hadd hcu hdv
    change (((c i : ℝ) • u.1 + (d i : ℝ) • v.1 : Ω →ₘ[μ] ℝ) : Ω → ℝ) ω = _
    rw [hadd, Pi.add_apply, hcu, hdv]
    rfl
  apply Subtype.ext
  apply AEEqFun.ext
  filter_upwards [ae_termRealizer hp x t, ae_all_iff.mpr hcoords,
    ae_nonneg_of_space_nonneg hu, ae_nonneg_of_space_nonneg hv,
    latticeDisjoint_iff_ae_eq_zero_or.mp hdis,
    AEEqFun.coeFn_add ((rationalTermRealizer t c : ℝ) • u.1)
      ((rationalTermRealizer t d : ℝ) • v.1),
    AEEqFun.coeFn_smul (rationalTermRealizer t c : ℝ) u.1,
    AEEqFun.coeFn_smul (rationalTermRealizer t d : ℝ) v.1]
    with ω ht hxω huω hvω hdω hadd hcu hdv
  change (t.realize (standardNakanoStructure parameters p μ hp).toPrestructure x).1.1 ω =
    (((rationalTermRealizer t c : ℝ) • u.1 +
      (rationalTermRealizer t d : ℝ) • v.1 : Ω →ₘ[μ] ℝ) : Ω → ℝ) ω
  rw [ht, hadd, Pi.add_apply, hcu, hdv]
  have hvalues : assignmentValues x ω =
      fun i => (c i : ℝ) * u.1 ω + (d i : ℝ) * v.1 ω := funext hxω
  rw [hvalues]
  exact termRealizer_disjoint_nonneg_rays t c d huω hvω hdω

/-- Differences of actual term values have the corresponding rational
coefficient differences, for subsequent distance-atom comparisons. The
two terms may have different ball radii. -/
theorem realize_terms_sub_of_disjoint_rat_assignments
    (hp : parameters.Compatible p)
    (x : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ)
    (u v : p.Space μ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hdis : |u| ⊓ |v| = 0)
    (c d : Fin n → ℚ)
    (hx : ∀ i, (x i).1 = (c i : ℝ) • u + (d i : ℝ) • v)
    {r' : BallRadius} (t : Term (nakanoSignature parameters) Γ r)
    (s : Term (nakanoSignature parameters) Γ r') :
    (t.realize (standardNakanoStructure parameters p μ hp).toPrestructure x).1 -
        (s.realize (standardNakanoStructure parameters p μ hp).toPrestructure x).1 =
      ((rationalTermRealizer t c - rationalTermRealizer s c : ℚ) : ℝ) • u +
        ((rationalTermRealizer t d - rationalTermRealizer s d : ℚ) : ℝ) • v := by
  rw [realize_term_of_disjoint_rat_assignments hp x u v hu hv hdis c d hx t,
    realize_term_of_disjoint_rat_assignments hp x u v hu hv hdis c d hx s]
  simp only [Rat.cast_sub, sub_smul]
  abel

/-- The specialization to a nonnegative anchor and its two indicator
components supplies the term coefficients used in component extension. -/
theorem realize_term_of_indicator_rat_assignments
    (hp : parameters.Compatible p)
    (x : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ)
    (a : p.Space μ) (ha : 0 ≤ a) {s : Set Ω} (hs : MeasurableSet s)
    (c d : Fin n → ℚ)
    (hx : ∀ i, (x i).1 =
      (c i : ℝ) • Exponent.Space.indicatorPart p a s hs +
        (d i : ℝ) • Exponent.Space.indicatorPart p a sᶜ hs.compl)
    (t : Term (nakanoSignature parameters) Γ r) :
    (t.realize (standardNakanoStructure parameters p μ hp).toPrestructure x).1 =
      (rationalTermRealizer t c : ℝ) • Exponent.Space.indicatorPart p a s hs +
        (rationalTermRealizer t d : ℝ) • Exponent.Space.indicatorPart p a sᶜ hs.compl := by
  apply realize_term_of_disjoint_rat_assignments hp x _ _
    (show 0 ≤ Exponent.Space.indicatorPart p a s hs from
      Exponent.Space.indicatorPart_nonneg p (show (0 : Ω →ₘ[μ] ℝ) ≤ a.1 from ha) s hs)
    (show 0 ≤ Exponent.Space.indicatorPart p a sᶜ hs.compl from
      Exponent.Space.indicatorPart_nonneg p (show (0 : Ω →ₘ[μ] ℝ) ≤ a.1 from ha) sᶜ hs.compl)
    (indicatorPart_abs_inf_abs_compl_eq_zero a s hs) c d hx t

end ConditionalKernelsNondividing
