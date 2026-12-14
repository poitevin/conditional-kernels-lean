import ConditionalKernelsNondividing.ArbitraryBaseExtension
import ConditionalKernelsNondividing.QuantifierFreeBackAndForth

/-! Full actual formulas agree on qf-equal tuples in saturated canonical
Nakano models with common supported essential exponents. Essential-window
realization and ambient exponent support are separate explicit hypotheses. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic MeasureTheory Nakano.Analysis Nakano.ContinuousLogic Set

universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}

/-- Every vector's modular measure is absolutely continuous with respect
to the ambient measure, even when that measure is not finite. -/
theorem modularMeasure_absolutelyContinuous_ambient (z : p.Space μ) :
    (p.modularMeasure μ z : Measure Ω) ≪ μ := by
  rw [p.modularMeasure_toMeasure]
  exact withDensity_absolutelyContinuous _ _

/-- Ambient exponent support supplies the source-law hypothesis for every
object in the finite qf extension theorem. -/
theorem modularMeasure_exponent_support_of_ae {K : Set ℝ}
    (hsupport : ∀ᵐ ω ∂μ, p ω ∈ closure K) (z : p.Space μ) :
    ∀ᵐ ω ∂(p.modularMeasure μ z : Measure Ω), p ω ∈ closure K :=
  (modularMeasure_absolutelyContinuous_ambient z).ae_le hsupport

variable {Y : Type v} [MeasurableSpace Y] {q : Exponent Y} {ν : Measure Y}
  {parameters : LanguageParameters} {κ : Cardinal.{v}}

/-- A saturated target admits qf extension for all finite bases and all
source objects when the source ambient exponents have the required support. -/
theorem hasFiniteQuantifierFreeExtension_of_isSaturated
    (hp : parameters.Compatible p) (hq : parameters.Compatible q)
    (D : Axioms2.StrictLocalization ν) (hν : IsAtomlessMeasure ν)
    {K : Set ℝ} (hessential : q.HasEssentialRange ν K)
    (hsupport : ∀ᵐ ω ∂μ, p ω ∈ closure K)
    (hsat : IsSaturated (standardNakanoStructure parameters q ν hq).toPrestructure κ)
    (hκ : Cardinal.aleph0 ≤ κ) :
    HasFiniteQuantifierFreeExtension
      (standardNakanoStructure parameters p μ hp).toPrestructure
      (standardNakanoStructure parameters q ν hq).toPrestructure := by
  intro m Γ r a b hbase z
  exact exists_fixedTuple_quantifierFree_eq_of_isSaturated hp hq D hν hessential hsat hκ
    a b hbase z (modularMeasure_exponent_support_of_ae hsupport z.1)

/-- Two-sided one-vector extension determines the full formula diagram in
saturated canonical models. The original base balls need not agree with
one another and the base coordinates may overlap or have either sign. -/
theorem realize_eq_of_quantifierFree_eq_of_saturated_nakano
    {κsource : Cardinal.{u}}
    (hp : parameters.Compatible p) (hq : parameters.Compatible q)
    (Dμ : Axioms2.StrictLocalization μ) (Dν : Axioms2.StrictLocalization ν)
    (hμ : IsAtomlessMeasure μ) (hν : IsAtomlessMeasure ν)
    {K : Set ℝ} (hpessential : p.HasEssentialRange μ K) (hqessential : q.HasEssentialRange ν K)
    (hpsupport : ∀ᵐ ω ∂μ, p ω ∈ closure K) (hqsupport : ∀ᵐ ω ∂ν, q ω ∈ closure K)
    (hMsat : IsSaturated (standardNakanoStructure parameters p μ hp).toPrestructure κsource)
    (hNsat : IsSaturated (standardNakanoStructure parameters q ν hq).toPrestructure κ)
    (hκsource : Cardinal.aleph0 ≤ κsource) (hκtarget : Cardinal.aleph0 ≤ κ)
    {m : ℕ} {Γ : Context (nakanoSignature parameters) m}
    (a : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ)
    (b : Assignment (L := nakanoSignature parameters) (ClosedBall (q.Space ν)) Γ)
    (hbase : ∀ ψ : Formula (nakanoSignature parameters) Γ, ψ.IsQuantifierFree →
      ψ.realize (standardNakanoStructure parameters q ν hq).toPrestructure b =
        ψ.realize (standardNakanoStructure parameters p μ hp).toPrestructure a)
    (φ : Formula (nakanoSignature parameters) Γ) :
    φ.realize (standardNakanoStructure parameters q ν hq).toPrestructure b =
      φ.realize (standardNakanoStructure parameters p μ hp).toPrestructure a := by
  exact realize_eq_of_quantifierFreeExtensions
    (hasFiniteQuantifierFreeExtension_of_isSaturated hp hq Dν hν hqessential hpsupport hNsat hκtarget)
    (hasFiniteQuantifierFreeExtension_of_isSaturated hq hp Dμ hμ hpessential hqsupport hMsat hκsource)
    φ a b hbase

end ConditionalKernelsNondividing
