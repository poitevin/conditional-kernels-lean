import NakanoLattices.Conditioning.ConditionalDistributionAtoms
import NakanoLattices.ParameterBands.RatioAlgebraRestriction

/-! Conditional distributions on the original weighted principal band (Definition 8.1). -/

namespace NakanoLattices.BooleanNakanoSpace

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section
set_option autoImplicit false

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joinLUB" => fun _ => isLUB_iSup
local instance weightedSupportIdeal (e : C) : CompleteBooleanAlgebra (Iic e) :=
  principalIdealCompleteBooleanAlgebra e

variable {μ : BooleanSigmaMeasureData C (fun a : ℕ → C => ⨆ n, a n)}
  {p : BooleanNakanoExponent (fun a : ℕ → C => ⨆ n, a n) (fun _ => isLUB_iSup)}

variable (A : Set (BooleanNakanoSpace μ p)) (a : BooleanNakanoSpace μ p)
  {ι : Type*} [Countable ι] (u : ι → BooleanNakanoSpace μ p)

local notation "e" => booleanScalarSupport (fun f : ℕ → C => ⨆ n, f n) joinLUB a.scalar
local notation "ν" => conditionalScaleSupportMeasure a
local notation "hν" => conditionalScaleSupportMeasure_finite a
local notation "H" => supportRatioAlgebra A a
local notation "hH" => supportRatioAlgebra_countablyClosed A a
local notation "supportJoins" => fun f : ℕ → Iic e => ⨆ n, f n
local notation "Z" => fun i : ι => supportRatio a (u i)
local notation "β" => intrinsicJointBorel supportJoins joinLUB Z
local notation "constOnSupport" => booleanScalarConst supportJoins joinLUB

/-- Evaluate the Borel test at the tuple of ratios and take its Boolean
conditional expectation over the exponent and parameter ratios. -/
def supportConditionalLaw (L : (ι → ℝ) → ℝ) (hL : Measurable L)
    (M : ℝ≥0) (hM : ∀ z, |L z| ≤ (M : ℝ)) : IntrinsicRationalScalar (Iic e) ⊥ ⊤ :=
  booleanConditionalLaw Z ν hν H hH L hL M hM

/-- The conditional probability of a Borel event of the ratios. -/
def supportConditionalLawIndicator (D : Set (ι → ℝ)) (hD : MeasurableSet D) :
    IntrinsicRationalScalar (Iic e) ⊥ ⊤ :=
  booleanConditionalLawIndicator Z ν hν H hH D hD

theorem supportConditionalLaw_eventIntegral (L : (ι → ℝ) → ℝ) (hL : Measurable L)
    (M : ℝ≥0) (hM : ∀ z, |L z| ≤ (M : ℝ)) (c : Iic e) (hc : c ∈ H) :
    booleanSignedEventIntegral ν (supportConditionalLaw A a u L hL M hM) c =
      ∫ z, L z ∂coordinateEventDistribution β ν c :=
  booleanConditionalLaw_eventIntegral Z ν hν H hH L hL M hM c hc

/-- Equation (8.2). Test the conditional probability on an event of the
conditioning algebra using the original weighted measure. -/
theorem supportConditionalLawIndicator_eventIntegral (c : Iic e) (hc : c ∈ H)
    (D : Set (ι → ℝ)) (hD : MeasurableSet D) :
    booleanSignedEventIntegral ν (supportConditionalLawIndicator A a u D hD) c =
      ((ν).mass (c ⊓ (β).value D hD)).toReal :=
  booleanConditionalLawIndicator_eventIntegral Z ν hν H hH c hc D hD

/-- The conditional probability on a conditioning atom is the fraction of
its weighted mass occupied by the event. -/
theorem supportConditionalLawIndicator_cut_on_atom (c : H) (hc : IsAtom c)
    (D : Set (ι → ℝ)) (hD : MeasurableSet D) (q : ℚ) :
    (c : Iic e) ⊓ (supportConditionalLawIndicator A a u D hD).cut q =
      (c : Iic e) ⊓ (constOnSupport
        (((ν).mass ((c : Iic e) ⊓ (β).value D hD)).toReal / ((ν).mass c).toReal)).cut q :=
  booleanConditionalLawIndicator_cut_on_atom ν hν H Z hH c hc D hD q

/-- On a conditioning atom, every bounded Borel test is integrated against
the normalized Borel law of the ratio tuple on that atom. -/
theorem supportConditionalLaw_cut_on_atom (c : H) (hc : IsAtom c)
    (L : (ι → ℝ) → ℝ) (hL : Measurable L) (M : ℝ≥0) (hM : ∀ z, |L z| ≤ (M : ℝ)) (q : ℚ) :
    (c : Iic e) ⊓ (supportConditionalLaw A a u L hL M hM).cut q =
      (c : Iic e) ⊓ (constOnSupport
        (∫ z, L z ∂normalizedCoordinateEventDistribution ν Z c)).cut q :=
  booleanConditionalLaw_cut_on_atom ν hν H Z hH c hc L hL M hM q

end
end NakanoLattices.BooleanNakanoSpace
