import NakanoLattices.MetricImaginaries.QuotientLimit
import NakanoLattices.CanonicalBases.SmallTupleSliceBases

/-! Recovery in the notation of Lemma 11.12 for the original
Boolean lattice, with the action on the real indexed global type. -/

namespace NakanoLattices.MetricImaginaries.Approximate

open BooleanNakanoSpace ContinuousLogic ContinuousLogic.CompleteTypeSpace MeasureTheory
  ContinuousLogic.CountableDefinableMetricQuotientFamily Nakano.ContinuousLogic
open ContinuousLogic.CountableImaginaryFamily (QuotientData family distances approximates isPseudometric expansion)
open ContinuousLogic.CountableDefinableMetricQuotient (ProfileSpace)
open scoped ENNReal

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
universe v

variable {D : Type v} [CompleteBooleanAlgebra D]
  {μ : BooleanSigmaMeasureData D (fun f : ℕ → D => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → D => ⨆ n, f n) (fun _ => isLUB_iSup)}
  {L : LanguageParameters} (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)

local notation "U" => originalBallStructure (m := μ) (p := p) L hp
local notation "P" => (U).toPrestructure
local notation "F" => family P
local notation "δ" => distances P
local notation "ha" => approximates P
local notation "hd" => isPseudometric P
local notation "W" => expansion P
local notation "Q(" R ")" => restrictRealIndexedType F δ ha hd R

/-- Lemma 11.13 for an arbitrary automorphism of the expansion. -/
theorem original_recover_limit (i : QuotientData P) (R : Global i) (e : ProfileSpace P i.distance)
    (hw : ∀ j, Within i R e j) (τ : Isomorphism W W)
    (hQ : restrictAutomorphism F δ ha τ • Q(R) = Q(R)) :
    τ (.inr i) e = e := by
  let g := restrictAutomorphism F δ ha τ
  exact recover_limit i R e τ hw (((Q(R)).pullback_eq_iff_formulas g).mpr
    ((indexedGlobalType_fixed_iff_formulaValues hp (sorts i) (Q(R)) g).mp hQ))

/-- The same conclusion starting with an automorphism of the real model. -/
theorem real_stabilizer_fixes_limit (i : QuotientData P) (R : Global i) (e : ProfileSpace P i.distance)
    (hw : ∀ j, Within i R e j) (g : Isomorphism P P) (hQ : g • Q(R) = Q(R)) :
    CountableImaginaryFamily.mapAutomorphism P g (.inr i) e = e := by
  let τ := mapAutomorphism F δ ha hd g
  apply original_recover_limit hp i R e hw τ
  apply (indexedGlobalType_fixed_iff_formulaValues hp (sorts i) (Q(R)) _).mpr
  have hlift : (fun r x => restrictAutomorphism F δ ha τ r x) = (fun r x => g r x) :=
    funext fun r => funext ((mapAutomorphism_isCodeLift F δ ha hd g).1 r)
  rw [hlift]
  exact (indexedGlobalType_fixed_iff_formulaValues hp (sorts i) (Q(R)) g).mp hQ

end
end NakanoLattices.MetricImaginaries.Approximate
