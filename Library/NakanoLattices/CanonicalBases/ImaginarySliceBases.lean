import NakanoLattices.CanonicalBases.SmallestRealBase
import ConditionalKernelsNondividing.CanonicalParameterModelProperties
import ConditionalKernelsNondividing.CountableCanonicalAlgebraicDescent
import ConditionalKernelsNondividing.RationalCanonicalDescent

/-! Formula definitions and the imaginary canonical base of the slice type. -/

namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing ContinuousLogic ContinuousLogic.CompleteTypeSpace
  ContinuousLogic.CountableDefinableMetricQuotientFamily
  MeasureTheory Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

universe u

variable {C : Type u} [CompleteBooleanAlgebra C]
  {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}
  {L : LanguageParameters} (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)
  {n : ℕ} {Γ : Context (nakanoSignature L) n}

local notation "X" => BooleanNakanoSpace μ p
local notation "M" => originalBallStructure (m := μ) L hp
local notation "P" => (M).toPrestructure
local notation "Aut" => Isomorphism P P
local notation "Family" => (∀ r, Set (ClosedBall X r))
local notation "Names[" A "]" => LiftedSubsetNames M A
local notation "param[" A "]" => liftedSubsetParameter M A
local notation "tp[" A "](" v ")" => CompleteTypeSpace.realizedType P (param[A]) v
local notation "Global" => OverModel P Γ
local notation "restrict[" A "]" => parameterRestriction (domain := Γ) (param[A]) P (fun _ x => x)
local notation "proj[" A "]" => eventProjection (parameterSupport (realBallParameters A))

/-- Definition 10.6, with the parameters allowed for the definable predicate specified. -/
def IsGlobalTypeFormulaDefinition (q : Global) (θ : FormulaSchema Γ) (T : Family)
    (f : (P).Assignment θ.domain → TruthValue) : Prop :=
  IsDefinablePredicateOver P T θ.domain f ∧ ∀ b, f b = θ.sectionValue q b

variable {K : CompactNakanoRange} (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
  (hM : (atomlessCompactRangeTheory L K).Models (originalBallStructure (m := μ) L hp).toPrestructure)
  (hfull : (booleanScalarEvaluation (fun f : ℕ → C => ⨆ j, f j) (fun _ => isLUB_iSup)
    p.scalar).value K.values K.compact.measurableSet = ⊤)
  {κ : Cardinal.{u}} (hsat : IsSaturated (originalBallStructure (m := μ) L hp).toPrestructure κ)
  (hκ : Cardinal.aleph0 < κ) (hhom : IsStronglyHomogeneous (originalBallStructure (m := μ) L hp) κ)
  {A : ∀ r, Set (ClosedBall (BooleanNakanoSpace μ p) r)}
  (hA : Cardinal.mk (Σ r, LiftedSubsetNames (originalBallStructure (m := μ) L hp) A r) < κ)

include hK hM hfull hsat hκ hhom hA

set_option maxHeartbeats 1100000 in
/-- Every formula of the global nondividing type has a definition over
the full slice family. -/
theorem globalTypeFormulaDefinition_over_fullTermSlices
    (hD : Cardinal.mk (Σ r, Names[definableClosure M A] r) < κ) (v : (P).Assignment Γ)
    (q : Global) (hq : restrict[A] q = tp[A](v)) (hnq : HasNondividingRestrictions hp A κ q)
    (θ : FormulaSchema Γ) :
    IsGlobalTypeFormulaDefinition hp q θ (fullTermSliceParameters hp A v) (θ.sectionValue q) := by
  let S := fullTermSliceParameters hp A v
  have hS : Cardinal.mk (Σ r, Names[S] r) < κ :=
    (Cardinal.mk_le_aleph0_iff.mpr (countable_fullTermSliceNames hp A v)).trans_lt hκ
  have hcanon := (realCanonicalBases_fullTerm_and_rationalLinear hp hK hM hfull hsat hκ hhom hA hD v q hq hnq).1
  have hcanon' : IsRealCanonicalBase hp q (realBallParameters S) := by
    simpa only [S, fullTermSliceParameters, realBallParameters_ballParametersOfVectors] using hcanon
  have hstabilizer := (isRealCanonicalBase_realBallParameters_iff hp q S).mp hcanon'
  have hSInv : IsInvariantOver (param[S]) q := (isInvariantOver_iff_fixedBy_baseAutomorphisms q).mpr
    (fun g hg => (hstabilizer g).mpr hg)
  have hdefs := hasDefinableFormulaSections_of_invariant_of_stable
    (originalBallStructure_hasStableFormulas hp hM) hsat hhom hκ.le hS hSInv
  exact ⟨hdefs.section_isDefinablePredicateOver θ, fun _ => rfl⟩

set_option maxHeartbeats 1200000 in
omit hK hfull hA in
/-- The canonical parameters of all formula definitions are interdefinable
with a countable real stabilizer base in the corresponding quotient expansion. -/
theorem exists_canonicalBaseRepresentation_eq_realStabilizerClosure
    (q : Global) (S : Family) [Countable (Σ r, Names[S] r)]
    (hSchemas : Cardinal.lift.{u} (Cardinal.mk (FormulaSchema Γ)) < κ)
    (hstabilizer : ∀ g : Aut, g • q = q ↔ g.Fixes S) :
    ∃ R : CanonicalBaseRepresentation q,
      let V := expandStructure R.schema M R.distances R.approximates
      definableClosure V (sortedParameterImage («M» := M) (N := V) Sum.inl (fun _ a => a) S) =
        definableClosure V R.canonicalParameterFamily := by
  letI : Nonempty (nakanoSignature L).SortType := ⟨(1 : BallRadius)⟩
  let R : CanonicalBaseRepresentation q :=
    (hasDefinableFormulaSections_of_stable (originalBallStructure_hasStableFormulas hp hM) q).canonicalBaseRepresentation
  refine ⟨R, ?_⟩
  exact R.definableClosure_realImage_eq_canonicalParameterFamily_of_realModel_schemaSmall
    hsat hhom hκ S hSchemas (fun g => (globalType_fixed_iff_formulaValues hp q g).symm.trans (hstabilizer g))

set_option maxHeartbeats 1200000 in
/-- The canonical parameters of the global nondividing type and the full
slice family have the same definable closure in the imaginary expansion. -/
theorem fullTermSlices_interdefinable_with_canonicalParameters
    (hD : Cardinal.mk (Σ r, Names[definableClosure M A] r) < κ) (v : (P).Assignment Γ)
    (q : Global) (hq : restrict[A] q = tp[A](v)) (hnq : HasNondividingRestrictions hp A κ q)
    (hSchemas : Cardinal.lift.{u} (Cardinal.mk (FormulaSchema Γ)) < κ) :
    ∃ R : CanonicalBaseRepresentation q,
      let V := expandStructure R.schema M R.distances R.approximates
      definableClosure V (sortedParameterImage («M» := M) (N := V) Sum.inl (fun _ a => a)
        (fullTermSliceParameters hp A v)) = definableClosure V R.canonicalParameterFamily := by
  let S := fullTermSliceParameters hp A v
  letI : Countable (Σ r, Names[S] r) := countable_fullTermSliceNames hp A v
  have hcanon := (realCanonicalBases_fullTerm_and_rationalLinear hp hK hM hfull hsat hκ hhom hA hD v q hq hnq).1
  have hcanon' : IsRealCanonicalBase hp q (realBallParameters S) := by
    simpa only [S, fullTermSliceParameters, realBallParameters_ballParametersOfVectors] using hcanon
  exact exists_canonicalBaseRepresentation_eq_realStabilizerClosure hp hM hsat hκ hhom q S hSchemas
    ((isRealCanonicalBase_realBallParameters_iff hp q S).mp hcanon')

set_option maxHeartbeats 1200000 in
/-- Rational formulas give a countable imaginary canonical family with the
same closure, without a size bound on the full formula-schema family. -/
theorem fullTermSlices_interdefinable_with_rationalCanonicalParameters
    (hD : Cardinal.mk (Σ r, Names[definableClosure M A] r) < κ) (v : (P).Assignment Γ)
    (q : Global) (hq : restrict[A] q = tp[A](v)) (hnq : HasNondividingRestrictions hp A κ q) :
    ∃ R : RationalCanonicalBaseRepresentation q,
      let V := expandStructure R.schema M R.distances R.approximates
      definableClosure V (realBase R.schema R.distances R.approximates (fullTermSliceParameters hp A v)) =
        definableClosure V R.canonicalParameterFamily := by
  let S := fullTermSliceParameters hp A v
  letI : Nonempty (nakanoSignature L).SortType := ⟨(1 : BallRadius)⟩
  let R := rationalCanonicalBaseRepresentation_of_stable (originalBallStructure_hasStableFormulas hp hM) q
  have hcanon := (realCanonicalBases_fullTerm_and_rationalLinear hp hK hM hfull hsat hκ hhom hA hD v q hq hnq).1
  have hcanon' : IsRealCanonicalBase hp q (realBallParameters S) := by
    simpa only [S, fullTermSliceParameters, realBallParameters_ballParametersOfVectors] using hcanon
  have hS : Cardinal.mk (Σ r, Names[S] r) < κ :=
    (Cardinal.mk_le_aleph0_iff.mpr (countable_fullTermSliceNames hp A v)).trans_lt hκ
  exact ⟨R, R.definableClosure_realBase_eq_canonicalParameterFamily hsat hhom hκ S hS
    (fun g => (globalType_fixed_iff_formulaValues hp q g).symm.trans
      ((isRealCanonicalBase_realBallParameters_iff hp q S).mp hcanon' g))⟩

set_option maxHeartbeats 1150000 in
/-- A zero projected tuple has imaginary canonical parameters definable
over the empty set. -/
theorem canonicalParameters_definableOver_empty_of_zero_projection
    (hD : Cardinal.mk (Σ r, Names[definableClosure M A] r) < κ) (v : (P).Assignment Γ)
    (hv : ∀ i, proj[A] (v i).1 = 0)
    (q : Global) (hq : restrict[A] q = tp[A](v)) (hnq : HasNondividingRestrictions hp A κ q)
    (hSchemas : Cardinal.lift.{u} (Cardinal.mk (FormulaSchema Γ)) < κ) :
    ∃ R : CanonicalBaseRepresentation q,
      let V := expandStructure R.schema M R.distances R.approximates
      ∀ s, R.canonicalParameterFamily s ⊆ definableClosure V (fun _ => ∅) s := by
  let S := ballParametersOfVectors (∅ : Set X)
  letI : Countable (Σ r, Names[S] r) :=
    countable_liftedNames_ballParametersOfVectors hp _ Set.countable_empty
  have hInv := globalNondividingExtension_invariantOver_empty_of_zero_projection
    hp hK hM hfull hsat hκ hhom hA hD v hv q hq hnq
  have hstab (g : Aut) : g • q = q ↔ g.Fixes S :=
    ⟨fun _ _ _ hx => hx.elim, (isInvariantOver_iff_fixedBy_baseAutomorphisms q).mp hInv g⟩
  obtain ⟨R, hR⟩ := exists_canonicalBaseRepresentation_eq_realStabilizerClosure hp hM hsat hκ hhom q S hSchemas hstab
  let V := expandStructure R.schema M R.distances R.approximates
  have hEmpty : sortedParameterImage («M» := M) (N := V) Sum.inl (fun _ a => a) S = fun _ => ∅ := by
    funext s
    ext x
    exact ⟨fun ⟨_, _, h, _⟩ => h.elim, fun h => h.elim⟩
  change definableClosure V (sortedParameterImage («M» := M) (N := V) Sum.inl (fun _ a => a) S) =
    definableClosure V R.canonicalParameterFamily at hR
  rw [hEmpty] at hR
  refine ⟨R, ?_⟩
  change ∀ s, R.canonicalParameterFamily s ⊆ definableClosure V (fun _ => ∅) s
  intro s
  rw [hR]
  exact subset_definableClosure V R.canonicalParameterFamily s

end
end NakanoLattices.BooleanNakanoSpace
