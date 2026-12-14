import NakanoFoundations.StableRelationLimits
import ConditionalKernelsNondividing.StableElementaryExtensions
import NakanoLattices.QuantifierElimination.CompactQuantifierElimination
import NakanoLattices.Reconstruction.OriginalBooleanPresentation
import NakanoLattices.Stability.ExponentRounding
import NakanoLattices.Stability.FiniteRangeStability
import NakanoLattices.Stability.QuantifierFreeEstimate

/-! Stability in the modular language by rounding on the original Boolean algebra. -/

namespace NakanoLattices

open Axioms2 ConditionalKernelsNondividing ContinuousLogic ContinuousLogic.CompleteTypeSpace
  GurarijBanachLattice Nakano.ContinuousLogic Nakano.ContinuousLogic.BanachLatticeTheory Set
open scoped ENNReal

noncomputable section

universe v

set_option quotPrecheck false

attribute [local instance] modelOrderProductBandAlgebra

namespace BooleanNakanoSpace

variable {C : Type*} [BooleanAlgebra C] {cSup : (ℕ → C) → C}
  {hcSup : ∀ u, IsLUB (range u) (cSup u)} {m : BooleanSigmaMeasureData C cSup}
  {p : BooleanNakanoExponent cSup hcSup} {L : LanguageParameters}
  (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)

local notation "M" => Structure.toPrestructure (originalBallStructure (m := m) L hp)

/-- The typed assignment of a schema commutes with any family of sort maps.
This applies to independently changing the exponent in the object and parameter tuples. -/
private theorem map_schemaAssignment
    {S : Signature} {P Q : Prestructure S} {n : ℕ} {Γ : Context S n}
    (θ : FormulaSchema Γ) (F : ∀ s, P.Carrier s → Q.Carrier s)
    (a : P.Assignment Γ) (b : P.Assignment θ.domain) :
    (fun i => F _ (θ.formula.assignment P (fun _ w => w.lookup b) a i)) =
      θ.formula.assignment Q (fun _ w => w.lookup (fun j => F _ (b j)))
        (fun j => F _ (a j)) := by
  have mapLookup {d : ℕ} {Δ : Context S d} {s : S.SortType}
      (w : Context.Variable Δ s) (u : P.Assignment Δ) :
      F s (w.lookup u) = w.lookup (fun j => F _ (u j)) := by
    cases w
    rfl
  funext i
  change F _ ((θ.formula.source i).value P (fun _ w => w.lookup b) a) =
    (θ.formula.source i).value Q (fun _ w => w.lookup (fun j => F _ (b j)))
      (fun j => F _ (a j))
  cases θ.formula.source i with
  | «variable» w => exact mapLookup w a
  | parameter w => exact mapLookup w b

/-- Rounding and the uniform formula estimate give quantifier-free stability
on the original algebra for any bounded exponent compatible with the language. -/
theorem originalBallStructure_hasStableQuantifierFreeFormulas :
    HasStableQuantifierFreeFormulas M := by
  intro n Γ θ hθ
  apply IsStableRelation.of_uniform_approximations
  intro ε hε
  obtain ⟨η, hη, hclose⟩ := exists_uniform_quantifierFree_exponentChange hθ p.upper ε hε
  obtain ⟨q, V, _, hupper, _, hV, _, hnear⟩ := p.exists_finiteRange_rounding hη
  have hq : (2 : ℝ≥0∞) ^ q.upper ≤ L.k₀ := by simpa only [hupper] using hp
  let N := (originalBallStructure (m := m) L hq).toPrestructure
  have ht : HasStableQuantifierFreeFormulas N :=
    hasStableQuantifierFreeFormulas_of_finiteExponentRange hq V hV
  let F (r : (nakanoSignature L).SortType) : (M).Carrier r → N.Carrier r :=
    exponentChangeBallEquiv (m := m) p q r
  let left (a : (M).Assignment Γ) : N.Assignment Γ := fun i => F _ (a i)
  let right (b : (M).Assignment θ.domain) : N.Assignment θ.domain := fun i => F _ (b i)
  refine ⟨_, (ht n Γ θ hθ).precompose left right, ?_⟩
  intro a b
  have h := hclose cSup hcSup m p q le_rfl hupper.le hp hq hnear
    (θ.formula.assignment M (fun _ w => w.lookup b) a)
  change dist (θ.formula.formula.realize M (θ.formula.assignment M (fun _ w => w.lookup b) a))
    (θ.formula.formula.realize N (fun i => F _ (θ.formula.assignment M (fun _ w => w.lookup b) a i))) < ε at h
  rw [map_schemaAssignment (P := M) (Q := N) θ F a b] at h
  exact h

/-- Compact-range quantifier elimination gives stability of all formulas on
the original balls of a model of the compact atomless theory. -/
theorem originalBallStructure_hasStableFormulas
    {K : CompactNakanoRange} (hM : (atomlessCompactRangeTheory L K).Models M) :
    HasStableFormulas M :=
  hasStableFormulas_of_uniformQE hM atomlessCompact_hasUniformQuantifierElimination
    (originalBallStructure_hasStableQuantifierFreeFormulas hp)

end BooleanNakanoSpace

set_option maxHeartbeats 700000 in
/-- Every model of the compact atomless theory is stable under the manuscript's
language bound. The argument uses the product of its order-defined bands. -/
theorem atomlessCompact_hasStableFormulas
    {K : CompactNakanoRange} {L : LanguageParameters}
    {M : Prestructure.{0, 0, 0, v} (nakanoSignature L)}
    (hL : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    (hM : (atomlessCompactRangeTheory L K).Models M) :
    HasStableFormulas M := by
  let T := atomlessCompactRangeTheory L K
  let e := M.completionElementaryEmbedding
  have hP : T.Models M.completion.toPrestructure := (e.models_iff T).mp hM
  letI : ∀ r, CompleteSpace (M.completion.Carrier r) := fun r =>
    show CompleteSpace (M.CompletedCarrier r) from inferInstance
  let hR := atomlessCompactModel_reconstruction hP
  let cover := maximalPrincipalBandCover (modelReduct hR).CompletedSeparatedDirectedPoint
  let f := ElementaryEmbedding.ofIsomorphism (modelReconstructedModularIsomorphism hR)
  let g := ElementaryEmbedding.ofIsomorphism (reconstructedProductIsomorphism hR cover hL)
  let j := g.comp (f.comp e)
  have hproduct := (j.models_iff T).mp hM
  exact (BooleanNakanoSpace.originalBallStructure_hasStableFormulas hL hproduct).elementarySubmodel j

/-- The manuscript's absolute-gap order pattern is excluded on every model,
with the actual object and parameter tuples of the schema. -/
theorem atomlessCompact_not_exists_infinite_absolute_gap
    {K : CompactNakanoRange} {L : LanguageParameters}
    {M : Prestructure.{0, 0, 0, v} (nakanoSignature L)}
    (hL : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    (hM : (atomlessCompactRangeTheory L K).Models M)
    {n : ℕ} {Γ : Context (nakanoSignature L) n} (θ : FormulaSchema Γ) {ε : ℝ} (hε : 0 < ε) :
    ¬ ∃ (a : ℕ → M.Assignment Γ) (b : ℕ → M.Assignment θ.domain), ∀ i j, i < j →
      ε ≤ |(θ.formula.value M (fun _ w => w.lookup (b j)) (a i) : ℝ) -
        (θ.formula.value M (fun _ w => w.lookup (b i)) (a j) : ℝ)| :=
  (atomlessCompact_hasStableFormulas hL hM n Γ θ).noInfiniteOrderPatterns ε hε

end
end NakanoLattices
