import NakanoLattices.MetricImaginaries.SubmodelInvariance
import NakanoLattices.CanonicalBases.SmallTupleSliceBases
import ConditionalKernelsNondividing.NondividingDefinableBase

/-! Lemma 11.12 on the original Boolean algebra. The family consists
of all term slices of all finite selections in the given balls. -/

namespace NakanoLattices.MetricImaginaries

open BooleanNakanoSpace ConditionalKernelsNondividing ContinuousLogic ContinuousLogic.CompleteTypeSpace
  ContinuousLogic.CountableDefinableMetricQuotientFamily GurarijBanachLattice MeasureTheory
  Nakano.ContinuousLogic Set
open ContinuousLogic.CountableImaginaryFamily (QuotientData family distances approximates isPseudometric expansion)
open scoped ENNReal

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
universe v w z

variable {D : Type v} [CompleteBooleanAlgebra D]
  {μ : BooleanSigmaMeasureData D (fun f : ℕ → D => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → D => ⨆ n, f n) (fun _ => isLUB_iSup)}
  {L : LanguageParameters} (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)
  {I : Type z} [Countable I] (sorts : I → BallRadius)

local notation "X" => BooleanNakanoSpace μ p
local notation "U" => originalBallStructure (m := μ) (p := p) L hp
local notation "P" => (U).toPrestructure
local notation "F" => family P
local notation "δ" => distances P
local notation "ha" => approximates P
local notation "hd" => isPseudometric P
local notation "V" => expandStructure F U δ ha
local notation "W" => expansion P
local notation "names(" A ")" => LiftedSubsetNames U A
local notation "Tuple" => (∀ a, ClosedBall X (sorts a))

/-- Count the finite selections and then the term slices in each one.
Both the ball names and the underlying set of vectors are countable. -/
theorem countable_indexed_slices (A : ∀ r, Set (ClosedBall X r)) (v : Tuple) :
    let C := indexedFullTermSliceParameters hp sorts A v
    Countable (Σ r, names(C) r) ∧ (realBallParameters C).Countable := by
  intro C
  let selections := Σ n : ℕ, Fin n → I
  let piece (a : selections) := fullTermSliceParameters hp A (Γ := sorts ∘ a.2)
    (fun k => v (a.2 k))
  letI (a : selections) : Countable (Σ r, names(piece a) r) :=
    countable_fullTermSliceNames hp A (fun k => v (a.2 k))
  let send : (Σ a : selections, Σ r, names(piece a) r) → (Σ r, names(C) r) :=
    fun ⟨a,r,x⟩ => ⟨r, ULift.up ⟨x.down.1,a.1,a.2,x.down.2⟩⟩
  have h : Function.Surjective send := by
    rintro ⟨r, ⟨⟨x, n, indices, hx⟩⟩⟩
    exact ⟨⟨⟨n,indices⟩,r,ULift.up ⟨x,hx⟩⟩,rfl⟩
  letI : Countable (Σ r, names(C) r) := h.countable
  refine ⟨inferInstance, (countable_range (fun a : Σ r, names(C) r => a.2.down.1.1)).mono ?_⟩
  rintro _ ⟨⟨r,x⟩, rfl⟩
  exact ⟨⟨r, ULift.up x⟩,rfl⟩

variable {K : CompactNakanoRange}
    (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    (hU : (atomlessCompactRangeTheory L K).Models
      (originalBallStructure (m := μ) (p := p) L hp).toPrestructure)
    (hfull : (booleanScalarEvaluation (fun f : ℕ → D => ⨆ j, f j) (fun _ => isLUB_iSup)
      p.scalar).value K.values K.compact.measurableSet = ⊤)
    {κ : Cardinal.{v}}
    (hsat : IsSaturated (originalBallStructure (m := μ) (p := p) L hp).toPrestructure κ)
    (hhom : IsStronglyHomogeneous (originalBallStructure (m := μ) (p := p) L hp) κ)
    (hκ : Cardinal.aleph0 < κ)
    {M : Structure.{0,0,0,w} (nakanoSignature L)} [∀ r, CompleteSpace (M.Carrier r)]
    (j : ElementaryEmbedding M.toPrestructure
      (originalBallStructure (m := μ) (p := p) L hp).toPrestructure)

local notation "B" => elementaryModelBase j
local notation "param" => liftedSubsetParameter U B
local notation "A(" e ")" => algebraicClosure V (pointParameterFamily V e)
local notation "Q(" R ")" => restrictRealIndexedType F δ ha hd R
local notation "S(" v ")" => indexedFullTermSliceParameters hp sorts B v
local notation "Aut" => Isomorphism P P

include hK hU hfull hsat hhom hκ

omit [Countable I] in
/-- The real restriction of the given global imaginary type is the
nondividing extension of the type of v over the elementary image.
Lemma 10.10 identifies its pointwise stabilizer. -/
theorem representative_stabilizer
    (hB : Cardinal.mk (Σ r, names(B) r) < κ)
    {s : (signature F).SortType} (e : (V).Carrier s) (he : e ∈ Submodel.image j s)
    (R : IndexedGlobalType W (Sum.inl ∘ sorts))
    (hinv : ∀ n indices, IsInvariantOver (liftedSubsetParameter V (A(e))) (R.finiteType n indices))
    (v : Tuple)
    (hv : ∀ n indices, parameterRestriction param P (fun _ x => x) ((Q(R)).finiteType n indices) =
      realizedType P param (fun k => v (indices k))) :
    (∀ r, S(v) r ⊆ B r) ∧ ∀ g : Aut, g • Q(R) = Q(R) ↔ g.Fixes (S(v)) := by
  have hi := Submodel.model_invariant j sorts hsat hκ he R hinv
  have hnd : IsIndexedGlobalNondividingExtension hp sorts B κ v (Q(R)) := by
    intro n indices
    refine ⟨hv n indices, fun T _ hT => ?_⟩
    exact (hi n indices).restriction_doesNotDivideOverInExtensions hsat hhom hκ hB hT
      (liftedSubsetParameter U T)
  obtain ⟨hsub, q, ⟨hq, hfix⟩, _⟩ :=
    existsUnique_smallModel_indexedGlobalExtension_with_fullTermSlices
      hp sorts hK hU hfull hsat hκ hhom j hB v
  have heq : Q(R) = q := (existsUnique_indexedGlobalNondividingExtension
    hp sorts hK hU hfull hsat hκ hhom hB v).unique hnd hq
  rw [heq]
  exact ⟨hsub, hfix⟩

/-- Lemma 11.12. The intersection is taken in the real sorts of the
same expansion, and C is the specific slice family of the realization. -/
theorem algebraic_slices
    (hB : Cardinal.mk (Σ r, names(B) r) < κ)
    {s : (signature F).SortType} (e : (V).Carrier s) (he : e ∈ Submodel.image j s)
    (hA : Cardinal.mk (Σ t, LiftedSubsetNames V (A(e)) t) < κ)
    (R : IndexedGlobalType W (Sum.inl ∘ sorts))
    (hinv : ∀ n indices, IsInvariantOver (liftedSubsetParameter V (A(e))) (R.finiteType n indices))
    (v : Tuple)
    (hv : ∀ n indices, parameterRestriction param P (fun _ x => x) ((Q(R)).finiteType n indices) =
      realizedType P param (fun k => v (indices k))) :
    let C := S(v)
    Countable (Σ r, names(C) r) ∧ (realBallParameters C).Countable ∧
      (∀ r, C r ⊆ B r ∩ A(e) (.inl r)) ∧
      ∀ g : Aut, g • Q(R) = Q(R) ↔ g.Fixes C := by
  intro C
  obtain ⟨hsub, hfix⟩ := representative_stabilizer hp sorts hK hU hfull hsat hhom hκ j hB e he R hinv v hv
  obtain ⟨hcount, hreal⟩ := countable_indexed_slices hp sorts B v
  have halg := Submodel.algebraic_of_fixed sorts hsat hhom hκ e hA R hinv C
    (fun g hg => (hfix g).mp ((indexedGlobalType_fixed_iff_formulaValues hp sorts (Q(R)) g).mpr hg))
  exact ⟨hcount, hreal, fun r x hx => ⟨hsub r hx, halg r hx⟩, hfix⟩

end
end NakanoLattices.MetricImaginaries
