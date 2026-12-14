import NakanoLattices.CanonicalBases.RealSliceBases
import ConditionalKernelsNondividing.CountableImaginaryFamily
import ConditionalKernelsNondividing.ElementaryModelClosures
import ConditionalKernelsNondividing.IndexedRealRestriction
import ConditionalKernelsNondividing.IndexedTypeAutomorphisms

/-! Canonical bases of indexed tuples from their finite nondividing extensions. -/

namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing ContinuousLogic ContinuousLogic.CompleteTypeSpace
  ContinuousLogic.CountableDefinableMetricQuotientFamily
  GurarijBanachLattice MeasureTheory Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

universe u w z

variable {C : Type u} [CompleteBooleanAlgebra C]
  {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ j, f j)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ j, f j) (fun _ => isLUB_iSup)}
  {L : LanguageParameters} (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)
  {I : Type z} (sorts : I → BallRadius)

local notation "X" => BooleanNakanoSpace μ p
local notation "M" => originalBallStructure (m := μ) L hp
local notation "P" => (M).toPrestructure
local notation "Aut" => Isomorphism P P
local notation "Family" => (∀ r, Set (ClosedBall X r))
local notation "Names[" A "]" => LiftedSubsetNames M A
local notation "param[" A "]" => liftedSubsetParameter M A
local notation "tp[" A "](" v ")" => CompleteTypeSpace.realizedType P (param[A]) v
local notation "restrict[" A "]" => parameterRestriction (param[A]) P (fun _ x => x)
local notation "Global" => IndexedGlobalType P sorts
local notation "Tuple" => (∀ i, ClosedBall X (sorts i))
local notation "Θ" => cutModular (m := μ) (p := p)
local notation "bound" => cutModular_toReal_le_modularBound (m := μ) L hp
local notation "diffBound" => abs_cutModular_toReal_sub_le_on_ball (m := μ) L hp
local notation "J[" g "]" => latticeIsometryOfModularBallEmbedding Θ Θ bound bound diffBound diffBound
  (g : Aut).toEmbedding
local notation "F" => CountableImaginaryFamily.family P
local notation "δ" => CountableImaginaryFamily.distances P
local notation "approx" => CountableImaginaryFamily.approximates P
local notation "hδ" => CountableImaginaryFamily.isPseudometric P
local notation "Imag" => CountableImaginaryFamily.expansion P

/-- The union of the full term slice families of the finite selections. -/
def indexedFullTermSliceParameters (A : Family) (v : Tuple) (r : BallRadius) : Set (ClosedBall X r) :=
  {x | ∃ (n : ℕ) (indices : Fin n → I), x ∈ fullTermSliceParameters hp A (fun i => v (indices i)) r}

/-- Each finite selection extends its original type and is nondividing on
every small restriction. Coherence is part of `IndexedGlobalType`. -/
def IsIndexedGlobalNondividingExtension (A : Family) (κ : Cardinal.{u}) (v : Tuple) (q : Global) : Prop :=
  ∀ n indices, restrict[A] (q.finiteType n indices) = tp[A](fun i => v (indices i)) ∧
    HasNondividingRestrictions hp A κ (q.finiteType n indices)

variable {K : CompactNakanoRange} (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
  (hM : (atomlessCompactRangeTheory L K).Models (originalBallStructure (m := μ) L hp).toPrestructure)
  (hfull : (booleanScalarEvaluation (fun f : ℕ → C => ⨆ j, f j) (fun _ => isLUB_iSup)
    p.scalar).value K.values K.compact.measurableSet = ⊤)
  {κ : Cardinal.{u}} (hsat : IsSaturated (originalBallStructure (m := μ) L hp).toPrestructure κ)
  (hκ : Cardinal.aleph0 < κ) (hhom : IsStronglyHomogeneous (originalBallStructure (m := μ) L hp) κ)
  {A : ∀ r, Set (ClosedBall (BooleanNakanoSpace μ p) r)}
  (hA : Cardinal.mk (Σ r, LiftedSubsetNames (originalBallStructure (m := μ) L hp) A r) < κ)

include hK hM hfull hsat hκ hhom hA

theorem indexedFullTermSliceParameters_subset_definableClosure (v : Tuple) :
    ∀ r, indexedFullTermSliceParameters hp sorts A v r ⊆ definableClosure M A r := by
  rintro r x ⟨n, indices, hx⟩
  exact fullTermSliceParameters_subset_definableClosure hp hK hM hfull hsat hκ hhom hA
    (fun i : Fin n => v (indices i)) r hx

set_option maxHeartbeats 1150000 in
/-- The unique finite global nondividing extensions assemble to one coherent
indexed global extension. Restricting along any finite selection preserves
nondividing, so finite uniqueness gives exactly the required coherence. -/
theorem existsUnique_indexedGlobalNondividingExtension (v : Tuple) :
    ∃! q : Global, IsIndexedGlobalNondividingExtension hp sorts A κ v q := by
  have hexists (n : ℕ) (indices : Fin n → I) :=
    existsUnique_globalNondividingExtension hp hK hM hfull hsat hκ hhom hA (tp[A](fun i => v (indices i)))
  let f (n : ℕ) (indices : Fin n → I) := (hexists n indices).exists.choose
  have hf (n : ℕ) (indices : Fin n → I) :
      restrict[A] (f n indices) = tp[A](fun i => v (indices i)) ∧
      HasNondividingRestrictions hp A κ (f n indices) := (hexists n indices).exists.choose_spec
  let q : Global := {
    finiteType := f
    coherent := by
      intro m n indices select
      let ren : Context.Renaming (L := nakanoSignature L) (sorts ∘ indices ∘ select) (sorts ∘ indices) :=
        indexedRenaming (L := nakanoSignature L) sorts indices select
      apply (hexists m (indices ∘ select)).unique _ (hf m (indices ∘ select))
      constructor
      · refine (parameterRestriction_variableRestriction (param[A]) ren (f n indices)).trans ?_
        exact (congrArg (variableRestriction ren P (param[A])) (hf n indices).1).trans
          (variableRestriction_realizedType ren P (param[A]) (fun i => v (indices i)))
      · intro B hAB hB
        have he := parameterRestriction_variableRestriction (param[B]) ren (f n indices)
        exact (congrArg (DoesNotDivideOverInExtensions (param[A])) he).mpr
          (((hf n indices).2 B hAB hB).variableRestriction ren) }
  refine ⟨q, hf, ?_⟩
  intro q' hq'
  apply IndexedGlobalType.ext («M» := P) sorts
  intro n indices
  exact (hexists n indices).unique (hq' n indices) (hf n indices)

omit hK hM hfull hsat hκ hhom hA in
/-- The two overlapping pairs in the three-coordinate example are both
restrictions of the type on the three indicated variables. -/
theorem indexedGlobalType_threeCoordinateRestrictions (q : Global) (indices : Fin 3 → I) :
    let select₁ : Fin 2 → Fin 3 := ![0, 1]
    let select₂ : Fin 2 → Fin 3 := ![1, 2]
    variableRestriction (indexedRenaming (L := nakanoSignature L) sorts indices select₁) P
        (fun _ x => x) (q.finiteType 3 indices) = q.finiteType 2 (indices ∘ select₁) ∧
    variableRestriction (indexedRenaming (L := nakanoSignature L) sorts indices select₂) P
        (fun _ x => x) (q.finiteType 3 indices) = q.finiteType 2 (indices ∘ select₂) :=
  ⟨q.coherent indices ![0, 1], q.coherent indices ![1, 2]⟩

omit hK hM hfull hsat hκ hhom hA in
/-- A single tuple in an elementary extension realizes all the finite
restrictions, so their formula conditions are jointly consistent. -/
theorem indexedGlobalType_exists_simultaneousRealization (q : Global) :
    ∃ N : Structure.{0, 0, 0, max u z} (nakanoSignature L),
      ∃ j : ElementaryEmbedding P N.toPrestructure,
      ∃ v : ∀ i, N.Carrier (sorts i),
        ∀ n indices, typeOfElementaryExtension (parameter := fun _ x => x) j
          (fun i => v (indices i)) = q.finiteType n indices :=
  q.exists_elementaryRealization

set_option maxHeartbeats 1100000 in
/-- Fixing every finite slice family is exactly fixing the indexed extension. -/
theorem indexedGlobalNondividingExtension_fixed_iff_fixesFullTermSlices
    (hD : Cardinal.mk (Σ r, Names[definableClosure M A] r) < κ)
    (v : Tuple) (q : Global) (hq : IsIndexedGlobalNondividingExtension hp sorts A κ v q) (g : Aut) :
    g • q = q ↔ g.Fixes (indexedFullTermSliceParameters hp sorts A v) := by
  have hfinite (n : ℕ) (indices : Fin n → I) : g • q.finiteType n indices = q.finiteType n indices ↔
      g.Fixes (fullTermSliceParameters hp A (fun i => v (indices i))) := by
    let w (i : Fin n) := v (indices i)
    let T := fullTermSliceParameters hp A w
    have hcanon := (realCanonicalBases_fullTerm_and_rationalLinear
      hp hK hM hfull hsat hκ hhom hA hD w (q.finiteType n indices) (hq n indices).1 (hq n indices).2).1
    have hcanon' : IsRealCanonicalBase hp (q.finiteType n indices) (realBallParameters T) := by
      simpa only [T, fullTermSliceParameters, realBallParameters_ballParametersOfVectors] using hcanon
    exact (isRealCanonicalBase_realBallParameters_iff hp (q.finiteType n indices) T).mp hcanon' g
  constructor
  · intro hg r x hx
    obtain ⟨n, indices, hx⟩ := hx
    exact ((hfinite n indices).mp (congrArg (fun s : Global => s.finiteType n indices) hg)) r x hx
  · intro hg
    apply IndexedGlobalType.ext («M» := P) sorts
    intro n indices
    exact (hfinite n indices).mpr (fun r x hx => hg r x ⟨n, indices, hx⟩)

theorem indexedGlobalNondividingExtension_fixed_iff_fixesRealSliceVectors
    (hD : Cardinal.mk (Σ r, Names[definableClosure M A] r) < κ)
    (v : Tuple) (q : Global) (hq : IsIndexedGlobalNondividingExtension hp sorts A κ v q) (g : Aut) :
    g • q = q ↔ ∀ x ∈ realBallParameters (indexedFullTermSliceParameters hp sorts A v), J[g] x = x :=
  (indexedGlobalNondividingExtension_fixed_iff_fixesFullTermSlices
    hp sorts hK hM hfull hsat hκ hhom hA hD v q hq g).trans
    (fixes_iff_fixes_realBallParameters («Θ» := Θ) (hbound := bound) (hdiff := diffBound) g _)

set_option maxHeartbeats 1100000 in
omit hA in
/-- Lemma 10.10 on the original Boolean lattice. The finite term slices lie
in the small elementary model and give the stabilizer of the unique extension. -/
theorem existsUnique_smallModel_indexedGlobalExtension_with_fullTermSlices
    {N : Structure.{0, 0, 0, w} (nakanoSignature L)}
    [∀ r, CompleteSpace (N.Carrier r)] (j : ElementaryEmbedding N.toPrestructure P)
    (hB : Cardinal.mk (Σ r, Names[elementaryModelBase j] r) < κ) (v : Tuple) :
    let B := elementaryModelBase j
    let S := indexedFullTermSliceParameters hp sorts B v
    (∀ r, S r ⊆ B r) ∧
      ∃! q : Global, IsIndexedGlobalNondividingExtension hp sorts B κ v q ∧
        ∀ g : Aut, g • q = q ↔ g.Fixes S := by
  intro B S
  have hd : definableClosure M B = B := definableClosure_elementaryModelBase j
  have hD : Cardinal.mk (Σ r, Names[definableClosure M B] r) < κ := hd.symm ▸ hB
  have hsub := indexedFullTermSliceParameters_subset_definableClosure hp sorts hK hM hfull hsat hκ hhom hB v
  obtain ⟨q, hq, huniq⟩ := existsUnique_indexedGlobalNondividingExtension hp sorts hK hM hfull hsat hκ hhom hB v
  refine ⟨hd ▸ hsub, q, ⟨hq, ?_⟩, ?_⟩
  · exact indexedGlobalNondividingExtension_fixed_iff_fixesFullTermSlices hp sorts hK hM hfull hsat hκ hhom hB hD v q hq
  · intro q' hq'
    exact huniq q' hq'.1

omit hK hM hfull hsat hκ hhom hA in
/-- Fixing a coherent indexed global type is equivalent to preserving the
formula values of every finite restriction. -/
theorem indexedGlobalType_fixed_iff_formulaValues (q : Global) (g : Aut) :
    g • q = q ↔ ∀ n indices (φ : ParameterizedFormula (nakanoSignature L) (P).Carrier (sorts ∘ indices)),
      (q.finiteType n indices).1 (φ.reindexParameters (fun r x => g r x)) = (q.finiteType n indices).1 φ := by
  constructor
  · intro h n indices
    exact (globalType_fixed_iff_formulaValues hp (q.finiteType n indices) g).mp
      (congrArg (fun w : Global => w.finiteType n indices) h)
  · intro h
    apply IndexedGlobalType.ext («M» := P) sorts
    intro n indices
    exact (globalType_fixed_iff_formulaValues hp (q.finiteType n indices) g).mpr (h n indices)

omit hK hM hfull hsat hκ hhom hA in
/-- Every indexed global real type has a unique interpretation over all
completed metric imaginaries. -/
theorem indexedGlobalType_existsUnique_imaginaryExtension (q : Global) :
    ∃! Q : IndexedGlobalType Imag (Sum.inl ∘ sorts), restrictRealIndexedType F δ approx hδ Q = q := by
  refine ⟨interpretIndexedType F δ approx hδ q, restrictRealIndexedType_interpretIndexedType F δ approx hδ q, ?_⟩
  intro Q hQ
  exact (interpretIndexedType_restrictRealIndexedType F δ approx hδ Q).symm.trans
    (congrArg (interpretIndexedType F δ approx hδ) hQ)

set_option maxHeartbeats 1100000 in
/-- The fixed-point test for the small tuple is unchanged after interpreting
its real variables over the completed metric imaginaries. -/
theorem indexedImaginaryExtension_fixed_iff_fixesFullTermSlices
    (hD : Cardinal.mk (Σ r, Names[definableClosure M A] r) < κ)
    (v : Tuple) (q : Global) (hq : IsIndexedGlobalNondividingExtension hp sorts A κ v q)
    (τ : Isomorphism Imag Imag) :
    (∀ n indices (φ : ParameterizedFormula (signature F) (Imag).Carrier ((Sum.inl ∘ sorts) ∘ indices)),
      ((interpretIndexedType F δ approx hδ q).finiteType n indices).1 (φ.reindexParameters (fun r x => τ r x)) =
        ((interpretIndexedType F δ approx hδ q).finiteType n indices).1 φ) ↔
      τ.Fixes (realBase F δ approx (indexedFullTermSliceParameters hp sorts A v)) := by
  apply interpretIndexedType_stabilizer_iff F δ approx hδ q _ _ τ
  intro g
  exact (indexedGlobalType_fixed_iff_formulaValues hp sorts q g).symm.trans
    (indexedGlobalNondividingExtension_fixed_iff_fixesFullTermSlices hp sorts hK hM hfull hsat hκ hhom hA hD v q hq g)

set_option maxHeartbeats 1000000 in
omit hK hM hfull hsat hκ hhom hA in
/-- A real automorphism fixes the indexed global type exactly when its lift
fixes the values of all formulas with imaginary parameters. -/
theorem indexedGlobalType_fixed_iff_lift_preservesImaginaryValues (q : Global) (g : Aut) :
    g • q = q ↔
      ∀ n indices (φ : ParameterizedFormula (signature F) (Imag).Carrier ((Sum.inl ∘ sorts) ∘ indices)),
        ((interpretIndexedType F δ approx hδ q).finiteType n indices).1
          (φ.reindexParameters (fun r x => CountableImaginaryFamily.mapAutomorphism P g r x)) =
            ((interpretIndexedType F δ approx hδ q).finiteType n indices).1 φ := by
  let τ := CountableImaginaryFamily.mapAutomorphism P g
  have hres : restrictAutomorphism F δ approx τ = g := by
    apply Isomorphism.ext
    intro r x
    exact (mapAutomorphism_isCodeLift F δ approx hδ g).1 r x
  have he := interpretIndexedType_fixed_iff F δ approx hδ q τ
  rw [hres] at he
  have hr := (q.pullback_eq_iff_formulas g).trans
    (indexedGlobalType_fixed_iff_formulaValues hp sorts q g).symm
  exact (he.trans hr).symm.trans ((interpretIndexedType F δ approx hδ q).pullback_eq_iff_formulas τ)

end
end NakanoLattices.BooleanNakanoSpace
