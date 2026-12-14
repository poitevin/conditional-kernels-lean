import NakanoLattices.Nondividing.DividingTests
import NakanoLattices.Conditioning.ConditionalLawIndependence
import NakanoLattices.Stability.CompactStability
import ConditionalKernelsNondividing.NondividingDefinableBase
import ConditionalKernelsNondividing.StableExactConditions

/-! Finite-tuple nondividing on the original Boolean measure algebras. -/

namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing ContinuousLogic ContinuousLogic.CompleteTypeSpace
  GurarijBanachLattice MeasureTheory Nakano.ContinuousLogic Set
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
local notation "Family" => (∀ r, Set (ClosedBall X r))
local notation "Names[" A "]" => LiftedSubsetNames M A
local notation "param[" A "]" => liftedSubsetParameter M A
local notation "s[" A "]" => parameterSupport (realBallParameters A)
local notation "proj[" A "](" v ")" => fun i => projectBall (s[A]) (v i)
local notation "σ" => fun x : X => booleanScalarSupport (fun f : ℕ → C => ⨆ n, f n)
  (fun _ => isLUB_iSup) x.scalar
local notation "Θ" => cutModular (m := μ) (p := p)
local notation "bound" => cutModular_toReal_le_modularBound (m := μ) L hp
local notation "diffBound" => abs_cutModular_toReal_sub_le_on_ball (m := μ) L hp
local notation "eval" => booleanScalarEvaluation (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)
local notation "dcl[" A "]" => realDefinableClosure («Θ» := Θ) (hbound := bound) (hdiff := diffBound) A
local notation "TypeEq[" A "](" x "," y ")" => ParameterizedTuplesHaveSameType P P (param[A]) (param[A]) x y
local notation "tpSpace[" A "]" => CompleteTypeSpace P (param[A]) Γ
local notation "Global" => CompleteTypeSpace P (fun _ x => x) Γ
local notation "restrict[" B "]" => parameterRestriction (domain := Γ) (param[B]) P (fun _ x => x)
local notation "tp[" B "](" v ")" => realizedType P (param[B]) v
local notation "Law[" A "," B "," a "](" v ")" =>
  SupportConditionalLawAgreement (realBallParameters A) (realBallParameters B) a
    (fun i => ((proj[A](v)) i).1) (fun i => ((proj[A](v)) i).1)

local instance (e : C) : CompleteBooleanAlgebra (Iic e) := principalIdealCompleteBooleanAlgebra e

set_option maxHeartbeats 1000000 in
/-- Every realization of the extension type still has the prescribed
projections and conditional law. -/
theorem IsBandLawExtension.of_sameType_over_largerBase
    {K : CompactNakanoRange} (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    (hM : (atomlessCompactRangeTheory L K).Models P)
    (hfull : (eval p.scalar).value K.values K.compact.measurableSet = ⊤)
    {κ : Cardinal.{u}} (hsat : IsSaturated P κ) (hκ : Cardinal.aleph0 < κ)
    (hhom : IsStronglyHomogeneous M κ) {A B : Family} (hAB : ∀ r, A r ⊆ B r)
    (hB : Cardinal.mk (Σ r, Names[B] r) < κ)
    {a : X} (ha : 0 ≤ a) (haA : a ∈ ClosedBanachSublattice.generated (realBallParameters A))
    {v w z : (P).Assignment Γ} (hw : IsBandLawExtension hp A B a v w) (h : TypeEq[B](w, z)) :
    IsBandLawExtension hp A B a v z := by
  obtain ⟨g, hfixB, hmap⟩ :=
    (parameterizedSameType_iff_exists_automorphism hhom hκ.le B hB w z).mp h
  have hfixA : g.Fixes A := fun r x hx => hfixB r x (hAB r hx)
  have hmapProj (S : Family) (hfix : g.Fixes S) (i : Fin n) :
      g (Γ i) ((proj[S](w)) i) = (proj[S](z)) i := by
    have himage : (fun r => g r '' S r) = S := by
      funext r
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        rwa [hfix r y hy]
      · intro hx
        exact ⟨x, hx, hfix r x hx⟩
    have hsupport : s[fun r => g r '' S r] = s[S] :=
      congrArg (fun T : Family => s[T]) himage
    have hn := (parameterProjectionBalls_natural hp S g (w i)).1
    rw [hsupport, hmap i] at hn
    exact hn
  have haB : a ∈ ClosedBanachSublattice.generated (realBallParameters B) :=
    ClosedBanachSublattice.generated_minimal _
      ((realBallParameters_mono hAB).trans (ClosedBanachSublattice.subset_generated _)) haA
  have haD : a ∈ dcl[B] :=
    generated_realBallParameters_subset_realDefinableClosure hsat hhom hκ.le B hB haB
  have hprojType : TypeEq[B](proj[A](w), proj[A](z)) :=
    (parameterizedSameType_iff_exists_automorphism hhom hκ.le B hB _ _).mpr ⟨g, hfixB, hmapProj A hfixA⟩
  have hlaw := sameSupportLaw_of_parameterizedSameType hp B hK hM hfull hsat hhom hκ hB
    a ha haD (proj[A](w)) (proj[A](z)) hprojType
  have hAz : TypeEq[A](w, z) := by
    intro φ
    simpa only [ParameterizedFormulaCondition.satisfiedBy_reindexParameters] using
      h (φ.reindexParameters (subsetNameInclusion hAB))
  refine ⟨fun φ => (hw.1 φ).trans (hAz φ), fun i => ?_, ?_⟩
  · exact (hmapProj B hfixB i).symm.trans
      ((congrArg (g (Γ i)) (hw.2.1 i)).trans (hmapProj A hfixA i))
  · exact fun F hF R hR => (hlaw F hF R hR).symm.trans (hw.2.2 F hF R hR)

/-- A global type is nondividing over the smaller base when every small
restriction extending that base is nondividing. -/
def HasNondividingRestrictions (A : Family) (κ : Cardinal.{u}) (q : Global) : Prop :=
  ∀ B : Family, (∀ r, A r ⊆ B r) → Cardinal.mk (Σ r, Names[B] r) < κ →
    DoesNotDivideOverInExtensions (param[A]) (restrict[B] q)

section Criterion

variable {K : CompactNakanoRange} (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
  (hM : (atomlessCompactRangeTheory L K).Models (originalBallStructure (m := μ) L hp).toPrestructure)
  (hfull : (booleanScalarEvaluation (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup) p.scalar).value
    K.values K.compact.measurableSet = ⊤)
  {κ : Cardinal.{u}} (hsat : IsSaturated (originalBallStructure (m := μ) L hp).toPrestructure κ)
  (hκ : Cardinal.aleph0 < κ) (hhom : IsStronglyHomogeneous (originalBallStructure (m := μ) L hp) κ)
  {A B : ∀ r, Set (ClosedBall (BooleanNakanoSpace μ p) r)} (hAB : ∀ r, A r ⊆ B r)
  (hA : Cardinal.mk (Σ r, LiftedSubsetNames (originalBallStructure (m := μ) L hp) A r) < κ)
  (hB : Cardinal.mk (Σ r, LiftedSubsetNames (originalBallStructure (m := μ) L hp) B r) < κ)

include hK hM hfull hsat hκ hhom hAB hA hB

omit hAB hB in
/-- Proposition 9.4 supplies invariant extensions in every finite real
context, as required by the stable stationarity theorem in the real language. -/
theorem originalBallStructure_hasInvariantExtensions : HasInvariantExtensions M A := by
  intro m Δ v
  obtain ⟨_, _, _, _, q, _, hqA, hqinv⟩ :=
    exists_invariant_globalBandLawType hp hK hM hfull hsat hκ hhom A hA v
  exact ⟨q, hqinv, hqA⟩

private theorem nondividing_iff_eq_invariantRestriction
    {q : Global} (hinv : IsInvariantOver (param[A]) q) {t : tpSpace[B]}
    (ht : subsetRestriction hAB t = restrict[A] q) :
    DoesNotDivideOverInExtensions (param[A]) t ↔ t = restrict[B] q := by
  have hqB := hinv.restriction_doesNotDivideOverInExtensions hsat hhom hκ hA hB (param[B])
  have hstat := existsUnique_nondividingExtension_of_hasInvariantExtensions
    hsat hhom hκ hA (originalBallStructure_hasStableFormulas hp hM)
    (originalBallStructure_hasInvariantExtensions hp hK hM hfull hsat hκ hhom hA) hAB hB hinv
  exact ⟨fun hnd => hstat.unique ⟨ht, hnd⟩ ⟨subsetRestriction_restrictGlobal hAB q, hqB⟩,
    fun he => he.symm ▸ hqB⟩

set_option maxHeartbeats 1200000 in
/-- The two conditions in Theorem 9.11 characterize nondividing at a
covering anchor in the closed lattice generated by the smaller base. -/
theorem realizedType_doesNotDivide_iff_bandLaw_of_generatedAnchor
    (v : (P).Assignment Γ) (a : X) (ha : 0 ≤ a)
    (haA : a ∈ ClosedBanachSublattice.generated (realBallParameters A))
    (hcover : ∀ i, σ ((proj[A](v)) i).1 ≤ σ a) :
    DoesNotDivideOverInExtensions (param[A]) (tp[B](v)) ↔
      (∀ i, (proj[B](v)) i = (proj[A](v)) i) ∧ Law[A,B,a](v) := by
  obtain ⟨q, hq⟩ := exists_globalBandLawType hp hK hM hsat hκ hhom A hA a ha haA v hcover
  have hinv := hq.isInvariantOver hp hK hM hfull hsat hκ hhom A hA a ha haA v hcover
  obtain ⟨w, hw⟩ := exists_bandLawExtension hp hK hM hsat hκ A B hAB hB a ha
    (anchorSupport_le_parameterSupport haA) v hcover
  have hqB : restrict[B] q = tp[B](w) := hq B hAB hB w hw
  have hsubset (z : (P).Assignment Γ) : subsetRestriction hAB (tp[B](z)) = tp[A](z) :=
    parameterRestriction_realizedType (subsetNameInclusion hAB) P (param[B]) z
  have hqA : restrict[A] q = tp[A](v) :=
    (subsetRestriction_restrictGlobal hAB q).symm.trans
      ((congrArg (subsetRestriction hAB) hqB).trans
        ((hsubset w).trans (Subtype.ext (realizedCompleteTypeProfile_eq_iff.mpr hw.1).symm)))
  have hstationary := nondividing_iff_eq_invariantRestriction hp hK hM hfull hsat hκ hhom hAB hA hB hinv
    ((hsubset v).trans hqA.symm)
  constructor
  · intro hnd
    have htw : TypeEq[B](w, v) := realizedCompleteTypeProfile_eq_iff.mp
      (congrArg Subtype.val (hqB.symm.trans (hstationary.mp hnd).symm))
    exact (hw.of_sameType_over_largerBase hp hK hM hfull hsat hκ hhom hAB hB ha haA htw).2
  · intro he
    exact hstationary.mpr (hq B hAB hB v ⟨fun _ => Iff.rfl, he⟩).symm

/-- The law condition alone is independent of the covering definable
anchor, even before imposing the equality of projections. -/
theorem supportConditionalLawAgreement_self_iff_changeDefinableAnchor
    (v : (P).Assignment Γ) (a b : X) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haD : a ∈ dcl[A]) (hbD : b ∈ dcl[A])
    (hac : ∀ i, σ ((proj[A](v)) i).1 ≤ σ a) (hbc : ∀ i, σ ((proj[A](v)) i).1 ≤ σ b) :
    Law[A,B,a](v) ↔ Law[A,B,b](v) := by
  let u := fun i => ((proj[A](v)) i).1
  have hₐ (i : Fin n) : u i ∈ principalBand a := (mem_principalBand_iff_support_le a _).mpr (hac i)
  have hᵦ (i : Fin n) : u i ∈ principalBand b := (mem_principalBand_iff_support_le b _).mpr (hbc i)
  have hST := realBallParameters_mono hAB
  exact ⟨supportConditionalLaw_agreement_changeDefinableAnchors a hp A B hK hM hfull hsat hhom hκ
      hA hB hST b ha hb haD hbD u hₐ,
    supportConditionalLaw_agreement_changeDefinableAnchors b hp A B hK hM hfull hsat hhom hκ
      hA hB hST a hb ha hbD haD u hᵦ⟩

/-- Theorem 9.11 at any covering anchor in definable closure. -/
theorem realizedType_doesNotDivide_iff_bandLaw
    (v : (P).Assignment Γ) (a : X) (ha : 0 ≤ a) (haD : a ∈ dcl[A])
    (hcover : ∀ i, σ ((proj[A](v)) i).1 ≤ σ a) :
    DoesNotDivideOverInExtensions (param[A]) (tp[B](v)) ↔
      (∀ i, (proj[B](v)) i = (proj[A](v)) i) ∧ Law[A,B,a](v) := by
  have hs (i : Fin n) : σ ((proj[A](v)) i).1 ≤ s[A] := by
    change σ (eventProjection (s[A]) (v i).1) ≤ s[A]
    dsimp only
    rw [support_eventProjection]
    exact inf_le_left
  obtain ⟨b, hbA, hb, hbcover, _⟩ := exists_parameterCoveringAnchor (realBallParameters A)
    (fun i => ((proj[A](v)) i).1) hs
  have hc (i : Fin n) : σ ((proj[A](v)) i).1 ≤ σ b :=
    (mem_principalBand_iff_support_le b _).mp (hbcover i)
  have hbD : b ∈ dcl[A] :=
    generated_realBallParameters_subset_realDefinableClosure hsat hhom hκ.le A hA hbA
  exact (realizedType_doesNotDivide_iff_bandLaw_of_generatedAnchor
    hp hK hM hfull hsat hκ hhom hAB hA hB v b hb hbA hc).trans
    (and_congr Iff.rfl (supportConditionalLawAgreement_self_iff_changeDefinableAnchor
      hp hK hM hfull hsat hκ hhom hAB hA hB v b a hb ha hbD haD hc hcover))

/-- With a zero smaller-band tuple, the equality of projections is the
entire nondividing criterion. -/
theorem realizedType_doesNotDivide_iff_band_of_zero_projection
    (v : (P).Assignment Γ) (hz : ∀ i, ((proj[A](v)) i).1 = 0) :
    DoesNotDivideOverInExtensions (param[A]) (tp[B](v)) ↔
      ∀ i, (proj[B](v)) i = (proj[A](v)) i := by
  have hcover (i : Fin n) : σ ((proj[A](v)) i).1 ≤ σ (0 : X) := by rw [hz i]
  refine (realizedType_doesNotDivide_iff_bandLaw_of_generatedAnchor
    hp hK hM hfull hsat hκ hhom hAB hA hB v 0 le_rfl
      (ClosedBanachSublattice.generated (realBallParameters A)).toClosedSubmodule.zero_mem hcover).trans ?_
  exact and_iff_left (lawAgreement_zeroAnchor (realBallParameters A) (realBallParameters B) _ _)

/-- Every finite-tuple type over the smaller base has exactly one
nondividing extension to the larger base. -/
theorem existsUnique_nondividingExtension
    (π : tpSpace[A]) : ∃! t : tpSpace[B], subsetRestriction hAB t = π ∧
      DoesNotDivideOverInExtensions (param[A]) t := by
  obtain ⟨v, hv⟩ := realizedType_surjective_of_isSaturated hsat (param[A]) hA π
  obtain ⟨_, _, _, _, q, _, hqA, hinv⟩ :=
    exists_invariant_globalBandLawType hp hK hM hfull hsat hκ hhom A hA v
  have hbase : restrict[A] q = π := hqA.trans hv
  refine ⟨restrict[B] q, ⟨(subsetRestriction_restrictGlobal hAB q).trans hbase,
    hinv.restriction_doesNotDivideOverInExtensions hsat hhom hκ hA hB (param[B])⟩, ?_⟩
  intro t ht
  exact (nondividing_iff_eq_invariantRestriction hp hK hM hfull hsat hκ hhom hAB hA hB
    hinv (ht.1.trans hbase.symm)).mp ht.2

omit hAB hB in
/-- The global band-and-law type is the unique nondividing global
extension. The small restrictions determine its values on all formulas. -/
theorem existsUnique_globalNondividingExtension (π : tpSpace[A]) :
    ∃! q : Global, restrict[A] q = π ∧ HasNondividingRestrictions hp A κ q := by
  obtain ⟨v, hv⟩ := realizedType_surjective_of_isSaturated hsat (param[A]) hA π
  obtain ⟨a, haA, ha, hcover, q, hq, hqA, hinv⟩ :=
    exists_invariant_globalBandLawType hp hK hM hfull hsat hκ hhom A hA v
  have hbase : restrict[A] q = π := hqA.trans hv
  refine ⟨q, ⟨hbase, fun B _ hB =>
    hinv.restriction_doesNotDivideOverInExtensions hsat hhom hκ hA hB (param[B])⟩, ?_⟩
  intro r hr
  apply HasBandLawRestrictions.eq hp hK hM hsat hκ A hA a ha (anchorSupport_le_parameterSupport haA)
    v hcover _ hq
  intro B hAB hB w hw
  have hrA : subsetRestriction hAB (restrict[B] r) = restrict[A] q :=
    (subsetRestriction_restrictGlobal hAB r).trans (hr.1.trans hbase.symm)
  have hrB := (nondividing_iff_eq_invariantRestriction hp hK hM hfull hsat hκ hhom hAB hA hB
    hinv hrA).mp (hr.2 B hAB hB)
  exact hrB.trans (hq B hAB hB w hw)

end Criterion

/-- The difference of nested band projections is the projection onto
the part of the larger event outside the smaller event. -/
theorem eventProjection_sub_of_le {e f : C} (h : e ≤ f) (x : X) :
    eventProjection f x - eventProjection e x = eventProjection (f ⊓ eᶜ) x := by
  have he := eventProjection_comp_eventProjection x e f
  rw [inf_eq_left.mpr h] at he
  have hc := eventProjection_comp_eventProjection x eᶜ f
  rw [inf_comm eᶜ f] at hc
  have hsum := eventProjection_add_compl e (eventProjection f x)
  rw [he, hc] at hsum
  exact sub_eq_iff_eq_add.mpr (by simpa only [add_comm] using hsum.symm)

/-- The band equation says that the tuple vanishes on the region added
by the larger parameter family. -/
theorem parameterBandProjections_eq_iff_zero_on_difference
    {A B : Family} (hAB : ∀ r, A r ⊆ B r) (v : (P).Assignment Γ) :
    (∀ i, (proj[B](v)) i = (proj[A](v)) i) ↔
      ∀ i, eventProjection (s[B] ⊓ s[A]ᶜ) (v i).1 = 0 := by
  have hle : s[A] ≤ s[B] := by
    apply iSup_le
    intro x
    exact support_le_parameterSupport (realBallParameters_mono hAB x.2)
  constructor
  · intro h i
    rw [← eventProjection_sub_of_le hle, show eventProjection (s[B]) (v i).1 =
      eventProjection (s[A]) (v i).1 from congrArg Subtype.val (h i), sub_self]
  · intro h i
    apply Subtype.ext
    exact sub_eq_zero.mp ((eventProjection_sub_of_le hle (v i).1).trans (h i))

/-- Equality of the conditional laws in the criterion is the conditional
independence of the adjoined ratios and the larger parameter algebra. -/
theorem supportConditionalLawAgreement_self_iff_independence
    {S T : Set X} (hST : S ⊆ T) (a : X) {k : ℕ} (u : Fin k → X) :
    SupportConditionalLawAgreement S T a u u ↔
      BooleanConditionalIndependence (conditionalScaleSupportMeasure a) (conditionalScaleSupportMeasure_finite a)
        (supportRatioAlgebra S a) (supportRatioAlgebra_countablyClosed S a)
        (booleanAdjoinTuple (fun i => supportRatio a (u i)) (supportRatioAlgebra S a))
        (supportRatioAlgebra T a) :=
  booleanConditionalLawAgreement_iff_independence (conditionalScaleSupportMeasure a)
    (conditionalScaleSupportMeasure_finite a) (supportRatioAlgebra S a) (supportRatioAlgebra T a)
    (supportRatioAlgebra_countablyClosed S a) (supportRatioAlgebra_countablyClosed T a)
    (fun i => supportRatio a (u i)) (supportRatioAlgebra_mono a hST)

end
end NakanoLattices.BooleanNakanoSpace
