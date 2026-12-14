import NakanoLattices.CanonicalBases.RealSliceBases
import ConditionalKernelsNondividing.ElementaryModelClosures

/-! The least definably closed real base for nondividing. -/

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
local notation "Aut" => Isomorphism P P
local notation "Family" => (∀ r, Set (ClosedBall X r))
local notation "Names[" A "]" => LiftedSubsetNames M A
local notation "param[" A "]" => liftedSubsetParameter M A
local notation "tp[" A "](" v ")" => CompleteTypeSpace.realizedType P (param[A]) v
local notation "Θ" => cutModular (m := μ) (p := p)
local notation "bound" => cutModular_toReal_le_modularBound (m := μ) L hp
local notation "diffBound" => abs_cutModular_toReal_sub_le_on_ball (m := μ) L hp
local notation "dcl[" A "]" => realDefinableClosure («Θ» := Θ) (hbound := bound) (hdiff := diffBound) A
local notation "Global" => OverModel P Γ
local notation "restrict[" A "]" => parameterRestriction (domain := Γ) (param[A]) P (fun _ x => x)
local notation "proj[" A "]" => eventProjection (parameterSupport (realBallParameters A))
local notation "Empty" => ballParametersOfVectors (∅ : Set X)
local notation "Levels" => {t : ℚ // 0 < (t : ℝ) ∧ (t : ℝ) < 1}

variable {K : CompactNakanoRange} (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
  (hM : (atomlessCompactRangeTheory L K).Models (originalBallStructure (m := μ) L hp).toPrestructure)
  (hfull : (booleanScalarEvaluation (fun f : ℕ → C => ⨆ j, f j) (fun _ => isLUB_iSup)
    p.scalar).value K.values K.compact.measurableSet = ⊤)
  {κ : Cardinal.{u}} (hsat : IsSaturated (originalBallStructure (m := μ) L hp).toPrestructure κ)
  (hκ : Cardinal.aleph0 < κ) (hhom : IsStronglyHomogeneous (originalBallStructure (m := μ) L hp) κ)
  {A : ∀ r, Set (ClosedBall (BooleanNakanoSpace μ p) r)}
  (hA : Cardinal.mk (Σ r, LiftedSubsetNames (originalBallStructure (m := μ) L hp) A r) < κ)

include hK hM hfull hsat hκ hhom hA

omit hK hM hfull hA in
/-- Real definable vectors can be named in all their balls without enlarging
the sorted definable closure. -/
theorem ballParametersOfVectors_realDefinableClosure_eq {T : Family}
    (hT : Cardinal.mk (Σ r, Names[T] r) < κ) :
    ballParametersOfVectors dcl[T] = definableClosure M T := by
  funext r
  ext x
  exact ⟨mem_ball_definableClosure_of_mem_realDefinableClosure hp hsat hκ hhom hT x,
    fun hx => ⟨⟨r, ⟨x, hx⟩⟩, rfl⟩⟩

set_option maxHeartbeats 1100000 in
/-- Corollary 10.8 with ball names. The smaller base is nondividing
exactly when its definable closure contains the full term slice family. -/
theorem realizedType_doesNotDivide_iff_fullTermSliceClosure_subset
    (hD : Cardinal.mk (Σ r, Names[definableClosure M A] r) < κ) {T : Family}
    (hTD : ∀ r, T r ⊆ definableClosure M A r) (v : (P).Assignment Γ) :
    DoesNotDivideOverInExtensions (param[T]) (tp[definableClosure M A](v)) ↔
      ∀ r, definableClosure M (fullTermSliceParameters hp A v) r ⊆ definableClosure M T r := by
  let D := definableClosure M A
  let S := fullTermSliceParameters hp A v
  have hT : Cardinal.mk (Σ r, Names[T] r) < κ :=
    (cardinal_liftedSubsetNames_mono hTD).trans_lt hD
  have hcrit := realizedType_doesNotDivide_iff_latticeTermSlices hp hK hM hfull hsat hκ hhom hTD hT hD v
  refine (hcrit.1.trans hcrit.2).trans ⟨?_, ?_⟩
  · intro h
    apply definableClosure_mono_of_subset_definableClosure M
    rintro r x ⟨⟨⟨s, τ⟩, t⟩, hx⟩
    apply mem_ball_definableClosure_of_mem_realDefinableClosure hp hsat hκ hhom hT x
    have he := conditionalSlice_realDefinableClosure hp A hK hM hfull hsat hhom hκ hA
      (τ.realize P v).1 (t.1 : ℝ) t.2.1 t.2.2
    exact (he.trans hx) ▸ h τ t
  · intro h r τ t
    let f := fullTermSlice hp A v (⟨r, τ⟩, t)
    obtain ⟨s, hs⟩ := exists_ballRadius_ge ‖f‖
    let x : ClosedBall X s := ⟨f, hs⟩
    have hx : x ∈ S s := ⟨(⟨r, τ⟩, t), rfl⟩
    have hd : f ∈ dcl[T] := ⟨⟨s, ⟨x, h s (subset_definableClosure M S s hx)⟩⟩, rfl⟩
    have he := conditionalSlice_realDefinableClosure hp A hK hM hfull hsat hhom hκ hA
      (τ.realize P v).1 (t.1 : ℝ) t.2.1 t.2.2
    exact he.symm ▸ hd

set_option maxHeartbeats 1000000 in
/-- Corollary 10.8 for a set of real vectors, including all its ball names. -/
theorem realizedType_doesNotDivide_over_realSet_iff_sliceClosure_subset
    (hD : Cardinal.mk (Σ r, Names[definableClosure M A] r) < κ)
    (V : Set (BooleanNakanoSpace μ p)) (hV : V ⊆ dcl[A]) (v : (P).Assignment Γ) :
    DoesNotDivideOverInExtensions (param[ballParametersOfVectors V]) (tp[definableClosure M A](v)) ↔
      dcl[fullTermSliceParameters hp A v] ⊆ dcl[ballParametersOfVectors V] := by
  let T := ballParametersOfVectors V
  have hTD (r : BallRadius) : T r ⊆ definableClosure M A r := fun x hx =>
    mem_ball_definableClosure_of_mem_realDefinableClosure hp hsat hκ hhom hA x (hV hx)
  have hT : Cardinal.mk (Σ r, Names[T] r) < κ :=
    (cardinal_liftedSubsetNames_mono hTD).trans_lt hD
  refine (realizedType_doesNotDivide_iff_fullTermSliceClosure_subset hp hK hM hfull hsat hκ hhom
    hA hD hTD v).trans ⟨?_, ?_⟩
  · rintro h _ ⟨⟨r, x⟩, rfl⟩
    exact ⟨⟨r, ⟨x.1, h r x.2⟩⟩, rfl⟩
  · intro h r x hx
    exact mem_ball_definableClosure_of_mem_realDefinableClosure hp hsat hκ hhom hT x
      (h ⟨⟨r, ⟨x, hx⟩⟩, rfl⟩)

set_option maxHeartbeats 1100000 in
/-- The closure of the full slice family is the smallest definably closed
real subset of the original closed base over which the tuple does not divide. -/
theorem isLeast_realDefinablyClosed_nondividingBase
    (hD : Cardinal.mk (Σ r, Names[definableClosure M A] r) < κ) (v : (P).Assignment Γ) :
    IsLeast {V : Set (BooleanNakanoSpace μ p) | V ⊆ dcl[A] ∧ dcl[ballParametersOfVectors V] = V ∧
      DoesNotDivideOverInExtensions (param[ballParametersOfVectors V]) (tp[definableClosure M A](v))}
      dcl[fullTermSliceParameters hp A v] := by
  let S := fullTermSliceParameters hp A v
  let V := dcl[S]
  have hS : Cardinal.mk (Σ r, Names[S] r) < κ :=
    (Cardinal.mk_le_aleph0_iff.mpr (countable_fullTermSliceNames hp A v)).trans_lt hκ
  have hSD := fullTermSliceParameters_subset_definableClosure hp hK hM hfull hsat hκ hhom hA v
  have hVD : V ⊆ dcl[A] := by
    rintro _ ⟨⟨r, x⟩, rfl⟩
    exact ⟨⟨r, ⟨x.1, definableClosure_mono_of_subset_definableClosure M hSD r x.2⟩⟩, rfl⟩
  have hclosed : dcl[ballParametersOfVectors V] = V := by
    rw [ballParametersOfVectors_realDefinableClosure_eq hp hsat hκ hhom hS]
    exact congrArg realBallParameters (funext (definableClosure_idempotent M S))
  have hnd := (realizedType_doesNotDivide_over_realSet_iff_sliceClosure_subset
    hp hK hM hfull hsat hκ hhom hA hD V hVD v).mpr hclosed.ge
  refine ⟨⟨hVD, hclosed, hnd⟩, ?_⟩
  rintro T ⟨hTD, hT, hndT⟩
  exact ((realizedType_doesNotDivide_over_realSet_iff_sliceClosure_subset
    hp hK hM hfull hsat hκ hhom hA hD T hTD v).mp hndT).trans hT.le

omit hK hM hfull hsat hκ hhom hA in
private theorem eventProjection_bot_eq_zero (f : X) : eventProjection (⊥ : C) f = 0 :=
  eventProjection_eq_zero_iff.mpr (bot_inf_eq _)

omit hK hM hfull hsat hκ hhom hA in
private theorem parameterSupport_empty_eq_bot : parameterSupport (∅ : Set X) = (⊥ : C) :=
  iSup_eq_bot.mpr (fun x => x.2.elim)

set_option maxHeartbeats 850000 in
omit hK hM hfull hsat hκ hhom hA in
/-- A zero projected tuple gives zero for every parameter-free term slice. -/
theorem fullTermSlice_eq_zero_of_zero_projection (v : (P).Assignment Γ)
    (hv : ∀ i, proj[A] (v i).1 = 0)
    (i : (Σ r : BallRadius, Term (nakanoSignature L) Γ r) × Levels) : fullTermSlice hp A v i = 0 := by
  obtain ⟨⟨r, τ⟩, t⟩ := i
  have hargs : (fun j => projectBall (parameterSupport (realBallParameters A)) (v j)) =
      fun j => projectBall (⊥ : C) (v j) := by
    funext j
    exact Subtype.ext ((hv j).trans (eventProjection_bot_eq_zero (v j).1).symm)
  have hz : proj[A] (τ.realize P v).1 = 0 := calc
    _ = (τ.realize P (fun j => projectBall (parameterSupport (realBallParameters A)) (v j))).1 :=
      eventProjection_realize hp τ _ v
    _ = (τ.realize P (fun j => projectBall (⊥ : C) (v j))).1 :=
      congrArg (fun w => (τ.realize P w).1) hargs
    _ = eventProjection (⊥ : C) (τ.realize P v).1 := (eventProjection_realize hp τ _ v).symm
    _ = 0 := eventProjection_bot_eq_zero _
  exact conditionalSlice_zero_projection (realBallParameters A) _ hz (t.1 : ℝ) t.2.1 t.2.2

omit hK hM hfull hsat hhom hA in
private theorem emptyRealSliceBase_small : Cardinal.mk (Σ r, Names[Empty] r) < κ :=
  (Cardinal.mk_le_aleph0_iff.mpr (countable_liftedNames_ballParametersOfVectors hp _ Set.countable_empty)).trans_lt hκ

set_option maxHeartbeats 850000 in
omit hfull hA in
/-- The real definable closure of the empty set consists of the zero vector. -/
theorem realDefinableClosure_empty_eq_zero : dcl[Empty] = {(0 : X)} := by
  have hE := emptyRealSliceBase_small (μ := μ) hp hκ
  apply le_antisymm
  · intro x hx
    have hband := realDefinableClosure_subset_parameterBand hp hK hM hsat hκ Empty hhom hE hx
    have hle := mem_eventBand_iff.mp hband
    rw [realBallParameters_ballParametersOfVectors, parameterSupport_empty_eq_bot] at hle
    exact ((eventProjection_eq_self_iff (⊥ : C) x).mpr hle).symm.trans (eventProjection_bot_eq_zero x)
  · rintro _ (rfl : _ = 0)
    exact generated_realBallParameters_subset_realDefinableClosure
      («Θ» := Θ) (hbound := bound) (hdiff := diffBound) hsat hhom hκ.le Empty hE
      (ClosedBanachSublattice.generated (realBallParameters Empty)).toClosedSubmodule.zero_mem

set_option maxHeartbeats 950000 in
omit hfull hA in
/-- For a zero projected tuple the smallest real base is just the zero vector. -/
theorem realDefinableClosure_fullTermSlices_eq_zero_of_zero_projection (v : (P).Assignment Γ)
    (hv : ∀ i, proj[A] (v i).1 = 0) : dcl[fullTermSliceParameters hp A v] = {(0 : X)} := by
  let S := fullTermSliceParameters hp A v
  have hE := emptyRealSliceBase_small (μ := μ) hp hκ
  have hz := realDefinableClosure_empty_eq_zero hp hK hM hsat hκ hhom
  have hc : definableClosure M S = definableClosure M Empty := by
    funext r
    apply le_antisymm
    · apply definableClosure_mono_of_subset_definableClosure M
      rintro s x ⟨i, hx⟩
      apply mem_ball_definableClosure_of_mem_realDefinableClosure hp hsat hκ hhom hE x
      rw [hz, ← hx, fullTermSlice_eq_zero_of_zero_projection hp v hv]
      rfl
    · exact definableClosure_mono M (fun _ _ h => h.elim) r
  exact (congrArg realBallParameters hc).trans hz

set_option maxHeartbeats 950000 in
omit hK hfull hsat in
/-- For tuples disjoint from the parameter band, their type over the base
is equivalent to their joint type over the empty set. -/
theorem sameType_over_base_iff_same_emptyType_of_zero_projections (v w : (P).Assignment Γ)
    (hv : ∀ i, proj[A] (v i).1 = 0) (hw : ∀ i, proj[A] (w i).1 = 0) :
    ParameterizedTuplesHaveSameType P P (param[A]) (param[A]) v w ↔
      ∀ φ : Formula (nakanoSignature L) Γ, φ.realize P v = φ.realize P w := by
  let e := parameterSupport (realBallParameters A)
  have h₀ : (fun i => projectBall e (v i)) = fun i => projectBall e (w i) :=
    funext fun i => Subtype.ext ((hv i).trans (hw i).symm)
  have hres (z : (P).Assignment Γ) (hz : ∀ i, proj[A] (z i).1 = 0) :
      (fun i => projectBall eᶜ (z i)) = z := by
    funext i
    apply Subtype.ext
    have hs := eventProjection_add_compl e (z i).1
    have hzi : eventProjection e (z i).1 = 0 := hz i
    rw [hzi, zero_add] at hs
    exact hs
  have hparts := parameterizedSameType_iff_parameterBandProjections hp A hM hhom hκ.le hA v w
  refine hparts.trans ?_
  change (ParameterizedTuplesHaveSameType P P (param[A]) (param[A])
    (fun i => projectBall e (v i)) (fun i => projectBall e (w i)) ∧
      (∀ φ : Formula (nakanoSignature L) Γ, φ.realize P (fun i => projectBall eᶜ (v i)) =
        φ.realize P (fun i => projectBall eᶜ (w i)))) ↔ _
  rw [h₀, hres v hv, hres w hw]
  exact and_iff_right (fun _ => Iff.rfl)

set_option maxHeartbeats 1100000 in
/-- With zero projected tuple, its global nondividing extension is invariant
over the empty set. -/
theorem globalNondividingExtension_invariantOver_empty_of_zero_projection
    (hD : Cardinal.mk (Σ r, Names[definableClosure M A] r) < κ) (v : (P).Assignment Γ)
    (hv : ∀ i, proj[A] (v i).1 = 0) (q : Global) (hq : restrict[A] q = tp[A](v))
    (hnq : HasNondividingRestrictions hp A κ q) : IsInvariantOver (param[Empty]) q := by
  have hcanon := (realCanonicalBases_fullTerm_and_rationalLinear hp hK hM hfull hsat hκ hhom hA hD v q hq hnq).1
  apply (isInvariantOver_iff_fixedBy_baseAutomorphisms q).mpr
  intro g _
  apply (hcanon g).mpr
  rintro _ ⟨i, rfl⟩
  rw [fullTermSlice_eq_zero_of_zero_projection hp v hv]
  exact (latticeIsometryOfModularBallEmbedding Θ Θ bound bound diffBound diffBound g.toEmbedding).map_zero

set_option maxHeartbeats 1000000 in
omit hA in
/-- Every small restriction of an empty-base invariant global type has its
realized coordinates outside the band of its parameters. -/
theorem projection_eq_zero_of_invariantOver_empty_globalRestriction
    {B : Family} (hB : Cardinal.mk (Σ r, Names[B] r) < κ)
    (q : Global) (hInv : IsInvariantOver (param[Empty]) q) (w : (P).Assignment Γ)
    (hw : restrict[B] q = tp[B](w)) : ∀ i, proj[B] (w i).1 = 0 := by
  have hE := emptyRealSliceBase_small (μ := μ) hp hκ
  have hEB : ∀ r, Empty r ⊆ B r := fun _ _ h => h.elim
  have he (i : Fin n) : proj[Empty] (w i).1 = 0 := by
    rw [realBallParameters_ballParametersOfVectors, parameterSupport_empty_eq_bot]
    exact eventProjection_bot_eq_zero _
  have hnd := hInv.restriction_doesNotDivideOverInExtensions hsat hhom hκ hE hB (param[B])
  rw [hw] at hnd
  have hz := (realizedType_doesNotDivide_iff_band_of_zero_projection
    hp hK hM hfull hsat hκ hhom hEB hE hB w he).mp hnd
  exact fun i => (congrArg Subtype.val (hz i)).trans (he i)

end
end NakanoLattices.BooleanNakanoSpace
