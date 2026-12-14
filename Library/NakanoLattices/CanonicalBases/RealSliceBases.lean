import NakanoLattices.CanonicalBases.SliceFamilies
import ConditionalKernelsNondividing.InvariantTypeConjugacy

/-! Real canonical bases from the stabilizers of global nondividing extensions. -/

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
local notation "Global" => OverModel P Γ
local notation "Names[" A "]" => LiftedSubsetNames M A
local notation "param[" A "]" => liftedSubsetParameter M A
local notation "restrict[" A "]" => parameterRestriction (domain := Γ) (param[A]) P (fun _ x => x)
local notation "tp[" A "](" v ")" => CompleteTypeSpace.realizedType P (param[A]) v
local notation "Θ" => cutModular (m := μ) (p := p)
local notation "bound" => cutModular_toReal_le_modularBound (m := μ) L hp
local notation "diffBound" => abs_cutModular_toReal_sub_le_on_ball (m := μ) L hp
local notation "J[" g "]" => latticeIsometryOfModularBallEmbedding Θ Θ bound bound diffBound diffBound
  (g : Aut).toEmbedding

/-- Definition 10.5 for the given global nondividing extension. -/
def IsRealCanonicalBase (q : Global) (V : Set X) : Prop :=
  ∀ g : Aut, g • q = q ↔ ∀ x ∈ V, J[g] x = x

/-- A global type is fixed exactly when its formula values are preserved
under moving the parameter tuple. -/
theorem globalType_fixed_iff_formulaValues (q : Global) (g : Aut) :
    g • q = q ↔ ∀ φ : ParameterizedFormula (nakanoSignature L) (P).Carrier Γ,
      q.1 (φ.reindexParameters (fun r x => g r x)) = q.1 φ := by
  constructor
  · intro h φ
    have hi : g⁻¹ • q = q := calc
      g⁻¹ • q = g⁻¹ • (g • q) := congrArg (g⁻¹ • ·) h.symm
      _ = q := inv_smul_smul g q
    simpa only [automorphism_smul_apply, inv_inv] using congrArg (fun s : Global => s.1 φ) hi
  · intro h
    have hi : g⁻¹ • q = q := by
      apply CompleteTypeSpace.ext
      intro φ
      simpa only [automorphism_smul_apply, inv_inv] using h φ
    calc
      g • q = g • (g⁻¹ • q) := congrArg (g • ·) hi.symm
      _ = q := smul_inv_smul g q

theorem isRealCanonicalBase_realBallParameters_iff (q : Global) (T : Family) :
    IsRealCanonicalBase hp q (realBallParameters T) ↔ ∀ g : Aut, g • q = q ↔ g.Fixes T := by
  unfold IsRealCanonicalBase
  exact forall_congr' fun g => iff_congr Iff.rfl
    (fixes_iff_fixes_realBallParameters («Θ» := Θ) (hbound := bound) (hdiff := diffBound) g T).symm

private theorem liftedSubsetNames_union_lt (A B : Family) {κ : Cardinal.{u}}
    (hκ : Cardinal.aleph0 ≤ κ) (hA : Cardinal.mk (Σ r, Names[A] r) < κ)
    (hB : Cardinal.mk (Σ r, Names[B] r) < κ) :
    Cardinal.mk (Σ r, Names[fun s => A s ∪ B s] r) < κ := by
  let send : (Σ r, Names[A] r) ⊕ (Σ r, Names[B] r) → (Σ r, Names[fun s => A s ∪ B s] r)
    | .inl x => ⟨x.1, ULift.up ⟨x.2.down.1, Or.inl x.2.down.2⟩⟩
    | .inr x => ⟨x.1, ULift.up ⟨x.2.down.1, Or.inr x.2.down.2⟩⟩
  have hsurj : Function.Surjective send := by
    rintro ⟨r, ⟨⟨x, hx | hx⟩⟩⟩
    · exact ⟨.inl ⟨r, ULift.up ⟨x, hx⟩⟩, rfl⟩
    · exact ⟨.inr ⟨r, ULift.up ⟨x, hx⟩⟩, rfl⟩
  exact (Cardinal.mk_le_of_surjective hsurj).trans_lt (by
    simpa only [Cardinal.mk_sum, Cardinal.lift_id] using Cardinal.add_lt_of_lt hκ hA hB)

set_option maxHeartbeats 700000 in
/-- Transport a realized restriction of a global type along an automorphism. -/
theorem restrictGlobal_automorphism_image (g : Aut) (A : Family) (q : Global)
    (v : (P).Assignment Γ) (hv : restrict[A] q = tp[A](v)) :
    restrict[fun r => g r '' A r] (g • q) =
      tp[fun r => g r '' A r](g.toEmbedding.mapAssignment v) := by
  let B := fun r => g r '' A r
  let pullName (r : BallRadius) (x : Names[B] r) : Names[A] r :=
    ULift.up ⟨Classical.choose x.down.2, (Classical.choose_spec x.down.2).1⟩
  have hname (r : BallRadius) (x : Names[B] r) : g r (param[A] r (pullName r x)) = param[B] r x :=
    (Classical.choose_spec x.down.2).2
  have hnameInv : (fun r x => g⁻¹ r (param[B] r x)) = fun r x => param[A] r (pullName r x) := by
    funext r x
    rw [← hname r x, Isomorphism.inv_apply_apply]
  apply CompleteTypeSpace.ext
  intro φ
  have h := congrFun (congrArg Subtype.val hv) (φ.reindexParameters pullName)
  change q.1 ((φ.reindexParameters pullName).reindexParameters (param[A])) =
    (φ.reindexParameters pullName).value P (param[A]) v at h
  rw [reindexParameters_reindexParameters, ParameterizedFormula.value_reindexParameters] at h
  change (g • q).1 (φ.reindexParameters (param[B])) =
    φ.value P (param[B]) (g.toEmbedding.mapAssignment v)
  rw [automorphism_smul_apply, reindexParameters_reindexParameters, hnameInv]
  exact h.trans (ParameterizedFormula.value_isomorphism g
    (fun r x => param[A] r (pullName r x)) (param[B]) hname φ v)

private theorem invariantOver_automorphism_image (g : Aut) (A : Family) (q : Global)
    (h : IsInvariantOver (param[A]) q) :
    IsInvariantOver (param[fun r => g r '' A r]) (g • q) := by
  apply (isInvariantOver_iff_fixedBy_baseAutomorphisms _).mpr
  intro f hf
  have hfix : (g⁻¹ * f * g).Fixes A := by
    intro r x hx
    simp only [Isomorphism.mul_apply, hf r (g r x) ⟨x, hx, rfl⟩, Isomorphism.inv_apply_apply]
  have he := (isInvariantOver_iff_fixedBy_baseAutomorphisms q).mp h _ hfix
  have hgroup : f * g = g * (g⁻¹ * f * g) := by group
  rw [← mul_smul, hgroup, mul_smul, he]

variable {K : CompactNakanoRange} (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
  (hM : (atomlessCompactRangeTheory L K).Models (originalBallStructure (m := μ) L hp).toPrestructure)
  (hfull : (booleanScalarEvaluation (fun f : ℕ → C => ⨆ j, f j) (fun _ => isLUB_iSup)
    p.scalar).value K.values K.compact.measurableSet = ⊤)
  {κ : Cardinal.{u}} (hsat : IsSaturated (originalBallStructure (m := μ) L hp).toPrestructure κ)
  (hκ : Cardinal.aleph0 < κ) (hhom : IsStronglyHomogeneous (originalBallStructure (m := μ) L hp) κ)
  {A : ∀ r, Set (ClosedBall (BooleanNakanoSpace μ p) r)}
  (hA : Cardinal.mk (Σ r, LiftedSubsetNames (originalBallStructure (m := μ) L hp) A r) < κ)

include hK hM hfull hsat hκ hhom hA

set_option maxHeartbeats 1200000 in
/-- The global nondividing extension is invariant over the original base
and over the rational linear slice family. -/
theorem globalNondividingExtension_invariantOver_rationalLinearSlices
    (hD : Cardinal.mk (Σ r, Names[definableClosure M A] r) < κ)
    (v : (P).Assignment Γ) (q : Global) (hq : restrict[A] q = tp[A](v))
    (hnq : HasNondividingRestrictions hp A κ q) :
    IsInvariantOver (param[A]) q ∧ IsInvariantOver (param[rationalLinearSliceParameters hp A v]) q := by
  let D := definableClosure M A
  let T := rationalLinearSliceParameters hp A v
  have hT : Cardinal.mk (Σ r, Names[T] r) < κ :=
    (Cardinal.mk_le_aleph0_iff.mpr (countable_rationalLinearSliceNames hp A v)).trans_lt hκ
  have hTD : ∀ r, T r ⊆ D r :=
    rationalLinearSliceParameters_subset_definableClosure hp hK hM hfull hsat hκ hhom hA v
  obtain ⟨_, _, _, _, R, _, hRT, hRi⟩ :=
    exists_invariant_globalBandLawType hp hK hM hfull hsat hκ hhom T hT v
  have hnd := realizedType_doesNotDivide_over_rationalLinearSliceParameters hp hK hM hfull hsat hκ hhom hA hD v
  have hu := existsUnique_nondividingExtension hp hK hM hfull hsat hκ hhom hTD hT hD (tp[T](v))
  have hRD : restrict[D] R = tp[D](v) := hu.unique
    ⟨(subsetRestriction_restrictGlobal hTD R).trans hRT,
      hRi.restriction_doesNotDivideOverInExtensions hsat hhom hκ hT hD (param[D])⟩
    ⟨parameterRestriction_realizedType (subsetNameInclusion hTD) P (param[D]) v, hnd⟩
  have hAD : ∀ r, A r ⊆ D r := subset_definableClosure M A
  have hRA : restrict[A] R = tp[A](v) := by
    rw [← subsetRestriction_restrictGlobal hAD R, hRD]
    exact parameterRestriction_realizedType (subsetNameInclusion hAD) P (param[D]) v
  have hRiA : IsInvariantOver (param[A]) R := by
    intro g hg φ
    have hfix : g.Fixes A := fun r x hx => hg r (ULift.up ⟨x, hx⟩)
    exact hRi g (fun r x => g.fixed_of_mem_definableClosure hfix (hTD r x.down.2)) φ
  have hRn : HasNondividingRestrictions hp A κ R := fun B _ hB =>
    hRiA.restriction_doesNotDivideOverInExtensions hsat hhom hκ hA hB (param[B])
  have hRq : R = q := (existsUnique_globalNondividingExtension hp hK hM hfull hsat hκ hhom hA
    (tp[A](v))).unique ⟨hRA, hRn⟩ ⟨hq, hnq⟩
  exact hRq ▸ ⟨hRiA, hRi⟩

set_option maxHeartbeats 1400000 in
/-- An automorphism preserving the global type fixes all rational linear
slices, by comparing one realization over the union of the base and its image. -/
theorem isRealCanonicalBase_rationalLinearSlices
    (hD : Cardinal.mk (Σ r, Names[definableClosure M A] r) < κ)
    (v : (P).Assignment Γ) (q : Global) (hq : restrict[A] q = tp[A](v))
    (hnq : HasNondividingRestrictions hp A κ q) :
    IsRealCanonicalBase hp q (range (rationalLinearSlice hp A v)) := by
  obtain ⟨hinvA, hinvT⟩ := globalNondividingExtension_invariantOver_rationalLinearSlices
    hp hK hM hfull hsat hκ hhom hA hD v q hq hnq
  have hbase : IsRealCanonicalBase hp q (realBallParameters (rationalLinearSliceParameters hp A v)) := by
    apply (isRealCanonicalBase_realBallParameters_iff hp q _).mpr
    intro g
    refine ⟨?_, fun hg => (isInvariantOver_iff_fixedBy_baseAutomorphisms q).mp hinvT g hg⟩
    intro hg
    let A' := fun r => g r '' A r
    let B := fun r => A r ∪ A' r
    have hA' : Cardinal.mk (Σ r, Names[A'] r) < κ := liftedSubsetNames_automorphism_image_small hp g A hA
    have hB : Cardinal.mk (Σ r, Names[B] r) < κ := liftedSubsetNames_union_lt hp A A' hκ.le hA hA'
    have hAB : ∀ r, A r ⊆ B r := fun _ _ h => Or.inl h
    have hA'B : ∀ r, A' r ⊆ B r := fun _ _ h => Or.inr h
    obtain ⟨w, hw⟩ := realizedType_surjective_of_isSaturated hsat (param[B]) hB (restrict[B] q)
    have hndA := hinvA.restriction_doesNotDivideOverInExtensions hsat hhom hκ hA hB (param[B])
    have hInv' := invariantOver_automorphism_image hp g A q hinvA
    rw [hg] at hInv'
    have hndA' := hInv'.restriction_doesNotDivideOverInExtensions hsat hhom hκ hA' hB (param[B])
    rw [← hw] at hndA hndA'
    have hrestrict {D : Family} (hDB : ∀ r, D r ⊆ B r) : restrict[D] q = tp[D](w) := by
      rw [← subsetRestriction_restrictGlobal hDB q, ← hw]
      exact parameterRestriction_realizedType (subsetNameInclusion hDB) P (param[B]) w
    have hq' : restrict[A'] q = tp[A'](g.toEmbedding.mapAssignment v) := by
      have h := restrictGlobal_automorphism_image hp g A q v hq
      rwa [hg] at h
    have htypeA := realizedCompleteTypeProfile_eq_iff.mp
      (congrArg Subtype.val ((hrestrict hAB).symm.trans hq))
    have htypeA' := realizedCompleteTypeProfile_eq_iff.mp
      (congrArg Subtype.val ((hrestrict hA'B).symm.trans hq'))
    have hsameA := (sliceFamilies_eq_of_sameType hp hK hM hfull hsat hκ hhom hA w v htypeA).2
    have hsameA' := (sliceFamilies_eq_of_sameType hp hK hM hfull hsat hκ hhom hA' w
      (g.toEmbedding.mapAssignment v) htypeA').2
    apply (fixes_iff_fixes_realBallParameters («Θ» := Θ) (hbound := bound) (hdiff := diffBound) g _).mpr
    rw [rationalLinearSliceParameters, realBallParameters_ballParametersOfVectors]
    rintro _ ⟨⟨c, t⟩, rfl⟩
    have h₀ : rationalLinearSlice hp B w (c, t) = rationalLinearSlice hp A w (c, t) :=
      rationalLinearSlices_eq_of_realizedType_doesNotDivide hp hK hM hfull hsat hκ hhom hAB hA hB
        w hndA c (t.1 : ℝ) t.2.1 t.2.2
    have h₁ : rationalLinearSlice hp B w (c, t) = rationalLinearSlice hp A' w (c, t) :=
      rationalLinearSlices_eq_of_realizedType_doesNotDivide hp hK hM hfull hsat hκ hhom hA'B hA' hB
        w hndA' c (t.1 : ℝ) t.2.1 t.2.2
    exact (rationalLinearSlice_map_automorphism hp hK hM hfull hsat hκ hhom hA g v (c, t)).trans
      ((congrFun hsameA' (c, t)).symm.trans (h₁.symm.trans (h₀.trans (congrFun hsameA (c, t)))))
  simpa only [rationalLinearSliceParameters, realBallParameters_ballParametersOfVectors] using hbase

set_option maxHeartbeats 1000000 in
/-- The full lattice-term family and its rational linear subfamily are
real canonical bases with identical definable closures. -/
theorem realCanonicalBases_fullTerm_and_rationalLinear
    (hD : Cardinal.mk (Σ r, Names[definableClosure M A] r) < κ)
    (v : (P).Assignment Γ) (q : Global) (hq : restrict[A] q = tp[A](v))
    (hnq : HasNondividingRestrictions hp A κ q) :
    IsRealCanonicalBase hp q (range (fullTermSlice hp A v)) ∧
      IsRealCanonicalBase hp q (range (rationalLinearSlice hp A v)) ∧
      definableClosure M (fullTermSliceParameters hp A v) =
        definableClosure M (rationalLinearSliceParameters hp A v) := by
  have hlinear := isRealCanonicalBase_rationalLinearSlices hp hK hM hfull hsat hκ hhom hA hD v q hq hnq
  have hclosure := definableClosure_fullTermSliceParameters_eq_rationalLinear
    hp hK hM hfull hsat hκ hhom hA hD v
  refine ⟨?_, hlinear, hclosure⟩
  have hlin : IsRealCanonicalBase hp q (realBallParameters (rationalLinearSliceParameters hp A v)) := by
    simpa only [rationalLinearSliceParameters, realBallParameters_ballParametersOfVectors] using hlinear
  have hfull : IsRealCanonicalBase hp q (realBallParameters (fullTermSliceParameters hp A v)) := by
    apply (isRealCanonicalBase_realBallParameters_iff hp q _).mpr
    intro g
    refine ((isRealCanonicalBase_realBallParameters_iff hp q _).mp hlin g).trans ⟨?_, ?_⟩
    · intro hg r x hx
      have hd := subset_definableClosure M (fullTermSliceParameters hp A v) r hx
      rw [hclosure] at hd
      exact g.fixed_of_mem_definableClosure hg hd
    · intro hg r x hx
      exact hg r x (rationalLinearSliceParameters_subset_fullTerm hp A v r hx)
  simpa only [fullTermSliceParameters, realBallParameters_ballParametersOfVectors] using hfull

set_option maxHeartbeats 1000000 in
/-- For a single vector the identity slices form a real canonical base. -/
theorem isRealCanonicalBase_identitySlices
    (hD : Cardinal.mk (Σ r, Names[definableClosure M A] r) < κ)
    {Δ : Context (nakanoSignature L) 1} (v : (P).Assignment Δ)
    (q : OverModel P Δ)
    (hq : parameterRestriction (param[A]) P (fun _ x => x) q = tp[A](v))
    (hnq : HasNondividingRestrictions hp A κ q) :
    IsRealCanonicalBase hp q (realBallParameters (identitySliceParameters A (v 0).1)) := by
  have hlinear := isRealCanonicalBase_rationalLinearSlices hp hK hM hfull hsat hκ hhom hA hD v q hq hnq
  have hclosure := definableClosure_rationalLinearSliceParameters_eq_identity
    hp hK hM hfull hsat hκ hhom hA hD v
  have hlin : IsRealCanonicalBase hp q (realBallParameters (rationalLinearSliceParameters hp A v)) := by
    simpa only [rationalLinearSliceParameters, realBallParameters_ballParametersOfVectors] using hlinear
  apply (isRealCanonicalBase_realBallParameters_iff hp q _).mpr
  intro g
  refine ((isRealCanonicalBase_realBallParameters_iff hp q _).mp hlin g).trans ⟨?_, ?_⟩
  · intro hg r x hx
    exact hg r x (identitySliceParameters_subset_rationalLinear hp A v r hx)
  · intro hg r x hx
    have hd := subset_definableClosure M (rationalLinearSliceParameters hp A v) r hx
    rw [hclosure] at hd
    exact g.fixed_of_mem_definableClosure hg hd

end
end NakanoLattices.BooleanNakanoSpace
