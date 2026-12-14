import NakanoLattices.MetricImaginaries.RepresentativeDistances
import ConditionalKernelsNondividing.UniversalCanonicalSections
import ConditionalKernelsNondividing.WeakRealCodeDescent

/-! Theorem 11.14 uses the same completed sort in the small model and
the monster. The Lean indices for the simultaneous expansions depend on
the model. Compare the two actions at this sort before pulling the code back. -/

namespace NakanoLattices.MetricImaginaries.Descent

open ContinuousLogic ContinuousLogic.CompleteTypeSpace Set
open ContinuousLogic.CountableDefinableMetricQuotientFamily
open ContinuousLogic.CountableDefinableMetricQuotient (ProfileSpace profileCode denseRange_profileCode)
open ContinuousLogic.CountableImaginaryFamily (QuotientData family distances approximates isPseudometric)

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
universe v

variable {L : Signature.{0,0,0}} {U M : Structure.{0,0,0,v} L}
    (j : ElementaryEmbedding M.toPrestructure U.toPrestructure)
    (i : QuotientData M.toPrestructure)

local notation "P" => U.toPrestructure
local notation "F" => family M.toPrestructure
local notation "δ" => distances M.toPrestructure
local notation "ha" => approximates M.toPrestructure
local notation "hd" => isPseudometric M.toPrestructure
local notation "Δ" => extendDistances F δ ha j
local notation "ha'" => (ha).extend j
local notation "hd'" => (hd).extend ha j
local notation "N" => expandStructure F U Δ ha'
local notation "G" => family P
local notation "ρ" => distances P
local notation "hb" => approximates P
local notation "hc" => isPseudometric P
local notation "V" => expandStructure G U ρ hb
local notation "k" => Approximate.liftIndex j i
local notation "Point" => ProfileSpace P (k).distance
local notation "up(" τ ")" => mapAutomorphism G ρ hb hc (restrictAutomorphism F Δ ha' τ)

/-- On the distinguished completed sort both lifts agree on tuple images,
hence everywhere. No tuple representing the point is chosen. -/
theorem same_action (τ : Isomorphism (N).toPrestructure (N).toPrestructure) (a : Point) :
    up(τ) (.inr k) a = τ (.inr i) a := by
  let g := restrictAutomorphism F Δ ha' τ
  let f : Point → Point := mapAutomorphism G ρ hb hc g (.inr k)
  let d : Point → Point := mapAutomorphism F Δ ha' hd' g (.inr i)
  have hf : Isometry f := (mapAutomorphism G ρ hb hc g).isometry (.inr k)
  have hd₁ : Isometry d := (mapAutomorphism F Δ ha' hd' g).isometry (.inr i)
  have he : f = d := by
    refine (denseRange_profileCode P (k).distance).equalizer hf.continuous hd₁.continuous ?_
    funext x
    exact ((mapAutomorphism_isCodeLift G ρ hb hc g).2 k x).trans
      ((mapAutomorphism_isCodeLift F Δ ha' hd' g).2 i x).symm
  have hτ : mapAutomorphism F Δ ha' hd' g = τ :=
    mapAutomorphism_restrictAutomorphism F Δ ha' hd' τ
  exact (congrFun he a).trans (congrArg (fun σ => σ (.inr i) a) hτ)

theorem orbit_subset (a : Point) (r : L.SortType) (x : U.Carrier r) :
    automorphismOrbit N (pointParameterFamily N (s := .inr i) a) (.inl r) x ⊆
      automorphismOrbit V (pointParameterFamily V (s := .inr k) a) (.inl r) x := by
  rintro _ ⟨τ, hτ, rfl⟩
  refine ⟨up(τ), ?_, (mapAutomorphism_isCodeLift G ρ hb hc
    (restrictAutomorphism F Δ ha' τ)).1 r x⟩
  intro t y hy
  change (⟨t,y⟩ : Σ s, (V).Carrier s) = ⟨.inr k, a⟩ at hy
  cases hy
  exact (same_action j i τ a).trans (hτ (.inr i) a rfl)

variable {κ : Cardinal.{v}}
    (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
    (hκ : Cardinal.aleph0 < κ)

include hsat hhom hκ

/-- Keep the very same real code when using the quotient symbols indexed
by M. The fixed-point test transfers definability, and the orbit inclusion
transfers algebraicity. -/
theorem restrict_code (a : Point) (C : ∀ r, Set (U.Carrier r))
    (hC : Countable (Σ r, LiftedSubsetNames U C r))
    (hcode : IsWeakRealCode G ρ hb (U := U) (s := .inr k) a C) :
    IsWeakRealCode F Δ ha' (U := U) (s := .inr i) a C := by
  have hs : IsSaturated (N).toPrestructure κ := by
    simpa only [Cardinal.lift_id] using isSaturated_expand F hsat hκ Δ ha' hd'
  have hh : IsStronglyHomogeneous N κ := by
    simpa only [Cardinal.lift_id] using isStronglyHomogeneous_expand F hsat hhom hκ Δ ha' hd'
  constructor
  · have hsmall : Cardinal.mk (Σ t, LiftedSubsetNames N (realBase F Δ ha' C) t) < κ := by
      rw [mk_realBaseNames, Cardinal.lift_id]
      exact (Cardinal.mk_le_aleph0_iff.mpr hC).trans_lt hκ
    rw [definableClosure_eq_automorphismFixedPoints hs hh hκ.le _ _ hsmall]
    intro τ hτ
    have hf := mapAutomorphism_fixes_realBase G ρ hb hc (restrictAutomorphism F Δ ha' τ)
      (restrictAutomorphism_fixes F Δ ha' τ hτ)
    exact (same_action j i τ a).symm.trans
      (definableClosure_subset_automorphismFixedPoints V _ _ hcode.1 _ hf)
  · rintro (r | t) x hx
    · have h₁ := Cardinal.aleph0_lt_iff_aleph_one_le.mp hκ
      apply (mem_algebraicClosure_iff_totallyBounded_automorphismOrbit hs hh h₁ _
        ((Cardinal.mk_le_aleph0_iff.mpr
          (countable_liftedPointParameterNames N (s := .inr i) a)).trans_lt hκ)).mpr
      have hbdd := (mem_algebraicClosure_iff_totallyBounded_automorphismOrbit
        (CountableImaginaryFamily.isSaturated_expansion hsat hκ)
        (CountableImaginaryFamily.isStronglyHomogeneous_expansion hsat hhom hκ)
        h₁ _ ((Cardinal.mk_le_aleph0_iff.mpr
          (countable_liftedPointParameterNames V (s := .inr k) a)).trans_lt hκ)).mp
          (hcode.2 (.inl r) hx)
      exact hbdd.subset (orbit_subset j i a r x)
    · exact False.elim hx

/-- Pull the countable family back to the given complete model by the
elementary lift. The point in the source may be any completion point. -/
theorem to_model [∀ r, CompleteSpace (M.Carrier r)]
    (e : ProfileSpace M.toPrestructure i.distance) (C : ∀ r, Set (U.Carrier r))
    (hC : Countable (Σ r, LiftedSubsetNames U C r))
    (hcode : IsWeakRealCode G ρ hb (U := U) (s := .inr k) (Approximate.liftPoint j i e) C) :
    ∃ S : ∀ r, Set (M.Carrier r), Countable (Σ r, LiftedSubsetNames M S r) ∧
      IsWeakRealCode F δ ha (U := M) (s := .inr i) e S := by
  letI := hsat.completeSpace_carrier (Cardinal.aleph0_lt_iff_aleph_one_le.mp hκ)
  apply exists_countable_weakRealCode_of_elementary (U := M) («N» := U)
    F δ ha Δ ha' (elementaryEmbed F δ ha j hd) (s := .inr i) e
  exact ⟨C, hC, restrict_code j i hsat hhom hκ (Approximate.liftPoint j i e) C hC hcode⟩

end
end NakanoLattices.MetricImaginaries.Descent
