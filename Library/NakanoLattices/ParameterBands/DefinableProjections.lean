import NakanoLattices.ParameterBands.DefinableClosure
import NakanoLattices.ParameterBands.Support
import NakanoLattices.Stability.FiniteBandDecomposition

/-! Definability and automorphism equivariance of both parameter-band components (§7.1). -/

noncomputable section

open ContinuousLogic ConditionalKernelsNondividing GurarijBanachLattice
  Nakano.ContinuousLogic Set
open scoped ENNReal

namespace NakanoLattices

variable {E : Type*} [NormedAddCommGroup E]

/-- Adjoin one vector with its specified ball name. -/
def adjoinBallParameter (A : ∀ r, Set (ClosedBall E r))
    {r : BallRadius} (x : ClosedBall E r) (s : BallRadius) : Set (ClosedBall E s) :=
  {y | y ∈ A s ∨ (⟨s, y⟩ : Σ t, ClosedBall E t) = ⟨r, x⟩}

end NakanoLattices

namespace NakanoLattices.BooleanNakanoSpace

set_option quotPrecheck false

universe u

variable {C : Type u} [CompleteBooleanAlgebra C]

local notation "joins" => fun a : ℕ → _ => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup

variable {μ : BooleanSigmaMeasureData C (fun a : ℕ → C => ⨆ n, a n)}
  {p : BooleanNakanoExponent (fun a : ℕ → C => ⨆ n, a n) (fun _ => isLUB_iSup)}
  {L : LanguageParameters} (hL : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)

local notation "X" => BooleanNakanoSpace μ p
local notation "M" => originalBallStructure (m := μ) L hL
local notation "Aut" => Isomorphism (M).toPrestructure (M).toPrestructure
local notation "Θ" => cutModular (m := μ) (p := p)
local notation "hb" => cutModular_toReal_le_modularBound (m := μ) L hL
local notation "hd" => abs_cutModular_toReal_sub_le_on_ball (m := μ) L hL
local notation "J" => fun f : Aut =>
  latticeIsometryOfModularBallEmbedding Θ Θ hb hb hd hd f.toEmbedding

private theorem parameterNames_small_adjoin
    {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ) (A : ∀ r, Set (ClosedBall X r))
    (hA : Cardinal.mk (Σ r, LiftedSubsetNames M A r) < κ)
    {r : BallRadius} (x : ClosedBall X r) :
    Cardinal.mk (Σ s, LiftedSubsetNames M (adjoinBallParameter A x) s) < κ := by
  let send : ((Σ s, LiftedSubsetNames M A s) ⊕ ULift.{u} Unit) →
      (Σ s, LiftedSubsetNames M (adjoinBallParameter A x) s)
    | .inl ⟨s, y⟩ => ⟨s, ULift.up ⟨y.down.1, Or.inl y.down.2⟩⟩
    | .inr _ => ⟨r, ULift.up ⟨x, Or.inr rfl⟩⟩
  have hsurj : Function.Surjective send := by
    rintro ⟨s, ⟨⟨y, hy⟩⟩⟩
    rcases hy with hy | hy
    · exact ⟨.inl ⟨s, ULift.up ⟨y, hy⟩⟩, rfl⟩
    · change (⟨s, y⟩ : Σ t, ClosedBall X t) = ⟨r, x⟩ at hy
      cases hy
      exact ⟨.inr (ULift.up ()), rfl⟩
  apply (Cardinal.mk_le_of_surjective hsurj).trans_lt
  have hunit : Cardinal.mk (ULift.{u} Unit) < κ := by
    simpa only [Cardinal.mk_uLift, Cardinal.mk_unit, Cardinal.lift_one] using
      (Cardinal.natCast_lt_aleph0 (n := 1)).trans_le hκ
  simpa only [Cardinal.mk_sum, Cardinal.lift_id] using Cardinal.add_lt_of_lt hκ hA hunit

private theorem realBallParameters_automorphism_image (f : Aut)
    (A : ∀ r, Set (ClosedBall X r)) :
    realBallParameters (fun s => f s '' A s) = J f '' realBallParameters A := by
  ext y
  constructor
  · rintro ⟨⟨s, z⟩, rfl⟩
    obtain ⟨x, hx, he⟩ := z.2
    refine ⟨x.1, ⟨⟨s, ⟨x, hx⟩⟩, rfl⟩, ?_⟩
    exact (latticeIsometryOfModularBallEmbedding_apply_ball Θ Θ hb hb hd hd f.toEmbedding s x).trans
      (congrArg Subtype.val he)
  · rintro ⟨_, ⟨⟨s, x⟩, rfl⟩, rfl⟩
    exact ⟨⟨s, ⟨f s x.1, mem_image_of_mem (f s) x.2⟩⟩,
      (latticeIsometryOfModularBallEmbedding_apply_ball Θ Θ hb hb hd hd f.toEmbedding s x.1).symm⟩

/-- Both projections keep the declared ball and commute with an automorphism
as the parameter family is transported. -/
theorem parameterProjectionBalls_natural (A : ∀ r, Set (ClosedBall X r))
    (f : Aut) {r : BallRadius} (x : ClosedBall X r) :
    f r (projectBall (parameterSupport (realBallParameters A)) x) =
      projectBall (parameterSupport (realBallParameters (fun s => f s '' A s))) (f r x) ∧
    f r (projectBall (parameterSupport (realBallParameters A))ᶜ x) =
      projectBall (parameterSupport (realBallParameters (fun s => f s '' A s)))ᶜ (f r x) := by
  have hsurj : Function.Surjective (J f) :=
    latticeIsometryOfBanachLatticeBallEmbedding_surjective
      (normBallEmbeddingOfModularBallEmbedding Θ Θ hb hb hd hd f.toEmbedding)
      (fun s => (f.bijective s).surjective)
  have h := map_parameterProjections (J f) hsurj (realBallParameters A) x.1
  have hx := latticeIsometryOfModularBallEmbedding_apply_ball Θ Θ hb hb hd hd f.toEmbedding r x
  rw [← realBallParameters_automorphism_image hL f A, hx] at h
  constructor
  · apply Subtype.ext
    exact (latticeIsometryOfModularBallEmbedding_apply_ball Θ Θ hb hb hd hd f.toEmbedding r _).symm.trans h.1
  · apply Subtype.ext
    exact (latticeIsometryOfModularBallEmbedding_apply_ball Θ Θ hb hb hd hd f.toEmbedding r _).symm.trans h.2

/-- The two components of a vector over the parameter band belong to the
definable closure after naming that vector. -/
theorem parameterProjectionBalls_mem_definableClosure
    {κ : Cardinal.{u}} (hsat : IsSaturated (M).toPrestructure κ)
    (hhom : IsStronglyHomogeneous M κ) (hκ : Cardinal.aleph0 ≤ κ)
    (A : ∀ r, Set (ClosedBall X r))
    (hA : Cardinal.mk (Σ r, LiftedSubsetNames M A r) < κ)
    {r : BallRadius} (x : ClosedBall X r) :
    projectBall (parameterSupport (realBallParameters A)) x ∈
        definableClosure M (adjoinBallParameter A x) r ∧
    projectBall (parameterSupport (realBallParameters A))ᶜ x ∈
        definableClosure M (adjoinBallParameter A x) r := by
  rw [definableClosure_eq_automorphismFixedPoints hsat hhom hκ _ r
    (parameterNames_small_adjoin hL hκ A hA x)]
  have h (f : Aut) (hf : f.Fixes (adjoinBallParameter A x)) :
      f r (projectBall (parameterSupport (realBallParameters A)) x) =
        projectBall (parameterSupport (realBallParameters A)) x ∧
      f r (projectBall (parameterSupport (realBallParameters A))ᶜ x) =
        projectBall (parameterSupport (realBallParameters A))ᶜ x := by
    have hfix : f.Fixes A := fun s y hy => hf s y (Or.inl hy)
    have hx : f r x = x := hf r x (Or.inr rfl)
    have himage (s : BallRadius) : f s '' A s = A s := by
      ext y
      exact ⟨by rintro ⟨z, hz, rfl⟩; simpa only [hfix s z hz] using hz,
        fun hy => ⟨y, hy, hfix s y hy⟩⟩
    let B : ∀ s, Set (ClosedBall X s) := fun s => f s '' A s
    have hB : B = A := funext himage
    have hproj := parameterProjectionBalls_natural hL A f x
    change _ = projectBall (parameterSupport (realBallParameters B)) (f r x) ∧
      _ = projectBall (parameterSupport (realBallParameters B))ᶜ (f r x) at hproj
    rw [hB, hx] at hproj
    exact hproj
  exact ⟨fun f hf => (h f hf).1, fun f hf => (h f hf).2⟩

end NakanoLattices.BooleanNakanoSpace
