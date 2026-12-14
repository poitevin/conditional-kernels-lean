import ConditionalKernelsNondividing.RealSliceBase
import ContinuousLogic.Types.TypeAutomorphism

/-! Automorphism transport and type dependence of the families of real slices. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic GurarijBanachLattice MeasureTheory Nakano.Analysis Nakano.ContinuousLogic Set

noncomputable section

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}
  {parameters : LanguageParameters} {n : ℕ} {Γ : Context (nakanoSignature parameters) n}

variable (hp : parameters.Compatible p)

local notation "Model" => standardNakanoStructure parameters p μ hp
local notation "M₀" => Structure.toPrestructure Model
local notation "Assignments" => Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ
local notation "named(" A ")" => liftedSubsetParameter Model A

set_option quotPrecheck false in
local notation "vectors(" A ")" => (fun i : Σ r, A r => i.2.1.1)

private theorem image_eq_of_fixes
    {A : ∀ r : BallRadius, Set (ClosedBall (p.Space μ) r)}
    {σ : Isomorphism M₀ M₀} (hfix : σ.Fixes A) (r : BallRadius) :
    σ r '' A r = A r := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [hfix r y hy]
  · intro hx
    exact ⟨x, hx, hfix r x hx⟩

private theorem map_rationalLinearCombination (J : LatticeLinearIsometry (p.Space μ) (p.Space μ))
    (q : Fin n → ℚ) (u : Fin n → p.Space μ) :
    J (rationalLinearCombination q u) = rationalLinearCombination q (J ∘ u) := by
  change J.toLinearIsometry.toLinearMap (∑ i, (q i : ℝ) • u i) = ∑ i, (q i : ℝ) • J (u i)
  simp only [map_sum, map_smul, LinearIsometry.coe_toLinearMap]

/-- An automorphism transports each rational linear slice with its tuple and base. -/
theorem isomorphism_map_rationalLinearSlice
    (σ : Isomorphism M₀ M₀) (A : ∀ r : BallRadius, Set (ClosedBall (p.Space μ) r))
    (w : Assignments) (q : Fin n → ℚ) (t : QuantileLevel) :
    let J := latticeIsometryOfStandardNakanoEmbedding (p := p) (q := p) (μ := μ) (ν := μ) σ.toEmbedding
    let B := fun r => σ r '' A r
    J (conditionalSlice vectors(A) t (rationalLinearCombination q (fun i => (w i).1))) =
      conditionalSlice vectors(B) t
        (rationalLinearCombination q (fun i => (σ.toEmbedding.mapAssignment w i).1)) := by
  intro J B
  have htuple : J ∘ (fun i => (w i).1) = (fun i => (σ.toEmbedding.mapAssignment w i).1) := by
    funext i
    exact latticeIsometryOfStandardNakanoEmbedding_apply_ball (q := p) (ν := μ)
      σ.toEmbedding (Γ i) (w i)
  have htransport := isomorphism_map_conditionalSlice hp A σ t
    (rationalLinearCombination q (fun i => (w i).1))
  change J (conditionalSlice vectors(A) t (rationalLinearCombination q (fun i => (w i).1))) =
    conditionalSlice vectors(B) t (J (rationalLinearCombination q (fun i => (w i).1))) at htransport
  rwa [map_rationalLinearCombination, htuple] at htransport

/-- The image of the real slice family is exactly the slice family of
the transported tuple over the transported parameters. -/
theorem rationalSliceParameters_image_eq
    (σ : Isomorphism M₀ M₀) (A : ∀ r : BallRadius, Set (ClosedBall (p.Space μ) r))
    (w : Assignments) (r : BallRadius) :
    σ r '' rationalSliceParameters A w r =
      rationalSliceParameters (fun s => σ s '' A s) (σ.toEmbedding.mapAssignment w) r := by
  let J := latticeIsometryOfStandardNakanoEmbedding (p := p) (q := p) (μ := μ) (ν := μ) σ.toEmbedding
  let B := fun s => σ s '' A s
  let v := σ.toEmbedding.mapAssignment w
  let f := fun q t => conditionalSlice vectors(A) t (rationalLinearCombination q (fun i => (w i).1))
  let g := fun q t => conditionalSlice vectors(B) t (rationalLinearCombination q (fun i => (v i).1))
  have htransport (q : Fin n → ℚ) (t : QuantileLevel) : J (f q t) = g q t :=
    isomorphism_map_rationalLinearSlice hp σ A w q t
  have hJ (x : ClosedBall (p.Space μ) r) : J x.1 = (σ r x).1 :=
    latticeIsometryOfStandardNakanoEmbedding_apply_ball (q := p) (ν := μ) σ.toEmbedding r x
  change σ r '' rationalSliceParameters A w r = rationalSliceParameters B v r
  ext x
  constructor
  · rintro ⟨y, ⟨q, t, hy⟩, rfl⟩
    change y.1 = f q t at hy
    exact ⟨q, t, (hJ y).symm.trans ((congrArg J hy).trans (htransport q t))⟩
  · rintro ⟨q, t, hx⟩
    obtain ⟨y, hy⟩ := (σ.bijective r).surjective x
    refine ⟨y, ⟨q, t, J.toLinearIsometry.injective ?_⟩, hy⟩
    change J y.1 = J (f q t)
    rw [hJ, hy, htransport]
    exact hx

/-- Pointwise fixation of the sorted family is equivalent to fixation of
each indexed slice in the underlying real lattice. -/
theorem fixes_rationalSliceParameters_iff
    (σ : Isomorphism M₀ M₀) (A : ∀ r : BallRadius, Set (ClosedBall (p.Space μ) r))
    (w : Assignments) :
    let J := latticeIsometryOfStandardNakanoEmbedding (p := p) (q := p) (μ := μ) (ν := μ) σ.toEmbedding
    let f := fun q t => conditionalSlice vectors(A) t (rationalLinearCombination q (fun i => (w i).1))
    σ.Fixes (rationalSliceParameters A w) ↔ ∀ q t, J (f q t) = f q t := by
  intro J f
  have hJ (r : BallRadius) (x : ClosedBall (p.Space μ) r) : J x.1 = (σ r x).1 :=
    latticeIsometryOfStandardNakanoEmbedding_apply_ball (q := p) (ν := μ) σ.toEmbedding r x
  constructor
  · intro h q t
    obtain ⟨r, hr⟩ := exists_ballRadius_ge ‖f q t‖
    let x : ClosedBall (p.Space μ) r := ⟨f q t, hr⟩
    exact (hJ r x).trans (congrArg Subtype.val (h r x ⟨q, t, rfl⟩))
  · intro h r x hx
    obtain ⟨q, t, he⟩ := hx
    apply Subtype.ext
    change x.1 = f q t at he
    rw [← hJ r x, he, h q t]

/-- Each indexed rational linear slice depends only on the tuple's complete type over the base. -/
theorem rationalLinearSlice_eq_of_type_eq
    {κ : Cardinal.{v}} (hsat : IsSaturated M₀ κ) (hhom : IsStronglyHomogeneous Model κ)
    (hinfinite : Cardinal.aleph0 ≤ κ)
    (A : ∀ r : BallRadius, Set (ClosedBall (p.Space μ) r))
    (hA : Cardinal.mk (Σ r, LiftedSubsetNames Model A r) < κ)
    {u w : Assignments}
    (htype : CompleteTypeSpace.realizedType M₀ named(A) u =
      CompleteTypeSpace.realizedType M₀ named(A) w)
    (q : Fin n → ℚ) (t : QuantileLevel) :
    conditionalSlice vectors(A) t (rationalLinearCombination q (fun i => (u i).1)) =
      conditionalSlice vectors(A) t (rationalLinearCombination q (fun i => (w i).1)) := by
  obtain ⟨σ, hfix, hmove⟩ :=
    (tuplesHaveSameTypeOver_iff_exists_automorphism hhom hinfinite A Γ u w hA).mp htype
  have hfixSlices : σ.Fixes (rationalSliceParameters A u) := fun r x hx =>
    σ.fixed_of_mem_definableClosure hfix
      (rationalSliceParameters_subset_definableClosure hp hsat hhom hinfinite A hA u r hx)
  let J := latticeIsometryOfStandardNakanoEmbedding (p := p) (q := p) (μ := μ) (ν := μ) σ.toEmbedding
  let B := fun r => σ r '' A r
  let f := conditionalSlice vectors(A) t (rationalLinearCombination q (fun i => (u i).1))
  have hfixed : J f = f := (fixes_rationalSliceParameters_iff hp σ A u).mp hfixSlices q t
  have hAimage : B = A := funext (image_eq_of_fixes hp hfix)
  have htransport : J f = conditionalSlice vectors(B) t
      (rationalLinearCombination q (fun i => (σ.toEmbedding.mapAssignment u i).1)) :=
    isomorphism_map_rationalLinearSlice hp σ A u q t
  rwa [hfixed, hAimage, hmove] at htransport

/-- The real slice family depends only on the finite tuple's complete type over the base. -/
theorem rationalSliceParameters_eq_of_type_eq
    {κ : Cardinal.{v}} (hsat : IsSaturated M₀ κ) (hhom : IsStronglyHomogeneous Model κ)
    (hinfinite : Cardinal.aleph0 ≤ κ)
    (A : ∀ r : BallRadius, Set (ClosedBall (p.Space μ) r))
    (hA : Cardinal.mk (Σ r, LiftedSubsetNames Model A r) < κ)
    {u w : Assignments}
    (htype : CompleteTypeSpace.realizedType M₀ named(A) u =
      CompleteTypeSpace.realizedType M₀ named(A) w) :
    rationalSliceParameters A u = rationalSliceParameters A w := by
  funext r
  ext x
  have hs := rationalLinearSlice_eq_of_type_eq hp hsat hhom hinfinite A hA htype
  constructor
  · rintro ⟨q, t, hx⟩
    exact ⟨q, t, hx.trans (hs q t)⟩
  · rintro ⟨q, t, hx⟩
    exact ⟨q, t, hx.trans (hs q t).symm⟩

/-- The conditional slice of any parameter-free term depends only on
the finite tuple's complete type over the parameters. -/
theorem conditionalSlice_realize_term_eq_of_type_eq
    {κ : Cardinal.{v}} (hsat : IsSaturated M₀ κ) (hhom : IsStronglyHomogeneous Model κ)
    (hinfinite : Cardinal.aleph0 ≤ κ)
    (A : ∀ r : BallRadius, Set (ClosedBall (p.Space μ) r))
    (hA : Cardinal.mk (Σ r, LiftedSubsetNames Model A r) < κ)
    {u w : Assignments}
    (htype : CompleteTypeSpace.realizedType M₀ named(A) u =
      CompleteTypeSpace.realizedType M₀ named(A) w)
    {r : BallRadius} (τ : Term (nakanoSignature parameters) Γ r) (t : QuantileLevel) :
    conditionalSlice vectors(A) t (τ.realize M₀ u).1 =
      conditionalSlice vectors(A) t (τ.realize M₀ w).1 := by
  obtain ⟨σ, hfix, hmove⟩ :=
    (tuplesHaveSameTypeOver_iff_exists_automorphism hhom hinfinite A Γ u w hA).mp htype
  let J := latticeIsometryOfStandardNakanoEmbedding (p := p) (q := p) (μ := μ) (ν := μ) σ.toEmbedding
  let B := fun s => σ s '' A s
  let f := (τ.realize M₀ u).1
  let g := (τ.realize M₀ w).1
  let x := conditionalSlice vectors(A) t f
  have hAimage : B = A := funext (image_eq_of_fixes hp hfix)
  have hterm := σ.toEmbedding.realize_term τ u
  rw [hmove] at hterm
  have hmap : J f = g :=
    (latticeIsometryOfStandardNakanoEmbedding_apply_ball (q := p) (ν := μ)
      σ.toEmbedding r (τ.realize M₀ u)).trans (congrArg Subtype.val hterm)
  obtain ⟨s, hs⟩ := exists_ballRadius_ge ‖x‖
  let xb : ClosedBall (p.Space μ) s := ⟨x, hs⟩
  have hx := conditionalSlice_mem_definableClosure hp A hsat hhom hinfinite hA t f hs
  have hfixx : J x = x :=
    (latticeIsometryOfStandardNakanoEmbedding_apply_ball (q := p) (ν := μ) σ.toEmbedding s xb).trans
      (congrArg Subtype.val (σ.fixed_of_mem_definableClosure hfix hx))
  have htransport := isomorphism_map_conditionalSlice hp A σ t f
  change J x = conditionalSlice vectors(B) t (J f) at htransport
  rwa [hfixx, hAimage, hmap] at htransport

end

end ConditionalKernelsNondividing
