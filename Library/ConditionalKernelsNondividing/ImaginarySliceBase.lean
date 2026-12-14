import ConditionalKernelsNondividing.CanonicalSliceStabilizer

/-! Transfer of the real stabilizer criterion to a model with imaginary parameters. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic MeasureTheory Nakano.Analysis Nakano.ContinuousLogic Set

noncomputable section

universe u v w x u' v' w' x' z

section Stabilizers

variable {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}

/-- In a saturated strongly homogeneous model, two small families
generate the same definable closure exactly when their pointwise stabilizers agree. -/
theorem definableClosure_eq_iff_same_pointwise_stabilizer
    {κ : Cardinal.{max u v w x}}
    (hsat : IsSaturated M.toPrestructure κ) (hhom : IsStronglyHomogeneous M κ)
    (hinfinite : Cardinal.aleph0 ≤ κ)
    (A B : ∀ s, Set (M.Carrier s))
    (hA : Cardinal.mk (Σ s, LiftedSubsetNames M A s) < κ)
    (hB : Cardinal.mk (Σ s, LiftedSubsetNames M B s) < κ) :
    definableClosure M A = definableClosure M B ↔
      ∀ σ : Isomorphism M.toPrestructure M.toPrestructure, σ.Fixes A ↔ σ.Fixes B := by
  constructor
  · intro he σ
    constructor
    · intro hfix s y hy
      have hmem := subset_definableClosure M B s hy
      rw [← he] at hmem
      exact σ.fixed_of_mem_definableClosure hfix hmem
    · intro hfix s y hy
      have hmem := subset_definableClosure M A s hy
      rw [he] at hmem
      exact σ.fixed_of_mem_definableClosure hfix hmem
  · intro he
    funext s
    rw [definableClosure_eq_automorphismFixedPoints hsat hhom hinfinite A s hA,
      definableClosure_eq_automorphismFixedPoints hsat hhom hinfinite B s hB]
    ext y
    constructor
    · intro hy σ hfix
      exact hy σ ((he σ).mpr hfix)
    · intro hy σ hfix
      exact hy σ ((he σ).mp hfix)

end Stabilizers

section ParameterImage

variable {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
  {L' : Signature.{u', v', w'}} {N : Structure.{u', v', w', x'} L'}
  (sortMap : L.SortType → L'.SortType)
  (pointMap : ∀ s, M.Carrier s → N.Carrier (sortMap s))

/-- The image of a many-sorted parameter family under a map of sorts and their carriers. -/
def sortedParameterImage (A : ∀ s, Set (M.Carrier s)) (t : L'.SortType) : Set (N.Carrier t) :=
  {y | ∃ s, ∃ x : M.Carrier s, x ∈ A s ∧
    (⟨sortMap s, pointMap s x⟩ : Σ r, N.Carrier r) = ⟨t, y⟩}

theorem countable_liftedNames_sortedParameterImage
    (A : ∀ s, Set (M.Carrier s)) [Countable (Σ s, LiftedSubsetNames M A s)] :
    Countable (Σ t, LiftedSubsetNames N (sortedParameterImage sortMap pointMap A) t) := by
  let send (i : Σ s, LiftedSubsetNames M A s) :
      Σ t, LiftedSubsetNames N (sortedParameterImage sortMap pointMap A) t :=
    ⟨sortMap i.1, ULift.up ⟨pointMap i.1 i.2.down.1, ⟨i.1, i.2.down.1, i.2.down.2, rfl⟩⟩⟩
  have hsurj : Function.Surjective send := by
    rintro ⟨t, ⟨⟨y, ⟨s, x, hx, he⟩⟩⟩⟩
    cases he
    exact ⟨⟨s, ULift.up ⟨x, hx⟩⟩, rfl⟩
  exact hsurj.countable

/-- An equivariant injection on each carrier reflects fixation of the image family. -/
theorem fixes_sortedParameterImage_iff
    (hinj : ∀ s, Function.Injective (pointMap s))
    (A : ∀ s, Set (M.Carrier s))
    (σ : Isomorphism N.toPrestructure N.toPrestructure)
    (τ : Isomorphism M.toPrestructure M.toPrestructure)
    (hequiv : ∀ s x, σ (sortMap s) (pointMap s x) = pointMap s (τ s x)) :
    σ.Fixes (sortedParameterImage sortMap pointMap A) ↔ τ.Fixes A := by
  constructor
  · intro hfix s x hx
    apply hinj s
    rw [← hequiv s x]
    exact hfix (sortMap s) (pointMap s x) ⟨s, x, hx, rfl⟩
  · intro hfix t y hy
    obtain ⟨s, x, hx, he⟩ := hy
    cases he
    rw [hequiv s x, hfix s x hx]

end ParameterImage

section Nakano

variable {Ω : Type z} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}
  {parameters : LanguageParameters} {n : ℕ} {Γ : Context (nakanoSignature parameters) n}
  (hp : parameters.Compatible p)

local notation "Model" => standardNakanoStructure parameters p μ hp
local notation "M₀" => Structure.toPrestructure Model
local notation "Assignments" => Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ

set_option maxHeartbeats 800000 in
/-- The image of the rational slice base and a family of imaginary
canonical parameters generate the same definable closure, given the
equivariant real inclusion and the canonical parameters' stabilizer
description in the imaginary model. -/
theorem definableClosure_realSliceImage_eq_of_imaginaryStabilizer
    {L' : Signature.{u, v, w}} {N : Structure.{u, v, w, x} L'}
    {κ : Cardinal.{max u v w x}}
    (hsat : IsSaturated N.toPrestructure κ) (hhom : IsStronglyHomogeneous N κ)
    (hcountable : Cardinal.aleph0 < κ)
    (sortMap : BallRadius → L'.SortType)
    (pointMap : ∀ s, ClosedBall (p.Space μ) s → N.Carrier (sortMap s))
    (hinj : ∀ s, Function.Injective (pointMap s))
    (restrict : Isomorphism N.toPrestructure N.toPrestructure → Isomorphism M₀ M₀)
    (hequiv : ∀ σ s a, σ (sortMap s) (pointMap s a) = pointMap s (restrict σ s a))
    (A : ∀ s : BallRadius, Set (ClosedBall (p.Space μ) s)) (u : Assignments)
    (q : CompleteTypeSpace M₀ (fun _ y => y) Γ)
    (P : ∀ s, Set (N.Carrier s))
    (hP : Cardinal.mk (Σ s, LiftedSubsetNames N P s) < κ)
    (hreal : ∀ τ : Isomorphism M₀ M₀,
      (∀ φ : ParameterizedFormula (nakanoSignature parameters) (M₀).Carrier Γ,
        q.1 (φ.reindexParameters (fun s y => τ s y)) = q.1 φ) ↔
        τ.Fixes (rationalSliceParameters A u))
    (hcanonical : ∀ σ : Isomorphism N.toPrestructure N.toPrestructure, σ.Fixes P ↔
      ∀ φ : ParameterizedFormula (nakanoSignature parameters) (M₀).Carrier Γ,
        q.1 (φ.reindexParameters (fun s y => restrict σ s y)) = q.1 φ) :
    definableClosure N (sortedParameterImage (M := Model) (N := N)
      sortMap pointMap (rationalSliceParameters A u)) = definableClosure N P := by
  let S := rationalSliceParameters A u
  let T := sortedParameterImage (M := Model) (N := N) sortMap pointMap S
  letI : Countable (Σ s, LiftedSubsetNames Model S s) := countable_liftedRationalSliceNames hp A u
  have hT : Cardinal.mk (Σ s, LiftedSubsetNames N T s) < κ :=
    (Cardinal.mk_le_aleph0_iff.mpr
      (countable_liftedNames_sortedParameterImage (M := Model) (N := N) sortMap pointMap S)).trans_lt hcountable
  apply (definableClosure_eq_iff_same_pointwise_stabilizer hsat hhom hcountable.le T P hT hP).mpr
  intro σ
  exact (fixes_sortedParameterImage_iff (M := Model) (N := N)
    sortMap pointMap hinj S σ (restrict σ) (hequiv σ)).trans
    ((hreal (restrict σ)).symm.trans (hcanonical σ).symm)

end Nakano

end

end ConditionalKernelsNondividing
