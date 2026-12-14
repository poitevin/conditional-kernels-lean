import ContinuousLogic.Types.DefinableAutomorphism
import ContinuousLogic.Types.DefinableElementaryExtension
import NakanoLattices.Signatures.OriginalBallEmbeddings

/-! Fixed points and real definable closure in the many-ball language (§7.1). -/

noncomputable section

namespace ContinuousLogic

universe u v w x

variable {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}

/-- The realizations of a finite tuple type over a small set form its orbit
under the pointwise stabilizer of that set. -/
theorem parameterizedSameType_iff_exists_automorphism
    {κ : Cardinal.{max u v w x}} (hhom : IsStronglyHomogeneous M κ)
    (hκ : Cardinal.aleph0 ≤ κ) (A : ∀ r, Set (M.Carrier r))
    (hA : Cardinal.mk (Σ r, LiftedSubsetNames M A r) < κ)
    {n : ℕ} {Γ : Context L n} (a b : M.toPrestructure.Assignment Γ) :
    ParameterizedTuplesHaveSameType M.toPrestructure M.toPrestructure
        (liftedSubsetParameter M A) (liftedSubsetParameter M A) a b ↔
      ∃ f : Isomorphism M.toPrestructure M.toPrestructure,
        f.Fixes A ∧ (∀ i, f (Γ i) (a i) = b i) := by
  let P := liftedSubsetParameter M A
  constructor
  · intro h
    obtain ⟨f, hf⟩ := hhom (ExtendedParameters (LiftedSubsetNames M A) Γ)
      (extendedParameters_small Γ hκ hA)
      (extendParameterInterpretation P a) (extendParameterInterpretation P b) h.extendParameters
    refine ⟨f, ?_, ?_⟩
    · intro r y hy
      exact hf r (.inl (ULift.up ⟨y, hy⟩))
    · intro i
      exact hf (Γ i) (.inr (Context.Variable.ofIndex i))
  · rintro ⟨f, hf, hab⟩ condition
    let j := ElementaryEmbedding.ofIsomorphism f
    have hparam : (fun r z => j r (P r z)) = P := by
      funext r z
      exact hf r z.down.1 z.down.2
    have htuple : (fun i => j (Γ i) (a i)) = b := funext hab
    simpa only [hparam, htuple] using condition.satisfiedBy_iff_elementaryEmbedding j P a

/-- The three equivalent descriptions of a definable element in a fixed sort. -/
theorem definableClosure_iff_unique_realization
    {κ : Cardinal.{max u v w x}} (hsat : IsSaturated M.toPrestructure κ)
    (hhom : IsStronglyHomogeneous M κ) (hκ : Cardinal.aleph0 ≤ κ)
    (A : ∀ r, Set (M.Carrier r)) (hA : Cardinal.mk (Σ r, LiftedSubsetNames M A r) < κ)
    {r : L.SortType} (a : M.Carrier r) :
    a ∈ definableClosure M A r ↔
      ∀ b : M.Carrier r, ParameterizedTuplesHaveSameType M.toPrestructure M.toPrestructure
        (liftedSubsetParameter M A) (liftedSubsetParameter M A)
        (M.toPrestructure.singletonAssignment r a)
        (M.toPrestructure.singletonAssignment r b) → b = a := by
  rw [definableClosure_eq_automorphismFixedPoints hsat hhom hκ A r hA]
  constructor
  · intro ha b hb
    obtain ⟨f, hf, hab⟩ := (parameterizedSameType_iff_exists_automorphism hhom hκ A hA _ _).mp hb
    exact (hab 0).symm.trans (ha f hf)
  · intro ha f hf
    apply ha (f r a)
    apply (parameterizedSameType_iff_exists_automorphism hhom hκ A hA _ _).mpr
    exact ⟨f, hf, fun i => by fin_cases i; rfl⟩

end ContinuousLogic

namespace NakanoLattices

open ContinuousLogic ConditionalKernelsNondividing GurarijBanachLattice
  Nakano.ContinuousLogic Set
open scoped ENNReal

set_option quotPrecheck false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [RealBanachLattice E]
  {L : LanguageParameters} {Θ : E → ℝ≥0∞}
  {hbound : ∀ n (x : ClosedBall E n), (Θ x.1).toReal ≤ modularBound L n}
  {hdiff : ∀ n (x y : ClosedBall E n), |(Θ x.1).toReal - (Θ y.1).toReal| ≤
    ((modularBound L (n + n) : ℝ) / (n : ℕ)) * ‖x.1 - y.1‖}

local notation "M" => modularLatticeStructure L Θ hbound hdiff
local notation "Aut" => Isomorphism (M).toPrestructure (M).toPrestructure
local notation "J" => fun f : Aut => latticeIsometryOfModularBallEmbedding Θ Θ
  hbound hbound hdiff hdiff f.toEmbedding

/-- The real vectors named by a family of ball parameters. -/
def realBallParameters (A : ∀ r, Set (ClosedBall E r)) : Set E :=
  range (fun i : Σ r, A r => i.2.1.1)

/-- Real definable closure identifies the names of a vector in different balls. -/
def realDefinableClosure (A : ∀ r, Set (ClosedBall E r)) : Set E :=
  realBallParameters (definableClosure M A)

theorem fixes_iff_fixes_realBallParameters (f : Aut) (A : ∀ r, Set (ClosedBall E r)) :
    f.Fixes A ↔ ∀ x ∈ realBallParameters A, J f x = x := by
  constructor
  · rintro hf _ ⟨⟨r, x⟩, rfl⟩
    rw [latticeIsometryOfModularBallEmbedding_apply_ball,
      hf r x.1 x.2]
  · intro hf r x hx
    apply Subtype.ext
    rw [← latticeIsometryOfModularBallEmbedding_apply_ball]
    exact hf x.1 ⟨⟨r, ⟨x, hx⟩⟩, rfl⟩

/-- The real fixed set of the pointwise stabilizer is a closed sublattice. -/
def fixedRealSublattice (A : ∀ r, Set (ClosedBall E r)) : ClosedBanachSublattice E where
  toClosedSubmodule :=
    { carrier := {x | ∀ f : Aut, f.Fixes A → J f x = x}
      zero_mem' := fun f _ => (J f).map_zero
      add_mem' := fun {x y} hx hy f hf => by
        change J f (x + y) = x + y
        rw [(J f).map_add, hx f hf, hy f hf]
      smul_mem' := fun c x hx f hf => by
        change J f (c • x) = c • x
        rw [(J f).map_smul, hx f hf]
      isClosed' := by
        have h : {x : E | ∀ f : Aut, f.Fixes A → J f x = x} =
            ⋂ f : {f : Aut // f.Fixes A}, {x : E | J f.1 x = x} := by
          ext x
          simp only [mem_setOf_eq, mem_iInter, Subtype.forall]
        rw [h]
        exact isClosed_iInter fun f =>
          isClosed_eq (J f.1).toLinearIsometry.continuous continuous_id }
  latticeAbs_mem' := fun {x} hx f hf => by
    change J f |x| = |x|
    rw [(J f).map_latticeAbs, hx f hf]

theorem mem_fixedRealSublattice_iff (A : ∀ r, Set (ClosedBall E r)) (x : E) :
    x ∈ fixedRealSublattice (Θ := Θ) (hbound := hbound) (hdiff := hdiff) A ↔
      ∀ f : Aut, f.Fixes A → J f x = x := Iff.rfl

theorem ball_mem_definableClosure_iff_mem_fixedRealSublattice
    {κ : Cardinal} (hsat : IsSaturated (M).toPrestructure κ)
    (hhom : IsStronglyHomogeneous M κ) (hκ : Cardinal.aleph0 ≤ κ)
    (A : ∀ r, Set (ClosedBall E r))
    (hA : Cardinal.mk (Σ r, LiftedSubsetNames M A r) < κ) {r : BallRadius} (x : ClosedBall E r) :
    x ∈ definableClosure M A r ↔
      x.1 ∈ fixedRealSublattice (Θ := Θ) (hbound := hbound) (hdiff := hdiff) A := by
  rw [definableClosure_eq_automorphismFixedPoints hsat hhom hκ A r hA, mem_fixedRealSublattice_iff]
  constructor
  · intro hx f hf
    rw [latticeIsometryOfModularBallEmbedding_apply_ball, hx f hf]
  · intro hx f hf
    apply Subtype.ext
    rw [← latticeIsometryOfModularBallEmbedding_apply_ball]
    exact hx f hf

/-- The actual definable vectors, over all ball names, are the fixed sublattice. -/
theorem realDefinableClosure_eq_fixedRealSublattice
    {κ : Cardinal} (hsat : IsSaturated (M).toPrestructure κ)
    (hhom : IsStronglyHomogeneous M κ) (hκ : Cardinal.aleph0 ≤ κ)
    (A : ∀ r, Set (ClosedBall E r))
    (hA : Cardinal.mk (Σ r, LiftedSubsetNames M A r) < κ) :
    realDefinableClosure (Θ := Θ) (hbound := hbound) (hdiff := hdiff) A =
      (fixedRealSublattice (Θ := Θ) (hbound := hbound) (hdiff := hdiff) A : Set E) := by
  ext x
  constructor
  · rintro ⟨⟨r, a⟩, rfl⟩
    exact (ball_mem_definableClosure_iff_mem_fixedRealSublattice hsat hhom hκ A hA a.1).mp a.2
  · intro hx
    obtain ⟨r, hr⟩ := exists_ballRadius_ge ‖x‖
    let a : ClosedBall E r := ⟨x, hr⟩
    exact ⟨⟨r, ⟨a, (ball_mem_definableClosure_iff_mem_fixedRealSublattice
      hsat hhom hκ A hA a).mpr hx⟩⟩, rfl⟩

/-- Choosing different small families of names for the same real parameters
does not change real definable closure. -/
theorem realDefinableClosure_eq_of_realBallParameters_eq
    {κ : Cardinal} (hsat : IsSaturated (M).toPrestructure κ)
    (hhom : IsStronglyHomogeneous M κ) (hκ : Cardinal.aleph0 ≤ κ)
    {A B : ∀ r, Set (ClosedBall E r)}
    (hA : Cardinal.mk (Σ r, LiftedSubsetNames M A r) < κ)
    (hB : Cardinal.mk (Σ r, LiftedSubsetNames M B r) < κ)
    (h : realBallParameters A = realBallParameters B) :
    realDefinableClosure (Θ := Θ) (hbound := hbound) (hdiff := hdiff) A =
      realDefinableClosure (Θ := Θ) (hbound := hbound) (hdiff := hdiff) B := by
  rw [realDefinableClosure_eq_fixedRealSublattice hsat hhom hκ A hA,
    realDefinableClosure_eq_fixedRealSublattice hsat hhom hκ B hB]
  ext x
  change x ∈ fixedRealSublattice A ↔ x ∈ fixedRealSublattice B
  simp only [mem_fixedRealSublattice_iff, fixes_iff_fixes_realBallParameters, h]

/-- The closed lattice generated by the real parameters is definable over them. -/
theorem generated_realBallParameters_subset_realDefinableClosure
    {κ : Cardinal} (hsat : IsSaturated (M).toPrestructure κ)
    (hhom : IsStronglyHomogeneous M κ) (hκ : Cardinal.aleph0 ≤ κ)
    (A : ∀ r, Set (ClosedBall E r))
    (hA : Cardinal.mk (Σ r, LiftedSubsetNames M A r) < κ) :
    (ClosedBanachSublattice.generated (realBallParameters A) : Set E) ⊆
      realDefinableClosure (Θ := Θ) (hbound := hbound) (hdiff := hdiff) A := by
  rw [realDefinableClosure_eq_fixedRealSublattice hsat hhom hκ A hA]
  exact ClosedBanachSublattice.generated_minimal _ fun y hy =>
    (mem_fixedRealSublattice_iff A y).mpr fun f hf =>
      (fixes_iff_fixes_realBallParameters f A).mp hf y hy

/-- A definable vector belongs to every complete elementary submodel
containing its parameters. Here the submodel is given by its embedding. -/
theorem realDefinableClosure_subset_elementaryImage
    {N : Structure (nakanoSignature L)} [∀ r, CompleteSpace (N.Carrier r)]
    (j : ElementaryEmbedding N.toPrestructure (M).toPrestructure)
    (A : ∀ r, Set (ClosedBall E r)) (hA : ∀ r, A r ⊆ range (j r)) :
    realDefinableClosure (Θ := Θ) (hbound := hbound) (hdiff := hdiff) A ⊆
      realBallParameters (fun r => range (j r)) := by
  rintro _ ⟨⟨r, a⟩, rfl⟩
  have hsub : ∀ s, A s ⊆ j.parameterImage (fun _ => univ) s := by
    intro s
    rw [j.parameterImage_univ]
    exact hA s
  have ha := definableClosure_mono M hsub r a.2
  exact ⟨⟨r, ⟨a.1, j.definableClosure_parameterImage_univ_subset_range r ha⟩⟩, rfl⟩

end NakanoLattices
