import ConditionalKernelsNondividing.SliceBaseTransport

/-! The automorphisms preserving a global extension fix its rational slices. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic MeasureTheory Nakano.Analysis Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}
  {parameters : LanguageParameters} {interval : WeightedDefect.ExponentInterval}
  {n : ℕ} {Γ : Context (nakanoSignature parameters) n}

variable (hp : parameters.Compatible p)

local notation "Model" => standardNakanoStructure parameters p μ hp
local notation "M₀" => Structure.toPrestructure Model
local notation "Assignments" => Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ
local notation "GlobalTypes" => CompleteTypeSpace M₀ (fun _ x => x) Γ
local notation "named(" A ")" => liftedSubsetParameter Model A
local notation "restrictTo(" A ")" =>
  CompleteTypeSpace.parameterRestriction named(A) M₀ (fun _ x => x)

set_option quotPrecheck false in
local notation "vectors(" A ")" => (fun i : Σ r, A r => i.2.1.1)

private theorem liftedSubsetNames_image_small
    (σ : Isomorphism M₀ M₀) (A : ∀ r : BallRadius, Set (ClosedBall (p.Space μ) r))
    {κ : Cardinal.{v}} (hA : Cardinal.mk (Σ r, LiftedSubsetNames Model A r) < κ) :
    Cardinal.mk (Σ r, LiftedSubsetNames Model (fun s => σ s '' A s) r) < κ := by
  let send (i : Σ r, LiftedSubsetNames Model A r) :
      Σ r, LiftedSubsetNames Model (fun s => σ s '' A s) r :=
    ⟨i.1, ULift.up ⟨σ i.1 i.2.down.1, ⟨i.2.down.1, i.2.down.2, rfl⟩⟩⟩
  have hsurj : Function.Surjective send := by
    rintro ⟨r, ⟨⟨y, ⟨x, hx, rfl⟩⟩⟩⟩
    exact ⟨⟨r, ULift.up ⟨x, hx⟩⟩, rfl⟩
  exact (Cardinal.mk_le_of_surjective hsurj).trans_lt hA

private theorem liftedSubsetNames_union_small
    (A B : ∀ r : BallRadius, Set (ClosedBall (p.Space μ) r))
    {κ : Cardinal.{v}} (hinfinite : Cardinal.aleph0 ≤ κ)
    (hA : Cardinal.mk (Σ r, LiftedSubsetNames Model A r) < κ)
    (hB : Cardinal.mk (Σ r, LiftedSubsetNames Model B r) < κ) :
    Cardinal.mk (Σ r, LiftedSubsetNames Model (fun s => A s ∪ B s) r) < κ := by
  let join (r : BallRadius) :
      LiftedSubsetNames Model A r ⊕ LiftedSubsetNames Model B r →
        LiftedSubsetNames Model (fun s => A s ∪ B s) r
    | .inl x => ULift.up ⟨x.down.1, Or.inl x.down.2⟩
    | .inr x => ULift.up ⟨x.down.1, Or.inr x.down.2⟩
  let send (i : Σ r, LiftedSubsetNames Model A r ⊕ LiftedSubsetNames Model B r) :
      Σ r, LiftedSubsetNames Model (fun s => A s ∪ B s) r := ⟨i.1, join i.1 i.2⟩
  have hsurj : Function.Surjective send := by
    rintro ⟨r, ⟨⟨x, hx⟩⟩⟩
    rcases hx with hx | hx
    · exact ⟨⟨r, .inl (ULift.up ⟨x, hx⟩)⟩, rfl⟩
    · exact ⟨⟨r, .inr (ULift.up ⟨x, hx⟩)⟩, rfl⟩
  apply (Cardinal.mk_le_of_surjective hsurj).trans_lt
  rw [Cardinal.mk_congr (Equiv.sigmaSumDistrib (LiftedSubsetNames Model A) (LiftedSubsetNames Model B)),
    Cardinal.mk_sum]
  simpa only [Cardinal.lift_id] using Cardinal.add_lt_of_lt hinfinite hA hB

private theorem restrictGlobal_image_eq_realizedType_mapAssignment
    (σ : Isomorphism M₀ M₀) (B : ∀ r : BallRadius, Set (ClosedBall (p.Space μ) r))
    (q : GlobalTypes)
    (hσ : ∀ φ : ParameterizedFormula (nakanoSignature parameters) (M₀).Carrier Γ,
      q.1 (φ.reindexParameters (fun r x => σ r x)) = q.1 φ)
    (w : Assignments) (hw : restrictTo(B) q = CompleteTypeSpace.realizedType M₀ named(B) w) :
    restrictTo(fun r => σ r '' B r) q =
      CompleteTypeSpace.realizedType M₀ named(fun r => σ r '' B r)
        (σ.toEmbedding.mapAssignment w) := by
  let C := fun r => σ r '' B r
  let lift (r : BallRadius) (x : LiftedSubsetNames Model C r) : LiftedSubsetNames Model B r :=
    ULift.up ⟨Classical.choose x.down.2, (Classical.choose_spec x.down.2).1⟩
  have hlift (r : BallRadius) (x : LiftedSubsetNames Model C r) :
      σ r (named(B) r (lift r x)) = named(C) r x :=
    (Classical.choose_spec x.down.2).2
  have hliftFun : (fun r x => σ r (named(B) r (lift r x))) = named(C) :=
    funext fun r => funext (hlift r)
  change restrictTo(C) q = _
  apply CompleteTypeSpace.ext
  intro φ
  change q.1 (φ.reindexParameters named(C)) =
    φ.value M₀ named(C) (σ.toEmbedding.mapAssignment w)
  calc
    _ = q.1 (((φ.reindexParameters lift).reindexParameters named(B)).reindexParameters (fun r x => σ r x)) := by
      rw [CompleteTypeSpace.reindexParameters_reindexParameters,
        CompleteTypeSpace.reindexParameters_reindexParameters, hliftFun]
    _ = q.1 ((φ.reindexParameters lift).reindexParameters named(B)) := hσ _
    _ = (φ.reindexParameters lift).value M₀ named(B) w :=
      congrFun (congrArg Subtype.val hw) (φ.reindexParameters lift)
    _ = _ := by
      rw [ParameterizedFormula.value_reindexParameters]
      exact ParameterizedFormula.value_isomorphism σ (fun r x => named(B) r (lift r x))
        named(C) hlift φ w

/-- Agreement of a global type with a realization descends to a smaller parameter family. -/
theorem restrictGlobal_eq_realizedType_of_subset
    {A B : ∀ r : BallRadius, Set (ClosedBall (p.Space μ) r)} (hAB : ∀ r, A r ⊆ B r)
    {q : GlobalTypes} {w : Assignments}
    (hw : restrictTo(B) q = CompleteTypeSpace.realizedType M₀ named(B) w) :
    restrictTo(A) q = CompleteTypeSpace.realizedType M₀ named(A) w := by
  rw [← CompleteTypeSpace.subsetRestriction_restrictGlobal hAB q, hw]
  exact CompleteTypeSpace.parameterRestriction_realizedType
    (CompleteTypeSpace.subsetNameInclusion hAB) M₀ named(B) w

set_option maxHeartbeats 1500000 in
/-- A global extension invariant over both the original base and the real
slice family is fixed by exactly the automorphisms fixing the slice family
pointwise. -/
theorem globalExtension_stabilizer_iff_fixes_rationalSliceParameters
    {A D : ∀ r : BallRadius, Set (ClosedBall (p.Space μ) r)}
    (hAD : ∀ r, A r ⊆ D r)
    {κ : Cardinal.{v}} (hsat : IsSaturated M₀ κ) (hhom : IsStronglyHomogeneous Model κ)
    (hcountable : Cardinal.aleph0 < κ)
    (hA : Cardinal.mk (Σ r, LiftedSubsetNames Model A r) < κ)
    (hD : Cardinal.mk (Σ r, LiftedSubsetNames Model D r) < κ)
    (hpreserved : ∀ σ : Isomorphism M₀ M₀, σ.Fixes A → ∀ r x, x ∈ D r → σ r x ∈ D r)
    (criterion : CompleteTypeSpace.ExactValueInvariantExtensionCriterion (U := Model) named(A) named(D) Γ)
    (hstationarity : ∀ {q₁ q₂ : GlobalTypes},
      CompleteTypeSpace.IsInvariantOver named(D) q₁ → CompleteTypeSpace.IsInvariantOver named(D) q₂ →
      restrictTo(D) q₁ = restrictTo(D) q₂ → q₁ = q₂)
    (localization : Axioms2.StrictLocalization μ)
    (hμ : IsAtomlessMeasure μ) (hinterval : interval.Contains p)
    (hessential : p.HasEssentialRange μ (Icc interval.lower interval.upper))
    (hbound : (2 : ℝ≥0∞) ^ interval.upper ≤ (parameters.k₀ : ℝ≥0∞))
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (u : Assignments) (q : GlobalTypes)
    (hqA : CompleteTypeSpace.IsInvariantOver named(A) q)
    (hqS : CompleteTypeSpace.IsInvariantOver named(rationalSliceParameters A u) q)
    (hu : restrictTo(A) q = CompleteTypeSpace.realizedType M₀ named(A) u)
    (σ : Isomorphism M₀ M₀) :
    (∀ φ : ParameterizedFormula (nakanoSignature parameters) (M₀).Carrier Γ,
      q.1 (φ.reindexParameters (fun r x => σ r x)) = q.1 φ) ↔
      σ.Fixes (rationalSliceParameters A u) := by
  refine ⟨?_, fun hfix φ => hqS σ (fun r x => hfix r x.down.1 x.down.2) φ⟩
  intro hσ
  let B := fun r => A r ∪ σ.symm r '' A r
  let C := fun r => σ r '' B r
  have hB := liftedSubsetNames_union_small hp A (fun r => σ.symm r '' A r) hcountable.le hA
    (liftedSubsetNames_image_small hp σ.symm A hA)
  have hC := liftedSubsetNames_image_small hp σ B hB
  have hAB (r : BallRadius) : A r ⊆ B r := fun _ hx => Or.inl hx
  have hAC (r : BallRadius) : A r ⊆ C r := fun x hx =>
    ⟨σ.symm r x, Or.inr ⟨x, hx, rfl⟩, (σ.toEquiv r).apply_symm_apply x⟩
  obtain ⟨w, hw⟩ :=
    CompleteTypeSpace.realizedType_surjective_of_isSaturated (domain := Γ) hsat named(B) hB (restrictTo(B) q)
  let z := σ.toEmbedding.mapAssignment w
  have hwB : restrictTo(B) q = CompleteTypeSpace.realizedType M₀ named(B) w := hw.symm
  have hzC : restrictTo(C) q = CompleteTypeSpace.realizedType M₀ named(C) z :=
    restrictGlobal_image_eq_realizedType_mapAssignment hp σ B q hσ w hwB
  have slice_agreement {T : ∀ r : BallRadius, Set (ClosedBall (p.Space μ) r)}
      (hAT : ∀ r, A r ⊆ T r) (hT : Cardinal.mk (Σ r, LiftedSubsetNames Model T r) < κ)
      (v : Assignments) (hv : restrictTo(T) q = CompleteTypeSpace.realizedType M₀ named(T) v)
      (c : Fin n → ℚ) (t : QuantileLevel) :
      conditionalSlice vectors(T) t (rationalLinearCombination c (fun i => (v i).1)) =
        conditionalSlice vectors(A) t (rationalLinearCombination c (fun i => (u i).1)) := by
    have hnd := (CompleteTypeSpace.doesNotDivideOver_iff_inExtensions hsat hcountable.le
      (CompleteTypeSpace.indiscernibleTestNames_small hcountable hA hT) named(A) (restrictTo(T) q)).mp
      (hqA.restriction_doesNotDivideOver hhom hcountable.le hA hT named(T))
    rw [hv] at hnd
    have htype := (restrictGlobal_eq_realizedType_of_subset hp hAT hv).symm.trans hu
    exact ((realizedType_doesNotDivideOverInExtensions_iff_rationalLinearSlices hp
      hAT hAD hsat hhom hcountable hA hT hD hpreserved criterion hstationarity
      localization hμ hinterval hessential hbound hqe v).1.mp hnd c t).trans
      (rationalLinearSlice_eq_of_type_eq hp hsat hhom hcountable.le A hA htype c t)
  apply (fixes_rationalSliceParameters_iff hp σ A u).2
  intro c t
  let J := latticeIsometryOfStandardNakanoEmbedding (p := p) (q := p) (μ := μ) (ν := μ) σ.toEmbedding
  calc
    J (conditionalSlice vectors(A) t (rationalLinearCombination c (fun i => (u i).1))) =
      J (conditionalSlice vectors(B) t (rationalLinearCombination c (fun i => (w i).1))) :=
      congrArg J (slice_agreement hAB hB w hwB c t).symm
    _ = conditionalSlice vectors(C) t (rationalLinearCombination c (fun i => (z i).1)) :=
      isomorphism_map_rationalLinearSlice hp σ B w c t
    _ = _ := slice_agreement hAC hC z hzC c t

end

end ConditionalKernelsNondividing
