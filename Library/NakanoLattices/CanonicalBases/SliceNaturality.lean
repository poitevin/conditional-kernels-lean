import NakanoLattices.CanonicalBases.DefinableSliceAnchors
import NakanoLattices.CanonicalBases.DefinableSlices
import NakanoLattices.CanonicalBases.SliceTransport
import NakanoLattices.Nondividing.BandLawCoherence

/-! Naturality and type dependence of the conditional slices. -/

namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing ContinuousLogic GurarijBanachLattice MeasureTheory
  Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

universe u

variable {C : Type u} [CompleteBooleanAlgebra C]
  {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}

local notation "joins" => fun f : ℕ → C => ⨆ n, f n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "σ" => booleanScalarSupport joins joinLUB
local notation "X" => BooleanNakanoSpace μ p
local notation "proj[" S "]" => eventProjection (parameterSupport S)
local instance sliceNaturalityIdeal (d : C) : CompleteBooleanAlgebra (Iic d) :=
  principalIdealCompleteBooleanAlgebra d

private theorem conditionalSliceAtAnchor_congr (S T : Set X) (a v w : X)
    (hST : S = T) (hvw : v = w) (hv : σ v.scalar ≤ σ a.scalar) (hw : σ w.scalar ≤ σ a.scalar)
    (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    conditionalSliceAtAnchor S a v hv t ht₀ ht₁ = conditionalSliceAtAnchor T a w hw t ht₀ ht₁ := by
  subst T
  subst w
  rfl

/-- For a fixed level and ball radius, a single output ball contains all
slices, uniformly in the parameter set. -/
theorem exists_ballRadius_conditionalSlice (r : BallRadius) (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    ∃ s : BallRadius, ∀ (S : Set X) (v : ClosedBall X r),
      ‖conditionalSlice S v.1 t ht₀ ht₁‖ ≤ (s : ℕ) := by
  let c := (min t (1 - t)) ^ (-1 / p.lower)
  have hc : 0 ≤ c := Real.rpow_nonneg (lt_min ht₀ (sub_pos.mpr ht₁)).le _
  obtain ⟨s, hs⟩ := exists_ballRadius_ge (c * (r : ℕ))
  refine ⟨s, fun S v => ?_⟩
  have hv : ‖proj[S] v.1‖ ≤ (r : ℕ) :=
    (norm_eventProjection_le _ _).trans v.2
  exact (conditionalSlice_norm_le S v.1 t ht₀ ht₁).trans ((mul_le_mul_of_nonneg_left hv hc).trans hs)

variable {Lang : LanguageParameters} {K : CompactNakanoRange}
  (hp : (2 : ℝ≥0∞) ^ p.upper ≤ Lang.k₀)
  (A : ∀ r, Set (ClosedBall (BooleanNakanoSpace μ p) r))

local notation "Model" => originalBallStructure (m := μ) Lang hp
local notation "P" => (Model).toPrestructure
local notation "Aut" => Isomorphism P P
local notation "Θ" => cutModular (m := μ) (p := p)
local notation "bound" => cutModular_toReal_le_modularBound (m := μ) Lang hp
local notation "diffBound" => abs_cutModular_toReal_sub_le_on_ball (m := μ) Lang hp
local notation "J[" g "]" =>
  latticeIsometryOfModularBallEmbedding Θ Θ bound bound diffBound diffBound (g : Aut).toEmbedding
local notation "S" => realBallParameters A
local notation "D" => realDefinableClosure («Θ» := Θ) (hbound := bound) (hdiff := diffBound) A

set_option maxHeartbeats 1000000 in
/-- Automorphisms commute with the Boolean projection and carry the
conditional quantile and its anchor to the corresponding target quantities. -/
theorem conditionalSlice_map_automorphism
    (hK : (2 : ℝ≥0∞) ^ K.upper ≤ Lang.k₀)
    (hM : (atomlessCompactRangeTheory Lang K).Models P)
    (hfull : (booleanScalarEvaluation joins joinLUB p.scalar).value
      K.values K.compact.measurableSet = ⊤)
    {κ : Cardinal.{u}} (hsat : IsSaturated P κ) (hhom : IsStronglyHomogeneous Model κ)
    (hκ : Cardinal.aleph0 < κ) (hA : Cardinal.mk (Σ r, LiftedSubsetNames Model A r) < κ)
    (g : Aut) (f : BooleanNakanoSpace μ p) (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    J[g] (conditionalSlice S f t ht₀ ht₁) =
      conditionalSlice (realBallParameters (fun r => g r '' A r)) (J[g] f) t ht₀ ht₁ := by
  let B := fun r => g r '' A r
  let J := J[g]
  have honto : Function.Surjective J :=
    latticeIsometryOfBanachLatticeBallEmbedding_surjective
      (normBallEmbeddingOfModularBallEmbedding Θ Θ bound bound diffBound diffBound g.toEmbedding)
      (fun r => (g.bijective r).surjective)
  have hmod : ∀ v, Θ (J v) = Θ v :=
    modular_latticeIsometryOfModularBallEmbedding Θ Θ bound bound diffBound diffBound g.toEmbedding
      (fun v => v.finite_modular.ne) (fun v => v.finite_modular.ne)
  obtain ⟨a, ha, ha₀, hu, _, hslice⟩ := conditionalSlice_exists_generatedAnchor S f t ht₀ ht₁
  have hB := liftedSubsetNames_automorphism_image_small hp g A hA
  have haB : J a ∈ ClosedBanachSublattice.generated (realBallParameters B) :=
    generated_mem_automorphism_image hp g A ha
  have haBD : J a ∈ realDefinableClosure («Θ» := Θ) (hbound := bound) (hdiff := diffBound) B :=
    @generated_realBallParameters_subset_realDefinableClosure
      (BooleanNakanoSpace μ p) inferInstance inferInstance inferInstance inferInstance
      Lang Θ bound diffBound κ hsat hhom hκ.le B hB (J a) haB
  have haJ₀ : 0 ≤ J a := by
    apply sup_eq_right.mp
    rw [← J.map_zero, ← J.map_sup, sup_eq_right.mpr ha₀]
  have hn : J '' S = realBallParameters B := image_realBallParameters hp g A
  have hproj : J (proj[S] f) = proj[realBallParameters B] (J f) := by
    rw [← hn]
    exact (map_parameterProjections J honto S f).1
  have huJ : σ (J (proj[S] f)).scalar ≤ σ (J a).scalar := support_le_map_anchor J a ha₀ hu
  have huB : σ (proj[realBallParameters B] (J f)).scalar ≤ σ (J a).scalar := hproj ▸ huJ
  have htransport := conditionalSliceAtAnchor_map J honto a ha₀ hmod S K.compact hfull
    (proj[S] f) hu t ht₀ ht₁
  have htarget := conditionalSlice_eq_at_definableAnchor hp B hK hM hfull hsat hhom hκ hB
    (J a) (J f) haJ₀ haBD huB t ht₀ ht₁
  exact (congrArg J hslice).trans (htransport.trans
    ((conditionalSliceAtAnchor_congr _ _ _ _ _ hn hproj huJ huB t ht₀ ht₁).trans htarget.symm))

set_option maxHeartbeats 1000000 in
/-- An automorphism fixing the parameters fixes every slice over them. -/
theorem conditionalSlice_fixed_of_fixes
    (hK : (2 : ℝ≥0∞) ^ K.upper ≤ Lang.k₀)
    (hM : (atomlessCompactRangeTheory Lang K).Models P)
    (hfull : (booleanScalarEvaluation joins joinLUB p.scalar).value
      K.values K.compact.measurableSet = ⊤)
    {κ : Cardinal.{u}} (hsat : IsSaturated P κ) (hhom : IsStronglyHomogeneous Model κ)
    (hκ : Cardinal.aleph0 < κ) (hA : Cardinal.mk (Σ r, LiftedSubsetNames Model A r) < κ)
    (g : Aut) (hg : g.Fixes A) (f : BooleanNakanoSpace μ p) (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    J[g] (conditionalSlice S f t ht₀ ht₁) = conditionalSlice S f t ht₀ ht₁ := by
  obtain ⟨⟨r, x⟩, hx⟩ := conditionalSlice_mem_realDefinableClosure hp A
    hK hM hfull hsat hhom hκ hA f t ht₀ ht₁
  change x.1.1 = conditionalSlice S f t ht₀ ht₁ at hx
  rw [← hx]
  exact (latticeIsometryOfModularBallEmbedding_apply_ball Θ Θ bound bound diffBound diffBound g.toEmbedding
    r x.1).trans (congrArg Subtype.val (g.fixed_of_mem_definableClosure hg x.2))

set_option maxHeartbeats 1000000 in
/-- Equal complete real types over a small base have identical slices. -/
theorem conditionalSlice_eq_of_singleton_type_eq
    (hK : (2 : ℝ≥0∞) ^ K.upper ≤ Lang.k₀)
    (hM : (atomlessCompactRangeTheory Lang K).Models P)
    (hfull : (booleanScalarEvaluation joins joinLUB p.scalar).value
      K.values K.compact.measurableSet = ⊤)
    {κ : Cardinal.{u}} (hsat : IsSaturated P κ) (hhom : IsStronglyHomogeneous Model κ)
    (hκ : Cardinal.aleph0 < κ) (hA : Cardinal.mk (Σ r, LiftedSubsetNames Model A r) < κ)
    {r : BallRadius} (f g : ClosedBall (BooleanNakanoSpace μ p) r)
    (htype : CompleteTypeSpace.realizedType P (liftedSubsetParameter Model A)
        ((P).singletonAssignment r f) =
      CompleteTypeSpace.realizedType P (liftedSubsetParameter Model A) ((P).singletonAssignment r g))
    (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    conditionalSlice S f.1 t ht₀ ht₁ = conditionalSlice S g.1 t ht₀ ht₁ := by
  have hprofile := congrArg Subtype.val htype
  obtain ⟨e, he, hfg⟩ := (parameterizedSameType_iff_exists_automorphism hhom hκ.le A hA
    ((P).singletonAssignment r f) ((P).singletonAssignment r g)).mp
      (realizedCompleteTypeProfile_eq_iff.mp hprofile)
  have hf : e r f = g := hfg 0
  have hJf : J[e] f.1 = g.1 :=
    (latticeIsometryOfModularBallEmbedding_apply_ball Θ Θ bound bound diffBound diffBound e.toEmbedding r f).trans
      (congrArg Subtype.val hf)
  have himage : (fun s => e s '' A s) = A := by
    funext s
    ext x
    exact ⟨by rintro ⟨y, hy, rfl⟩; rwa [he s y hy], fun hx => ⟨x, hx, he s x hx⟩⟩
  have hmap := conditionalSlice_map_automorphism hp A hK hM hfull hsat hhom hκ hA e f.1 t ht₀ ht₁
  have hbase := congrArg
    (fun B : (s : BallRadius) → Set (ClosedBall X s) =>
      conditionalSlice (realBallParameters B) (J[e] f.1) t ht₀ ht₁) himage
  exact (conditionalSlice_fixed_of_fixes hp A hK hM hfull hsat hhom hκ hA e he f.1 t ht₀ ht₁).symm.trans
    (hmap.trans (hbase.trans (congrArg (fun v => conditionalSlice S v t ht₀ ht₁) hJf)))

set_option maxHeartbeats 800000 in
/-- Adding definable parameters leaves the original ratio algebra unchanged
on the support of a nonnegative definable denominator. -/
theorem supportRatioAlgebra_realDefinableClosure
    (hK : (2 : ℝ≥0∞) ^ K.upper ≤ Lang.k₀)
    (hM : (atomlessCompactRangeTheory Lang K).Models P)
    (hfull : (booleanScalarEvaluation joins joinLUB p.scalar).value
      K.values K.compact.measurableSet = ⊤)
    {κ : Cardinal.{u}} (hsat : IsSaturated P κ) (hhom : IsStronglyHomogeneous Model κ)
    (hκ : Cardinal.aleph0 < κ) (hA : Cardinal.mk (Σ r, LiftedSubsetNames Model A r) < κ)
    (a : BooleanNakanoSpace μ p) (ha₀ : 0 ≤ a) (ha : a ∈ D) :
    supportRatioAlgebra D a = supportRatioAlgebra S a := by
  obtain ⟨_, htrace⟩ := supportRatioAlgebra_eq_trace_of_definableAnchor hp A
    hK hM hfull hsat hhom hκ hA a ha₀ ha
  have hSD : S ⊆ D := fun b hb =>
    generated_realBallParameters_subset_realDefinableClosure
      («Θ» := Θ) (hbound := bound) (hdiff := diffBound) hsat hhom hκ.le A hA
      (ClosedBanachSublattice.subset_generated S hb)
  refine le_antisymm ?_ (supportRatioAlgebra_mono a hSD)
  apply booleanSigmaClosure_le (supportRatioAlgebra_countablyClosed S a)
  rintro _ (hq | ⟨b, hb, r, rfl⟩)
  · exact subset_booleanSigmaClosure (Or.inl hq)
  · rw [htrace]
    exact supportRatio_cut_mem_of_definableDenominator hp A hK hM hfull hsat hhom hκ hA a b ha hb r

set_option maxHeartbeats 1000000 in
/-- The slice is unchanged when all definable vectors are adjoined to the
base. Smallness is used only for the original parameter family. -/
theorem conditionalSlice_realDefinableClosure
    (hK : (2 : ℝ≥0∞) ^ K.upper ≤ Lang.k₀)
    (hM : (atomlessCompactRangeTheory Lang K).Models P)
    (hfull : (booleanScalarEvaluation joins joinLUB p.scalar).value
      K.values K.compact.measurableSet = ⊤)
    {κ : Cardinal.{u}} (hsat : IsSaturated P κ) (hhom : IsStronglyHomogeneous Model κ)
    (hκ : Cardinal.aleph0 < κ) (hA : Cardinal.mk (Σ r, LiftedSubsetNames Model A r) < κ)
    (f : BooleanNakanoSpace μ p) (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    conditionalSlice D f t ht₀ ht₁ = conditionalSlice S f t ht₀ ht₁ := by
  obtain ⟨a, ha, ha₀, hu, _, hslice⟩ := conditionalSlice_exists_generatedAnchor D f t ht₀ ht₁
  have hgen := generated_realDefinableClosure_eq hp A hsat hhom hκ.le hA
  have haD : a ∈ D := by
    rw [← hgen]
    exact ha
  have hproj : proj[D] f = proj[S] f := by
    rw [(parameterSupport_realDefinableClosure hp A hK hM hsat hhom hκ hA).1]
  have huS : σ (proj[S] f).scalar ≤ σ a.scalar := hproj ▸ hu
  have hH := supportRatioAlgebra_realDefinableClosure hp A hK hM hfull hsat hhom hκ hA a ha₀ haD
  have hcompare := conditionalSliceAtAnchor_eq_of_supportRatioAlgebra_eq D S a (proj[D] f) hH hu t ht₀ ht₁
  have hsame := conditionalSliceAtAnchor_congr S S a (proj[D] f) (proj[S] f) rfl hproj hu huS t ht₀ ht₁
  have htarget := conditionalSlice_eq_at_definableAnchor hp A hK hM hfull hsat hhom hκ hA a f ha₀ haD
    huS t ht₀ ht₁
  exact hslice.trans (hcompare.trans (hsame.trans htarget.symm))

end
end NakanoLattices.BooleanNakanoSpace
