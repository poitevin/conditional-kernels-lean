import NakanoLattices.CanonicalBases.SliceFamilies
import NakanoLattices.ParameterBands.DefinableMeasurableRatios
import NakanoLattices.ParameterBands.DefinableRatioNecessity

/-! The weighted Boolean measure algebra of the real slice base. -/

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
  {n : ℕ}

local notation "X" => BooleanNakanoSpace μ p
local notation "joins" => fun f : ℕ → _ => ⨆ n, f n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "σ" => booleanScalarSupport joins joinLUB
local notation "Rel[" b "]" => IntrinsicRationalScalar (Iic (σ (b).scalar)) ⊥ ⊤
local notation "ν[" b "]" => conditionalScaleSupportMeasure b
local notation "hν[" b "]" => conditionalScaleSupportMeasure_finite b
local notation "H[" S "," b "]" => supportRatioAlgebra S b
local notation "hH[" S "," b "]" => supportRatioAlgebra_countablyClosed S b
local notation "proj[" S "]" => eventProjection (parameterSupport S)
local notation "Z[" b "," u "]" => fun i => supportRatio b (u i)
local notation "Q[" S "," b "]" => booleanConditionalLowerQuantile ν[b] hν[b] H[S,b] hH[S,b]
local notation "Levels" => {t : ℚ // 0 < (t : ℝ) ∧ (t : ℝ) < 1}
local notation "slice[" S "," f "," t "]" => conditionalSlice S f (t.1 : ℝ) t.2.1 t.2.2
local notation "weightModular[" b "]" => fun h =>
  booleanNakanoModular joins joinLUB ν[b] h (conditionalScaleSupportExponent b)

local instance realBaseAlgebraIdeal (e : C) : CompleteBooleanAlgebra (Iic e) :=
  principalIdealCompleteBooleanAlgebra e

/-- The join of the exponent cuts with the conditional law algebra of the
projected tuple, computed on the original weighted support of the anchor. -/
def exponentAndSliceLawAlgebra (S : Set X) (b : X) (u : Fin n → X) : BooleanSubalgebra (Iic (σ b.scalar)) :=
  booleanSigmaClosure (range (conditionalScaleSupportExponent b).cut ∪
    (booleanConditionalQuantileAlgebra ν[b] hν[b] H[S,b] hH[S,b] Z[b,u] : Set (Iic (σ b.scalar))))

variable {L : LanguageParameters} (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)
  {Γ : Context (nakanoSignature L) n}

local notation "Model" => originalBallStructure (m := μ) L hp
local notation "P" => (Model).toPrestructure
local notation "Θ" => cutModular (m := μ) (p := p)
local notation "bound" => cutModular_toReal_le_modularBound (m := μ) L hp
local notation "diffBound" => abs_cutModular_toReal_sub_le_on_ball (m := μ) L hp
local notation "dcl[" A "]" => realDefinableClosure («Θ» := Θ) (hbound := bound) (hdiff := diffBound) A
local notation "S[" A "]" => realBallParameters A

variable {K : CompactNakanoRange} (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
  (hM : (atomlessCompactRangeTheory L K).Models (originalBallStructure (m := μ) L hp).toPrestructure)
  (hfull : (booleanScalarEvaluation (fun f : ℕ → C => ⨆ j, f j) (fun _ => isLUB_iSup)
    p.scalar).value K.values K.compact.measurableSet = ⊤)
  {κ : Cardinal.{u}} (hsat : IsSaturated (originalBallStructure (m := μ) L hp).toPrestructure κ)
  (hκ : Cardinal.aleph0 < κ) (hhom : IsStronglyHomogeneous (originalBallStructure (m := μ) L hp) κ)
  {A : ∀ r, Set (ClosedBall (BooleanNakanoSpace μ p) r)}
  (hA : Cardinal.mk (Σ r, LiftedSubsetNames (originalBallStructure (m := μ) L hp) A r) < κ)

include hK hM hfull hsat hκ hhom hA

set_option maxHeartbeats 900000 in
/-- At a common covering anchor the ratio cuts of every rational linear slice
are exactly those of the corresponding lower quantile. -/
theorem rationalLinearSlice_ratio_at_definableAnchor (v : (P).Assignment Γ)
    (b : BooleanNakanoSpace μ p) (hb : 0 ≤ b) (hbA : b ∈ dcl[A])
    (hu : ∀ i, σ (proj[S[A]] (v i).1).scalar ≤ σ b.scalar)
    (q : Fin n → ℚ) (t : Levels) :
    let u (i : Fin n) := proj[S[A]] (v i).1
    let g := rationalLinearSlice hp A v (q, t)
    σ g.scalar ≤ σ b.scalar ∧
      supportRatio b g = Q[S[A],b] (booleanScalarRationalLinearForm Z[b,u] q) (t.1 : ℝ) t.2.1 t.2.2 := by
  intro u g
  let f := rationalLinearVector q (fun i => (v i).1)
  have hf : proj[S[A]] f = rationalLinearVector q u := eventProjection_rationalLinearVector _ _ _
  have hcov : σ (proj[S[A]] f).scalar ≤ σ b.scalar := by
    rw [hf]
    exact support_rationalLinearVector_le _ _ _ hu
  have hg : g = conditionalSliceAtAnchor S[A] b (proj[S[A]] f) hcov (t.1 : ℝ) t.2.1 t.2.2 :=
    conditionalSlice_eq_at_definableAnchor hp A hK hM hfull hsat hhom hκ hA b f hb hbA hcov
      (t.1 : ℝ) t.2.1 t.2.2
  refine ⟨hg.symm ▸ conditionalSliceAtAnchor_support_le S[A] b _ hcov (t.1 : ℝ) t.2.1 t.2.2, ?_⟩
  have hr : supportRatio b (proj[S[A]] f) = booleanScalarRationalLinearForm Z[b,u] q :=
    (congrArg (supportRatio b) hf).trans (supportRatio_rationalLinearVector b q u)
  rw [hg, conditionalSliceAtAnchor_ratio, hr]

set_option maxHeartbeats 1100000 in
/-- The conditioning algebra of the slices at a covering anchor consists
of the exponent cuts adjoined to the quantile algebra. -/
theorem supportRatioAlgebra_rationalLinearSlices_eq_exponentAndSliceLawAlgebra (v : (P).Assignment Γ)
    (b : BooleanNakanoSpace μ p) (hb : 0 ≤ b) (hbA : b ∈ dcl[A])
    (hu : ∀ i, σ (proj[S[A]] (v i).1).scalar ≤ σ b.scalar) :
    H[S[rationalLinearSliceParameters hp A v],b] =
      exponentAndSliceLawAlgebra S[A] b (fun i => proj[S[A]] (v i).1) := by
  let u (i : Fin n) := proj[S[A]] (v i).1
  let E := range (conditionalScaleSupportExponent b).cut
  let D := conditionalQuantileCuts ν[b] hν[b] H[S[A],b] hH[S[A],b] Z[b,u]
  have hcuts : {c : Iic (σ b.scalar) | ∃ f ∈ S[rationalLinearSliceParameters hp A v],
      ∃ r : ℚ, c = (supportRatio b f).cut r} = D := by
    ext c
    simp only [Set.mem_setOf_eq, rationalLinearSliceParameters, realBallParameters_ballParametersOfVectors]
    constructor
    · rintro ⟨_, ⟨⟨q, t⟩, rfl⟩, r, rfl⟩
      refine ⟨q, t.1, t.2.1, t.2.2, r, ?_⟩
      rw [(rationalLinearSlice_ratio_at_definableAnchor hp hK hM hfull hsat hκ hhom hA v b hb hbA hu q t).2]
    · rintro ⟨q, t, ht₀, ht₁, r, rfl⟩
      let t₀ : Levels := ⟨t, ht₀, ht₁⟩
      refine ⟨_, mem_range_self (q, t₀), r, ?_⟩
      rw [(rationalLinearSlice_ratio_at_definableAnchor hp hK hM hfull hsat hκ hhom hA v b hb hbA hu q t₀).2]
  unfold supportRatioAlgebra
  rw [hcuts]
  change booleanSigmaClosure (E ∪ D) = booleanSigmaClosure (E ∪ (booleanSigmaClosure D : Set _))
  apply le_antisymm
  · apply booleanSigmaClosure_le (booleanSigmaClosure_countableSupClosed _)
    rintro c (hc | hc)
    · exact subset_booleanSigmaClosure (Or.inl hc)
    · exact subset_booleanSigmaClosure (Or.inr (subset_booleanSigmaClosure hc))
  · apply booleanSigmaClosure_le (booleanSigmaClosure_countableSupClosed _)
    rintro c (hc | hc)
    · exact subset_booleanSigmaClosure (Or.inl hc)
    · exact (booleanSigmaClosure_le (booleanSigmaClosure_countableSupClosed _)
        (fun _ hd => subset_booleanSigmaClosure (Or.inr hd))) hc

set_option maxHeartbeats 1400000 in
/-- The product description at any definable covering anchor that generates
the support of the rational linear slice family. -/
theorem realDefinableClosure_rationalLinearSlices_iff_exponentAndSliceLawProduct
    (v : (P).Assignment Γ) (b : BooleanNakanoSpace μ p)
    (hb : 0 ≤ b) (hbA : b ∈ dcl[A])
    (hbR : b ∈ ClosedBanachSublattice.generated S[rationalLinearSliceParameters hp A v])
    (hs : σ b.scalar = parameterSupport S[rationalLinearSliceParameters hp A v])
    (hu : ∀ i, σ (proj[S[A]] (v i).1).scalar ≤ σ b.scalar) (f : BooleanNakanoSpace μ p) :
    f ∈ dcl[rationalLinearSliceParameters hp A v] ↔
      ∃ h : Rel[b],
        (∀ r : ℚ, h.cut r ∈ exponentAndSliceLawAlgebra S[A] b (fun i => proj[S[A]] (v i).1)) ∧
        weightModular[b] h < ⊤ ∧ f.scalar = fromSupportScalar b h := by
  let R := rationalLinearSliceParameters hp A v
  have hR : Cardinal.mk (Σ r, LiftedSubsetNames Model R r) < κ :=
    (Cardinal.mk_le_aleph0_iff.mpr (countable_rationalLinearSliceNames hp A v)).trans_lt hκ
  have htrace := (parameterRatioAlgebra_restrictions S[R] K.compact.measurableSet hfull b hbR hb).1.trans
    (supportRatioAlgebra_rationalLinearSlices_eq_exponentAndSliceLawAlgebra
      hp hK hM hfull hsat hκ hhom hA v b hb hbA hu)
  constructor
  · intro hf
    have hband := mem_eventBand_iff.mp
      (realDefinableClosure_subset_parameterBand hp hK hM hsat hκ R hhom hR hf)
    have hfSupp : σ f.scalar ≤ σ b.scalar := hband.trans_eq hs.symm
    have hmod : weightModular[b] (supportRatio b f) < ⊤ :=
      (supportRatio_spec b f hfSupp).2.trans_lt f.finite_modular
    have hmul : f.scalar = fromSupportScalar b (supportRatio b f) := by
      rw [fromSupportScalar_supportRatio, (eventProjection_eq_self_iff _ _).mpr hfSupp]
    refine ⟨supportRatio b f, fun r => ?_, hmod, hmul⟩
    rw [← htrace]
    exact supportRatio_cut_mem_of_realDefinableClosure hp R hK hM hfull hsat hhom hκ hR b hb hbR f hf r
  · rintro ⟨h, hcuts, _, hmul⟩
    have hfSupp : σ f.scalar ≤ σ b.scalar := by
      rw [hmul, (fromSupportScalar_spec b h).1]
      exact (booleanScalarSupport joins joinLUB h).2
    have he := supportRatio_eq_of_scalar_eq_fromSupportScalar b f h hmul
    apply realDefinableClosure_of_measurable_supportRatio hp hsat hhom hκ.le R hR
      K.compact.measurableSet hfull b f hb hbR ((mem_principalBand_iff_support_le b f).mpr hfSupp)
    intro r
    rw [htrace, he]
    exact hcuts r

set_option maxHeartbeats 1350000 in
/-- The coordinate support sum is a nonzero covering anchor in the
generated lattice of the rational slices, and its support is their join. -/
theorem coordinateSliceSupportSum_rationalLinearBase (v : (P).Assignment Γ)
    (e : ℕ → Fin n × Levels) (he : Function.Surjective e)
    (hu : ∃ i, proj[S[A]] (v i).1 ≠ 0) :
    let b := coordinateSliceSupportSum S[A] (fun i => (v i).1) e
    0 ≤ b ∧ b ≠ 0 ∧ b ∈ dcl[A] ∧
      b ∈ ClosedBanachSublattice.generated S[rationalLinearSliceParameters hp A v] ∧
      σ b.scalar = parameterSupport S[rationalLinearSliceParameters hp A v] ∧
      ∀ i, σ (proj[S[A]] (v i).1).scalar ≤ σ b.scalar := by
  intro b
  let R := rationalLinearSliceParameters hp A v
  have hg (i : Fin n) (t : Levels) : slice[S[A],(v i).1,t] ∈ dcl[A] :=
    conditionalSlice_mem_realDefinableClosure hp A hK hM hfull hsat hhom hκ hA (v i).1
      (t.1 : ℝ) t.2.1 t.2.2
  obtain ⟨_, _, hb, hb₀, hbD, hbGen, _, hcover⟩ := coordinateSliceSupportSum_spec
    (A := A) (B := A) hp hK hM hfull hsat hhom hκ hA hA Subset.rfl (fun i => (v i).1) hg e he hu
  have hbR : b ∈ ClosedBanachSublattice.generated S[R] := by
    apply ClosedBanachSublattice.generated_minimal _ _ hbGen
    rintro _ ⟨j, rfl⟩
    apply ClosedBanachSublattice.subset_generated
    rw [show S[R] = range (rationalLinearSlice hp A v) from realBallParameters_ballParametersOfVectors _]
    refine ⟨(Pi.single (e j).1 1, (e j).2), ?_⟩
    unfold rationalLinearSlice
    rw [rationalLinearVector_single]
  have hcov (i : Fin n) : σ (proj[S[A]] (v i).1).scalar ≤ σ b.scalar :=
    (mem_principalBand_iff_support_le _ _).mp (hcover i)
  refine ⟨hb, hb₀, hbD, hbR, le_antisymm (anchorSupport_le_parameterSupport hbR) ?_, hcov⟩
  apply iSup_le
  intro f
  have hR : S[R] = range (rationalLinearSlice hp A v) := realBallParameters_ballParametersOfVectors _
  have hf := (Set.ext_iff.mp hR f.1).mp f.2
  obtain ⟨⟨q, t⟩, hq⟩ := hf
  exact hq ▸ (rationalLinearSlice_ratio_at_definableAnchor hp hK hM hfull hsat hκ hhom hA v b hb hbD hcov q t).1

set_option maxHeartbeats 1500000 in
/-- Proposition 10.9. The support sum supplies the finite weighted algebra
on which the real slice base is exactly the space of measurable multiples. -/
theorem realSliceBase_eq_weightedProducts (v : (P).Assignment Γ)
    (e : ℕ → Fin n × Levels) (he : Function.Surjective e)
    (hu : ∃ i, proj[S[A]] (v i).1 ≠ 0) :
    let b := coordinateSliceSupportSum S[A] (fun i => (v i).1) e
    0 ≤ b ∧ b ≠ 0 ∧ b ∈ ClosedBanachSublattice.generated S[rationalLinearSliceParameters hp A v] ∧
    (∀ a : BooleanNakanoSpace μ p, 0 ≤ a → a ∈ dcl[A] →
      (∀ i, σ (proj[S[A]] (v i).1).scalar ≤ σ a.scalar) →
      ∃ d : Iic (σ a.scalar), d.val = σ b.scalar ∧
        IsLeast {c : Iic (σ a.scalar) | c ∈ H[S[A],a] ∧ ∀ i, σ (proj[S[A]] (v i).1).scalar ≤ c.val} d) ∧
    dcl[rationalLinearSliceParameters hp A v] = {f | ∃ h : Rel[b],
      (∀ r : ℚ, h.cut r ∈ exponentAndSliceLawAlgebra S[A] b (fun i => proj[S[A]] (v i).1)) ∧
      weightModular[b] h < ⊤ ∧ f.scalar = fromSupportScalar b h} := by
  intro b
  obtain ⟨hb, hb₀, hbA, hbR, hs, hcov⟩ := coordinateSliceSupportSum_rationalLinearBase
    hp hK hM hfull hsat hκ hhom hA v e he hu
  refine ⟨hb, hb₀, hbR, ?_, ?_⟩
  · intro a ha haA haCov
    obtain ⟨d, hd, hleast⟩ := coordinateSliceSupport_isLeast hp hK hM hfull hsat hhom hκ hA
      (fun i => (v i).1) a ha haA haCov
    exact ⟨d, hd.trans (support_coordinateSliceSupportSum S[A] (fun i => (v i).1) e he).symm, hleast⟩
  · ext f
    exact realDefinableClosure_rationalLinearSlices_iff_exponentAndSliceLawProduct
      hp hK hM hfull hsat hκ hhom hA v b hb hbA hbR hs hcov f

set_option maxHeartbeats 1050000 in
/-- Every integrable multiplier measurable over the exponent and law algebra
gives a vector in the real slice base. -/
theorem exists_realSliceVector_of_weightedProduct (v : (P).Assignment Γ)
    (e : ℕ → Fin n × Levels) (he : Function.Surjective e) (hu : ∃ i, proj[S[A]] (v i).1 ≠ 0)
    (h : Rel[coordinateSliceSupportSum S[A] (fun i => (v i).1) e])
    (hcuts : ∀ r : ℚ, h.cut r ∈ exponentAndSliceLawAlgebra S[A]
      (coordinateSliceSupportSum S[A] (fun i => (v i).1) e) (fun i => proj[S[A]] (v i).1))
    (hfinite : weightModular[coordinateSliceSupportSum S[A] (fun i => (v i).1) e] h < ⊤) :
    ∃ f ∈ dcl[rationalLinearSliceParameters hp A v],
      f.scalar = fromSupportScalar (coordinateSliceSupportSum S[A] (fun i => (v i).1) e) h := by
  let b := coordinateSliceSupportSum S[A] (fun i => (v i).1) e
  let f : X := ⟨fromSupportScalar b h, (fromSupportScalar_spec b h).2.trans_lt hfinite⟩
  have heq := (realSliceBase_eq_weightedProducts hp hK hM hfull hsat hκ hhom hA v e he hu).2.2.2.2
  exact ⟨f, (Set.ext_iff.mp heq f).mpr ⟨h, hcuts, hfinite, rfl⟩, rfl⟩

end
end NakanoLattices.BooleanNakanoSpace
