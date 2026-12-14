import NakanoLattices.CanonicalBases.DefinableSlices
import NakanoLattices.CanonicalBases.SliceSupportSum
import NakanoLattices.CanonicalBases.SliceTermRatios
import NakanoLattices.Conditioning.ConditionalMinimalLaw
import NakanoLattices.Nondividing.FiniteTupleCriterion
import NakanoLattices.Stability.FiniteBandDecomposition
import NakanoLattices.Stability.QuantifierFreeEstimate

/-! The rational linear forms in the conditional slice criterion. -/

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
local notation "joins" => fun f : ℕ → _ => ⨆ n, f n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "σ" => booleanScalarSupport joins joinLUB
local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤
local notation "Θ" => cutModular (m := μ) (p := p)
local notation "bound" => cutModular_toReal_le_modularBound (m := μ) L hp
local notation "diffBound" => abs_cutModular_toReal_sub_le_on_ball (m := μ) L hp
local notation "S[" A "]" => realBallParameters A
local notation "s[" A "]" => parameterSupport S[A]
local notation "dcl[" A "]" => realDefinableClosure («Θ» := Θ) (hbound := bound) (hdiff := diffBound) A
local notation "proj[" A "]" => eventProjection (s[A])
local notation "H[" A "," a "]" => supportRatioAlgebra S[A] a
local notation "hH[" A "," a "]" => supportRatioAlgebra_countablyClosed S[A] a
local notation "Q[" A "," a "]" => booleanConditionalLowerQuantile (conditionalScaleSupportMeasure a)
  (conditionalScaleSupportMeasure_finite a) H[A,a] hH[A,a]
local notation "Levels" => {t : ℚ // 0 < (t : ℝ) ∧ (t : ℝ) < 1}
local notation "slice[" A "," f "," t "]" => conditionalSlice S[A] f (t.1 : ℝ) t.2.1 t.2.2
local notation "param[" A "]" => liftedSubsetParameter M A
local notation "ND[" A "," B "](" v ")" => DoesNotDivideOverInExtensions (param[A]) (realizedType P (param[B]) v)

local instance sliceCriterionIdeal (d : C) : CompleteBooleanAlgebra (Iic d) :=
  principalIdealCompleteBooleanAlgebra d

private theorem cdf_jointBorelApply_eq_lawIndicator
    (ν : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ j, f j)) (hν : ν.mass ⊤ ≠ ∞)
    (H : BooleanSubalgebra C) (hH : IsCountableSupClosed joins H)
    (Z : Fin n → Scalar) (F : (Fin n → ℝ) → ℝ) (hF : Measurable F) (r : ℚ) :
    booleanConditionalCDF ν hν H hH (intrinsicJointBorelApply joins joinLUB Z F hF) r =
      booleanConditionalLawIndicator Z ν hν H hH (F ⁻¹' Iic (r : ℝ)) (hF measurableSet_Iic) := by
  let β := intrinsicJointBorel joins joinLUB Z
  have he : (booleanScalarEvaluation joins joinLUB (intrinsicJointBorelApply joins joinLUB Z F hF)).value
      (Iic (r : ℝ)) measurableSet_Iic = β.value (F ⁻¹' Iic (r : ℝ)) (hF measurableSet_Iic) := by
    rw [intrinsicJointBorelApply, booleanScalarEvaluation_coordinate]
    rfl
  rw [booleanConditionalCDF, he]
  unfold booleanConditionalLawIndicator booleanConditionalLaw booleanEventProbability
  exact conditionalExpectation_eq_of_input_eq ν hν H hH (booleanScalarIndicator_coordinate β _ _) _ _

variable {K : CompactNakanoRange} (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
  (hM : (atomlessCompactRangeTheory L K).Models (originalBallStructure (m := μ) L hp).toPrestructure)
  (hfull : (booleanScalarEvaluation (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)
    p.scalar).value K.values K.compact.measurableSet = ⊤)
  {κ : Cardinal.{u}} (hsat : IsSaturated (originalBallStructure (m := μ) L hp).toPrestructure κ)
  (hκ : Cardinal.aleph0 < κ) (hhom : IsStronglyHomogeneous (originalBallStructure (m := μ) L hp) κ)
  {A B : ∀ r, Set (ClosedBall (BooleanNakanoSpace μ p) r)} (hAB : ∀ r, A r ⊆ B r)
  (hA : Cardinal.mk (Σ r, LiftedSubsetNames (originalBallStructure (m := μ) L hp) A r) < κ)
  (hB : Cardinal.mk (Σ r, LiftedSubsetNames (originalBallStructure (m := μ) L hp) B r) < κ)

include hK hM hfull hsat hκ hhom hAB hA hB

set_option maxHeartbeats 800000 in
/-- Dividing a definable slice over the larger base by a covering anchor
from the smaller base gives a quantile measurable over the smaller algebra. -/
theorem lowerQuantile_cut_mem_of_definableSlice (a f : BooleanNakanoSpace μ p)
    (ha : 0 ≤ a) (haA : a ∈ ClosedBanachSublattice.generated S[A])
    (hcover : σ (proj[B] f).scalar ≤ σ a.scalar)
    (t : Levels) (ht : slice[B,f,t] ∈ dcl[A]) (r : ℚ) :
    (Q[B,a] (supportRatio a (proj[B] f)) (t.1 : ℝ) t.2.1 t.2.2).cut r ∈ H[A,a] := by
  have haD : a ∈ dcl[A] := generated_realBallParameters_subset_realDefinableClosure
    («Θ» := Θ) (hbound := bound) (hdiff := diffBound) hsat hhom hκ.le A hA haA
  have haB : a ∈ ClosedBanachSublattice.generated S[B] :=
    (ClosedBanachSublattice.generated_minimal _ (fun _ hx =>
      ClosedBanachSublattice.subset_generated _ (realBallParameters_mono hAB hx))) haA
  have haBD : a ∈ dcl[B] := generated_realBallParameters_subset_realDefinableClosure
    («Θ» := Θ) (hbound := bound) (hdiff := diffBound) hsat hhom hκ.le B hB haB
  obtain ⟨_, htrace⟩ := supportRatioAlgebra_eq_trace_of_definableAnchor hp A
    hK hM hfull hsat hhom hκ hA a ha haD
  rw [← conditionalSliceAtAnchor_ratio S[B] a _ hcover,
    ← conditionalSlice_eq_at_definableAnchor hp B hK hM hfull hsat hhom hκ hB
      a f ha haBD hcover, htrace]
  exact supportRatio_cut_mem_of_definableDenominator hp A hK hM hfull hsat hhom hκ hA a _ haD ht r

set_option maxHeartbeats 800000 in
omit hK hM hfull hsat hκ hhom hAB hA hB in
private theorem exists_sliceCriterionAnchor (v : (P).Assignment Γ) :
    ∃ a ∈ ClosedBanachSublattice.generated S[A], 0 ≤ a ∧ ∀ i, σ (proj[A] (v i).1).scalar ≤ σ a.scalar := by
  obtain ⟨a, haA, ha, hc, _⟩ := exists_parameterCoveringAnchor S[A] (fun i => proj[A] (v i).1)
    (fun i => (support_eventProjection (s[A]) (v i).1).trans_le inf_le_left)
  exact ⟨a, haA, ha, fun i => (mem_principalBand_iff_support_le _ _).mp (hc i)⟩

set_option maxHeartbeats 1000000 in
/-- If the projections of a vector agree and its ratio is a Borel function
of the common supported tuple, agreement of the joint laws gives equal slices. -/
theorem conditionalSlice_eq_of_supportConditionalLawAgreement
    (a f : BooleanNakanoSpace μ p) (ha : 0 ≤ a) (haA : a ∈ ClosedBanachSublattice.generated S[A])
    (hu : proj[B] f = proj[A] f) (hf : σ (proj[A] f).scalar ≤ σ a.scalar)
    (u : Fin n → BooleanNakanoSpace μ p) (hlaw : SupportConditionalLawAgreement S[A] S[B] a u u)
    (F : (Fin n → ℝ) → ℝ) (hF : Measurable F)
    (hratio : supportRatio a (proj[A] f) =
      intrinsicJointBorelApply joins joinLUB (fun i => supportRatio a (u i)) F hF)
    (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    conditionalSlice S[B] f t ht₀ ht₁ = conditionalSlice S[A] f t ht₀ ht₁ := by
  have haD : a ∈ dcl[A] := generated_realBallParameters_subset_realDefinableClosure
    («Θ» := Θ) (hbound := bound) (hdiff := diffBound) hsat hhom hκ.le A hA haA
  have haB : a ∈ ClosedBanachSublattice.generated S[B] :=
    (ClosedBanachSublattice.generated_minimal _ (fun _ hx =>
      ClosedBanachSublattice.subset_generated _ (realBallParameters_mono hAB hx))) haA
  have haBD : a ∈ dcl[B] := generated_realBallParameters_subset_realDefinableClosure
    («Θ» := Θ) (hbound := bound) (hdiff := diffBound) hsat hhom hκ.le B hB haB
  have hfB : σ (proj[B] f).scalar ≤ σ a.scalar := hu.symm ▸ hf
  rw [conditionalSlice_eq_at_definableAnchor hp B hK hM hfull hsat hhom hκ hB a f ha haBD hfB,
    conditionalSlice_eq_at_definableAnchor hp A hK hM hfull hsat hhom hκ hA a f ha haD hf]
  apply ext
  rw [conditionalSliceAtAnchor_scalar, conditionalSliceAtAnchor_scalar]
  apply congrArg (fromSupportScalar a)
  apply IntrinsicRationalScalar.ext
  intro r
  rw [booleanConditionalLowerQuantile_cut, booleanConditionalLowerQuantile_cut, hu, hratio,
    cdf_jointBorelApply_eq_lawIndicator, cdf_jointBorelApply_eq_lawIndicator]
  exact congrArg (fun z => booleanStrictLowerCut z t) (hlaw.indicator (hF measurableSet_Iic))

set_option maxHeartbeats 1100000 in
/-- The converse in Theorem 10.4. Definable rational linear slices recover
the projections first and the joint law on a common original support second. -/
theorem realizedType_doesNotDivide_of_definable_rationalLinearSlices (v : (P).Assignment Γ)
    (h : ∀ (q : Fin n → ℚ) (t : Levels),
      slice[B,rationalLinearVector q (fun i => (v i).1),t] ∈ dcl[A]) : ND[A,B](v) := by
  have hcoord (i : Fin n) (t : Levels) : slice[B,(v i).1,t] ∈ dcl[A] := by
    have hi := h (Pi.single i 1) t
    rw [rationalLinearVector_single] at hi
    exact hi
  have hproj : ∀ i : Fin n, proj[A] (v i).1 = proj[B] (v i).1 :=
    parameterProjections_eq_of_coordinateSlices_mem_realDefinableClosure (ι := Fin n)
      hp hK hM hfull hsat hhom hκ hA hB (realBallParameters_mono hAB) (fun i => (v i).1) hcoord
  obtain ⟨a, haA, ha, hcover⟩ := exists_sliceCriterionAnchor hp (A := A) v
  apply (realizedType_doesNotDivide_iff_bandLaw_of_generatedAnchor
    hp hK hM hfull hsat hκ hhom hAB hA hB v a ha haA hcover).mpr
  let u := fun i => proj[A] (v i).1
  let Z := fun i => supportRatio a (u i)
  have hKH : H[A,a] ≤ H[B,a] := supportRatioAlgebra_mono a (realBallParameters_mono hAB)
  let ν := conditionalScaleSupportMeasure a
  let hν := conditionalScaleSupportMeasure_finite a
  refine ⟨fun i => Subtype.ext (hproj i).symm, ?_⟩
  have hLaw : BooleanConditionalLawAgreement Z ν hν H[A,a] H[B,a] hH[A,a] hH[B,a] := by
    apply (booleanConditionalLawAgreement_iff_quantileAlgebra_le ν hν
      H[B,a] hH[B,a] H[A,a] hH[A,a] hKH Z).mpr
    apply (booleanConditionalQuantileAlgebra_le_iff ν hν H[B,a] hH[B,a] H[A,a] hH[A,a] Z).mpr
    intro q t ht₀ ht₁ r
    let f := rationalLinearVector q (fun i => (v i).1)
    have hf : proj[B] f = rationalLinearVector q u := by
      rw [show proj[B] f = rationalLinearVector q (fun i => proj[B] (v i).1) from
        eventProjection_rationalLinearVector _ _ _]
      exact congrArg (rationalLinearVector q) (funext fun i => (hproj i).symm)
    have hfa : σ (proj[B] f).scalar ≤ σ a.scalar := by
      rw [hf]
      exact support_rationalLinearVector_le _ _ _ hcover
    have hratio : supportRatio a (proj[B] f) = booleanScalarRationalLinearForm Z q := by
      rw [hf]
      exact supportRatio_rationalLinearVector a q u
    rw [← hratio]
    exact lowerQuantile_cut_mem_of_definableSlice hp hK hM hfull hsat hκ hhom hAB hA hB
      a f ha haA hfa ⟨t, ht₀, ht₁⟩ (h q ⟨t, ht₀, ht₁⟩) r
  exact hLaw

set_option maxHeartbeats 1100000 in
/-- Nondividing gives equal rational linear slices at every real interior level. -/
theorem rationalLinearSlices_eq_of_realizedType_doesNotDivide (v : (P).Assignment Γ)
    (h : ND[A,B](v)) (q : Fin n → ℚ) (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    conditionalSlice S[B] (rationalLinearVector q (fun i => (v i).1)) t ht₀ ht₁ =
      conditionalSlice S[A] (rationalLinearVector q (fun i => (v i).1)) t ht₀ ht₁ := by
  obtain ⟨a, haA, ha, hcover⟩ := exists_sliceCriterionAnchor hp (A := A) v
  obtain ⟨he, hLaw⟩ := (realizedType_doesNotDivide_iff_bandLaw_of_generatedAnchor
    hp hK hM hfull hsat hκ hhom hAB hA hB v a ha haA hcover).mp h
  let f := rationalLinearVector q (fun i => (v i).1)
  let u := fun i => proj[A] (v i).1
  have hf : proj[A] f = rationalLinearVector q u := eventProjection_rationalLinearVector _ _ _
  have hu : proj[B] f = proj[A] f := by
    rw [eventProjection_rationalLinearVector, hf]
    exact congrArg (rationalLinearVector q) (funext fun i => congrArg Subtype.val (he i))
  have hfA : σ (proj[A] f).scalar ≤ σ a.scalar := by
    rw [hf]
    exact support_rationalLinearVector_le _ _ _ hcover
  have hratio : supportRatio a (proj[A] f) = booleanScalarRationalLinearForm (fun i => supportRatio a (u i)) q := by
    rw [hf]
    exact supportRatio_rationalLinearVector a q u
  exact conditionalSlice_eq_of_supportConditionalLawAgreement hp hK hM hfull hsat hκ hhom hAB hA hB
    a f ha haA hu hfA u hLaw (rationalLinearForm q) (measurable_rationalLinearForm q) hratio t ht₀ ht₁

set_option maxHeartbeats 1100000 in
/-- The three conditions of Theorem 10.4 restricted to rational linear forms. -/
theorem realizedType_doesNotDivide_iff_rationalLinearSlices (v : (P).Assignment Γ) :
    let f := fun q => rationalLinearVector q (fun i => (v i).1)
    let same := ∀ q (t : Levels), slice[B,f q,t] = slice[A,f q,t]
    let definable := ∀ q (t : Levels), slice[B,f q,t] ∈ dcl[A]
    (ND[A,B](v) ↔ same) ∧ (same ↔ definable) := by
  intro f same definable
  have h₁ : ND[A,B](v) → same := fun hn q t =>
    rationalLinearSlices_eq_of_realizedType_doesNotDivide hp hK hM hfull hsat hκ hhom hAB hA hB
      v hn q (t.1 : ℝ) t.2.1 t.2.2
  have h₂ : same → definable := fun he q t => (he q t).symm ▸
    conditionalSlice_mem_realDefinableClosure hp A hK hM hfull hsat hhom hκ hA (f q) (t.1 : ℝ) t.2.1 t.2.2
  have h₃ : definable → ND[A,B](v) :=
    realizedType_doesNotDivide_of_definable_rationalLinearSlices hp hK hM hfull hsat hκ hhom hAB hA hB v
  exact ⟨⟨h₁, h₃ ∘ h₂⟩, ⟨h₂, h₁ ∘ h₃⟩⟩

set_option maxHeartbeats 1100000 in
/-- For a one-variable type, measurability of the identity quantiles alone
recovers the conditional law and hence nondividing. -/
theorem realizedType_doesNotDivide_of_definable_identitySlices
    {Δ : Context (nakanoSignature L) 1} (v : (P).Assignment Δ)
    (h : ∀ t : Levels, slice[B,(v 0).1,t] ∈ dcl[A]) : ND[A,B](v) := by
  have hcoord (i : Fin 1) (t : Levels) : slice[B,(v i).1,t] ∈ dcl[A] := by
    rw [Fin.fin_one_eq_zero i]
    exact h t
  have hproj : ∀ i : Fin 1, proj[A] (v i).1 = proj[B] (v i).1 :=
    parameterProjections_eq_of_coordinateSlices_mem_realDefinableClosure (ι := Fin 1)
      hp hK hM hfull hsat hhom hκ hA hB (realBallParameters_mono hAB) (fun i => (v i).1) hcoord
  obtain ⟨a, haA, ha, hcover⟩ := exists_sliceCriterionAnchor hp (A := A) v
  apply (realizedType_doesNotDivide_iff_bandLaw_of_generatedAnchor
    hp hK hM hfull hsat hκ hhom hAB hA hB v a ha haA hcover).mpr
  let Z := supportRatio a (proj[A] (v 0).1)
  have hZ : (fun i : Fin 1 => supportRatio a (proj[A] (v i).1)) = fun _ => Z := by
    funext i
    rw [Fin.fin_one_eq_zero i]
  have hKH : H[A,a] ≤ H[B,a] := supportRatioAlgebra_mono a (realBallParameters_mono hAB)
  let ν := conditionalScaleSupportMeasure a
  let hν := conditionalScaleSupportMeasure_finite a
  refine ⟨fun i => Subtype.ext (hproj i).symm, ?_⟩
  change BooleanConditionalLawAgreement (fun i => supportRatio a (proj[A] (v i).1))
    ν hν H[A,a] H[B,a] hH[A,a] hH[B,a]
  rw [hZ]
  apply (booleanConditionalLawAgreement_iff_singleQuantileCuts ν hν
    H[B,a] hH[B,a] H[A,a] hH[A,a] hKH Z).mpr
  intro t ht₀ ht₁ r
  have hvB : σ (proj[B] (v 0).1).scalar ≤ σ a.scalar := (hproj 0).symm ▸ hcover 0
  have hcuts := lowerQuantile_cut_mem_of_definableSlice hp hK hM hfull hsat hκ hhom hAB hA hB
    a (v 0).1 ha haA hvB ⟨t, ht₀, ht₁⟩ (h ⟨t, ht₀, ht₁⟩) r
  rwa [← hproj 0] at hcuts

set_option maxHeartbeats 950000 in
/-- The three conditions of Theorem 10.4 for the identity term of a single variable. -/
theorem realizedType_doesNotDivide_iff_identitySlices
    {Δ : Context (nakanoSignature L) 1} (v : (P).Assignment Δ) :
    let same := ∀ t : Levels, slice[B,(v 0).1,t] = slice[A,(v 0).1,t]
    let definable := ∀ t : Levels, slice[B,(v 0).1,t] ∈ dcl[A]
    (ND[A,B](v) ↔ same) ∧ (same ↔ definable) := by
  intro same definable
  have h₁ : ND[A,B](v) → same := fun hn t => by
    simpa only [rationalLinearVector_single] using
      rationalLinearSlices_eq_of_realizedType_doesNotDivide hp hK hM hfull hsat hκ hhom hAB hA hB
        v hn (Pi.single 0 1) (t.1 : ℝ) t.2.1 t.2.2
  have h₂ : same → definable := fun he t => (he t).symm ▸
    conditionalSlice_mem_realDefinableClosure hp A hK hM hfull hsat hhom hκ hA (v 0).1 (t.1 : ℝ) t.2.1 t.2.2
  have h₃ : definable → ND[A,B](v) :=
    realizedType_doesNotDivide_of_definable_identitySlices hp hK hM hfull hsat hκ hhom hAB hA hB v
  exact ⟨⟨h₁, h₃ ∘ h₂⟩, ⟨h₂, h₁ ∘ h₃⟩⟩

set_option maxHeartbeats 1000000 in
omit hK hM hfull hsat hκ hhom hAB hA hB in
/-- A rational linear form is realized by a parameter-free lattice term at a suitable radius. -/
theorem exists_term_realize_eq_rationalLinearVector (q : Fin n → ℚ) (v : (P).Assignment Γ) :
    ∃ r, ∃ τ : Term (nakanoSignature L) Γ r,
      (τ.realize P v).1 = rationalLinearVector q (fun i => (v i).1) := by
  have h (S : Finset (Fin n)) : ∃ r, ∃ τ : Term (nakanoSignature L) Γ r,
      (τ.realize P v).1 = ∑ i ∈ S, (q i : ℝ) • (v i).1 := by
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨(1 : BallRadius), .func (.zero 1) (fun i => i.elim0), ?_⟩
      change (0 : X) = _
      exact Finset.sum_empty.symm
    | @insert i S hi ih =>
      obtain ⟨r, τ, hτ⟩ := ih
      let ri : BallRadius := Γ i
      obtain ⟨N, hN⟩ := exists_nat_ge ((q i).nnabs * ((ri : ℕ) : ℚ≥0))
      let m : BallRadius := ⟨N + 1, Nat.succ_pos N⟩
      have hm : (q i).nnabs * ((ri : ℕ) : ℚ≥0) ≤ ((m : ℕ) : ℚ≥0) :=
        hN.trans (by exact_mod_cast Nat.le_succ N)
      let k := max m r
      let x : Term (nakanoSignature L) Γ m := .func
        (.smul (q i) ri m hm) (fun _ => .variable (.ofIndex i))
      let left : Term (nakanoSignature L) Γ k := .func (.inclusion (le_max_left m r)) (fun _ => x)
      let right : Term (nakanoSignature L) Γ k := .func (.inclusion (le_max_right m r)) (fun _ => τ)
      let args : ∀ j : Fin 2, Term (nakanoSignature L) Γ (![k, k] j) :=
        fun j => Fin.cases left (fun j' => Fin.cases right (fun j'' => j''.elim0) j') j
      refine ⟨k + k, .func (.add k) args, ?_⟩
      change (q i : ℝ) • (v i).1 + (τ.realize P v).1 = _
      rw [hτ, Finset.sum_insert hi]
  exact h Finset.univ

set_option maxHeartbeats 1300000 in
/-- Nondividing preserves all lattice-term slices, at every real interior level. -/
theorem latticeTermSlices_eq_of_realizedType_doesNotDivide (v : (P).Assignment Γ)
    (h : ND[A,B](v)) {r : BallRadius} (τ : Term (nakanoSignature L) Γ r)
    (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    conditionalSlice S[B] (τ.realize P v).1 t ht₀ ht₁ =
      conditionalSlice S[A] (τ.realize P v).1 t ht₀ ht₁ := by
  obtain ⟨a, haA, ha, hcover⟩ := exists_sliceCriterionAnchor hp (A := A) v
  obtain ⟨he, hLaw⟩ := (realizedType_doesNotDivide_iff_bandLaw_of_generatedAnchor
    hp hK hM hfull hsat hκ hhom hAB hA hB v a ha haA hcover).mp h
  let f := (τ.realize P v).1
  let b (i : Fin n) := projectBall (s[A]) (v i)
  let u (i : Fin n) := (b i).1
  let term := eraseBallTerm τ
  have hproj : proj[A] f = (τ.realize P b).1 := eventProjection_realize hp τ (s[A]) v
  have hu : proj[B] f = proj[A] f := by
    rw [show proj[B] f = (τ.realize P (fun i => projectBall (s[B]) (v i))).1 from
      eventProjection_realize hp τ (s[B]) v, hproj]
    exact congrArg (fun w => (τ.realize P w).1) (funext he)
  have hfix : (fun i : Fin n => projectBall (σ a.scalar) (b i)) = b := by
    funext i
    exact Subtype.ext ((eventProjection_eq_self_iff _ _).mpr (hcover i))
  have hfA : σ (proj[A] f).scalar ≤ σ a.scalar := by
    rw [hproj, ← eventProjection_eq_self_iff, eventProjection_realize hp τ, hfix]
  have hratio : supportRatio a (proj[A] f) =
      intrinsicJointBorelApply joins joinLUB (fun i => supportRatio a (u i))
        (fun z : Fin n → ℝ => term.eval z) (continuous_realTerm term).measurable := by
    rw [hproj, ← eraseBallTerm_eval hp b τ]
    exact supportRatio_termEval a ha term u
  exact conditionalSlice_eq_of_supportConditionalLawAgreement hp hK hM hfull hsat hκ hhom hAB hA hB
    a f ha haA hu hfA u hLaw _ (continuous_realTerm term).measurable hratio t ht₀ ht₁

set_option maxHeartbeats 1200000 in
/-- Theorem 10.4 for all parameter-free lattice terms at rational levels. -/
theorem realizedType_doesNotDivide_iff_latticeTermSlices (v : (P).Assignment Γ) :
    let same := ∀ {r : BallRadius} (τ : Term (nakanoSignature L) Γ r) (t : Levels),
      slice[B,(τ.realize P v).1,t] = slice[A,(τ.realize P v).1,t]
    let definable := ∀ {r : BallRadius} (τ : Term (nakanoSignature L) Γ r) (t : Levels),
      slice[B,(τ.realize P v).1,t] ∈ dcl[A]
    (ND[A,B](v) ↔ same) ∧ (same ↔ definable) := by
  intro same definable
  have h₁ : ND[A,B](v) → same := fun hn _ τ t =>
    latticeTermSlices_eq_of_realizedType_doesNotDivide hp hK hM hfull hsat hκ hhom hAB hA hB
      v hn τ (t.1 : ℝ) t.2.1 t.2.2
  have h₂ : same → definable := fun he _ τ t => (he τ t).symm ▸
    conditionalSlice_mem_realDefinableClosure hp A hK hM hfull hsat hhom hκ hA
      (τ.realize P v).1 (t.1 : ℝ) t.2.1 t.2.2
  have h₃ : definable → ND[A,B](v) := by
    intro hd
    apply realizedType_doesNotDivide_of_definable_rationalLinearSlices hp hK hM hfull hsat hκ hhom hAB hA hB v
    intro q t
    obtain ⟨r, τ, hτ⟩ := exists_term_realize_eq_rationalLinearVector hp q v
    simpa only [hτ] using hd τ t
  exact ⟨⟨h₁, h₃ ∘ h₂⟩, ⟨h₂, h₁ ∘ h₃⟩⟩

end
end NakanoLattices.BooleanNakanoSpace
