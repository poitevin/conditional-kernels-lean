import NakanoLattices.ParameterBands.BoundedMultipliers
import NakanoLattices.ParameterBands.CompleteRatioAlgebra
import NakanoLattices.ParameterBands.DefinableSupportTrace

/-! The original parameter algebras after adjoining definable vectors (Corollary 7.16). -/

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

local notation "joins" => fun f : ℕ → _ => ⨆ n, f n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "X" => BooleanNakanoSpace μ p
local notation "σ" => fun x : X => booleanScalarSupport joins joinLUB x.scalar
local notation "eval" => booleanScalarEvaluation joins joinLUB
local instance algebraInvarianceIdeal (e : C) : CompleteBooleanAlgebra (Iic e) :=
  principalIdealCompleteBooleanAlgebra e

/-- Outside a common covering support, a joint test agrees with the exponent
test obtained by substituting zero for every vector coordinate. -/
theorem tupleExponentValue_inf_compl_eq_exponent {n : ℕ} {K : Set ℝ}
    (e : C) (v : Fin n → X) (hv : ∀ i, σ (v i) ≤ e)
    (hK : MeasurableSet K) (B : Set ((Fin n → ℝ) × K)) (hB : MeasurableSet B) :
    ∃ (U : Set ℝ) (hU : MeasurableSet U),
      eᶜ ⊓ tupleExponentValue (fun i => (v i).scalar) p.scalar hK B hB =
        eᶜ ⊓ (eval p.scalar).value U hU := by
  let β := tupleExponentEvaluation (fun i => (v i).scalar) p.scalar
  let W := embedExponent '' B
  have hW : MeasurableSet W := (measurableEmbedding_embedExponent hK).measurableSet_image.mpr hB
  let U : Set ℝ := (fun q : ℝ => ((0 : Fin n → ℝ), q)) ⁻¹' W
  have hU : MeasurableSet U := (measurable_const.prodMk measurable_id) hW
  let E (i : Fin n) : Set ((Fin n → ℝ) × ℝ) := (fun z => z.1 i) ⁻¹' {0}ᶜ
  have hE (i : Fin n) : MeasurableSet (E i) :=
    (measurable_pi_apply i).comp measurable_fst (measurableSet_singleton (0 : ℝ)).compl
  let Z := (⋃ i, E i)ᶜ
  have hZ : MeasurableSet Z := (MeasurableSet.iUnion hE).compl
  have hz : eᶜ ≤ β.value Z hZ := by
    rw [show β.value Z hZ = (β.value (⋃ i, E i) (MeasurableSet.iUnion hE))ᶜ from
      β.map_compl _ _]
    apply compl_le_compl
    by_cases hn : Nonempty (Fin n)
    · letI := hn
      apply (coordinate_isLUB_iUnion β joinLUB E hE).2
      rintro _ ⟨i, rfl⟩
      change β.value (E i) (hE i) ≤ e
      rw [tupleExponentEvaluation_coordinate _ _ i (measurableSet_singleton (0 : ℝ)).compl]
      exact hv i
    · letI := not_nonempty_iff.mp hn
      have h0 : β.value (⋃ i, E i) (MeasurableSet.iUnion hE) = ⊥ := by
        rw [← β.map_empty]
        congr 1
        exact iUnion_of_empty E
      exact h0.trans_le bot_le
  have hEq : W ∩ Z = (Prod.snd ⁻¹' U) ∩ Z := by
    ext z
    apply and_congr_left
    intro hz
    have hz₀ : z.1 = 0 := by
      funext i
      by_contra hi
      exact hz (mem_iUnion.mpr ⟨i, hi⟩)
    change z ∈ W ↔ (0, z.2) ∈ W
    rw [← hz₀]
  refine ⟨U, hU, ?_⟩
  change eᶜ ⊓ β.value W hW = _
  rw [← tupleExponentEvaluation_exponent (fun i => (v i).scalar) p.scalar hU]
  change _ = eᶜ ⊓ β.value (Prod.snd ⁻¹' U) (measurable_snd hU)
  have hs (T : Set ((Fin n → ℝ) × ℝ)) (hT : MeasurableSet T) :
      eᶜ ⊓ β.value (T ∩ Z) (hT.inter hZ) = eᶜ ⊓ β.value T hT := by
    rw [β.map_inter joinLUB _ _ hT hZ, inf_left_comm, inf_eq_left.mpr hz, inf_comm]
  rw [← hs W hW, ← hs (Prod.snd ⁻¹' U) (measurable_snd hU)]
  have hval : β.value (W ∩ Z) (hW.inter hZ) =
      β.value ((Prod.snd ⁻¹' U) ∩ Z) ((measurable_snd hU).inter hZ) := by
    congr 1
  rw [hval]

/-- Enlarging the parameter set preserves the original tests on its old support. -/
theorem parameterRatioAlgebra_le_trace_of_subset {S T : Set X} {K : Set ℝ}
    (hK : MeasurableSet K) (hST : S ⊆ T) (he : parameterSupport S ≤ parameterSupport T) :
    parameterRatioAlgebra S hK ≤ restrictBooleanSubalgebra he (parameterRatioAlgebra T hK) := by
  apply booleanSigmaClosure_le (restrictBooleanSubalgebra_countablyClosed he _
    (parameterRatioAlgebra_countablyClosed T hK))
  rintro c ⟨n, v, hv, B, hB, hhom, hc⟩
  let e := tupleExponentValue (fun i => (v i).scalar) p.scalar hK B hB
  let b : Iic (parameterSupport T) := ⟨parameterSupport T ⊓ e, inf_le_left⟩
  have hgen : ClosedBanachSublattice.generated S ≤ ClosedBanachSublattice.generated T :=
    ClosedBanachSublattice.generated_minimal _ (fun _ hx =>
      ClosedBanachSublattice.subset_generated T (hST hx))
  refine ⟨b, subset_booleanSigmaClosure ⟨n, v, fun i => hgen (hv i), B, hB, hhom, rfl⟩, ?_⟩
  apply Subtype.ext
  change parameterSupport S ⊓ (parameterSupport T ⊓ e) = c.1
  rw [← inf_assoc, inf_eq_left.mpr he, hc]

variable {L : LanguageParameters} {K : CompactNakanoRange}
  (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀) (A : ∀ r, Set (ClosedBall (BooleanNakanoSpace μ p) r))

local notation "M" => originalBallStructure (m := μ) L hp
local notation "P" => (M).toPrestructure
local notation "Θ" => cutModular (m := μ) (p := p)
local notation "hb" => cutModular_toReal_le_modularBound (m := μ) L hp
local notation "hd" => abs_cutModular_toReal_sub_le_on_ball (m := μ) L hp
local notation "S" => realBallParameters A
local notation "D" => realDefinableClosure («Θ» := Θ) (hbound := hb) (hdiff := hd) A
local notation "hKval" => K.compact.measurableSet

set_option maxHeartbeats 1100000 in
private theorem parameterRatioAlgebra_mem_of_definable_test
    (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    (hM : (atomlessCompactRangeTheory L K).Models P)
    (hfull : (eval p.scalar).value K.values hKval = ⊤)
    {κ : Cardinal.{u}} (hsat : IsSaturated P κ) (hhom : IsStronglyHomogeneous M κ)
    (hκ : Cardinal.aleph0 < κ) (hA : Cardinal.mk (Σ r, LiftedSubsetNames M A r) < κ)
    {n : ℕ} (v : Fin n → X) (hv : ∀ i, v i ∈ D)
    (B : Set ((Fin n → ℝ) × K.values)) (hB : MeasurableSet B)
    (hBhom : PositivelyHomogeneousCondition B) :
    (⟨parameterSupport S ⊓ tupleExponentValue (fun i => (v i).scalar) p.scalar hKval B hB,
      inf_le_left⟩ : Iic (parameterSupport S)) ∈ parameterRatioAlgebra S hKval := by
  let H := parameterRatioAlgebra S hKval
  let e := tupleExponentValue (fun i => (v i).scalar) p.scalar hKval B hB
  let c : Iic (parameterSupport S) := ⟨parameterSupport S ⊓ e, inf_le_left⟩
  have hvs (i : Fin n) : σ (v i) ≤ parameterSupport S := mem_eventBand_iff.mp
    (realDefinableClosure_subset_parameterBand hp hK hM hsat hκ A hhom hA (hv i))
  obtain ⟨b, hbs, hb₀, hcover, _⟩ := exists_parameterCoveringAnchor S v hvs
  have hvb (i : Fin n) : σ (v i) ≤ σ b := by
    have hi : v i ∈ principalBand b := hcover i
    rwa [principalBand_eq_supportBand, mem_eventBand_iff] at hi
  let hs := anchorSupport_le_parameterSupport hbs
  let a : Iic (parameterSupport S) := ⟨σ b, hs⟩
  let R := supportRatioAlgebra S b
  have ha : a ∈ H := support_mem_parameterRatioAlgebra S hKval hfull hbs
  have htrace : restrictBooleanSubalgebra hs H = R :=
    (parameterRatioAlgebra_restrictions S hKval hfull b hbs hb₀).1
  have hcuts (i : Fin n) (q : ℚ) : (supportRatio b (v i)).cut q ∈ R := by
    rw [← htrace]
    exact supportRatio_cut_mem_of_realDefinableClosure hp A hK hM hfull
      hsat hhom hκ hA b hb₀ hbs (v i) (hv i) q
  have htest := tupleExponentValue_mem (conditionalScaleSupportMeasure b)
    (conditionalScaleSupportMeasure_finite b) R (supportRatioAlgebra_countablyClosed S b)
    (fun i => supportRatio b (v i)) (conditionalScaleSupportExponent b) hcuts
    (fun q => subset_booleanSigmaClosure (Or.inl (mem_range_self q))) hKval B hB
  have hanchor : relativeEventRestriction hs c ∈ restrictBooleanSubalgebra hs H := by
    rw [htrace]
    convert htest using 1
    apply Subtype.ext
    change σ b ⊓ (parameterSupport S ⊓ e) = _
    rw [tupleExponentValue_supportRatio b hb₀ v hKval B hB hBhom,
      ← inf_assoc, inf_eq_left.mpr hs]
  obtain ⟨d, hd', hde⟩ := hanchor
  have hon : a ⊓ c ∈ H := by
    have heq : a ⊓ d = a ⊓ c := Subtype.ext
      (congrArg (fun z : Iic (σ b) => z.1) hde)
    rw [← heq]
    exact H.inf_mem ha hd'
  obtain ⟨U, hU, hoff⟩ := tupleExponentValue_inf_compl_eq_exponent (σ b) v hvb hKval B hB
  let f : Iic (parameterSupport S) := ⟨parameterSupport S ⊓ (eval p.scalar).value U hU, inf_le_left⟩
  have hf : f ∈ H := exponentEvent_mem_parameterRatioAlgebra S hKval hfull hU
  have heq : aᶜ ⊓ c = aᶜ ⊓ f := by
    apply Subtype.ext
    change (parameterSupport S ⊓ (σ b)ᶜ) ⊓ (parameterSupport S ⊓ e) =
      (parameterSupport S ⊓ (σ b)ᶜ) ⊓ (parameterSupport S ⊓ (eval p.scalar).value U hU)
    simpa only [inf_inf_inf_comm (parameterSupport S) (σ b)ᶜ (parameterSupport S),
      inf_idem, e] using
      congrArg (fun z => parameterSupport S ⊓ z) hoff
  have hout : aᶜ ⊓ c ∈ H := heq.symm ▸ H.inf_mem (H.compl_mem ha) hf
  change c ∈ H
  rw [← top_inf_eq c, ← sup_compl_eq_top (x := a), inf_sup_right]
  exact H.sup_mem hon hout

set_option maxHeartbeats 1100000 in
/-- Adjoining the definable vectors preserves both global parameter
algebras, compared on the common original support. -/
theorem parameterRatioAlgebras_realDefinableClosure
    (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    (hM : (atomlessCompactRangeTheory L K).Models P)
    (hfull : (eval p.scalar).value K.values hKval = ⊤)
    {κ : Cardinal.{u}} (hsat : IsSaturated P κ) (hhom : IsStronglyHomogeneous M κ)
    (hκ : Cardinal.aleph0 < κ) (hA : Cardinal.mk (Σ r, LiftedSubsetNames M A r) < κ) :
    ∃ he : parameterSupport S ≤ parameterSupport D,
      restrictBooleanSubalgebra he (parameterRatioAlgebra D hKval) = parameterRatioAlgebra S hKval ∧
      restrictBooleanSubalgebra he (completeParameterRatioAlgebra D hKval) =
        completeParameterRatioAlgebra S hKval := by
  have he := (parameterSupport_realDefinableClosure hp A hK hM hsat hhom hκ hA).1.ge
  refine ⟨he, ?_⟩
  let j := relativeEventRestriction he
  let H := parameterRatioAlgebra S hKval
  let Hr := H.comap j
  have hclosed : IsCountableSupClosed joins Hr := by
    intro f hf
    change j (⨆ i, f i) ∈ H
    rw [relativeEventRestriction_iSup]
    exact parameterRatioAlgebra_countablyClosed S hKval _ hf
  have hgen : parameterRatioGenerators D hKval ⊆ Hr := by
    rintro c ⟨n, v, hv, B, hB, hhomB, hc⟩
    have hD := generated_realDefinableClosure_eq hp A hsat hhom hκ.le hA
    have hv' (i : Fin n) : v i ∈ D := hD ▸ hv i
    have htest := parameterRatioAlgebra_mem_of_definable_test hp A hK hM hfull
      hsat hhom hκ hA v hv' B hB hhomB
    have hval : j c = (⟨parameterSupport S ⊓ tupleExponentValue (fun i => (v i).scalar)
        p.scalar hKval B hB, inf_le_left⟩ : Iic (parameterSupport S)) := by
      apply Subtype.ext
      change parameterSupport S ⊓ c.1 = _
      rw [hc, ← inf_assoc, inf_eq_left.mpr he]
    change j c ∈ H
    rw [hval]
    exact htest
  have hσ : restrictBooleanSubalgebra he (parameterRatioAlgebra D hKval) = H := by
    apply le_antisymm
    · rintro _ ⟨c, hc, rfl⟩
      exact booleanSigmaClosure_le hclosed hgen hc
    · have hSD : S ⊆ D := fun x hx =>
        generated_realBallParameters_subset_realDefinableClosure hsat hhom hκ.le A hA
          (ClosedBanachSublattice.subset_generated S hx)
      exact parameterRatioAlgebra_le_trace_of_subset hKval hSD he
  refine ⟨hσ, le_antisymm ?_ ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    obtain ⟨T, hT, rfl⟩ := (mem_completeParameterRatioAlgebra_iff_sSup D hKval hfull c).mp hc
    rw [relativeEventRestriction_sSup]
    apply completeParameterRatioAlgebra_sSup_mem
    rintro _ ⟨x, hx, rfl⟩
    apply parameterRatioAlgebra_le_complete
    change j x ∈ H
    rw [← hσ]
    exact ⟨x, hT hx, rfl⟩
  · intro c hc
    obtain ⟨T, hT, rfl⟩ := (mem_completeParameterRatioAlgebra_iff_sSup S hKval hfull c).mp hc
    apply restrictBooleanSubalgebra_sSup_mem he _
      (fun _ hU => completeParameterRatioAlgebra_sSup_mem D hKval hU)
    change T ⊆ H at hT
    rw [← hσ] at hT
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hT hx
    exact ⟨y, parameterRatioAlgebra_le_complete D hKval hy, rfl⟩

end
end NakanoLattices.BooleanNakanoSpace
