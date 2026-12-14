import NakanoLattices.Conditioning.ConditionalExponentHalving
import NakanoLattices.ConditionalLaws.RelativeConditionalExpectation
import NakanoLattices.ParameterBands.DefinableAlgebraInvariance

/-! The conditioning algebra for a definable anchor is the trace of the global parameter algebra. -/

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
local instance definableLawTraceIdeal (d : C) : CompleteBooleanAlgebra (Iic d) :=
  principalIdealCompleteBooleanAlgebra d

private theorem supportRatioAlgebra_insert_self (S : Set X) (a : X) :
    supportRatioAlgebra (insert a S) a = supportRatioAlgebra S a := by
  have hself : supportRatio a a =
      booleanScalarConst (fun f : ℕ → Iic (σ a.scalar) => ⨆ n, f n) joinLUB 1 := by
    change booleanScalarRestrict (σ a.scalar) (booleanScalarDiv joins joinLUB a.scalar a.scalar) = _
    rw [booleanScalarRestrict_div]
    exact supportRatio_self a
  apply le_antisymm
  · apply booleanSigmaClosure_le (supportRatioAlgebra_countablyClosed S a)
    rintro c (hc | ⟨b, hb, q, rfl⟩)
    · exact subset_booleanSigmaClosure (Or.inl hc)
    · rcases mem_insert_iff.mp hb with rfl | hb
      · rw [hself, booleanScalarConst_cut]
        split
        · exact BooleanSubalgebra.top_mem
        · exact BooleanSubalgebra.bot_mem
      · exact subset_booleanSigmaClosure (Or.inr ⟨b, hb, q, rfl⟩)
  · apply booleanSigmaClosure_le (supportRatioAlgebra_countablyClosed (insert a S) a)
    rintro c (hc | ⟨b, hb, q, rfl⟩)
    · exact subset_booleanSigmaClosure (Or.inl hc)
    · exact subset_booleanSigmaClosure (Or.inr ⟨b, mem_insert_of_mem a hb, q, rfl⟩)

variable {L : LanguageParameters} {K : CompactNakanoRange}
  (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀) (A : ∀ r, Set (ClosedBall (BooleanNakanoSpace μ p) r))

local notation "M" => originalBallStructure (m := μ) L hp
local notation "P" => (M).toPrestructure
local notation "S" => realBallParameters A
local notation "Θ" => cutModular (m := μ) (p := p)
local notation "hb" => cutModular_toReal_le_modularBound (m := μ) L hp
local notation "diffBound" => abs_cutModular_toReal_sub_le_on_ball (m := μ) L hp
local notation "D" => realDefinableClosure («Θ» := Θ) (hbound := hb) (hdiff := diffBound) A
local notation "hKval" => K.compact.measurableSet

set_option maxHeartbeats 1000000 in
/-- Adjoin the definable anchor to use the generated-anchor trace theorem.
Its self-ratio is one, so the local generators give exactly the same algebra. -/
theorem supportRatioAlgebra_eq_trace_of_definableAnchor
    (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    (hM : (atomlessCompactRangeTheory L K).Models P)
    (hfull : (booleanScalarEvaluation joins joinLUB p.scalar).value K.values hKval = ⊤)
    {κ : Cardinal.{u}} (hsat : IsSaturated P κ) (hhom : IsStronglyHomogeneous M κ)
    (hκ : Cardinal.aleph0 < κ) (hA : Cardinal.mk (Σ r, LiftedSubsetNames M A r) < κ)
    (a : BooleanNakanoSpace μ p) (ha₀ : 0 ≤ a) (ha : a ∈ D) :
    ∃ he : σ a.scalar ≤ parameterSupport S,
      supportRatioAlgebra S a = restrictBooleanSubalgebra he (parameterRatioAlgebra S hKval) := by
  let T := insert a S
  let HS := parameterRatioAlgebra S hKval
  let HT := parameterRatioAlgebra T hKval
  let HD := parameterRatioAlgebra D hKval
  have hgen : a ∈ ClosedBanachSublattice.generated T :=
    ClosedBanachSublattice.subset_generated T (mem_insert a S)
  have heT := anchorSupport_le_parameterSupport hgen
  have heS := mem_eventBand_iff.mp
    (realDefinableClosure_subset_parameterBand hp hK hM hsat hκ A hhom hA ha)
  obtain ⟨hSD, hglob, _⟩ := parameterRatioAlgebras_realDefinableClosure hp A
    hK hM hfull hsat hhom hκ hA
  have hST : S ⊆ T := subset_insert a S
  have hTD : T ⊆ D := insert_subset ha (fun _ hx =>
    generated_realBallParameters_subset_realDefinableClosure hsat hhom hκ.le A hA
      (ClosedBanachSublattice.subset_generated S hx))
  have heST : parameterSupport S ≤ parameterSupport T :=
    iSup_le fun f => support_le_parameterSupport (hST f.2)
  have heTD : parameterSupport T ≤ parameterSupport D :=
    iSup_le fun f => support_le_parameterSupport (hTD f.2)
  have hleft : restrictBooleanSubalgebra heS HS ≤ restrictBooleanSubalgebra heT HT := by
    calc
      _ ≤ restrictBooleanSubalgebra heS (restrictBooleanSubalgebra heST HT) :=
        BooleanSubalgebra.map_mono (parameterRatioAlgebra_le_trace_of_subset hKval hST heST)
      _ = _ := restrictBooleanSubalgebra_restrict heS heST HT
  have hright : restrictBooleanSubalgebra heT HT ≤ restrictBooleanSubalgebra heS HS := by
    calc
      _ ≤ restrictBooleanSubalgebra heT (restrictBooleanSubalgebra heTD HD) :=
        BooleanSubalgebra.map_mono (parameterRatioAlgebra_le_trace_of_subset hKval hTD heTD)
      _ = restrictBooleanSubalgebra (heS.trans hSD) HD :=
        restrictBooleanSubalgebra_restrict heT heTD HD
      _ = _ := by rw [← restrictBooleanSubalgebra_restrict heS hSD HD, hglob]
  have hlocal := (parameterRatioAlgebra_restrictions T hKval hfull a hgen ha₀).1
  refine ⟨heS, ?_⟩
  rw [← supportRatioAlgebra_insert_self S a, ← hlocal]
  exact le_antisymm hright hleft

end
end NakanoLattices.BooleanNakanoSpace
