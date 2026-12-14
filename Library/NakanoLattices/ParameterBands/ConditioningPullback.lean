import NakanoLattices.ParameterBands.DefinableMeasurableRatios
import NakanoLattices.ParameterBands.RelativeProductComponents

/-! Pull the ambient conditioning algebra back to the original support of an elementary submodel. -/

namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing ContinuousLogic GurarijBanachLattice MeasureTheory
  Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

universe v

variable {C D : Type v} [CompleteBooleanAlgebra C] [CompleteBooleanAlgebra D]
  {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}
  {ν : BooleanSigmaMeasureData D (fun f : ℕ → D => ⨆ n, f n)}
  {q : BooleanNakanoExponent (fun f : ℕ → D => ⨆ n, f n) (fun _ => isLUB_iSup)}

local notation "joins" => fun f : ℕ → _ => ⨆ n, f n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "eval" => booleanScalarEvaluation joins joinLUB
local notation "χ" => booleanScalarIndicator joins joinLUB
local notation "σ" => booleanScalarSupport joins joinLUB
local notation "X" => BooleanNakanoSpace μ p
local notation "Y" => BooleanNakanoSpace ν q

local instance conditioningPullbackIdeal {E : Type*} [CompleteBooleanAlgebra E] (b : E) :
    CompleteBooleanAlgebra (Iic b) := principalIdealCompleteBooleanAlgebra b

section Transport

variable (J : LatticeLinearIsometry (BooleanNakanoSpace μ p) (BooleanNakanoSpace ν q))
  (a : BooleanNakanoSpace μ p) (ha : 0 ≤ a)
  (hJ : ∀ x, cutModular (J x) = cutModular x) (S : Set (BooleanNakanoSpace ν q))

local notation "j" => supportEventHom J a ha
local notation "H" => supportRatioAlgebra S (J a)
local notation "H₀" => (H).comap j

include hJ in
/-- The pullback of the ambient conditioning algebra is closed under arbitrary
joins in the submodel's original support algebra. -/
theorem supportRatioAlgebra_pullback_sSup_mem {T : Set (Iic (σ a.scalar))}
    (hT : T ⊆ H₀) : sSup T ∈ H₀ := by
  change j (sSup T) ∈ H
  rw [(supportEventHom_leftOrdContinuous J a ha hJ).map_sSup']
  exact supportRatioAlgebra_sSup_mem S (J a)
    (by rintro _ ⟨c, hc, rfl⟩; exact hT hc)

include hJ in
/-- In particular the original support pullback is a Boolean sigma algebra. -/
theorem supportRatioAlgebra_pullback_countablyClosed : IsCountableSupClosed joins H₀ := by
  intro f hf
  change (⨆ n, f n) ∈ H₀
  rw [← sSup_range]
  exact supportRatioAlgebra_pullback_sSup_mem J a ha hJ S
    (by rintro _ ⟨n, rfl⟩; exact hf n)

include hJ in
/-- The submodel exponent is measurable over the pullback. -/
theorem supportRatioAlgebra_pullback_exponentCut {K : Set ℝ} (hK : IsCompact K)
    (hp : (eval p.scalar).value K hK.measurableSet = ⊤)
    (hq : (eval q.scalar).value K hK.measurableSet = ⊤) (r : ℚ) :
    (conditionalScaleSupportExponent a).cut r ∈ H₀ := by
  change j ((conditionalScaleSupportExponent a).cut r) ∈ H
  rw [← supportScalarMap_cut J a ha hJ,
    supportScalarMap_exponent J a ha hJ hK hp hq]
  exact subset_booleanSigmaClosure (Or.inl (mem_range_self r))

/-- A rational cut of a submodel ratio belongs to the pullback exactly when
the ambient cut belongs to the conditioning algebra. -/
theorem supportRatioAlgebra_pullback_ratioCut_iff (x : X) (r : ℚ) :
    (supportRatio a x).cut r ∈ H₀ ↔ (supportRatio (J a) (J x)).cut r ∈ H := by
  change j ((supportRatio a x).cut r) ∈ H ↔ _
  rw [supportEventHom_ratioCut J a x ha]

/-- In particular the ratio of an original parameter is measurable in the pullback. -/
theorem supportRatioAlgebra_pullback_parameterCut {x : X} (hx : J x ∈ S) (r : ℚ) :
    (supportRatio a x).cut r ∈ H₀ :=
  (supportRatioAlgebra_pullback_ratioCut_iff J a ha S x r).mpr
    (subset_booleanSigmaClosure (Or.inr ⟨J x, hx, r, rfl⟩))

end Transport

section ElementaryImage

variable {L : LanguageParameters}
  (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀) (hq : (2 : ℝ≥0∞) ^ q.upper ≤ L.k₀)

local notation "M" => originalBallStructure (m := μ) L hp
local notation "N" => originalBallStructure (m := ν) L hq
local notation "ΘX" => cutModular (m := μ) (p := p)
local notation "ΘY" => cutModular (m := ν) (p := q)
local notation "bx" => cutModular_toReal_le_modularBound (m := μ) L hp
local notation "by'" => cutModular_toReal_le_modularBound (m := ν) L hq
local notation "dx" => abs_cutModular_toReal_sub_le_on_ball (m := μ) L hp
local notation "dy" => abs_cutModular_toReal_sub_le_on_ball (m := ν) L hq

variable (inclusion : ElementaryEmbedding (originalBallStructure (m := μ) L hp).toPrestructure
  (originalBallStructure (m := ν) L hq).toPrestructure)
  (A : ∀ r, Set (ClosedBall (BooleanNakanoSpace ν q) r))
  (a : BooleanNakanoSpace μ p) (ha : 0 ≤ a)

local notation "J" => latticeIsometryOfModularBallEmbedding ΘX ΘY bx by' dx dy inclusion.toEmbedding
local notation "j" => supportEventHom J a ha
local notation "H" => supportRatioAlgebra (realBallParameters A) (J a)

private theorem realBallParameters_elementaryImage_subset_range :
    realBallParameters (fun r => range (inclusion r)) ⊆ range J := by
  rintro _ ⟨⟨r, ⟨_, z, rfl⟩⟩, rfl⟩
  exact ⟨z.1, latticeIsometryOfModularBallEmbedding_apply_ball ΘX ΘY bx by' dx dy
    inclusion.toEmbedding r z⟩

/-- Every ambient conditioning event has a preimage in the submodel support:
its anchored component is definable over the parameters and hence is in the
elementary image. -/
theorem supportRatioAlgebra_subset_supportEventHom_range
    {κ : Cardinal.{v}} (hsat : IsSaturated (N).toPrestructure κ)
    (hhom : IsStronglyHomogeneous N κ) (hκ : Cardinal.aleph0 ≤ κ)
    (hA : Cardinal.mk (Σ r, LiftedSubsetNames (N) A r) < κ)
    (hcontained : ∀ r, A r ⊆ range (inclusion r))
    {K : Set ℝ} (hK : MeasurableSet K) (hfull : (eval q.scalar).value K hK = ⊤)
    (haA : J a ∈ ClosedBanachSublattice.generated (realBallParameters A)) :
    (H : Set (Iic (σ (J a).scalar))) ⊆ range j := by
  letI (r : BallRadius) : CompleteSpace ((M).Carrier r) := by
    change CompleteSpace (ClosedBall X r)
    exact (isClosed_le continuous_norm continuous_const).completeSpace_coe
  intro d hd
  let f := eventProjection d.1 (J a)
  have ha' : 0 ≤ J a := (J).map_zero.symm.le.trans ((J).toLatticeLinearMap.monotone ha)
  have hfBand : f ∈ principalBand (J a) := by
    rw [principalBand_eq_supportBand, mem_eventBand_iff]
    change σ (eventProjection d.1 (J a)).scalar ≤ σ (J a).scalar
    rw [support_eventProjection]
    exact inf_le_right
  have htrace :=
    (parameterRatioAlgebra_restrictions (realBallParameters A) hK hfull (J a) haA ha').1
  have hcuts (r : ℚ) : (supportRatio (J a) f).cut r ∈
      restrictBooleanSubalgebra (anchorSupport_le_parameterSupport haA)
        (parameterRatioAlgebra (realBallParameters A) hK) := by
    rw [htrace]
    change (supportRatio (J a) (eventProjection d.1 (J a))).cut r ∈ H
    rw [supportRatio_anchorComponent, booleanScalarIndicator_cut]
    split_ifs
    · exact BooleanSubalgebra.top_mem
    · exact hd
    · exact BooleanSubalgebra.bot_mem
  have hfDef := realDefinableClosure_of_measurable_supportRatio hq hsat hhom hκ A hA
    hK hfull (J a) f ha' haA hfBand hcuts
  exact (mem_range_supportEventHom_iff J a ha d).mpr
    (realBallParameters_elementaryImage_subset_range hp hq inclusion
      (realDefinableClosure_subset_elementaryImage inclusion A hcontained hfDef))

/-- The restriction of the complete event embedding has image precisely
the ambient conditioning algebra. Its domain is the Boolean pullback. -/
theorem supportRatioAlgebra_pullback_image
    {κ : Cardinal.{v}} (hsat : IsSaturated (N).toPrestructure κ)
    (hhom : IsStronglyHomogeneous N κ) (hκ : Cardinal.aleph0 ≤ κ)
    (hA : Cardinal.mk (Σ r, LiftedSubsetNames (N) A r) < κ)
    (hcontained : ∀ r, A r ⊆ range (inclusion r))
    {K : Set ℝ} (hK : MeasurableSet K) (hfull : (eval q.scalar).value K hK = ⊤)
    (haA : J a ∈ ClosedBanachSublattice.generated (realBallParameters A)) :
    ((H).comap j).map j = H := by
  apply SetLike.ext
  intro b
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact hd
  · intro hb
    obtain ⟨d, rfl⟩ := supportRatioAlgebra_subset_supportEventHom_range hp hq inclusion A a ha
      hsat hhom hκ hA hcontained hK hfull haA hb
    exact ⟨d, hb, rfl⟩

end ElementaryImage
end
end NakanoLattices.BooleanNakanoSpace
