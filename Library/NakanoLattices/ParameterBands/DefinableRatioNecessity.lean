import NakanoLattices.ParameterBands.ConditioningPullback
import NakanoLattices.ParameterBands.RelativeProductModel
import NakanoLattices.ParameterBands.TwoCopyReturn
import NakanoLattices.Reconstruction.OriginalBooleanPresentation
import ConditionalKernelsNondividing.NakanoCountableSignature

/-! Definability forces ratio measurability on the original support (Lemma 7.14). -/

namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing ContinuousLogic GurarijBanachLattice MeasureTheory
  Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

universe v

variable {D : Type v} [CompleteBooleanAlgebra D]
  {ν : BooleanSigmaMeasureData D (fun f : ℕ → D => ⨆ n, f n)}
  {q : BooleanNakanoExponent (fun f : ℕ → D => ⨆ n, f n) (fun _ => isLUB_iSup)}
  {L : LanguageParameters} {K : CompactNakanoRange} (hq : (2 : ℝ≥0∞) ^ q.upper ≤ L.k₀)

local notation "joins" => fun f : ℕ → _ => ⨆ n, f n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "eval" => booleanScalarEvaluation joins joinLUB
local notation "Y" => BooleanNakanoSpace ν q
local notation "M" => originalBallStructure (m := ν) L hq
local notation "P" => (M).toPrestructure
local notation "ΘY" => cutModular (m := ν) (p := q)
local notation "by'" => cutModular_toReal_le_modularBound (m := ν) L hq
local notation "dy" => abs_cutModular_toReal_sub_le_on_ball (m := ν) L hq

local instance definableRatioIdeal {E : Type*} [CompleteBooleanAlgebra E] (b : E) :
    CompleteBooleanAlgebra (Iic b) := principalIdealCompleteBooleanAlgebra b

variable (A : ∀ r, Set (ClosedBall (BooleanNakanoSpace ν q) r))

local notation "Names" => LiftedSubsetNames (M) A
local notation "param" => liftedSubsetParameter (M) A

set_option maxHeartbeats 900000 in
/-- The cuts of a definable vector divided by a positive generated anchor
belong to the ambient parameter algebra restricted to that anchor. -/
theorem supportRatio_cut_mem_of_ball_definable
    (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    (hM : (atomlessCompactRangeTheory L K).Models P)
    (hfull : (eval q.scalar).value K.values K.compact.measurableSet = ⊤)
    {κ : Cardinal.{v}} (hsat : IsSaturated P κ) (hhom : IsStronglyHomogeneous M κ)
    (hκ : Cardinal.aleph0 < κ) (hA : Cardinal.mk (Σ r, Names r) < κ)
    (a : Y) (ha : 0 ≤ a) (haA : a ∈ ClosedBanachSublattice.generated (realBallParameters A))
    {r : BallRadius} (f : ClosedBall Y r) (hf : f ∈ definableClosure M A r) (t : ℚ) :
    (supportRatio a f.1).cut t ∈ restrictBooleanSubalgebra (anchorSupport_le_parameterSupport haA)
      (parameterRatioAlgebra (realBallParameters A) K.compact.measurableSet) := by
  classical
  rw [(parameterRatioAlgebra_restrictions (realBallParameters A) K.compact.measurableSet
    hfull a haA ha).1]
  by_contra hcut
  letI (n : BallRadius) : CompleteSpace ((M).Carrier n) := by
    change CompleteSpace (ClosedBall Y n)
    exact (isClosed_le continuous_norm continuous_const).completeSpace_coe
  obtain ⟨s, hs⟩ := exists_ballRadius_ge ‖a‖
  let aBall : ClosedBall Y s := ⟨a, hs⟩
  let Γ : Context (nakanoSignature L) 2 := Fin.cons r (fun _ => s)
  let tuple : (P).Assignment Γ := Fin.cons f (fun _ => aBall)
  let names := ExtendedParameters Names Γ
  let parameter : ∀ n, names n → (M).Carrier n := extendParameterInterpretation param tuple
  let B := WitnessIndexing.parameterHull parameter
  let intoM := WitnessIndexing.parameterHullElementaryEmbedding parameter
  let I := WitnessIndexing.ofParameters parameter
  letI (n : BallRadius) : CompleteSpace (B.Carrier n) :=
    WitnessIndexing.parameterHullCompleteSpace parameter n
  have hB : (atomlessCompactRangeTheory L K).Models B.toPrestructure :=
    (intoM.models_iff _).mpr hM
  have hsmall : Cardinal.mk (Σ n, I.LimitIndex n) < κ :=
    (parameterHull_denseNames_card_le parameter).trans_lt
      (parameterHullCardinal_lt_of_countable_signature hκ parameter
        (extendedParameters_small Γ hκ.le hA))
  obtain ⟨C, inst, μ, p, hp, hinterval, hpfull, hrange, hsemi, hsplit, ⟨iso⟩⟩ :=
    exists_originalBooleanPresentation hB hK
  letI := inst
  let Source := originalBallStructure (m := μ) L hp
  let inclusion := intoM.comp (ElementaryEmbedding.ofIsomorphism iso.symm)
  have hSource : (atomlessCompactRangeTheory L K).Models Source.toPrestructure :=
    ((ElementaryEmbedding.ofIsomorphism iso).models_iff _).mp hB
  have hpoint (n : BallRadius) (u : names n) :
      inclusion n (iso n (WitnessIndexing.parameterHullPoint parameter n u)) = parameter n u :=
    congrArg (intoM n) ((iso.toEquiv n).symm_apply_apply (WitnessIndexing.parameterHullPoint parameter n u))
  let f₀ := iso (Γ 0) (WitnessIndexing.parameterHullPoint parameter (Γ 0) (.inr (.ofIndex 0)))
  let a₀ := iso (Γ 1) (WitnessIndexing.parameterHullPoint parameter (Γ 1) (.inr (.ofIndex 1)))
  have hf₀ : inclusion r f₀ = f := hpoint (Γ 0) (.inr (.ofIndex 0))
  have ha₀ : inclusion s a₀ = aBall := hpoint (Γ 1) (.inr (.ofIndex 1))
  let sourceParameter : ∀ n, Names n → Source.Carrier n :=
    fun n u => iso n (WitnessIndexing.parameterHullPoint parameter n (.inl u))
  have hparameter (n : BallRadius) (u : Names n) :
      inclusion n (sourceParameter n u) = param n u := hpoint n (.inl u)
  let ΘX := cutModular (m := μ) (p := p)
  let bx := cutModular_toReal_le_modularBound (m := μ) L hp
  let dx := abs_cutModular_toReal_sub_le_on_ball (m := μ) L hp
  let J := latticeIsometryOfModularBallEmbedding ΘX ΘY bx by' dx dy inclusion.toEmbedding
  have hJ := modular_latticeIsometryOfModularBallEmbedding ΘX ΘY bx by' dx dy inclusion.toEmbedding
    (fun x => x.finite_modular.ne) (fun x => x.finite_modular.ne)
  have hball (n : BallRadius) (x : Source.Carrier n) : J x.1 = (inclusion n x).1 :=
    latticeIsometryOfModularBallEmbedding_apply_ball ΘX ΘY bx by' dx dy inclusion.toEmbedding n x
  have hJa : J a₀.1 = a := (hball s a₀).trans (congrArg Subtype.val ha₀)
  have hJf : J f₀.1 = f.1 := (hball r f₀).trans (congrArg Subtype.val hf₀)
  have ha₀pos : 0 ≤ a₀.1 := by
    apply inf_eq_left.mp
    apply J.toLinearIsometry.injective
    rw [J.map_inf, J.map_zero, hJa, inf_eq_left.mpr ha]
  let S := realBallParameters A
  let H := supportRatioAlgebra S (J a₀.1)
  let j := supportEventHom J a₀.1 ha₀pos
  let H₀ := H.comap j
  have hH₀ : IsCountableSupClosed joins H₀ :=
    supportRatioAlgebra_pullback_countablyClosed J a₀.1 ha₀pos hJ S
  have hExp : ∀ t, (conditionalScaleSupportExponent a₀.1).cut t ∈ H₀ :=
    supportRatioAlgebra_pullback_exponentCut J a₀.1 ha₀pos hJ S K.compact hpfull hfull
  have hParamCut (n : BallRadius) (u : Names n) (b : ℚ) :
      (supportRatio a₀.1 (sourceParameter n u).1).cut b ∈ H₀ := by
    apply supportRatioAlgebra_pullback_parameterCut J a₀.1 ha₀pos S
    rw [hball, hparameter]
    exact ⟨⟨n, u.down⟩, rfl⟩
  have hCutOut : (supportRatio a₀.1 f₀.1).cut t ∉ H₀ := by
    intro hm
    have hm' := (supportRatioAlgebra_pullback_ratioCut_iff J a₀.1 ha₀pos S f₀.1 t).mp hm
    let good (b g : Y) : Prop := (supportRatio b g).cut t ∈ supportRatioAlgebra S b
    have heq : good (J a₀.1) (J f₀.1) = good a f.1 := by rw [hJa, hJf]
    exact hcut (Eq.mp heq hm')
  let Target := originalBallStructure (m := relativeProductModelMeasure a₀.1 H₀ hH₀)
    (p := relativeProductModelExponent a₀.1 H₀ hH₀) L hp
  letI (n : BallRadius) : CompleteSpace (Target.Carrier n) := by
    change CompleteSpace (ClosedBall
      (BooleanNakanoSpace (relativeProductModelMeasure a₀.1 H₀ hH₀)
        (relativeProductModelExponent a₀.1 H₀ hH₀)) n)
    exact (isClosed_le continuous_norm continuous_const).completeSpace_coe
  let e (k : Bool) : ElementaryEmbedding Source.toPrestructure Target.toPrestructure :=
    ⟨relativeProductModelBallEmbedding a₀.1 H₀ hH₀ L hp hExp ha₀pos k,
      relativeProductModelBallEmbedding_isElementary a₀.1 H₀ hH₀ L hp K hSource hinterval
        hExp ha₀pos hpfull hrange hsemi hsplit k⟩
  have hagree (n : BallRadius) (u : Names n) :
      e false n (sourceParameter n u) = e true n (sourceParameter n u) :=
    (relativeProductModelBallEmbedding_eq_iff a₀.1 H₀ hH₀ L hp hExp ha₀pos n
      (sourceParameter n u)).mpr (hParamCut n u)
  have hne : e false r f₀ ≠ e true r f₀ := fun he =>
    hCutOut ((relativeProductModelBallEmbedding_eq_iff a₀.1 H₀ hH₀ L hp hExp ha₀pos r f₀).mp he t)
  let dense (n : BallRadius) (z : I.LimitIndex n) : Source.Carrier n := iso n (I.closedLimitPoint n z)
  have hdense (n : BallRadius) : DenseRange (dense n) :=
    (iso.bijective n).surjective.denseRange.comp (I.denseRange_closedLimitPoint n)
      (iso.toEmbedding.isometry n).continuous
  obtain ⟨g, hg, hsame⟩ := exists_distinct_realization_of_agreeing_elementaryEmbeddings
    inclusion (e false) (e true) hsat hκ dense hdense hsmall sourceParameter hagree (r := r) f₀ hne
  have hparam : (fun n u => inclusion n (sourceParameter n u)) = param := funext fun n =>
    funext (hparameter n)
  rw [hparam, hf₀] at hsame
  exact hg (((definableClosure_iff_unique_realization hsat hhom hκ.le A hA f).mp hf g hsame).trans hf₀.symm)

/-- Ratio measurability holds for the real definable closure across all ball names. -/
theorem supportRatio_cut_mem_of_realDefinableClosure
    (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    (hM : (atomlessCompactRangeTheory L K).Models P)
    (hfull : (eval q.scalar).value K.values K.compact.measurableSet = ⊤)
    {κ : Cardinal.{v}} (hsat : IsSaturated P κ) (hhom : IsStronglyHomogeneous M κ)
    (hκ : Cardinal.aleph0 < κ) (hA : Cardinal.mk (Σ r, Names r) < κ)
    (a : Y) (ha : 0 ≤ a) (haA : a ∈ ClosedBanachSublattice.generated (realBallParameters A))
    (f : Y) (hf : f ∈ realDefinableClosure («Θ» := ΘY) (hbound := by') (hdiff := dy) A) (t : ℚ) :
    (supportRatio a f).cut t ∈ restrictBooleanSubalgebra (anchorSupport_le_parameterSupport haA)
      (parameterRatioAlgebra (realBallParameters A) K.compact.measurableSet) := by
  obtain ⟨⟨r, x⟩, rfl⟩ := hf
  exact supportRatio_cut_mem_of_ball_definable hq A hK hM hfull hsat hhom hκ hA a ha haA x.1 x.2 t

end
end NakanoLattices.BooleanNakanoSpace
