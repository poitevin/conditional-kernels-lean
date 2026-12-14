import ConditionalKernelsNondividing.FairBitResidualBand

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter GurarijBanachLattice MeasureTheory Nakano.Analysis
  Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section

variable (parameters : LanguageParameters) (K : WeightedDefect.ExponentInterval)
  (hbound : (2 : ℝ≥0∞) ^ K.upper ≤ (parameters.k₀ : ℝ≥0∞))

local notation "P" => fairBitIntervalExponent K
local notation "V" => fairBitIntervalMeasure
local notation "M" => Structure.toPrestructure (fairBitIntervalStructure parameters K hbound)
local notation "N" => Structure.toPrestructure (fairBitResidualStructure parameters K hbound)
open Axioms2.SigmaMeasure

/-- Example 5.2, on the stated product. Test the diagonal event directly. -/
theorem paper_joint_laws :
    ¬ (conditionalKernel (fairBitAnchorConditioning volume (P)) V
          (fairBitNormalizedNames volume (P) (diagonalBitNames volume (P))) =ᵐ[V]
       conditionalKernel (fairBitAnchorConditioning volume (P)) V
          (fairBitNormalizedNames volume (P) (oppositeBitNames volume (P)))) := by
  rw [conditionalKernel_congr_ae (diagonalBitNames_normalized_ae volume (P)),
    conditionalKernel_congr_ae (oppositeBitNames_normalized_ae volume (P))]
  intro he
  have hd := conditionalKernel_fairBitAnchor_factor volume (P) (fairBitIntervalExponent_firstFactor K)
    diagonalBitTuple
  have ho := conditionalKernel_fairBitAnchor_factor volume (P) (fairBitIntervalExponent_firstFactor K)
    oppositeBitTuple
  have hfalse : ∀ᵐ _ : unitInterval × Bool ∂V, False :=
    (hd.symm.trans (he.trans ho)).mono fun _ h => fairBitTuple_joint_laws_ne h
  exact (IsProbabilityMeasure.ne_zero V) (by simpa using hfalse)

local notation "Z" => unitInterval × Bool
local notation "W" => (Σ _ : Bool, Z)
local notation "ν" => doubledMeasure V
local notation "q" => doubledExponent (P)
local notation "R" => splitNakanoIsometry (p := P) (μ := V) ∅ MeasurableSet.empty

private def flipCopies : W → W := fun x => ⟨x.1, fairBitFlip x.2⟩

private theorem flip_measure : MeasurePreserving flipCopies ν ν := by
  have hm : Measurable flipCopies := Axioms2.SigmaMeasure.measurable_iff.mpr
    fun i => (measurable_mk i).comp (measurePreserving_fairBitFlip (volume : Measure unitInterval)).measurable
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, doubledMeasure, measure_apply _ (hm hs), measure_apply _ hs]
  exact tsum_congr fun i =>
    (measurePreserving_fairBitFlip (volume : Measure unitInterval)).measure_preimage
      ((measurable_mk i hs).nullMeasurableSet)

private theorem flip_exp : (q : W → ℝ) =ᵐ[ν] ((q : W → ℝ) ∘ flipCopies) :=
  Eventually.of_forall fun _ => rfl

private def paperFlip : Isomorphism (N) (N) := by
  let J := pullbackNakano flip_measure (flip_exp K)
  let e := standardNakanoEmbedding (show parameters.Compatible (q) from hbound)
    (show parameters.Compatible (q) from hbound) J (modular_pullbackNakano flip_measure (flip_exp K))
  refine ⟨e, fun r => ?_⟩
  have hi : Function.Involutive (e r) := by
    intro x
    apply Subtype.ext
    apply Subtype.ext
    apply AEEqFun.ext
    filter_upwards [ae_pullbackNakano flip_measure (flip_exp K) (J x.1),
      flip_measure.quasiMeasurePreserving.ae_eq_comp
        (ae_pullbackNakano flip_measure (flip_exp K) x.1)] with z hz hz'
    have hzz : flipCopies (flipCopies z) = z :=
      congrArg (Sigma.mk z.1) (fairBitFlip_involutive z.2)
    exact hz.trans (hz'.trans (congrArg (x.1.1 : W → ℝ) hzz))
  exact hi.bijective

private theorem right_on_copy (i : Bool) (f : (P).Space V) :
    ∀ᵐ x ∂V, (R f).1 ⟨i,x⟩ = if i then f.1 x else 0 := by
  let g : Bool → Z →ₘ[V] ℝ
    | false => aeIndicator ∅ MeasurableSet.empty f.1
    | true => aeIndicator (∅ : Set Z)ᶜ MeasurableSet.empty.compl f.1
  have he : fiber (fun _ : Bool => V) i (R f).1 = g i := by
    rw [splitNakanoIsometry]
    erw [gluedIsometry_coe, fiber_glue]
    cases i <;> rfl
  have h := (ae_fiber (fun _ : Bool => V) i (R f).1).symm
  rw [he] at h
  apply h.trans
  cases i
  · simpa using aeIndicator_coeFn (∅ : Set Z) MeasurableSet.empty f.1
  · filter_upwards [aeIndicator_coeFn (∅ : Set Z)ᶜ MeasurableSet.empty.compl f.1] with x hx
    exact hx.trans (indicator_of_mem (by simp : x ∈ (∅ : Set Z)ᶜ) _)

private theorem flip_right (f : (P).Space V) :
    pullbackNakano flip_measure (flip_exp K) (R f) =
      R (fairBitFlipVector volume (unitIntervalExponent K) f) := by
  apply Subtype.ext
  apply AEEqFun.ext
  refine (ae_pullbackNakano flip_measure (flip_exp K) (R f)).trans ?_
  apply (Axioms2.SigmaMeasure.ae_iff (fun _ : Bool => V)
    (measurableSet_eq_fun ((R f).1.measurable.comp flip_measure.measurable)
      (R (fairBitFlipVector volume (unitIntervalExponent K) f)).1.measurable)).mpr
  intro i
  have hf := (measurePreserving_fairBitFlip (volume : Measure unitInterval)).quasiMeasurePreserving.ae
    (right_on_copy K i f)
  filter_upwards [hf, right_on_copy K i (fairBitFlipVector volume (unitIntervalExponent K) f),
    fairBitFlipVector_ae volume (unitIntervalExponent K) f] with x h₁ h₂ h₃
  exact h₁.trans ((congrArg (fun t => if i then t else 0) h₃.symm).trans h₂.symm)

/-- Equality of each coordinate type by an explicit symmetry of the copies. -/
theorem paper_residual_marginals (i : Fin 2) :
    realizedCompleteTypeProfile (N) (parameterFreeInterpretation (N))
        (fun _ : Fin 1 => fairBitResidualDiagonal parameters K hbound i) =
      realizedCompleteTypeProfile (N) (parameterFreeInterpretation (N))
        (fun _ : Fin 1 => fairBitResidualOpposite parameters K hbound i) := by
  fin_cases i
  · rfl
  let f := paperFlip parameters K hbound
  have hz := parameterFreeProfile_mapAssignment (ElementaryEmbedding.ofIsomorphism f)
    (fun _ : Fin 1 => fairBitResidualDiagonal parameters K hbound 1)
  have he : f.toEmbedding.mapAssignment (fun _ : Fin 1 => fairBitResidualDiagonal parameters K hbound 1) =
      (fun _ : Fin 1 => fairBitResidualOpposite parameters K hbound 1) := by
    funext i
    exact Subtype.ext ((flip_right K (fairBitVector volume (P) false)).trans
      (congrArg (R) (fairBitFlipVector_coordinate volume (unitIntervalExponent K) false)))
  change realizedCompleteTypeProfile _ _ (f.toEmbedding.mapAssignment _) = _ at hz
  rw [he] at hz
  exact hz.symm

/-- The joint type is already separated by the distance formula. -/
theorem paper_residual_joint :
    realizedCompleteTypeProfile (N) (parameterFreeInterpretation (N))
        (fairBitResidualDiagonal parameters K hbound) ≠
      realizedCompleteTypeProfile (N) (parameterFreeInterpretation (N))
        (fairBitResidualOpposite parameters K hbound) := by
  let φ : ParameterizedFormula (nakanoSignature parameters) (ParameterFreeNames (nakanoSignature parameters)) (fun _ : Fin 2 => (1 : BallRadius)) :=
    { formulaArity := 2
      formulaDomain := fun _ => (1 : BallRadius)
      source := fun i => .variable (.ofIndex i)
      formula := fairBitDistanceFormula parameters }
  intro h
  have hq : (fairBitDistanceFormula parameters).IsQuantifierFree := .distance _ _
  have ht := Formula.realize_embedding_of_quantifierFree (fairBitResidualRight parameters K hbound) hq
  exact fairBitDistanceFormula_separates volume (P) (parameters := parameters) hbound
    ((ht (diagonalBitNames volume (P))).trans
      ((congrFun h φ).trans (ht (oppositeBitNames volume (P))).symm))

end
end ConditionalKernelsNondividing
