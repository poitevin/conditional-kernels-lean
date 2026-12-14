import ConditionalKernelsPaper.WeightedProduct
import NakanoLattices.ParameterBands.SupportExponentLawTransport

/-! Restrict the coordinates to the weighted support, then transport them
to any elementary copy. No choice of representatives on the copy is used. -/
namespace NakanoLattices.WeightedProduct
open MeasureTheory Set BooleanNakanoSpace GurarijBanachLattice
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000

local notation "I" => unitInterval
local notation "j" => fun f : ℕ → _ => ⨆ n, f n
local notation "lub" => fun _ => isLUB_iSup
universe u v
variable {C : Type u} [CompleteBooleanAlgebra C]
  {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (C := C) j lub} {K : CompactNakanoRange}
local instance relative (s : C) : CompleteBooleanAlgebra (Iic s) := principalIdealCompleteBooleanAlgebra s
local notation "X" => BooleanNakanoSpace μ p
local notation "σ" => booleanScalarSupport j lub
local notation "eval" => booleanScalarEvaluation j lub
local notation "full[" p "]" => (eval (p).scalar).value K.values K.compact.measurableSet = ⊤

/-- Coordinates on the support, recorded by their joint law and exponent.
The distribution is with respect to the actual support measure of a. -/
structure Coordinates (K : CompactNakanoRange) (a : X)
    (hfull : (eval p.scalar).value K.values K.compact.measurableSet = ⊤) where
  γ : SigmaBooleanEvaluation (Space K) (Iic (σ a.scalar)) j
  exponent : ∀ U (hU : MeasurableSet U),
    γ.value ((fun z => z.1.1) ⁻¹' U) ((measurable_fst.comp measurable_fst) hU) =
      (positiveGeneratorExponentCoordinate a K.compact.measurableSet hfull).value U hU
  law : coordinateDistribution γ lub (conditionalScaleSupportMeasure a) = weighted K

def exponentValue (K : CompactNakanoRange) (z : Space K) : ℝ := z.1.1
theorem measurable_exponentValue (K : CompactNakanoRange) : Measurable (exponentValue K) :=
  measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)

/-- Start with p=q and a=(2x)^(1/q) in the unweighted product. -/
def coordinatesOfProduct (a : X) (hfull : full[p])
    (β : SigmaBooleanEvaluation (Space K) C j)
    (hβ : coordinateDistribution β lub μ = original K)
    (hq : p.scalar = (coordinateScalar β lub (exponentValue K) (measurable_exponentValue K)).toRational)
    (ha : a.scalar = (coordinateScalar β lub (anchor K) (measurable_anchor K)).toRational) :
    Coordinates K a hfull := by
  let s := σ a.scalar
  let δ := booleanEvaluationRestrict j lub s β
  let γ : SigmaBooleanEvaluation (Space K) (Iic s) j :=
    { value := δ.value
      map_empty := δ.map_empty
      map_compl := δ.map_compl
      map_iUnion := fun S hS => (δ.map_iUnion S hS).trans
        ((principalIdealCountableSup_isLUB j lub s _).unique isLUB_iSup) }
  refine ⟨γ, ?_, ?_⟩
  · intro U hU
    have hi := (MeasurableEmbedding.subtype_coe K.compact.measurableSet).measurableSet_image' hU
    apply Subtype.ext
    change s ⊓ β.value ((fun z => z.1.1) ⁻¹' U) _ =
      ((eval (booleanScalarRestrict s p.scalar)).value (Subtype.val '' U) hi : C)
    rw [booleanScalarEvaluation_restrict_value j lub s p.scalar j lub hi, hq,
      booleanScalarEvaluation_coordinate]
    have he : exponentValue K ⁻¹' (Subtype.val '' U) = (fun z : Space K => z.1.1) ⁻¹' U := by
      ext z
      exact ⟨fun ⟨x,hx,hxz⟩ => show z.1.1 ∈ U from (show x = z.1.1 from Subtype.ext hxz) ▸ hx,
        fun hz => ⟨_,hz,rfl⟩⟩
    change _ = s ⊓ β.value (exponentValue K ⁻¹' (Subtype.val '' U)) _
    congr 2
    exact he.symm
  · let w := fun z : Space K => |anchor K z| ^ max 1 (exponentValue K z)
    have hw : Measurable w := (measurable_anchor K).abs.pow (measurable_const.max (measurable_exponentValue K))
    have hw' : (coordinateScalar β lub w hw).toRational =
        booleanNakanoPower j lub a.scalar p.scalar := by
      rw [ha,hq,booleanNakanoPower_coordinate]
    have hd := coordinateDistribution_weightOn_coordinate j lub μ β a rfl w hw
      (fun _ => Real.rpow_nonneg (abs_nonneg _) _) hw'
    rw [hβ] at hd
    refine Eq.trans ?_ (hd.trans (change_of_weight K))
    ext U hU
    rw [coordinateDistribution_apply _ _ _ hU, coordinateDistribution_apply _ _ _ hU]
    rfl

namespace Coordinates
variable {a : BooleanNakanoSpace μ p}
  {hfull : (booleanScalarEvaluation (fun f : ℕ → C => ⨆ n, f n) lub p.scalar).value
    K.values K.compact.measurableSet = ⊤}
  (T : Coordinates K a hfull)

def map {D : Type v} [CompleteBooleanAlgebra D]
    {ν : BooleanSigmaMeasureData D (fun f : ℕ → D => ⨆ n, f n)}
    {q : BooleanNakanoExponent (C := D) j lub}
    (J : LatticeLinearIsometry X (BooleanNakanoSpace ν q)) (ha : 0 ≤ a)
    (hJ : ∀ x, cutModular (J x) = cutModular x) (hq : full[q]) :
    Coordinates K (J a) hq := by
  letI (s : D) : CompleteBooleanAlgebra (Iic s) := principalIdealCompleteBooleanAlgebra s
  let δ := T.γ.map (fun f : ℕ → Iic (σ (J a).scalar) => ⨆ n, f n) lub lub
    (supportEventHom J a ha) (supportEventHom_leftOrdContinuous J a ha hJ)
  refine ⟨δ, ?_, ?_⟩
  · intro U hU
    change supportEventHom J a ha (T.γ.value _ _) = _
    rw [T.exponent U hU, supportEventHom_exponentCoordinateValue J a ha hJ K.compact hfull hq hU]
  · rw [← T.law]
    ext U hU
    rw [coordinateDistribution_apply _ _ _ hU, coordinateDistribution_apply _ _ _ hU]
    exact supportEventHom_mass J a ha hJ _

local notation "A" => ({a} : Set X)
local notation "d[" b "]" => region T.γ b
local notation "U[" b "," t "]" => d[b] ⊓ xEvent T.γ t
local notation "V[" b "]" => d[b] ⊓ yEvent T.γ yHalf
local notation "B[" b "]" => ({eventProjection (U[b,xHalf]).1 a, a} : Set X)

theorem singleton_algebra : supportRatioAlgebra A a = qAlgebra T.γ := by
  apply le_antisymm
  · intro z hz
    rw [mem_supportRatioAlgebra_singleton_iff_exponentEvent a K.compact.measurableSet hfull] at hz
    obtain ⟨E,hE,rfl⟩ := hz
    exact ⟨E,hE,(T.exponent E hE).symm⟩
  · rintro _ ⟨E,hE,rfl⟩
    rw [mem_supportRatioAlgebra_singleton_iff_exponentEvent a K.compact.measurableSet hfull]
    exact ⟨E,hE,(T.exponent E hE).symm⟩

theorem named_le_qx (β : ℝ) : supportRatioAlgebra B[β] a ≤ qxAlgebra T.γ := by
  have hle : supportRatioAlgebra A a ≤ qxAlgebra T.γ := T.singleton_algebra.le.trans (q_le_qx _)
  have hu : U[β,xHalf] ∈ qxAlgebra T.γ :=
    (qxAlgebra T.γ).inf_mem (q_le_qx _ (region_mem _ _)) (x_mem _ _)
  apply booleanSigmaClosure_le (coordinateEventAlgebra_countableSupClosed _)
  rintro _ (⟨r,rfl⟩ | ⟨x,hx,r,rfl⟩)
  · exact hle (subset_booleanSigmaClosure (Or.inl (mem_range_self r)))
  · rcases hx with rfl | hx
    · rw [supportRatio_anchorComponent, booleanScalarIndicator_cut]
      split_ifs
      · exact BooleanSubalgebra.top_mem
      · exact hu
      · exact BooleanSubalgebra.bot_mem
    · exact hle (subset_booleanSigmaClosure (Or.inr ⟨_,hx,r,rfl⟩))

theorem x_probability (β : ℝ) (t : I) :
    componentProbability A a (U[β,t]) = bernoulliMass (d[β]) ((t:ℝ)^2) := by
  refine component_probability_on_region (sq_nonneg _) (by nlinarith [t.2.1,t.2.2])
    (T.singleton_algebra.ge (region_mem _ _)) ?_
  intro z hz
  rw [← tilted_Iic]
  exact x_factor _ (ξ := tilted) T.law t z (T.singleton_algebra.le hz)

theorem y_probability (β : ℝ) (S : Set X) (hS : A ⊆ S)
    (h : supportRatioAlgebra S a ≤ qxAlgebra T.γ) :
    componentProbability S a (V[β]) = bernoulliMass (d[β]) (1/2) := by
  refine component_probability_on_region (by norm_num) (by norm_num)
    (supportRatioAlgebra_mono a hS (T.singleton_algebra.ge (region_mem _ _))) ?_
  exact fun z hz => y_factor _ (ξ := tilted) T.law yHalf z (h hz)

theorem half_laws (β : ℝ) :
    componentProbability A a (U[β,xHalf]) = bernoulliMass (d[β]) (1/2) ∧
    componentProbability A a (V[β]) = bernoulliMass (d[β]) (1/2) ∧
    componentProbability B[β] a (V[β]) = bernoulliMass (d[β]) (1/2) :=
  ⟨by rw [T.x_probability, xHalf_sq],
    T.y_probability β _ Subset.rfl (T.singleton_algebra.le.trans (q_le_qx _)),
    T.y_probability β _ (by simp) (T.named_le_qx β)⟩

/-- §6. Over B the law of v is the original law of u over A. The mass
at one for u itself over B is u/a. -/
theorem extension_laws (β : ℝ) :
    SupportConditionalLawAgreement A B[β] a
      (fun _ : Fin 1 => eventProjection (U[β,xHalf]).1 a)
      (fun _ => eventProjection (V[β]).1 a) ∧
    componentProbability B[β] a (U[β,xHalf]) =
      supportRatio a (eventProjection (U[β,xHalf]).1 a) := by
  have h := T.half_laws β
  refine ⟨component_law_iff.mpr (h.1.trans h.2.2.symm), ?_⟩
  rw [supportRatio_anchorComponent]
  exact component_probability_named (by simp)

end Coordinates
end
end NakanoLattices.WeightedProduct
