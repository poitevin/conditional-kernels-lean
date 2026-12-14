import NakanoLattices.Conditioning.ConditionalScaleMeasurability
import NakanoLattices.ParameterBands.SupportTransport

/-! Recovery of the exponent transported by the component embedding (Lemma 7.7). -/

namespace NakanoLattices.BooleanNakanoSpace

open GurarijBanachLattice MeasureTheory Set

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

variable {C D : Type*} [CompleteBooleanAlgebra C] [CompleteBooleanAlgebra D]

local notation "joins" => fun u : ℕ → _ => ⨆ n, u n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "unary" => booleanScalarEvaluation joins joinLUB
local instance exponentTransportRelative {E : Type*} [CompleteBooleanAlgebra E] (e : E) :
    CompleteBooleanAlgebra (Iic e) := principalIdealCompleteBooleanAlgebra e

variable {μ : BooleanSigmaMeasureData C (fun u : ℕ → C => ⨆ n, u n)}
  {p : BooleanNakanoExponent (fun u : ℕ → C => ⨆ n, u n) (fun _ => isLUB_iSup)}
  {ν : BooleanSigmaMeasureData D (fun u : ℕ → D => ⨆ n, u n)}
  {q : BooleanNakanoExponent (fun u : ℕ → D => ⨆ n, u n) (fun _ => isLUB_iSup)}
  (J : LatticeLinearIsometry (BooleanNakanoSpace (C := C) μ p)
    (BooleanNakanoSpace (C := D) ν q))
  (a : BooleanNakanoSpace (C := C) μ p) (ha : 0 ≤ a)
  (hJ : ∀ x, cutModular (J x) = cutModular x)

local notation "σ" => booleanScalarSupport joins joinLUB
local notation "A" => Iic (σ a.scalar)
local notation "B" => Iic (σ (J a).scalar)
local notation "j" => supportEventHom J a ha
local notation "hj" => supportEventHom_leftOrdContinuous J a ha hJ
local notation "m" => conditionalScaleSupportMeasure a
local notation "n" => conditionalScaleSupportMeasure (J a)
local notation "hm" => conditionalScaleSupportMeasure_finite a
local notation "hn" => conditionalScaleSupportMeasure_finite (J a)
local notation "transport" => supportScalarMap J a ha hJ

private theorem supportScalarMap_constRpow (f : IntrinsicRationalScalar A ⊥ ⊤) (t : ℝ) (ht : 0 < t) :
    transport (booleanScalarConstRpow f t ht) = booleanScalarConstRpow (transport f) t ht := by
  apply IntrinsicRationalScalar.ext
  intro r
  rw [supportScalarMap_cut]
  have h := (Real.continuous_const_rpow ht.ne').measurable
  change j ((unary f).value ((fun q : ℝ => t ^ q) ⁻¹' Ioi (r : ℝ)) (h measurableSet_Ioi)) =
    (unary (intrinsicScalarMap j hj f)).value ((fun q : ℝ => t ^ q) ⁻¹' Ioi (r : ℝ))
      (h measurableSet_Ioi)
  exact (intrinsicScalarMap_booleanValue joins joins joinLUB joinLUB j hj f
    (h measurableSet_Ioi)).symm

local notation "H" => (⊤ : BooleanSubalgebra A).map j

include hJ in
private theorem supportImage_countablyClosed : IsCountableSupClosed joins H := by
  intro b hb
  have hb' : ∀ k, ∃ c : A, j c = b k := by
    intro k
    obtain ⟨c, _, he⟩ := hb k
    exact ⟨c, he⟩
  choose c hc using hb'
  refine ⟨⨆ k, c k, BooleanSubalgebra.mem_top, ?_⟩
  change j (⨆ k, c k) = ⨆ k, b k
  rw [(hj).map_iSup]
  exact congrArg iSup (funext hc)

private theorem scaled_component_integral (x : BooleanNakanoSpace (C := C) μ p)
    {K : Set ℝ} (hK : IsCompact K)
    (hfull : (unary (conditionalScaleSupportExponent x)).value K hK.measurableSet = ⊤)
    (b : Iic (σ x.scalar)) (t : ℝ) (ht : 0 < t) :
    booleanSignedEventIntegral (conditionalScaleSupportMeasure x)
      (booleanScalarConstRpow (conditionalScaleSupportExponent x) t ht) b =
        (cutModular (t • eventProjection b.1 x)).toReal :=
  (modular_smul_eventProjection_eq_conditionalScaleIntegral x ⊤
    (fun _ _ => BooleanSubalgebra.mem_top) hK hfull b (BooleanSubalgebra.mem_top) t ht).1.symm

set_option maxHeartbeats 1000000 in
/-- The exponent transported by the complete support embedding agrees with
the restricted target exponent, by the conditional scale tests at 2 and 4. -/
theorem supportScalarMap_exponent {K : Set ℝ} (hK : IsCompact K)
    (hp : (unary p.scalar).value K hK.measurableSet = ⊤)
    (hq : (unary q.scalar).value K hK.measurableSet = ⊤) :
    transport (conditionalScaleSupportExponent a) = conditionalScaleSupportExponent (J a) := by
  let P₀ := conditionalScaleSupportExponent a
  let P := conditionalScaleSupportExponent (J a)
  let Q := transport P₀
  have h₀ : (unary P₀).value K hK.measurableSet = ⊤ :=
    conditionalScaleSupportExponent_full_of_full a hK.measurableSet hp
  have hP : (unary P).value K hK.measurableSet = ⊤ :=
    conditionalScaleSupportExponent_full_of_full (J a) hK.measurableSet hq
  have hQ : (unary Q).value K hK.measurableSet = ⊤ := by
    change (unary (intrinsicScalarMap j hj P₀)).value K hK.measurableSet = ⊤
    rw [intrinsicScalarMap_booleanValue joins joins joinLUB joinLUB j hj, h₀, map_top]
  have hH := supportImage_countablyClosed J a ha hJ
  have hmeas (r : ℚ) : Q.cut r ∈ H := by
    change (transport P₀).cut r ∈ H
    rw [supportScalarMap_cut]
    exact ⟨P₀.cut r, BooleanSubalgebra.mem_top, rfl⟩
  have hscale (t : ℝ) (ht : 0 < t) :
      booleanConditionalScale P n hn H hH hK hP t ht = booleanScalarConstRpow Q t ht := by
    obtain ⟨_, _, hbound, hspec⟩ := booleanConditionalScale_spec P n hn H hH hK hP t ht
    obtain ⟨_, hqb, _, _⟩ := booleanConditionalScale_spec Q n hn H hH hK hQ t ht
    apply booleanConditionalExpectation_unique n hn hbound hqb hspec
    constructor
    · intro r
      exact conditioning_jointBorelValue_mem n hn H hH (fun _ : Fin 1 => Q) (fun _ => hmeas)
        (((Real.continuous_const_rpow ht.ne').measurable.comp (measurable_pi_apply (0 : Fin 1)))
          measurableSet_Ioi)
    · intro c hc
      obtain ⟨b, _, rfl⟩ := hc
      have hm₀ := scaled_component_integral a hK h₀ b t ht
      have hn₀ := scaled_component_integral (J a) hK hP (j b) t ht
      calc
        _ = booleanSignedEventIntegral m (booleanScalarConstRpow P₀ t ht) b := by
          rw [show booleanScalarConstRpow Q t ht = transport (booleanScalarConstRpow P₀ t ht) from
            (supportScalarMap_constRpow J a ha hJ P₀ t ht).symm]
          exact supportScalarMap_signedEventIntegral J a ha hJ _ b
        _ = (cutModular (t • eventProjection b.1 a)).toReal := hm₀
        _ = (cutModular (t • eventProjection (j b).1 (J a))).toReal := by
          rw [supportEventHom_projection, ← J.map_smul, hJ]
        _ = _ := hn₀.symm
  exact ((booleanConditionalScale_eq_of_twoScales n hn H hH P Q hK hP
    (hscale 2 (by norm_num)) (hscale 4 (by norm_num))).1).symm

end
end NakanoLattices.BooleanNakanoSpace
