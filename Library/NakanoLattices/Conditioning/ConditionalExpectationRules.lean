import NakanoLattices.Conditioning.ConditionalExpectation
import NakanoLattices.MeasureAlgebras.BooleanScalarProducts
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Conditional-expectation identities from the original conditioning-event tests. -/

namespace NakanoLattices

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

noncomputable section

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joinSeq" => fun a : ℕ → C => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "Mass" => BooleanSigmaMeasureData C joinSeq
local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤
local notation "addS" => booleanScalarAdd joinSeq joinLUB
local notation "scale" => booleanScalarSmul joinSeq joinLUB
local notation "mul" => booleanScalarMul joinSeq joinLUB
local notation "valueLaw" => coordinateEventDistribution
local notation "unary" => booleanScalarEvaluation joinSeq joinLUB

section BoundedCalculus

variable {Z : Type*} [MeasurableSpace Z]

theorem eventCoordinate_ae_abs_le (μ : Mass) (β : SigmaBooleanEvaluation Z C joinSeq)
    (a : C) {V : Z → ℝ} (hV : Measurable V) {M : ℝ≥0}
    (h : BooleanScalarBoundedBy M (coordinateScalar β joinLUB V hV).toRational) :
    ∀ᵐ z ∂valueLaw β μ a, |V z| ≤ (M : ℝ) := by
  have hl : (fun _ => -(M : ℝ)) ≤ᵐ[valueLaw β μ a] V :=
    coordinateEventDistribution_ae_le β μ a measurable_const hV
      ((booleanScalarConst_coordinate joinSeq joinLUB β (-(M : ℝ))).ge.trans h.1)
  have hu : V ≤ᵐ[valueLaw β μ a] (fun _ => (M : ℝ)) :=
    coordinateEventDistribution_ae_le β μ a hV measurable_const
      (h.2.trans (booleanScalarConst_coordinate joinSeq joinLUB β (M : ℝ)).le)
  filter_upwards [hl, hu] with z hz hw
  exact abs_le.mpr ⟨hz, hw⟩

theorem coordinate_boundedBy_of_ae (μ : Mass) (β : SigmaBooleanEvaluation Z C joinSeq)
    {V : Z → ℝ} (hV : Measurable V) {M : ℝ≥0}
    (h : ∀ᵐ z ∂valueLaw β μ ⊤, |V z| ≤ (M : ℝ)) :
    BooleanScalarBoundedBy M (coordinateScalar β joinLUB V hV).toRational := by
  refine ⟨?_, ?_⟩
  · rw [booleanScalarConst_coordinate joinSeq joinLUB β]
    exact coordinateScalar_le_of_ae μ β measurable_const hV (h.mono fun _ hz => (abs_le.mp hz).1)
  · rw [booleanScalarConst_coordinate joinSeq joinLUB β]
    exact coordinateScalar_le_of_ae μ β hV measurable_const (h.mono fun _ hz => (abs_le.mp hz).2)

end BoundedCalculus

theorem jointCoordinate_eq {ι : Type*} [Countable ι] (f : ι → Scalar) (i : ι) :
    (coordinateScalar (intrinsicJointBorel joinSeq joinLUB f) joinLUB (Function.eval i)
      (measurable_pi_apply i)).toRational = f i :=
  IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut joinSeq joinLUB f i)

private theorem boundedBy_jointBorelApply (μ : Mass) {ι : Type*} [Countable ι]
    (f : ι → Scalar) (M : ι → ℝ≥0) (hf : ∀ i, BooleanScalarBoundedBy (M i) (f i))
    (V : (ι → ℝ) → ℝ) (hV : Measurable V) (B : ℝ≥0)
    (h : ∀ z, (∀ i, |z i| ≤ (M i : ℝ)) → |V z| ≤ (B : ℝ)) :
    BooleanScalarBoundedBy B (intrinsicJointBorelApply joinSeq joinLUB f V hV) := by
  let β := intrinsicJointBorel joinSeq joinLUB f
  apply coordinate_boundedBy_of_ae μ β hV
  have hall : ∀ᵐ z ∂valueLaw β μ ⊤, ∀ i, |z i| ≤ (M i : ℝ) := by
    rw [ae_all_iff]
    intro i
    exact eventCoordinate_ae_abs_le μ β ⊤ (measurable_pi_apply i)
      (by rw [jointCoordinate_eq]; exact hf i)
  exact hall.mono h

theorem booleanScalarBoundedBy_add (μ : Mass) {f g : Scalar} {M N : ℝ≥0}
    (hf : BooleanScalarBoundedBy M f) (hg : BooleanScalarBoundedBy N g) :
    BooleanScalarBoundedBy (M + N) (addS f g) := by
  apply boundedBy_jointBorelApply μ ![f, g] ![M, N]
  · intro i
    fin_cases i
    · exact hf
    · exact hg
  · intro z hz
    exact (abs_add_le (z 0) (z 1)).trans (add_le_add (hz 0) (hz 1))

theorem booleanScalarBoundedBy_smul (μ : Mass) (t : ℝ) {f : Scalar} {M : ℝ≥0}
    (hf : BooleanScalarBoundedBy M f) :
    BooleanScalarBoundedBy (‖t‖₊ * M) (scale t f) := by
  apply boundedBy_jointBorelApply μ (fun _ : Fin 1 => f) (fun _ => M) (fun _ => hf)
  intro z hz
  simpa only [abs_mul, NNReal.coe_mul, coe_nnnorm, Real.norm_eq_abs] using
    mul_le_mul_of_nonneg_left (hz 0) (abs_nonneg t)

theorem booleanSignedEventIntegral_mono (μ : Mass) (hμ : μ.mass ⊤ ≠ ∞)
    {f g : Scalar} {M N : ℝ≥0} (hf : BooleanScalarBoundedBy M f) (hg : BooleanScalarBoundedBy N g)
    (h : f ≤ g) (a : C) : booleanSignedEventIntegral μ f a ≤ booleanSignedEventIntegral μ g a := by
  let u : Fin 2 → Scalar := ![f, g]
  let β := intrinsicJointBorel joinSeq joinLUB u
  let F : (Fin 2 → ℝ) → ℝ := Function.eval 0
  let G : (Fin 2 → ℝ) → ℝ := Function.eval 1
  have hF : Measurable F := measurable_pi_apply 0
  have hG : Measurable G := measurable_pi_apply 1
  have hFf : (coordinateScalar β joinLUB F hF).toRational = f := jointCoordinate_eq u 0
  have hGg : (coordinateScalar β joinLUB G hG).toRational = g := jointCoordinate_eq u 1
  have hiF := eventCoordinate_integrable μ hμ β a hF (by rwa [hFf] : BooleanScalarBoundedBy M _)
  have hiG := eventCoordinate_integrable μ hμ β a hG (by rwa [hGg] : BooleanScalarBoundedBy N _)
  rw [← hFf, ← hGg, booleanSignedEventIntegral_coordinate β μ a F hF hiF,
    booleanSignedEventIntegral_coordinate β μ a G hG hiG]
  exact integral_mono_ae hiF hiG (coordinateEventDistribution_ae_le β μ a hF hG (by rwa [hFf, hGg]))

theorem booleanSignedEventIntegral_add (μ : Mass) (hμ : μ.mass ⊤ ≠ ∞)
    {f g : Scalar} {M N : ℝ≥0} (hf : BooleanScalarBoundedBy M f) (hg : BooleanScalarBoundedBy N g)
    (a : C) : booleanSignedEventIntegral μ (addS f g) a =
      booleanSignedEventIntegral μ f a + booleanSignedEventIntegral μ g a := by
  let u : Fin 2 → Scalar := ![f, g]
  let β := intrinsicJointBorel joinSeq joinLUB u
  let F : (Fin 2 → ℝ) → ℝ := Function.eval 0
  let G : (Fin 2 → ℝ) → ℝ := Function.eval 1
  have hF : Measurable F := measurable_pi_apply 0
  have hG : Measurable G := measurable_pi_apply 1
  have hFf : (coordinateScalar β joinLUB F hF).toRational = f := jointCoordinate_eq u 0
  have hGg : (coordinateScalar β joinLUB G hG).toRational = g := jointCoordinate_eq u 1
  have hiF := eventCoordinate_integrable μ hμ β a hF (by rwa [hFf] : BooleanScalarBoundedBy M _)
  have hiG := eventCoordinate_integrable μ hμ β a hG (by rwa [hGg] : BooleanScalarBoundedBy N _)
  rw [← hFf, ← hGg, booleanScalarAdd_coordinate,
    booleanSignedEventIntegral_coordinate β μ a _ (hF.add hG) (hiF.add hiG),
    booleanSignedEventIntegral_coordinate β μ a F hF hiF,
    booleanSignedEventIntegral_coordinate β μ a G hG hiG]
  exact integral_add hiF hiG

theorem booleanSignedEventIntegral_smul (μ : Mass) (hμ : μ.mass ⊤ ≠ ∞)
    (t : ℝ) {f : Scalar} {M : ℝ≥0} (hf : BooleanScalarBoundedBy M f) (a : C) :
    booleanSignedEventIntegral μ (scale t f) a = t * booleanSignedEventIntegral μ f a := by
  let β := intrinsicJointBorel joinSeq joinLUB (fun _ : Fin 1 => f)
  let F : (Fin 1 → ℝ) → ℝ := Function.eval 0
  have hF : Measurable F := measurable_pi_apply 0
  have hFf : (coordinateScalar β joinLUB F hF).toRational = f := jointCoordinate_eq _ 0
  have hi := eventCoordinate_integrable μ hμ β a hF (by rwa [hFf] : BooleanScalarBoundedBy M _)
  rw [← hFf, booleanScalarSmul_coordinate,
    booleanSignedEventIntegral_coordinate β μ a _ (measurable_const.mul hF) (hi.const_mul t),
    booleanSignedEventIntegral_coordinate β μ a F hF hi, integral_const_mul]

section Rules

/-- Conditioning fixes all bounded scalars measurable over its algebra. -/
theorem booleanConditionalExpectation_fix (μ : Mass) (hμ : μ.mass ⊤ ≠ ∞)
    (H : BooleanSubalgebra C) (hH : IsCountableSupClosed joinSeq H) (f : Scalar) (M : ℝ≥0)
    (hf : BooleanScalarBoundedBy M f) (hfH : ∀ q, f.cut q ∈ H) :
    booleanConditionalExpectation μ hμ H hH f M hf = f := by
  have h := booleanConditionalExpectation_spec μ hμ H hH f M hf
  exact booleanConditionalExpectation_unique μ hμ h.1 hf h.2 ⟨hfH, fun _ _ => rfl⟩

/-- Order preservation follows by testing both expectations on conditioning events. -/
theorem booleanConditionalExpectation_mono (μ : Mass) (hμ : μ.mass ⊤ ≠ ∞)
    (H : BooleanSubalgebra C) (hH : IsCountableSupClosed joinSeq H) {f g : Scalar} (M N : ℝ≥0)
    (hf : BooleanScalarBoundedBy M f) (hg : BooleanScalarBoundedBy N g) (h : f ≤ g) :
    booleanConditionalExpectation μ hμ H hH f M hf ≤ booleanConditionalExpectation μ hμ H hH g N hg := by
  obtain ⟨hF, hFH, htestF⟩ := booleanConditionalExpectation_spec μ hμ H hH f M hf
  obtain ⟨hG, hGH, htestG⟩ := booleanConditionalExpectation_spec μ hμ H hH g N hg
  apply boundedScalar_le_of_eventTests μ hμ H hF hG hFH hGH
  intro a ha
  rw [htestF a ha, htestG a ha]
  exact booleanSignedEventIntegral_mono μ hμ hf hg h a

theorem booleanConditionalExpectation_nonneg (μ : Mass) (hμ : μ.mass ⊤ ≠ ∞)
    (H : BooleanSubalgebra C) (hH : IsCountableSupClosed joinSeq H)
    (f : Scalar) (M : ℝ≥0) (hf : BooleanScalarBoundedBy M f)
    (h : booleanScalarConst joinSeq joinLUB 0 ≤ f) :
    booleanScalarConst joinSeq joinLUB 0 ≤ booleanConditionalExpectation μ hμ H hH f M hf := by
  let zero : Scalar := booleanScalarConst joinSeq joinLUB 0
  have hz : BooleanScalarBoundedBy 0 zero := by simp [BooleanScalarBoundedBy, zero]
  have hzH (q : ℚ) : zero.cut q ∈ H := by
    change (booleanScalarConst joinSeq joinLUB 0).cut q ∈ H
    rw [booleanScalarConst_cut]
    split <;> simp
  change zero ≤ _
  rw [← booleanConditionalExpectation_fix μ hμ H hH zero 0 hz hzH]
  exact booleanConditionalExpectation_mono μ hμ H hH 0 M hz hf h

theorem booleanConditionalExpectation_add (μ : Mass) (hμ : μ.mass ⊤ ≠ ∞)
    (H : BooleanSubalgebra C) (hH : IsCountableSupClosed joinSeq H) (f g : Scalar) (M N : ℝ≥0)
    (hf : BooleanScalarBoundedBy M f) (hg : BooleanScalarBoundedBy N g) :
    booleanConditionalExpectation μ hμ H hH (addS f g) (M + N) (booleanScalarBoundedBy_add μ hf hg) =
      addS (booleanConditionalExpectation μ hμ H hH f M hf) (booleanConditionalExpectation μ hμ H hH g N hg) := by
  obtain ⟨hF, hFH, htestF⟩ := booleanConditionalExpectation_spec μ hμ H hH f M hf
  obtain ⟨hG, hGH, htestG⟩ := booleanConditionalExpectation_spec μ hμ H hH g N hg
  have h := booleanConditionalExpectation_spec μ hμ H hH (addS f g) (M + N) (booleanScalarBoundedBy_add μ hf hg)
  refine booleanConditionalExpectation_unique μ hμ h.1
    (booleanScalarBoundedBy_add μ hF hG) h.2 ⟨?_, ?_⟩
  · intro q
    rw [booleanScalarAdd, intrinsicJointBorelApply_cut]
    apply conditioning_jointBorelValue_mem μ hμ H hH
    intro i r
    fin_cases i
    · exact hFH r
    · exact hGH r
  · intro a ha
    rw [booleanSignedEventIntegral_add μ hμ hF hG,
      htestF a ha, htestG a ha, booleanSignedEventIntegral_add μ hμ hf hg]

theorem booleanConditionalExpectation_smul (μ : Mass) (hμ : μ.mass ⊤ ≠ ∞)
    (H : BooleanSubalgebra C) (hH : IsCountableSupClosed joinSeq H) (t : ℝ) (f : Scalar) (M : ℝ≥0)
    (hf : BooleanScalarBoundedBy M f) :
    booleanConditionalExpectation μ hμ H hH (scale t f) (‖t‖₊ * M)
      (booleanScalarBoundedBy_smul μ t hf) = scale t (booleanConditionalExpectation μ hμ H hH f M hf) := by
  obtain ⟨hF, hFH, htestF⟩ := booleanConditionalExpectation_spec μ hμ H hH f M hf
  have h := booleanConditionalExpectation_spec μ hμ H hH (scale t f) (‖t‖₊ * M)
    (booleanScalarBoundedBy_smul μ t hf)
  refine booleanConditionalExpectation_unique μ hμ h.1
    (booleanScalarBoundedBy_smul μ t hF) h.2 ⟨?_, ?_⟩
  · intro q
    rw [booleanScalarSmul, intrinsicJointBorelApply_cut]
    exact conditioning_jointBorelValue_mem μ hμ H hH _ (fun _ r => hFH r) _
  · intro a ha
    rw [booleanSignedEventIntegral_smul μ hμ t hF, htestF a ha,
      booleanSignedEventIntegral_smul μ hμ t hf]

/-- Expectations onto nested conditioning algebras obey the tower property. -/
theorem booleanConditionalExpectation_tower (μ : Mass) (hμ : μ.mass ⊤ ≠ ∞)
    (H : BooleanSubalgebra C) (hH : IsCountableSupClosed joinSeq H) (K : BooleanSubalgebra C)
    (hK : IsCountableSupClosed joinSeq K) (hKH : K ≤ H)
    (f : Scalar) (M : ℝ≥0) (hf : BooleanScalarBoundedBy M f) :
    booleanConditionalExpectation μ hμ K hK (booleanConditionalExpectation μ hμ H hH f M hf) M
      (booleanConditionalExpectation_spec μ hμ H hH f M hf).1 =
      booleanConditionalExpectation μ hμ K hK f M hf := by
  have hF := booleanConditionalExpectation_spec μ hμ H hH f M hf
  have h₁ := booleanConditionalExpectation_spec μ hμ K hK
    (booleanConditionalExpectation μ hμ H hH f M hf) M hF.1
  have h₂ := booleanConditionalExpectation_spec μ hμ K hK f M hf
  refine booleanConditionalExpectation_unique μ hμ h₁.1 h₂.1 ⟨h₁.2.1, ?_⟩ h₂.2
  intro a ha
  exact (h₁.2.2 a ha).trans (hF.2.2 a (hKH ha))

end Rules

section Pullout

/-- Restriction on the value space intersects the original event with
the Boolean value of the restriction set. -/
theorem coordinateEventDistribution_restrict {Z : Type*} [MeasurableSpace Z]
    (μ : Mass) (β : SigmaBooleanEvaluation Z C joinSeq) (c : C) {A : Set Z} (hA : MeasurableSet A) :
    (valueLaw β μ c).restrict A = valueLaw β μ (c ⊓ β.value A hA) := by
  ext S hS
  rw [Measure.restrict_apply hS, coordinateEventDistribution_apply β μ c (hS.inter hA),
    coordinateEventDistribution_apply β μ _ hS, β.map_inter joinLUB S A hS hA]
  ac_rfl

private theorem integral_mul_eq_of_preimage_tests {Z : Type*} [MeasurableSpace Z]
    (ρ : Measure Z) [IsFiniteMeasure ρ] {ψ F U : Z → ℝ}
    (hψ : Measurable ψ) (hF : Measurable F) (hU : Measurable U) (B M : ℝ≥0)
    (hψB : ∀ᵐ z ∂ρ, |ψ z| ≤ (B : ℝ))
    (hFB : ∀ᵐ z ∂ρ, |F z| ≤ (M : ℝ)) (hUB : ∀ᵐ z ∂ρ, |U z| ≤ (M : ℝ))
    (htest : ∀ A : Set ℝ, MeasurableSet A →
      (∫ z in ψ ⁻¹' A, F z ∂ρ) = ∫ z in ψ ⁻¹' A, U z ∂ρ) :
    (∫ z, ψ z * F z ∂ρ) = ∫ z, ψ z * U z ∂ρ := by
  have hint (s : SimpleFunc ℝ ℝ) {V : Z → ℝ} (hV : Measurable V)
      (hb : ∀ᵐ z ∂ρ, |V z| ≤ (M : ℝ)) : Integrable (fun z => s (ψ z) * V z) ρ :=
    (s.comp ψ hψ).integrable_of_isFiniteMeasure.mul_bdd hV.aestronglyMeasurable
      (by simpa only [Real.norm_eq_abs] using hb)
  have hsimple (s : SimpleFunc ℝ ℝ) :
      (∫ z, s (ψ z) * F z ∂ρ) = ∫ z, s (ψ z) * U z ∂ρ := by
    induction s using SimpleFunc.induction with
    | @const t A hA =>
        have he (V : Z → ℝ) :
            (fun z => (SimpleFunc.piecewise A hA (SimpleFunc.const _ t)
              (SimpleFunc.const _ 0)) (ψ z) * V z) =
              (ψ ⁻¹' A).indicator (fun z => t * V z) := by
          funext z
          by_cases hz : ψ z ∈ A <;> simp [SimpleFunc.coe_piecewise, hz]
        rw [he F, he U, integral_indicator (hψ hA), integral_indicator (hψ hA),
          integral_const_mul, integral_const_mul, htest _ hA]
    | @add f g _ hf hg =>
        simp only [SimpleFunc.add_apply, add_mul]
        rw [integral_add (hint f hF hFB) (hint g hF hFB),
          integral_add (hint f hU hUB) (hint g hU hUB), hf, hg]
  let S : Set ℝ := Icc (-(B : ℝ)) (B : ℝ)
  have hzero : (0 : ℝ) ∈ S := ⟨neg_nonpos.mpr B.coe_nonneg, B.coe_nonneg⟩
  let s n : SimpleFunc ℝ ℝ := SimpleFunc.approxOn id measurable_id S 0 hzero n
  have hsB (n : ℕ) (x : ℝ) : |s n x| ≤ (B : ℝ) :=
    abs_le.mpr (SimpleFunc.approxOn_mem measurable_id hzero n x)
  have hpoint : ∀ᵐ z ∂ρ, Tendsto (fun n => s n (ψ z)) atTop (𝓝 (ψ z)) := by
    filter_upwards [hψB] with z hz
    exact SimpleFunc.tendsto_approxOn measurable_id hzero (subset_closure (abs_le.mp hz))
  have hlim {V : Z → ℝ} (hV : Measurable V) (hb : ∀ᵐ z ∂ρ, |V z| ≤ (M : ℝ)) :
      Tendsto (fun n => ∫ z, s n (ψ z) * V z ∂ρ) atTop
        (𝓝 (∫ z, ψ z * V z ∂ρ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (B : ℝ) * (M : ℝ))
      (fun n => (((s n).measurable.comp hψ).mul hV).aestronglyMeasurable)
      (integrable_const _) (fun n => ?_) (hpoint.mono fun z hz => hz.mul tendsto_const_nhds)
    filter_upwards [hb] with z hz
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hsB n (ψ z)) hz (abs_nonneg _) B.coe_nonneg
  have h₁ := hlim hF hFB
  have h₂ := hlim hU hUB
  rw [← funext fun n => hsimple (s n)] at h₂
  exact tendsto_nhds_unique h₁ h₂

theorem booleanScalarBoundedBy_mul (μ : Mass) {f g : Scalar} {M N : ℝ≥0}
    (hf : BooleanScalarBoundedBy M f) (hg : BooleanScalarBoundedBy N g) :
    BooleanScalarBoundedBy (M * N) (mul f g) := by
  apply boundedBy_jointBorelApply μ ![f, g] ![M, N]
  · intro i
    fin_cases i
    · exact hf
    · exact hg
  · intro z hz
    rw [abs_mul]
    exact mul_le_mul (hz 0) (hz 1) (abs_nonneg _) M.coe_nonneg

/-- Integral tests on the Borel events of a bounded multiplier suffice
for equality of the two integrals after multiplication. -/
theorem booleanSignedEventIntegral_mul_of_scalarTests (μ : Mass) (hμ : μ.mass ⊤ ≠ ∞)
    (ψ f u : Scalar) (B M : ℝ≥0) (hψ : BooleanScalarBoundedBy B ψ)
    (hf : BooleanScalarBoundedBy M f) (hu : BooleanScalarBoundedBy M u)
    (c : C) (htests : ∀ A : Set ℝ, ∀ hA : MeasurableSet A,
      booleanSignedEventIntegral μ u (c ⊓ (unary ψ).value A hA) =
        booleanSignedEventIntegral μ f (c ⊓ (unary ψ).value A hA)) :
    booleanSignedEventIntegral μ (mul ψ u) c = booleanSignedEventIntegral μ (mul ψ f) c := by
  let x : Fin 3 → Scalar := ![ψ, f, u]
  let β := intrinsicJointBorel joinSeq joinLUB x
  let R : (Fin 3 → ℝ) → ℝ := Function.eval 0
  let F : (Fin 3 → ℝ) → ℝ := Function.eval 1
  let U : (Fin 3 → ℝ) → ℝ := Function.eval 2
  have hR : Measurable R := measurable_pi_apply 0
  have hF : Measurable F := measurable_pi_apply 1
  have hU : Measurable U := measurable_pi_apply 2
  have hRψ : (coordinateScalar β joinLUB R hR).toRational = ψ := jointCoordinate_eq x 0
  have hFf : (coordinateScalar β joinLUB F hF).toRational = f := jointCoordinate_eq x 1
  have hUu : (coordinateScalar β joinLUB U hU).toRational = u := jointCoordinate_eq x 2
  let ρ := valueLaw β μ c
  letI := isFiniteMeasure_coordinateEventDistribution β μ hμ c
  have hRB := eventCoordinate_ae_abs_le μ β c hR (by rwa [hRψ] : BooleanScalarBoundedBy B _)
  have hFB := eventCoordinate_ae_abs_le μ β c hF (by rwa [hFf] : BooleanScalarBoundedBy M _)
  have hUB := eventCoordinate_ae_abs_le μ β c hU (by rwa [hUu] : BooleanScalarBoundedBy M _)
  have htest (A : Set ℝ) (hA : MeasurableSet A) :
      (∫ z in R ⁻¹' A, U z ∂ρ) = ∫ z in R ⁻¹' A, F z ∂ρ := by
    let d := β.value (R ⁻¹' A) (hR hA)
    have he : intrinsicJointBorel joinSeq joinLUB (fun _ : Fin 1 => ψ) =
        β.comap (fun z (_ : Fin 1) => R z) (measurable_pi_iff.mpr fun _ => hR) := by
      rw [← hRψ]
      exact intrinsicJointBorel_of_coordinate joinSeq joinLUB β (fun _ : Fin 1 => R) (fun _ => hR)
    have hval : (unary ψ).value A hA = d := by
      unfold booleanScalarEvaluation
      rw [he]
      rfl
    have hUF := htests A hA
    rw [hval] at hUF
    have hiU := eventCoordinate_integrable μ hμ β (c ⊓ d) hU
      (by rwa [hUu] : BooleanScalarBoundedBy M _)
    have hiF := eventCoordinate_integrable μ hμ β (c ⊓ d) hF
      (by rwa [hFf] : BooleanScalarBoundedBy M _)
    rw [← hUu, ← hFf, booleanSignedEventIntegral_coordinate β μ _ U hU hiU,
      booleanSignedEventIntegral_coordinate β μ _ F hF hiF] at hUF
    change (∫ z, U z ∂ρ.restrict (R ⁻¹' A)) = ∫ z, F z ∂ρ.restrict (R ⁻¹' A)
    rwa [coordinateEventDistribution_restrict μ β c (hR hA)]
  have hiR := eventCoordinate_integrable μ hμ β c hR (by rwa [hRψ] : BooleanScalarBoundedBy B _)
  have hiRU := hiR.mul_bdd hU.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hUB)
  have hiRF := hiR.mul_bdd hF.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hFB)
  rw [← hRψ, ← hUu, ← hFf, booleanScalarMul_coordinate, booleanScalarMul_coordinate,
    booleanSignedEventIntegral_coordinate β μ c _ (hR.mul hU) hiRU,
    booleanSignedEventIntegral_coordinate β μ c _ (hR.mul hF) hiRF]
  exact integral_mul_eq_of_preimage_tests ρ hR hU hF B M hRB hUB hFB htest

/-- A bounded conditioning-measurable multiplier can be inserted in the
integral tests on every original conditioning event. -/
theorem booleanSignedEventIntegral_mul_of_conditioning (μ : Mass) (hμ : μ.mass ⊤ ≠ ∞)
    (H : BooleanSubalgebra C) (hH : IsCountableSupClosed joinSeq H)
    (ψ f u : Scalar) (B M : ℝ≥0) (hψ : BooleanScalarBoundedBy B ψ)
    (hf : BooleanScalarBoundedBy M f) (hu : BooleanScalarBoundedBy M u)
    (hψH : ∀ q, ψ.cut q ∈ H) (hCE : IsBooleanConditionalExpectation μ H f u)
    (c : C) (hc : c ∈ H) :
    booleanSignedEventIntegral μ (mul ψ u) c = booleanSignedEventIntegral μ (mul ψ f) c := by
  apply booleanSignedEventIntegral_mul_of_scalarTests μ hμ ψ f u B M hψ hf hu c
  intro A hA
  have hd : (unary ψ).value A hA ∈ H :=
    conditioning_jointBorelValue_mem μ hμ H hH (fun _ : Fin 1 => ψ)
      (fun _ => hψH) (measurable_pi_apply (0 : Fin 1) hA)
  exact hCE.2 _ (H.inf_mem hc hd)

/-- Pullout of a bounded conditioning-measurable multiplier. -/
theorem booleanConditionalExpectation_pullout (μ : Mass) (hμ : μ.mass ⊤ ≠ ∞)
    (H : BooleanSubalgebra C) (hH : IsCountableSupClosed joinSeq H)
    (ψ f : Scalar) (B M : ℝ≥0) (hψ : BooleanScalarBoundedBy B ψ)
    (hf : BooleanScalarBoundedBy M f) (hψH : ∀ q, ψ.cut q ∈ H) :
    booleanConditionalExpectation μ hμ H hH (mul ψ f) (B * M) (booleanScalarBoundedBy_mul μ hψ hf) =
      mul ψ (booleanConditionalExpectation μ hμ H hH f M hf) := by
  let u := booleanConditionalExpectation μ hμ H hH f M hf
  have hu := booleanConditionalExpectation_spec μ hμ H hH f M hf
  have h := booleanConditionalExpectation_spec μ hμ H hH (mul ψ f) (B * M)
    (booleanScalarBoundedBy_mul μ hψ hf)
  refine booleanConditionalExpectation_unique μ hμ h.1
    (booleanScalarBoundedBy_mul μ hψ hu.1) h.2 ⟨?_, ?_⟩
  · intro q
    change (mul ψ u).cut q ∈ H
    rw [booleanScalarMul, intrinsicJointBorelApply_cut]
    apply conditioning_jointBorelValue_mem μ hμ H hH
    intro i r
    fin_cases i
    · exact hψH r
    · exact hu.2.1 r
  · exact booleanSignedEventIntegral_mul_of_conditioning μ hμ H hH ψ f u B M hψ hf hu.1 hψH hu.2

/-- The event integral at the unit is the signed integral on the whole algebra. -/
theorem booleanSignedEventIntegral_top (μ : Mass) (f : Scalar) :
    booleanSignedEventIntegral μ f ⊤ = booleanSignedIntegral joinSeq joinLUB μ f := by
  simp only [booleanSignedEventIntegral, booleanSignedIntegral, booleanWeightedEventMass_eq_lintegral,
    top_inf_eq, booleanPositiveIntegral, intrinsicPositiveIntegral]

theorem booleanSignedIntegral_mul_conditioning (μ : Mass) (hμ : μ.mass ⊤ ≠ ∞)
    (H : BooleanSubalgebra C) (hH : IsCountableSupClosed joinSeq H)
    (ψ f : Scalar) (B M : ℝ≥0) (hψ : BooleanScalarBoundedBy B ψ)
    (hf : BooleanScalarBoundedBy M f) (hψH : ∀ q, ψ.cut q ∈ H) :
    booleanSignedIntegral joinSeq joinLUB μ (mul ψ f) =
      booleanSignedIntegral joinSeq joinLUB μ (mul ψ (booleanConditionalExpectation μ hμ H hH f M hf)) := by
  let u := booleanConditionalExpectation μ hμ H hH f M hf
  have hu := booleanConditionalExpectation_spec μ hμ H hH f M hf
  rw [← booleanSignedEventIntegral_top, ← booleanSignedEventIntegral_top]
  exact (booleanSignedEventIntegral_mul_of_conditioning μ hμ H hH ψ f u B M
    hψ hf hu.1 hψH hu.2 ⊤ H.top_mem).symm

end Pullout

end
end NakanoLattices
