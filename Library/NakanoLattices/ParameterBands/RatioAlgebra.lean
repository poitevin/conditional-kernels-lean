import NakanoLattices.MeasureAlgebras.BooleanMonotoneClass
import NakanoLattices.ParameterBands.Support

/-! The sigma and complete algebras of exponent and ratio conditions (Definition 7.4). -/

namespace NakanoLattices

open GurarijBanachLattice Set

noncomputable section

set_option quotPrecheck false

variable {n : ℕ} {K : Set ℝ}

/-- The vector coordinates of a condition may all be multiplied by the same
positive real number. The exponent coordinate is unchanged. -/
def PositivelyHomogeneousCondition (D : Set ((Fin n → ℝ) × K)) : Prop :=
  ∀ (z : Fin n → ℝ) (q : K) (t : ℝ), 0 < t →
    ((z, q) ∈ D ↔ ((fun i => t * z i), q) ∈ D)

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joins" => fun a : ℕ → _ => ⨆ j, a j
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤

private def tupleWithExponent (u : Fin n → Scalar) (p : Scalar) : Fin n ⊕ Unit → Scalar :=
  Sum.elim u (fun _ => p)

private def tupleExponentCoordinates (z : Fin n ⊕ Unit → ℝ) : (Fin n → ℝ) × ℝ :=
  (fun i => z (.inl i), z (.inr ()))

private theorem measurable_tupleExponentCoordinates :
    Measurable (tupleExponentCoordinates (n := n)) :=
  (measurable_pi_lambda _ (fun i => measurable_pi_apply (Sum.inl i : Fin n ⊕ Unit))).prodMk
    (measurable_pi_apply (Sum.inr () : Fin n ⊕ Unit))

/-- Joint Boolean evaluation of the vector tuple and the exponent, with the
coordinates in the product order of the manuscript. -/
def tupleExponentEvaluation (u : Fin n → Scalar) (p : Scalar) :
    SigmaBooleanEvaluation ((Fin n → ℝ) × ℝ) C (fun a : ℕ → C => ⨆ j, a j) :=
  (intrinsicJointBorel joins joinLUB (tupleWithExponent u p)).comap
    tupleExponentCoordinates measurable_tupleExponentCoordinates

theorem tupleExponentEvaluation_exponent (u : Fin n → Scalar) (p : Scalar)
    {D : Set ℝ} (hD : MeasurableSet D) :
    (tupleExponentEvaluation u p).value (Prod.snd ⁻¹' D) (measurable_snd hD) =
      (booleanScalarEvaluation joins joinLUB p).value D hD := by
  let v := tupleWithExponent u p
  let β := intrinsicJointBorel joins joinLUB v
  let i : Fin n ⊕ Unit := .inr ()
  have h := booleanScalarEvaluation_coordinate β (Function.eval i) (measurable_pi_apply i)
  rw [show (coordinateScalar β joinLUB (Function.eval i) (measurable_pi_apply i)).toRational =
    p from jointCoordinate_eq v i] at h
  exact congrArg (fun γ => γ.value D hD) h.symm

theorem tupleExponentEvaluation_coordinate (u : Fin n → Scalar) (p : Scalar)
    (i : Fin n) {D : Set ℝ} (hD : MeasurableSet D) :
    (tupleExponentEvaluation u p).value ((fun z => z.1 i) ⁻¹' D)
      ((measurable_pi_apply i).comp measurable_fst hD) =
      (booleanScalarEvaluation joins joinLUB (u i)).value D hD := by
  let v := tupleWithExponent u p
  let β := intrinsicJointBorel joins joinLUB v
  let j : Fin n ⊕ Unit := .inl i
  have hu := jointCoordinate_eq v j
  rw [← show (coordinateScalar β joinLUB (Function.eval j) (measurable_pi_apply j)).toRational =
    u i from hu, booleanScalarEvaluation_coordinate]
  rfl

/-- The inclusion of the exponent value set, with all vector coordinates unchanged. -/
def embedExponent : (Fin n → ℝ) × K → (Fin n → ℝ) × ℝ :=
  Prod.map id Subtype.val

theorem measurableEmbedding_embedExponent (hK : MeasurableSet K) :
    MeasurableEmbedding (embedExponent (n := n) (K := K)) :=
  MeasurableEmbedding.id.prodMap (MeasurableEmbedding.subtype_coe hK)

theorem mem_image_embedExponent {D : Set ((Fin n → ℝ) × K)} (z : Fin n → ℝ) (q : ℝ) :
    (z, q) ∈ embedExponent '' D ↔ ∃ h : q ∈ K, (z, (⟨q, h⟩ : K)) ∈ D := by
  constructor
  · rintro ⟨⟨v, t⟩, hD, h⟩
    change (v, (t : ℝ)) = (z, q) at h
    have hv : v = z := congrArg Prod.fst h
    have ht : (t : ℝ) = q := congrArg Prod.snd h
    subst z
    subst q
    exact ⟨t.2, hD⟩
  · rintro ⟨h, hD⟩
    exact ⟨(z, ⟨q, h⟩), hD, rfl⟩

/-- Evaluate a Borel condition whose exponent coordinate lies in the given
measurable set of exponents. -/
def tupleExponentValue (u : Fin n → Scalar) (p : Scalar) (hK : MeasurableSet K)
    (D : Set ((Fin n → ℝ) × K)) (hD : MeasurableSet D) : C :=
  (tupleExponentEvaluation u p).value (embedExponent '' D)
    ((measurableEmbedding_embedExponent hK).measurableSet_image.mpr hD)

/-- When all coordinates are given on one value space, their joint product
evaluation is obtained by pulling back the test to that space. -/
theorem tupleExponentEvaluation_of_coordinate {Z : Type*} [MeasurableSpace Z]
    (β : SigmaBooleanEvaluation Z C (fun f : ℕ → C => ⨆ j, f j))
    (u : Fin n → Z → ℝ) (hu : ∀ i, Measurable (u i)) (v : Z → ℝ) (hv : Measurable v) :
    tupleExponentEvaluation (fun i => (coordinateScalar β joinLUB (u i) (hu i)).toRational)
      (coordinateScalar β joinLUB v hv).toRational =
    β.comap (fun x => ((fun i => u i x), v x)) ((measurable_pi_lambda _ hu).prodMk hv) := by
  let f : Fin n ⊕ Unit → Z → ℝ := Sum.elim u (fun _ => v)
  have hf (i : Fin n ⊕ Unit) : Measurable (f i) := by
    cases i
    · exact hu _
    · exact hv
  have hcoord : tupleWithExponent (fun i => (coordinateScalar β joinLUB (u i) (hu i)).toRational)
      (coordinateScalar β joinLUB v hv).toRational =
      fun i => (coordinateScalar β joinLUB (f i) (hf i)).toRational := by
    funext i
    cases i <;> rfl
  unfold tupleExponentEvaluation
  rw [hcoord, intrinsicJointBorel_of_coordinate]
  apply SigmaBooleanEvaluation.eq_of_values joins
  funext E hE
  rfl

/-- Joint homogeneous tests lie in any finite conditioning algebra
containing the cuts of the tuple and the exponent. -/
theorem tupleExponentValue_mem (m : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ j, f j))
    (hm : m.mass ⊤ ≠ ⊤) (H : BooleanSubalgebra C) (hH : IsCountableSupClosed joins H)
    (u : Fin n → Scalar) (v : Scalar) (hu : ∀ i q, (u i).cut q ∈ H) (hv : ∀ q, v.cut q ∈ H)
    (hK : MeasurableSet K) (D : Set ((Fin n → ℝ) × K)) (hD : MeasurableSet D) :
    tupleExponentValue u v hK D hD ∈ H := by
  exact conditioning_jointBorelValue_mem m hm H hH (tupleWithExponent u v)
    (fun i q => by cases i; exact hu _ q; exact hv q)
    (measurable_tupleExponentCoordinates ((measurableEmbedding_embedExponent hK).measurableSet_image.mpr hD))

private theorem tupleExponentValue_preimage (u : Fin n → Scalar) (p : Scalar)
    (hK : MeasurableSet K)
    (hp : (booleanScalarEvaluation joins joinLUB p).value K hK = ⊤)
    {D : Set ((Fin n → ℝ) × ℝ)} (hD : MeasurableSet D) :
    tupleExponentValue u p hK (embedExponent ⁻¹' D)
      ((measurableEmbedding_embedExponent hK).measurable hD) =
      (tupleExponentEvaluation u p).value D hD := by
  let β := tupleExponentEvaluation u p
  have hrange : range (embedExponent (n := n) (K := K)) = Prod.snd ⁻¹' K := by
    ext ⟨z, q⟩
    constructor
    · rintro ⟨⟨v, t⟩, h⟩
      change q ∈ K
      have he : t.1 = q := congrArg Prod.snd h
      exact he ▸ t.2
    · intro hq
      exact ⟨(z, ⟨q, hq⟩), rfl⟩
  have hfull : β.value (Prod.snd ⁻¹' K) (measurable_snd hK) = ⊤ := by
    rw [tupleExponentEvaluation_exponent u p hK, hp]
  calc
    _ = β.value (D ∩ (Prod.snd ⁻¹' K)) (hD.inter (measurable_snd hK)) := by
      unfold tupleExponentValue
      congr 1
      rw [image_preimage_eq_inter_range, hrange]
    _ = _ := by rw [β.map_inter joinLUB _ _ hD (measurable_snd hK), hfull, inf_top_eq]

namespace BooleanNakanoSpace

variable {μ : BooleanSigmaMeasureData C (fun a : ℕ → C => ⨆ j, a j)}
  {p : BooleanNakanoExponent (fun a : ℕ → C => ⨆ j, a j) (fun _ => isLUB_iSup)}

local notation "X" => BooleanNakanoSpace μ p
local notation "σ" => fun x : X => booleanScalarSupport joins joinLUB x.scalar
local instance (e : C) : CompleteBooleanAlgebra (Iic e) := principalIdealCompleteBooleanAlgebra e

/-- All homogeneous Borel conditions on finite tuples from the closed
parameter lattice, restricted to the join of the parameter supports. -/
def parameterRatioGenerators (A : Set X) (hK : MeasurableSet K) :
    Set (Iic (parameterSupport A)) :=
  {e | ∃ (k : ℕ) (u : Fin k → X), (∀ i, u i ∈ ClosedBanachSublattice.generated A) ∧
    ∃ (D : Set ((Fin k → ℝ) × K)) (hD : MeasurableSet D), PositivelyHomogeneousCondition D ∧
      e.1 = parameterSupport A ⊓ tupleExponentValue (fun i => (u i).scalar) p.scalar hK D hD}

/-- The Boolean sigma algebra generated by homogeneous conditions. -/
def parameterRatioAlgebra (A : Set X) (hK : MeasurableSet K) :
    BooleanSubalgebra (Iic (parameterSupport A)) :=
  booleanSigmaClosure (parameterRatioGenerators A hK)

theorem parameterRatioAlgebra_countablyClosed (A : Set X) (hK : MeasurableSet K) :
    IsCountableSupClosed joins (parameterRatioAlgebra A hK) :=
  booleanSigmaClosure_countableSupClosed _

/-- The Boolean algebra generated by the same conditions under arbitrary joins. -/
def completeParameterRatioAlgebra (A : Set X) (hK : MeasurableSet K) :
    BooleanSubalgebra (Iic (parameterSupport A)) :=
  sInf {H | (∀ T : Set (Iic (parameterSupport A)), T ⊆ H → sSup T ∈ H) ∧
    parameterRatioGenerators A hK ⊆ H}

theorem completeParameterRatioAlgebra_sSup_mem (A : Set X) (hK : MeasurableSet K)
    {T : Set (Iic (parameterSupport A))} (hT : T ⊆ completeParameterRatioAlgebra A hK) :
    sSup T ∈ completeParameterRatioAlgebra A hK := by
  apply BooleanSubalgebra.mem_sInf.mpr
  intro H hH
  exact hH.1 T (fun _ ht => BooleanSubalgebra.mem_sInf.mp (hT ht) H hH)

theorem completeParameterRatioAlgebra_le (A : Set X) (hK : MeasurableSet K)
    {H : BooleanSubalgebra (Iic (parameterSupport A))}
    (hH : ∀ T : Set (Iic (parameterSupport A)), T ⊆ H → sSup T ∈ H)
    (hgen : parameterRatioGenerators A hK ⊆ H) : completeParameterRatioAlgebra A hK ≤ H :=
  sInf_le ⟨hH, hgen⟩

theorem parameterRatioAlgebra_le_complete (A : Set X) (hK : MeasurableSet K) :
    parameterRatioAlgebra A hK ≤ completeParameterRatioAlgebra A hK := by
  refine booleanSigmaClosure_le ?_ ?_
  · intro f hf
    exact completeParameterRatioAlgebra_sSup_mem A hK (T := range f)
      (by rintro _ ⟨i, rfl⟩; exact hf i)
  · intro e he
    exact BooleanSubalgebra.mem_sInf.mpr fun _ hH => hH.2 he

/-- Any full-range homogeneous test lands in the generated sigma algebra. -/
theorem parameterRatioAlgebra_mem_of_test (A : Set X) (hK : MeasurableSet K)
    (hp : (booleanScalarEvaluation joins joinLUB p.scalar).value K hK = ⊤)
    (u : Fin n → X) (hu : ∀ i, u i ∈ ClosedBanachSublattice.generated A)
    {D : Set ((Fin n → ℝ) × ℝ)} (hD : MeasurableSet D)
    (hh : ∀ (z : Fin n → ℝ) (q : ℝ) (t : ℝ), 0 < t →
      ((z, q) ∈ D ↔ ((fun i => t * z i), q) ∈ D)) :
    (⟨parameterSupport A ⊓ (tupleExponentEvaluation (fun i => (u i).scalar) p.scalar).value D hD,
      inf_le_left⟩ : Iic (parameterSupport A)) ∈ parameterRatioAlgebra A hK := by
  apply subset_booleanSigmaClosure
  refine ⟨n, u, hu, embedExponent ⁻¹' D,
    (measurableEmbedding_embedExponent hK).measurable hD, ?_, ?_⟩
  · intro z q t ht
    exact hh z q.1 t ht
  · rw [tupleExponentValue_preimage _ _ hK hp hD]

/-- All Borel exponent events arise from the arity-zero generators. -/
theorem exponentEvent_mem_parameterRatioAlgebra (A : Set X) (hK : MeasurableSet K)
    (hp : (booleanScalarEvaluation joins joinLUB p.scalar).value K hK = ⊤)
    {D : Set ℝ} (hD : MeasurableSet D) :
    (⟨parameterSupport A ⊓ (booleanScalarEvaluation joins joinLUB p.scalar).value D hD,
      inf_le_left⟩ : Iic (parameterSupport A)) ∈ parameterRatioAlgebra A hK := by
  have h := parameterRatioAlgebra_mem_of_test A hK hp (Fin.elim0 : Fin 0 → X)
    (fun i => Fin.elim0 i) (D := Prod.snd ⁻¹' D) (measurable_snd hD) (fun _ _ _ _ => Iff.rfl)
  rw [tupleExponentEvaluation_exponent _ _ hD] at h
  exact h

theorem exponentCut_mem_parameterRatioAlgebra (A : Set X) (hK : MeasurableSet K)
    (hp : (booleanScalarEvaluation joins joinLUB p.scalar).value K hK = ⊤)
    (q : ℚ) :
    (⟨parameterSupport A ⊓ p.scalar.cut q, inf_le_left⟩ : Iic (parameterSupport A)) ∈
      parameterRatioAlgebra A hK := by
  have h := exponentEvent_mem_parameterRatioAlgebra A hK hp (measurableSet_Ioi (a := (q : ℝ)))
  rw [booleanScalarEvaluation_cut] at h
  exact h

/-- Every vector in the closed generated lattice has its support in the
sigma algebra. Nonvanishing is a homogeneous condition even for signed vectors. -/
theorem support_mem_parameterRatioAlgebra (A : Set X) (hK : MeasurableSet K)
    (hp : (booleanScalarEvaluation joins joinLUB p.scalar).value K hK = ⊤)
    {a : X} (ha : a ∈ ClosedBanachSublattice.generated A) :
    (⟨σ a, mem_eventBand_iff.mp (generated_le_eventBand A ha)⟩ : Iic (parameterSupport A)) ∈
      parameterRatioAlgebra A hK := by
  have h := parameterRatioAlgebra_mem_of_test A hK hp (fun _ : Fin 1 => a) (fun _ => ha)
    (D := (fun z : (Fin 1 → ℝ) × ℝ => z.1 0) ⁻¹' {0}ᶜ)
    ((measurable_pi_apply (0 : Fin 1)).comp measurable_fst (measurableSet_singleton (0 : ℝ)).compl)
    (fun z _ t ht => by
      change (z 0 ≠ 0) ↔ (t * z 0 ≠ 0)
      exact ⟨fun hz hm => hz ((mul_eq_zero.mp hm).resolve_left ht.ne'),
        fun hz h0 => hz (by rw [h0, mul_zero])⟩)
  rw [tupleExponentEvaluation_coordinate _ _ 0 (measurableSet_singleton (0 : ℝ)).compl] at h
  change (⟨parameterSupport A ⊓ σ a, inf_le_left⟩ : Iic (parameterSupport A)) ∈
    parameterRatioAlgebra A hK at h
  convert h using 1
  apply Subtype.ext
  exact (inf_eq_right.mpr (mem_eventBand_iff.mp (generated_le_eventBand A ha))).symm

end BooleanNakanoSpace
end
end NakanoLattices
