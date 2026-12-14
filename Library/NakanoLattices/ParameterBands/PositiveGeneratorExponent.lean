import NakanoLattices.ParameterBands.BoundedMultipliers
import NakanoLattices.ParameterBands.SupportRelativeProduct

/-! The Borel exponent coordinate of one positive generator (Proposition 7.17). -/

namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing GurarijBanachLattice MeasureTheory Set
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
local instance positiveGeneratorIdeal (e : C) : CompleteBooleanAlgebra (Iic e) :=
  principalIdealCompleteBooleanAlgebra e

variable (a : BooleanNakanoSpace μ p) {K : Set ℝ} (hK : MeasurableSet K)
  (hfull : (booleanScalarEvaluation (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)
      p.scalar).value K hK = ⊤)

/-- The exponent as a coordinate with value space `K` on the original support. -/
def positiveGeneratorExponentCoordinate :
    SigmaBooleanEvaluation K (Iic (σ a)) joins :=
  coordinateOnFullSubtype joinLUB (eval (conditionalScaleSupportExponent a)) hK
    (conditionalScaleSupportExponent_full_of_full a hK hfull)

local notation "β" => positiveGeneratorExponentCoordinate a hK hfull
local notation "R" => supportRatioAlgebra ({a} : Set X) a
local notation "ν" => conditionalScaleSupportMeasure a

theorem positiveGeneratorExponentCoordinate_cut (q : ℚ) :
    (β).value (Subtype.val ⁻¹' Ioi (q : ℝ)) (measurable_subtype_coe measurableSet_Ioi) =
      (conditionalScaleSupportExponent a).cut q := by
  let E := Ioi (q : ℝ)
  let γ := eval (conditionalScaleSupportExponent a)
  have hE : MeasurableSet E := measurableSet_Ioi
  have hγ : γ.value K hK = ⊤ := conditionalScaleSupportExponent_full_of_full a hK hfull
  calc
    _ = γ.value (K ∩ E) (hK.inter hE) := by
      change γ.value (Subtype.val '' (Subtype.val ⁻¹' E : Set K))
        ((MeasurableEmbedding.subtype_coe hK).measurableSet_image' (measurable_subtype_coe hE)) = _
      congr 1
      rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_comm]
    _ = (conditionalScaleSupportExponent a).cut q := by
      rw [γ.map_inter joinLUB _ _ hK hE, hγ, top_inf_eq, booleanScalarEvaluation_cut]

private def positiveGeneratorExponentEvents : BooleanSubalgebra (Iic (σ a)) where
  carrier := range (fun E : {E : Set K // MeasurableSet E} => (β).value E.1 E.2)
  supClosed' := by
    rintro _ ⟨E, rfl⟩ _ ⟨F, rfl⟩
    exact ⟨⟨E.1 ∪ F.1, E.2.union F.2⟩, (β).map_union joinLUB E.1 F.1 E.2 F.2⟩
  infClosed' := by
    rintro _ ⟨E, rfl⟩ _ ⟨F, rfl⟩
    exact ⟨⟨E.1 ∩ F.1, E.2.inter F.2⟩, (β).map_inter joinLUB E.1 F.1 E.2 F.2⟩
  compl_mem' := by
    rintro _ ⟨E, rfl⟩
    exact ⟨⟨E.1ᶜ, E.2.compl⟩, (β).map_compl E.1 E.2⟩
  bot_mem' := ⟨⟨∅, MeasurableSet.empty⟩, (β).map_empty⟩

private theorem positiveGeneratorExponentEvents_countablyClosed :
    IsCountableSupClosed joins (positiveGeneratorExponentEvents a hK hfull) := by
  classical
  intro f hf
  change ∀ n, ∃ E : {E : Set K // MeasurableSet E}, (β).value E.1 E.2 = f n at hf
  choose E hE using hf
  refine ⟨⟨⋃ n, (E n).1, MeasurableSet.iUnion fun n => (E n).2⟩, ?_⟩
  change (β).value (⋃ n, (E n).1) (MeasurableSet.iUnion fun n => (E n).2) = _
  rw [(β).map_iUnion (fun n => (E n).1) (fun n => (E n).2), funext hE]

/-- Every event in the singleton support ratio algebra is the Borel value
of a set of exponent values, and every such value lies in the algebra. -/
theorem mem_supportRatioAlgebra_singleton_iff_exponentEvent (b : Iic (σ a)) :
    b ∈ R ↔ ∃ E : Set K, ∃ hE : MeasurableSet E, (β).value E hE = b := by
  have hR : R ≤ positiveGeneratorExponentEvents a hK hfull := by
    apply booleanSigmaClosure_le (positiveGeneratorExponentEvents_countablyClosed a hK hfull)
    rintro c (⟨q, rfl⟩ | ⟨x, hx, q, rfl⟩)
    · exact ⟨⟨_, measurable_subtype_coe measurableSet_Ioi⟩,
        positiveGeneratorExponentCoordinate_cut a hK hfull q⟩
    · have hx₀ : x = a := mem_singleton_iff.mp hx
      subst x
      rw [supportRatio_anchor, booleanScalarConst_cut]
      split_ifs
      · exact (positiveGeneratorExponentEvents a hK hfull).top_mem
      · exact (positiveGeneratorExponentEvents a hK hfull).bot_mem
  constructor
  · intro hb
    obtain ⟨E, hE⟩ := hR hb
    exact ⟨E.1, E.2, hE⟩
  · rintro ⟨E, hE, rfl⟩
    have hE' : MeasurableSet (Subtype.val '' E) :=
      (MeasurableEmbedding.subtype_coe hK).measurableSet_image' hE
    change (eval (conditionalScaleSupportExponent a)).value (Subtype.val '' E) hE' ∈ R
    exact jointBorelValue_mem_of_countablyClosed R (supportRatioAlgebra_countablyClosed {a} a)
      (fun _ : Fin 1 => conditionalScaleSupportExponent a)
      (fun _ q => subset_booleanSigmaClosure (Or.inl (mem_range_self q)))
      (measurable_pi_apply (0 : Fin 1) hE')

/-- The exponent distribution used by the singleton coordinate is the
original weighted exponent law of the anchor. -/
theorem positiveGeneratorExponentCoordinate_distribution :
    coordinateDistribution (β) joinLUB ν = booleanExponentDistribution joins joinLUB μ
      a.scalar p.scalar K := by
  rw [← sigmaCoordinateEventDistribution_top joinLUB (β) ν]
  exact compactExponentEventDistribution_support_top a hK
    (conditionalScaleSupportExponent_full_of_full a hK hfull)

/-- Scalars measurable over the singleton support algebra are precisely
real Borel functions of the exponent on that support. -/
theorem exists_exponentFunction_of_singleton_ratioCuts
    (f : IntrinsicRationalScalar (Iic (σ a)) ⊥ ⊤)
    (hf : ∀ r, f.cut r ∈ R) :
    ∃ g : K → ℝ, ∃ hg : Measurable g, (coordinateScalar (β) joinLUB g hg).toRational = f :=
  exists_coordinateScalar_of_liftable_rationalCuts (β) joinLUB f fun r =>
    (mem_supportRatioAlgebra_singleton_iff_exponentEvent a hK hfull (f.cut r)).mp (hf r)

local notation "law" => booleanExponentDistribution joins joinLUB μ a.scalar p.scalar K

private theorem exponentValue_le_iff_ae_le {E F : Set K}
    (hE : MeasurableSet E) (hF : MeasurableSet F) :
    (β).value E hE ≤ (β).value F hF ↔ E ≤ᵐ[law] F := by
  change _ ↔ ∀ᵐ x ∂law, x ∈ E → x ∈ F
  rw [ae_iff, show {x | ¬ (x ∈ E → x ∈ F)} = E ∩ Fᶜ by ext x; simp]
  rw [← positiveGeneratorExponentCoordinate_distribution a hK hfull,
    coordinateDistribution_apply (β) joinLUB ν (hE.inter hF.compl),
    (ν).mass_eq_zero_iff, (β).map_inter joinLUB E Fᶜ hE hF.compl, (β).map_compl F hF,
    ← disjoint_iff, ← le_compl_iff_disjoint_right, compl_compl]

private def exponentEventClass (b : MeasureAlgebra law) : R :=
  let E := MeasureAlgebra.representative law b
  ⟨(β).value E.1 E.2,
    (mem_supportRatioAlgebra_singleton_iff_exponentEvent a hK hfull _).mpr ⟨E.1, E.2, rfl⟩⟩

private theorem exponentEventClass_ofSet (E : Set K) (hE : MeasurableSet E) :
    (exponentEventClass a hK hfull (MeasureAlgebra.ofSet law E hE)).1 = (β).value E hE := by
  let b := MeasureAlgebra.ofSet law E hE
  let F := MeasureAlgebra.representative law b
  have heq : F.1 =ᵐ[law] E := (MeasureAlgebra.ofSet_eq_iff law F.2 hE).mp
    (MeasureAlgebra.ofSet_representative law b)
  exact le_antisymm ((exponentValue_le_iff_ae_le a hK hfull F.2 hE).mpr heq.le)
    ((exponentValue_le_iff_ae_le a hK hfull hE F.2).mpr heq.symm.le)

/-- The exponent map identifies the measure algebra of its weighted law
with the original support ratio algebra of the singleton. -/
def positiveGeneratorExponentOrderIso : MeasureAlgebra law ≃o R := by
  let j := OrderEmbedding.ofMapLEIff (exponentEventClass a hK hfull) (by
    intro b c
    let E := MeasureAlgebra.representative law b
    let F := MeasureAlgebra.representative law c
    change (β).value E.1 E.2 ≤ (β).value F.1 F.2 ↔ b ≤ c
    rw [exponentValue_le_iff_ae_le a hK hfull E.2 F.2,
      ← MeasureAlgebra.ofSet_le_iff law E.2 F.2,
      MeasureAlgebra.ofSet_representative, MeasureAlgebra.ofSet_representative])
  exact RelIso.ofSurjective j (by
    intro b
    obtain ⟨E, hE, he⟩ := (mem_supportRatioAlgebra_singleton_iff_exponentEvent a hK hfull b.1).mp b.2
    exact ⟨MeasureAlgebra.ofSet law E hE,
      Subtype.ext ((exponentEventClass_ofSet a hK hfull E hE).trans he)⟩)

theorem positiveGeneratorExponentOrderIso_ofSet (E : Set K) (hE : MeasurableSet E) :
    (positiveGeneratorExponentOrderIso a hK hfull (MeasureAlgebra.ofSet law E hE)).1 =
      (β).value E hE :=
  exponentEventClass_ofSet a hK hfull E hE

theorem positiveGeneratorExponentOrderIso_mass (b : MeasureAlgebra law) :
    (ν).mass (positiveGeneratorExponentOrderIso a hK hfull b).1 =
      MeasureAlgebra.mass law b := by
  let E := MeasureAlgebra.representative law b
  calc
    _ = (ν).mass ((β).value E.1 E.2) := by
      rw [← positiveGeneratorExponentOrderIso_ofSet a hK hfull E.1 E.2,
        MeasureAlgebra.ofSet_representative]
    _ = coordinateDistribution (β) joinLUB ν E.1 :=
      (coordinateDistribution_apply (β) joinLUB ν E.2).symm
    _ = _ := congrArg (fun m : Measure K => m E.1)
      (positiveGeneratorExponentCoordinate_distribution a hK hfull)

/-- Two exponent functions give the same Boolean scalar precisely when they
agree almost everywhere for the weighted exponent law. -/
theorem positiveGeneratorExponentFunction_eq_iff {g f : K → ℝ}
    (hg : Measurable g) (hf : Measurable f) :
    (coordinateScalar (β) joinLUB g hg).toRational =
        (coordinateScalar (β) joinLUB f hf).toRational ↔ g =ᵐ[law] f := by
  have hdist : coordinateEventDistribution (β) ν ⊤ = law :=
    (sigmaCoordinateEventDistribution_top joinLUB (β) ν).trans
      (positiveGeneratorExponentCoordinate_distribution a hK hfull)
  rw [← hdist]
  constructor
  · intro he
    filter_upwards [coordinateEventDistribution_ae_le (β) ν ⊤ hg hf he.le,
      coordinateEventDistribution_ae_le (β) ν ⊤ hf hg he.ge] with x h₁ h₂
    exact h₁.antisymm h₂
  · intro he
    exact le_antisymm (coordinateScalar_le_of_ae ν (β) hg hf he.le)
      (coordinateScalar_le_of_ae ν (β) hf hg he.symm.le)

/-- Multiplying an exponent function by its anchor gives the original
extended modular, including functions of infinite modular. -/
theorem positiveGeneratorExponentFunction_modular (hK₁ : K ⊆ Ici (1 : ℝ))
    (g : K → ℝ) (hg : Measurable g) :
    booleanNakanoModular joins joinLUB μ
      (fromSupportScalar a (coordinateScalar (β) joinLUB g hg).toRational) p.scalar =
        ∫⁻ q : K, ENNReal.ofReal (|g q| ^ (q : ℝ)) ∂law := by
  have hP : (coordinateScalar (β) joinLUB (Subtype.val : K → ℝ)
      measurable_subtype_coe).toRational = conditionalScaleSupportExponent a :=
    IntrinsicRationalScalar.ext (positiveGeneratorExponentCoordinate_cut a hK hfull)
  rw [(fromSupportScalar_spec a _).2, ← hP, booleanNakanoModular_coordinate,
    positiveGeneratorExponentCoordinate_distribution a hK hfull]
  apply lintegral_congr
  intro q
  rw [max_eq_right (hK₁ q.2)]

end
end NakanoLattices.BooleanNakanoSpace
