import ConditionalKernelsNondividing.AnchoredExtensionConditioning
import ConditionalKernelsNondividing.AnchoredKernelInvariance
import ConditionalKernelsNondividing.AnchoredRelativeProduct
import ConditionalKernelsNondividing.ConditioningAE
import ConditionalKernelsNondividing.RelativeProductLaw

/-! Exact conditional laws on the common anchor of the glued relative product. -/

namespace ConditionalKernelsNondividing

open Axioms2.SigmaMeasure Filter GurarijBanachLattice MeasureTheory Nakano.Analysis Set
open scoped ENNReal

noncomputable section

variable {Ω : Type*} {m d : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {p : Exponent Ω} {μ : Measure Ω}

/-- The projection to the first factor on the product fiber and the
original coordinate on the complementary fiber. -/
abbrev anchorProductFirstBase : Sigma (AnchorProductFiber Ω) → Ω :=
  anchorExtensionFirstBase

theorem measurable_anchorProductFirstBase :
    Measurable (anchorProductFirstBase : Sigma (AnchorProductFiber Ω) → Ω) :=
  measurable_anchorExtensionFirstBase

private theorem measurableEmbedding_anchorProductInclusion :
    MeasurableEmbedding (Sigma.mk (β := AnchorProductFiber Ω) false) :=
  measurableEmbedding_anchorExtensionInclusion

variable [StandardBorelSpace Ω] [Nonempty Ω] (a : p.Space μ) (hm : m ≤ mΩ)

local notation "P" => anchorProductMeasures a hm false
local notation "Q" => anchorProductMeasure a hm
local notation "q" => anchorProductExponent p
local notation "D" => MeasurableSpace.comap (anchorProductFirstBase (Ω := Ω)) d

local instance isFiniteMeasure_anchorWeight_forProductLaw : IsFiniteMeasure (anchorMeasure μ p a.1) :=
  isFiniteMeasure_anchorMeasure a.property

private theorem isFiniteMeasure_anchorProductFiber : IsFiniteMeasure P := by
  change IsFiniteMeasure (relativeProduct hm (anchorMeasure μ p a.1) (conditionalKernel m (anchorMeasure μ p a.1) id))
  infer_instance

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem ae_anchorWeight_ne_zero : ∀ᵐ ω ∂anchorMeasure μ p a.1, a.1 ω ≠ 0 := by
  apply (ae_withDensity_iff (variablePower_measurable p.measurable_toFun a.1.measurable p.one_le)).mpr
  refine Eventually.of_forall fun ω hd hz => hd ?_
  simp [variablePower, hz, ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le (p.one_le ω))]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem ae_anchorRatio_self :
    (fun ω => a.1 ω / a.1 ω) =ᵐ[anchorMeasure μ p a.1] (fun _ => 1) :=
  (ae_anchorWeight_ne_zero a).mono fun _ hx => div_self hx

/-- An anchor represented by one on the product fiber and zero elsewhere
has weight exactly the pushforward of the product-fiber measure. -/
theorem anchorMeasure_eq_map_productFiber (image : (anchorProductExponent p).Space Q)
    (hprod : (fun x : Ω × Ω => image.1 ⟨false, x⟩) =ᵐ[P] fun _ => 1)
    (hcomp : (fun x : Ω => image.1 ⟨true, x⟩) =ᵐ[anchorProductMeasures a hm true] fun _ => 0) :
    anchorMeasure Q q image.1 = Measure.map (Sigma.mk false) P :=
  anchorMeasure_eq_map_anchorExtensionFiber a P image hprod hcomp

/-- A vector that vanishes on the complementary fiber is supported by an
image anchor that equals one on the product fiber. -/
theorem mem_principalBand_of_ae_productFiber
    {image f : (anchorProductExponent p).Space Q}
    (hprod : (fun x : Ω × Ω => image.1 ⟨false, x⟩) =ᵐ[P] fun _ => 1)
    (hcomp : (fun x : Ω => f.1 ⟨true, x⟩) =ᵐ[anchorProductMeasures a hm true] fun _ => 0) :
    f ∈ principalBand image :=
  mem_principalBand_of_ae_anchorExtensionFiber a P hprod hcomp

/-- The jointly normalized second-copy tuple has the original kernel when
conditioned on the first-copy pullback of any intermediate algebra. The
identity uses the actual weight of the image anchor in the glued space. -/
theorem conditionalKernel_anchorProductPullback_snd
    (hmd : m ≤ d) (hd : d ≤ mΩ) (ha : 0 ≤ a)
    (hπ : MeasurePreserving (Prod.snd : Ω × Ω → Ω) P (anchorMeasure μ p a.1))
    (hq : (anchorProductFiberExponent p false : Ω × Ω → ℝ) =ᵐ[P] (p : Ω → ℝ) ∘ Prod.snd)
    {n : ℕ} (u : Fin n → p.Space μ) :
    let J := anchorProductPullback a hm hπ hq ha
    let α := J a
    let ν := anchorMeasure Q q α.1
    letI : IsFiniteMeasure ν := isFiniteMeasure_anchorMeasure α.property
    conditionalKernel (d.comap anchorProductFirstBase) ν (anchoredRatios α (J ∘ u)) =ᵐ[ν]
      fun x => conditionalKernel m (anchorMeasure μ p a.1) (anchoredRatios a u) (anchorProductFirstBase x) := by
  dsimp only
  let J := anchorProductPullback a hm hπ hq ha
  let α := J a
  let ν := anchorMeasure Q q α.1
  let e := Sigma.mk (β := AnchorProductFiber Ω) false
  let F := anchoredRatios α (J ∘ u)
  let G := anchoredRatios a u
  letI : IsFiniteMeasure ν := isFiniteMeasure_anchorMeasure α.property
  letI hP : IsFiniteMeasure P := isFiniteMeasure_anchorProductFiber a hm
  have hcoords (f : p.Space μ) := (ae_fiber (anchorProductMeasures a hm) false (J f).1).symm.trans
    (ae_anchorProductPullback_product a hm hπ hq ha f)
  have hα : (fun x : Ω × Ω => α.1 ⟨false, x⟩) =ᵐ[P] (fun _ => 1) :=
    (hcoords a).trans (hπ.quasiMeasurePreserving.ae_eq_comp (ae_anchorRatio_self a))
  have hαoff : (fun x : Ω => α.1 ⟨true, x⟩) =ᵐ[anchorProductMeasures a hm true] (fun _ => 0) := by
    have h := (ae_fiber (anchorProductMeasures a hm) true α.1).symm
    change (fun x => (J a).1 ⟨true, x⟩) =ᵐ[_] _ at h
    have hoff := fiber_anchorProductPullback_complement a hm hπ hq ha a
    rw [hoff] at h
    exact h.trans ((ae_anchorComplementLinear a a).trans
      ((ae_restrict_mem (measurableSet_eq_fun a.1.measurable measurable_const)).mono fun _ hx => hx))
  have he : MeasurePreserving e P ν :=
    ⟨measurable_mk false, (anchorMeasure_eq_map_productFiber a hm α hα hαoff).symm⟩
  have hd' : D ≤ (inferInstance : MeasurableSpace (Sigma (AnchorProductFiber Ω))) :=
    (MeasurableSpace.comap_mono hd).trans measurable_anchorProductFirstBase.comap_le
  have hF : Measurable F := measurable_normalizeTuple α.1.measurable
    (measurable_pi_iff.mpr fun i => (J (u i)).1.measurable)
  have hG : Measurable G := measurable_normalizeTuple a.1.measurable
    (measurable_pi_iff.mpr fun i => (u i).1.measurable)
  have hobs : F ∘ e =ᵐ[P] G ∘ Prod.snd := by
    filter_upwards [ae_all_iff.mpr (fun i => hcoords (u i)), hα] with x hx hαx
    funext i
    change (J (u i)).1 ⟨false, x⟩ / α.1 ⟨false, x⟩ = (u i).1 x.2 / a.1 x.2
    rw [hαx, div_one]
    exact hx i
  have htransport := conditionalKernel_comp_measurePreserving he hd' hF
  have hD : MeasurableSpace.comap e D = d.comap (Prod.fst : Ω × Ω → Ω) := by
    rw [MeasurableSpace.comap_comp]
    rfl
  rw [hD] at htransport
  have hlaw := conditionalKernel_relativeProduct_copies_comp_snd
    (μ := anchorMeasure μ p a.1) hmd hd hG
  have hchange := @conditionalKernel_congr_ae (AnchorProductFiber Ω false) (Fin n → ℝ)
    _ (d.comap (Prod.fst : Ω × Ω → Ω)) _ _ _ P hP (F ∘ e) (G ∘ Prod.snd) hobs
  have hstep := congrArg (fun k : @ProbabilityTheory.Kernel (AnchorProductFiber Ω false)
      (Fin n → ℝ) (d.comap (Prod.fst : Ω × Ω → Ω)) _ =>
    (k : AnchorProductFiber Ω false → Measure (Fin n → ℝ))) hchange
  change conditionalKernel D ν F =ᵐ[ν]
    (fun x => conditionalKernel m (anchorMeasure μ p a.1) G (anchorProductFirstBase x))
  have htarget : conditionalKernel D ν F =ᵐ[Measure.map e P]
      (fun x => conditionalKernel m (anchorMeasure μ p a.1) G (anchorProductFirstBase x)) :=
    measurableEmbedding_anchorProductInclusion.ae_map_iff.mpr
      (htransport.symm.trans ((EventuallyEq.of_eq hstep).trans hlaw))
  rwa [he.map_eq] at htarget

/-- The product-fiber exponent is the first pullback by construction. -/
theorem ae_anchorProductFiberExponent_fst :
    (anchorProductFiberExponent p false : Ω × Ω → ℝ) =ᵐ[P] (p : Ω → ℝ) ∘ Prod.fst :=
  ae_eq_rfl

private theorem anchorProductPullback_fst_anchor_weight
    (ha : 0 ≤ a)
    (hfst : MeasurePreserving (Prod.fst : Ω × Ω → Ω) P (anchorMeasure μ p a.1)) :
    let B := anchorProductPullback a hm hfst (ae_anchorProductFiberExponent_fst a hm) ha
    let α := B a
    ((fun x : Ω × Ω => α.1 ⟨false, x⟩) =ᵐ[P] fun _ => 1) ∧
      anchorMeasure Q q α.1 = Measure.map (Sigma.mk false) P := by
  dsimp only
  let B := anchorProductPullback a hm hfst (ae_anchorProductFiberExponent_fst a hm) ha
  let α := B a
  have hcoords := (ae_fiber (anchorProductMeasures a hm) false α.1).symm.trans
    (ae_anchorProductPullback_product a hm hfst (ae_anchorProductFiberExponent_fst a hm) ha a)
  have hα : (fun x : Ω × Ω => α.1 ⟨false, x⟩) =ᵐ[P] fun _ => 1 :=
    hcoords.trans (hfst.quasiMeasurePreserving.ae_eq_comp (ae_anchorRatio_self a))
  have hαoff : (fun x : Ω => α.1 ⟨true, x⟩) =ᵐ[anchorProductMeasures a hm true] fun _ => 0 := by
    have hoff := fiber_anchorProductPullback_complement a hm hfst (ae_anchorProductFiberExponent_fst a hm) ha a
    have h := (ae_fiber (anchorProductMeasures a hm) true α.1).symm
    change (fun x => (B a).1 ⟨true, x⟩) =ᵐ[_] _ at h
    rw [hoff] at h
    exact h.trans ((ae_anchorComplementLinear a a).trans
      ((ae_restrict_mem (measurableSet_eq_fun a.1.measurable measurable_const)).mono fun _ hx => hx))
  exact ⟨hα, anchorMeasure_eq_map_productFiber a hm α hα hαoff⟩

/-- The first projection preserves the image-anchor weight and pulls back
the normalized ratios of all vectors from the first copy. -/
theorem anchorProductPullback_fst_weight_ratio
    (ha : 0 ≤ a)
    (hfst : MeasurePreserving (Prod.fst : Ω × Ω → Ω) P (anchorMeasure μ p a.1)) :
    let B := anchorProductPullback a hm hfst (ae_anchorProductFiberExponent_fst a hm) ha
    let α := B a
    let ν := anchorMeasure Q q α.1
    MeasurePreserving anchorProductFirstBase ν (anchorMeasure μ p a.1) ∧
      ∀ f : p.Space μ, (fun x => (B f).1 x / α.1 x) =ᵐ[ν]
        fun x => f.1 (anchorProductFirstBase x) / a.1 (anchorProductFirstBase x) :=
  anchorExtensionFirstCopy_weight_ratio a P hfst ha

/-- The first-copy images of the support, exponent and parameter ratios
generate the pullback of the original conditioning algebra modulo null
events of the image-anchor weight. -/
theorem anchorConditioning_anchorProductPullback_fst
    (ha : 0 ≤ a)
    (hfst : MeasurePreserving (Prod.fst : Ω × Ω → Ω) P (anchorMeasure μ p a.1))
    {ι : Type*} (b : ι → p.Space μ) :
    let B := anchorProductPullback a hm hfst (ae_anchorProductFiberExponent_fst a hm) ha
    let α := B a
    let ν := anchorMeasure Q q α.1
    let sourcePullback := (anchorConditioning a.1 p (fun i ω => (b i).1 ω)).comap anchorProductFirstBase
    let imageConditioning := anchorConditioning α.1 q (fun i x => (B (b i)).1 x)
    imageConditioning ≤ conditioningWithNullSets sourcePullback ν ∧
      sourcePullback ≤ conditioningWithNullSets imageConditioning ν :=
  anchorConditioning_anchorExtensionFirstCopy a P hfst ha b

/-- The two coordinate pullbacks carry the ambient anchor to the same
vector. -/
theorem anchorProductPullback_fst_snd_anchor_eq
    (ha : 0 ≤ a)
    (hfst : MeasurePreserving (Prod.fst : Ω × Ω → Ω) P (anchorMeasure μ p a.1))
    (hsnd : MeasurePreserving (Prod.snd : Ω × Ω → Ω) P (anchorMeasure μ p a.1))
    (hqL : (anchorProductFiberExponent p false : Ω × Ω → ℝ) =ᵐ[P] (p : Ω → ℝ) ∘ Prod.snd) :
    anchorProductPullback a hm hfst (ae_anchorProductFiberExponent_fst a hm) ha a =
      anchorProductPullback a hm hsnd hqL ha a := by
  apply Subtype.ext
  apply eq_of_fiber_eq (anchorProductMeasures a hm)
  intro i
  cases i
  · have hB := (ae_anchorProductPullback_product a hm hfst (ae_anchorProductFiberExponent_fst a hm) ha a).trans
      (hfst.quasiMeasurePreserving.ae_eq_comp (ae_anchorRatio_self a))
    have hL := (ae_anchorProductPullback_product a hm hsnd hqL ha a).trans
      (hsnd.quasiMeasurePreserving.ae_eq_comp (ae_anchorRatio_self a))
    exact AEEqFun.ext (hB.trans hL.symm)
  · exact (fiber_anchorProductPullback_complement a hm hfst (ae_anchorProductFiberExponent_fst a hm) ha a).trans
      (fiber_anchorProductPullback_complement a hm hsnd hqL ha a).symm

/-- The second-copy tuple retains its prescribed kernel when conditioned on
the algebra generated by the actual first-copy images of the larger family. -/
theorem conditionalKernel_anchorProductPullback_snd_over_firstImage
    (ha : 0 ≤ a)
    (hfst : MeasurePreserving (Prod.fst : Ω × Ω → Ω) P (anchorMeasure μ p a.1))
    (hsnd : MeasurePreserving (Prod.snd : Ω × Ω → Ω) P (anchorMeasure μ p a.1))
    (hqL : (anchorProductFiberExponent p false : Ω × Ω → ℝ) =ᵐ[P] (p : Ω → ℝ) ∘ Prod.snd)
    {ι : Type*} (b : ι → p.Space μ) (hmd : m ≤ anchorConditioning a.1 p (fun i ω => (b i).1 ω))
    {n : ℕ} (u : Fin n → p.Space μ) :
    let B := anchorProductPullback a hm hfst (ae_anchorProductFiberExponent_fst a hm) ha
    let L := anchorProductPullback a hm hsnd hqL ha
    let α := L a
    let ν := anchorMeasure Q q α.1
    letI : IsFiniteMeasure ν := isFiniteMeasure_anchorMeasure α.property
    conditionalKernel (anchorConditioning α.1 q (fun i x => (B (b i)).1 x))
      ν (anchoredRatios α (L ∘ u)) =ᵐ[ν]
      fun x => conditionalKernel m (anchorMeasure μ p a.1) (anchoredRatios a u)
        (anchorProductFirstBase x) := by
  dsimp only
  let B := anchorProductPullback a hm hfst (ae_anchorProductFiberExponent_fst a hm) ha
  let L := anchorProductPullback a hm hsnd hqL ha
  let α := L a
  let ν := anchorMeasure Q q α.1
  let F := anchoredRatios α (L ∘ u)
  letI : IsFiniteMeasure ν := isFiniteMeasure_anchorMeasure α.property
  have hAnchor : B a = L a := anchorProductPullback_fst_snd_anchor_eq a hm ha hfst hsnd hqL
  have htransport := anchorConditioning_anchorProductPullback_fst a hm ha hfst b
  dsimp only at htransport
  rw [hAnchor] at htransport
  have hd := anchorConditioning_le_ambient a.1.measurable p.measurable_toFun
    (fun i => (b i).1.measurable)
  have hD : (anchorConditioning a.1 p (fun i ω => (b i).1 ω)).comap
      (anchorProductFirstBase : Sigma (AnchorProductFiber Ω) → Ω) ≤
        (inferInstance : MeasurableSpace (Sigma (AnchorProductFiber Ω))) :=
    (MeasurableSpace.comap_mono hd).trans measurable_anchorProductFirstBase.comap_le
  have hE := anchorConditioning_le_ambient α.1.measurable (anchorProductExponent p).measurable_toFun
    (fun i => (B (b i)).1.measurable)
  have hF : Measurable F := measurable_normalizeTuple α.1.measurable
    (measurable_pi_iff.mpr fun i => (L (u i)).1.measurable)
  exact (conditionalKernel_ae_eq_of_same_aeEvents hE hD htransport.1 htransport.2 hF.aemeasurable).trans
    (conditionalKernel_anchorProductPullback_snd a hm hmd hd ha hsnd hqL u)

/-- The first-copy base and the second-copy realization have a common
anchor and agree on all parameters whose ratios are measurable over the
smaller algebra. The second copy preserves support and realizes the
prescribed kernel over the larger first-copy algebra. -/
theorem exists_anchoredRelativeProduct_copies
    (hmd : m ≤ d) (hd : d ≤ mΩ) (ha : 0 ≤ a)
    (hp : ∃ r : Ω → ℝ, Measurable[m] r ∧ r =ᵐ[anchorMeasure μ p a.1] (p : Ω → ℝ)) :
    ∃ B L : LatticeLinearIsometry (p.Space μ) ((anchorProductExponent p).Space Q),
      (∀ f, Exponent.modular q Q (B f).1 = p.modular μ f.1 ∧
        Exponent.modular q Q (L f).1 = p.modular μ f.1) ∧
      B a = L a ∧
      (∀ f : p.Space μ, (∃ r : Ω → ℝ, Measurable[m] r ∧
        r =ᵐ[anchorMeasure μ p a.1] fun ω => f.1 ω / a.1 ω) → B f = L f) ∧
      (∀ f ∈ principalBand a, L f ∈ principalBand (L a)) ∧
      (let α := L a
       let ν := anchorMeasure Q q α.1
       MeasurePreserving anchorProductFirstBase ν (anchorMeasure μ p a.1) ∧
         ∀ f : p.Space μ, (fun x => (B f).1 x / α.1 x) =ᵐ[ν]
           fun x => f.1 (anchorProductFirstBase x) / a.1 (anchorProductFirstBase x)) ∧
      (∀ {n : ℕ} (u : Fin n → p.Space μ),
         let α := L a
         let ν := anchorMeasure Q q α.1
         letI : IsFiniteMeasure ν := isFiniteMeasure_anchorMeasure α.property
         conditionalKernel (d.comap anchorProductFirstBase) ν (anchoredRatios α (L ∘ u)) =ᵐ[ν]
           fun x => conditionalKernel m (anchorMeasure μ p a.1) (anchoredRatios a u)
             (anchorProductFirstBase x)) ∧
      ∀ {ι : Type*} (b : ι → p.Space μ) (_hmb : m ≤ anchorConditioning a.1 p (fun i ω => (b i).1 ω))
          {n : ℕ} (u : Fin n → p.Space μ),
        let α := L a
        let ν := anchorMeasure Q q α.1
        letI : IsFiniteMeasure ν := isFiniteMeasure_anchorMeasure α.property
        conditionalKernel (anchorConditioning α.1 q (fun i x => (B (b i)).1 x))
          ν (anchoredRatios α (L ∘ u)) =ᵐ[ν]
          fun x => conditionalKernel m (anchorMeasure μ p a.1) (anchoredRatios a u)
            (anchorProductFirstBase x) := by
  obtain ⟨hfst, hsnd⟩ := measurePreserving_relativeProduct_copies (μ := anchorMeasure μ p a.1) hm
  have hqB : (anchorProductFiberExponent p false : Ω × Ω → ℝ) =ᵐ[P] (p : Ω → ℝ) ∘ Prod.fst :=
    ae_eq_rfl
  have hqL : (anchorProductFiberExponent p false : Ω × Ω → ℝ) =ᵐ[P] (p : Ω → ℝ) ∘ Prod.snd :=
    (relativeProduct_copies_ae_eq_iff hm p.measurable_toFun).mpr hp
  let B := anchorProductPullback a hm hfst hqB ha
  let L := anchorProductPullback a hm hsnd hqL ha
  have hB (f : p.Space μ) := ae_anchorProductPullback_product a hm hfst hqB ha f
  have hL (f : p.Space μ) := ae_anchorProductPullback_product a hm hsnd hqL ha f
  have hagree (f : p.Space μ)
      (hf : ∃ r : Ω → ℝ, Measurable[m] r ∧
        r =ᵐ[anchorMeasure μ p a.1] fun ω => f.1 ω / a.1 ω) : B f = L f := by
    have hratio := (relativeProduct_copies_ae_eq_iff hm (f.1.measurable.div a.1.measurable)).mpr hf
    apply Subtype.ext
    apply eq_of_fiber_eq (anchorProductMeasures a hm)
    intro i
    cases i
    · exact AEEqFun.ext ((hB f).trans (hratio.trans (hL f).symm))
    · exact (fiber_anchorProductPullback_complement a hm hfst hqB ha f).trans
        (fiber_anchorProductPullback_complement a hm hsnd hqL ha f).symm
  have hAnchor : B a = L a :=
    hagree a ⟨fun _ => 1, measurable_const, (ae_anchorRatio_self a).symm⟩
  refine ⟨B, L, fun f => ⟨modular_anchorProductPullback a hm hfst hqB ha f,
    modular_anchorProductPullback a hm hsnd hqL ha f⟩, hAnchor, hagree, ?_, ?_, ?_, ?_⟩
  · intro f hf
    have hαprod := (ae_fiber (anchorProductMeasures a hm) false (L a).1).symm.trans
      ((hL a).trans (hsnd.quasiMeasurePreserving.ae_eq_comp (ae_anchorRatio_self a)))
    have hcomp := (fiber_anchorProductPullback_complement a hm hsnd hqL ha f).trans
      (congrArg Subtype.val ((anchorComplementLinear_eq_zero_iff a f).mpr hf))
    have hfoff := (ae_fiber (anchorProductMeasures a hm) true (L f).1).symm
    change (fun x => (L f).1 ⟨true, x⟩) =ᵐ[_] _ at hfoff
    rw [hcomp] at hfoff
    exact mem_principalBand_of_ae_productFiber a hm hαprod (hfoff.trans AEEqFun.coeFn_zero)
  · dsimp only
    rw [← hAnchor]
    exact anchorProductPullback_fst_weight_ratio a hm ha hfst
  · intro n u
    exact conditionalKernel_anchorProductPullback_snd a hm hmd hd ha hsnd hqL u
  · intro ι b hmb n u
    exact conditionalKernel_anchorProductPullback_snd_over_firstImage a hm ha hfst hsnd hqL b hmb u

/-- The two copies have a common anchor and the second copy realizes the
prescribed kernel over a larger first-copy pullback algebra. -/
theorem exists_anchoredRelativeProduct_kernelExtension
    (hmd : m ≤ d) (hd : d ≤ mΩ) (ha : 0 ≤ a)
    (hp : ∃ r : Ω → ℝ, Measurable[m] r ∧ r =ᵐ[anchorMeasure μ p a.1] (p : Ω → ℝ)) :
    ∃ B L : LatticeLinearIsometry (p.Space μ) ((anchorProductExponent p).Space Q),
      (∀ f, Exponent.modular q Q (B f).1 = p.modular μ f.1 ∧
        Exponent.modular q Q (L f).1 = p.modular μ f.1) ∧
      B a = L a ∧
      (∀ f : p.Space μ, (∃ r : Ω → ℝ, Measurable[m] r ∧
        r =ᵐ[anchorMeasure μ p a.1] fun ω => f.1 ω / a.1 ω) → B f = L f) ∧
      (∀ f ∈ principalBand a, L f ∈ principalBand (L a)) ∧
      ∀ {n : ℕ} (u : Fin n → p.Space μ),
        let α := L a
        let ν := anchorMeasure Q q α.1
        letI : IsFiniteMeasure ν := isFiniteMeasure_anchorMeasure α.property
        conditionalKernel (d.comap anchorProductFirstBase) ν (anchoredRatios α (L ∘ u)) =ᵐ[ν]
          fun x => conditionalKernel m (anchorMeasure μ p a.1) (anchoredRatios a u)
            (anchorProductFirstBase x) := by
  obtain ⟨B, L, hmod, haEq, hagree, hs, _, hK, _⟩ :=
    exists_anchoredRelativeProduct_copies.{_, 0} a hm hmd hd ha hp
  exact ⟨B, L, hmod, haEq, hagree, hs, hK⟩

end
end ConditionalKernelsNondividing
