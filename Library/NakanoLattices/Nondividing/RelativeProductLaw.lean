import NakanoLattices.ConditionalLaws.AdjoinedRatioAlgebra
import NakanoLattices.ConditionalLaws.SupportLawTransport
import NakanoLattices.Conditioning.ConditionalLawAlgebraTransport
import NakanoLattices.Conditioning.RelativeProductIndependentCopy
import NakanoLattices.ParameterBands.RelativeProductComponents
import NakanoLattices.ParameterBands.RelativeProductModel

/-! The law of the left tuple over the right copy in Proposition 9.1. -/

namespace NakanoLattices.BooleanNakanoSpace

open Axioms2 ConditionalKernelsNondividing ContinuousLogic GurarijBanachLattice MeasureTheory
  Nakano.ContinuousLogic RelativeGridCompletion Set
open scoped ENNReal NNReal

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

local notation "joins" => fun f : ℕ → _ => ⨆ n, f n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "σ" => booleanScalarSupport joins joinLUB
local notation "eval" => booleanScalarEvaluation joins joinLUB
local instance relativeProductLawIdeal {C : Type*} [CompleteBooleanAlgebra C] (e : C) :
    CompleteBooleanAlgebra (Iic e) := principalIdealCompleteBooleanAlgebra e

section CountableJoin

variable {C : Type*} [CompleteBooleanAlgebra C]
  {s : (ℕ → C) → C} {hs : ∀ f, IsLUB (range f) (s f)}
  (h : s = joins)

private def reindexMeasure (m : BooleanSigmaMeasureData C s) : BooleanSigmaMeasureData C joins := h ▸ m

private def reindexExponent (p : BooleanNakanoExponent s hs) : BooleanNakanoExponent (C := C) joins joinLUB := by
  subst s
  exact p

variable (m : BooleanSigmaMeasureData C s) (p : BooleanNakanoExponent s hs)

private def reindexSpace :
    LatticeLinearIsometry (BooleanNakanoSpace m p)
      (BooleanNakanoSpace (reindexMeasure h m) (reindexExponent h p)) := by
  subst s
  exact LatticeLinearIsometry.id

private theorem reindex_scalar (x : BooleanNakanoSpace m p) : (reindexSpace h m p x).scalar = x.scalar := by
  subst s
  rfl

private theorem reindex_projection (e : C) (x : BooleanNakanoSpace m p) :
    eventProjection e (reindexSpace h m p x) = reindexSpace h m p (eventProjection e x) := by
  subst s
  rfl

private theorem reindex_supportWeight (x : BooleanNakanoSpace m p)
    (d : Iic (σ (reindexSpace h m p x).scalar)) :
    (conditionalScaleSupportMeasure (reindexSpace h m p x)).mass d =
      booleanWeightedEventMass s hs m (booleanNakanoPower s hs x.scalar p.scalar) d.1 := by
  subst s
  rfl

private theorem reindex_lower : (reindexExponent h p).lower = p.lower := by
  subst s
  rfl

private theorem reindex_upper : (reindexExponent h p).upper = p.upper := by
  subst s
  rfl

private theorem reindex_modular (x : BooleanNakanoSpace m p) :
    cutModular (reindexSpace h m p x) = cutModular x := by
  subst s
  rfl

private theorem reindexBallEmbedding_isElementary {L : LanguageParameters}
    (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀) :
    (modularBallEmbedding (L := L) (cutModular (m := m) (p := p))
      (cutModular (m := reindexMeasure h m) (p := reindexExponent h p))
      (cutModular_toReal_le_modularBound L hp)
      (cutModular_toReal_le_modularBound L (by rw [reindex_upper]; exact hp))
      (abs_cutModular_toReal_sub_le_on_ball L hp)
      (abs_cutModular_toReal_sub_le_on_ball L (by rw [reindex_upper]; exact hp))
      (reindexSpace h m p) (reindex_modular h m p)).IsElementary := by
  subst s
  exact (ElementaryEmbedding.id _).isElementary

end CountableJoin

universe u w

variable {C : Type u} [CompleteBooleanAlgebra C]
  {μ : BooleanSigmaMeasureData C joins} {p : BooleanNakanoExponent (C := C) joins joinLUB}
  (a : BooleanNakanoSpace μ p)
  (H : BooleanSubalgebra (Iic (σ a.scalar)))
  (hH : IsCountableSupClosed joins H)

local notation "X" => BooleanNakanoSpace μ p
local notation "m" => conditionalScaleSupportMeasure a
local notation "hm" => conditionalScaleSupportMeasure_finite a
local notation "P" => RelativeGridCompletion m hm H hH
local notation "D" => relativeProductSummand a H hH
local notation "mass" => relativeProductModelMeasure a H hH
local notation "exponent" => relativeProductModelExponent a H hH
local notation "first" => relativeProductFirstEvent a H hH
local notation "copy" => supportProductEventCopy a H hH
local notation "massP" => sigmaMeasure m hm H hH

private theorem productJoins_eq :
    booleanProductSup (fun i : Bool => fun f : ℕ → D i => ⨆ n, f n) =
      (fun f : ℕ → (∀ i : Bool, D i) => ⨆ n, f n) :=
  funext fun f => (isLUB_booleanProductSup (fun _ _ => isLUB_iSup) f).unique isLUB_iSup

/-- The assembled measure written with the ambient complete Boolean joins. -/
abbrev relativeProductCompleteMeasure : BooleanSigmaMeasureData (∀ i, D i) joins :=
  reindexMeasure (productJoins_eq a H hH) mass

/-- The assembled exponent written with the ambient complete Boolean joins. -/
abbrev relativeProductCompleteExponent :
    BooleanNakanoExponent (C := ∀ i, D i) joins joinLUB :=
  reindexExponent (productJoins_eq a H hH) exponent

local notation "ν" => relativeProductCompleteMeasure a H hH
local notation "q" => relativeProductCompleteExponent a H hH
local notation "Y" => BooleanNakanoSpace ν q
local notation "ι" => reindexSpace (productJoins_eq a H hH) mass exponent

variable (hP : ∀ r : ℚ, (conditionalScaleSupportExponent a).cut r ∈ H) (ha : 0 ≤ a)

/-- The two lattice maps into the assembled model with its complete Boolean joins. -/
def relativeProductCompleteEmbedding (k : Bool) : LatticeLinearIsometry X Y :=
  (ι).comp (relativeProductEmbedding a H hH hP ha k)

local notation "J" => relativeProductCompleteEmbedding a H hH hP ha

theorem relativeProductCompleteEmbedding_modular (k : Bool) (x : X) :
    cutModular (J k x) = cutModular x :=
  (reindex_modular (productJoins_eq a H hH) mass exponent _).trans
    (relativeProductVector_modular a H hH hP k x)

theorem relativeProductCompleteEmbedding_anchor : J false a = J true a :=
  congrArg (ι) (relativeProductVectors_anchor_eq a H hH hP)

theorem relativeProductCompleteEmbedding_eq_of_ratioCuts (x : X)
    (hx : ∀ t, (supportRatio a x).cut t ∈ H) : J false x = J true x :=
  congrArg (ι) ((relativeProductVectors_eq_iff a H hH hP x).mpr hx)

theorem relativeProductCompleteExponent_upper : (q).upper = p.upper :=
  reindex_upper (productJoins_eq a H hH) exponent

theorem relativeProductCompleteExponent_full :
    (eval (q).scalar).value (Icc p.lower p.upper) measurableSet_Icc = ⊤ := by
  have h := (q).full
  rwa [reindex_lower, reindex_upper] at h

section BallMaps

variable {L : LanguageParameters} (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)

local notation "hq" => (show (2 : ℝ≥0∞) ^ (q).upper ≤ L.k₀ from by
  rw [relativeProductCompleteExponent_upper]; exact hp)
local notation "Source" => (originalBallStructure («m» := μ) L hp).toPrestructure
local notation "Target" => (originalBallStructure («m» := ν) L hq).toPrestructure
local notation "rawBound" => (show (2 : ℝ≥0∞) ^ (exponent).upper ≤ L.k₀ from hp)
local notation "jSup" => productJoins_eq a H hH

/-- The product embeddings on the original many-ball structures, with
the target countable joins written as complete Boolean joins. -/
def relativeProductCompleteBallEmbedding (K : CompactNakanoRange)
    (hSource : (atomlessCompactRangeTheory L K).Models Source)
    (hinterval : (⟨p.lower, p.upper, p.one_le_lower, p.lower_le_upper⟩ :
      WeightedDefect.ExponentInterval) = K.enclosingInterval)
    (hfull : (eval p.scalar).value K.values K.compact.measurableSet = ⊤)
    (hrange : K.values ⊆ sigmaBooleanEssentialRange (eval p.scalar) K.values)
    (hsemi : ∀ b : C, b ≠ ⊥ → ∃ c, c ≤ b ∧ c ≠ ⊥ ∧ μ.mass c < ∞)
    (hsplit : ∀ b : C, b ≠ ⊥ → ∃ c, ⊥ < c ∧ c < b) (k : Bool) :
    ElementaryEmbedding Source Target := by
  let raw := relativeProductModelBallEmbedding a H hH L hp hP ha k
  have hraw : raw.IsElementary := relativeProductModelBallEmbedding_isElementary a H hH L hp K
    hSource hinterval hP ha hfull hrange hsemi hsplit k
  let cast := modularBallEmbedding (L := L) (cutModular («m» := mass) (p := exponent))
    (cutModular («m» := ν) (p := q))
    (cutModular_toReal_le_modularBound L rawBound) (cutModular_toReal_le_modularBound L hq)
    (abs_cutModular_toReal_sub_le_on_ball L rawBound) (abs_cutModular_toReal_sub_le_on_ball L hq)
    (ι) (reindex_modular jSup mass exponent)
  exact (show ElementaryEmbedding _ _ from ⟨cast, reindexBallEmbedding_isElementary jSup mass exponent rawBound⟩).comp
    (show ElementaryEmbedding _ _ from ⟨raw, hraw⟩)

@[simp] theorem relativeProductCompleteBallEmbedding_apply_val (K : CompactNakanoRange)
    (hSource : (atomlessCompactRangeTheory L K).Models Source)
    (hinterval : (⟨p.lower, p.upper, p.one_le_lower, p.lower_le_upper⟩ :
      WeightedDefect.ExponentInterval) = K.enclosingInterval)
    (hfull : (eval p.scalar).value K.values K.compact.measurableSet = ⊤)
    (hrange : K.values ⊆ sigmaBooleanEssentialRange (eval p.scalar) K.values)
    (hsemi : ∀ b : C, b ≠ ⊥ → ∃ c, c ≤ b ∧ c ≠ ⊥ ∧ μ.mass c < ∞)
    (hsplit : ∀ b : C, b ≠ ⊥ → ∃ c, ⊥ < c ∧ c < b) (k : Bool)
    (r : BallRadius) (x : ClosedBall X r) :
    (relativeProductCompleteBallEmbedding a H hH (hP := hP) (ha := ha) hp K hSource
      hinterval hfull hrange hsemi hsplit k r x).1 = J k x.1 := rfl

end BallMaps

private theorem relativeProductCompleteEmbedding_support (k : Bool) :
    σ (J k a).scalar = first ⊤ := by
  change σ ((ι) (relativeProductVector a H hH hP k a)).scalar = _
  rw [reindex_scalar, relativeProductVector_anchor_scalar]
  have h : booleanScalarIndicator
      (booleanProductSup (fun i : Bool => fun f : ℕ → D i => ⨆ n, f n))
      (isLUB_booleanProductSup (fun _ _ => isLUB_iSup)) (first ⊤) =
      booleanScalarIndicator joins joinLUB (first ⊤) := by
    apply IntrinsicRationalScalar.ext
    intro r
    rw [booleanScalarIndicator_cut, booleanScalarIndicator_cut]
  rw [h, booleanScalarSupport_indicator]

private def relativeProductSupportIso (α : Y) (hα : σ α.scalar = first ⊤) : P ≃o Iic (σ α.scalar) where
  toFun b := ⟨first b, by
    rw [hα]
    intro k
    cases k
    · exact le_top
    · exact le_rfl⟩
  invFun b := b.1 false
  left_inv _ := rfl
  right_inv b := by
    apply Subtype.ext
    funext k
    cases k
    · rfl
    · have hb : b.1 ≤ first ⊤ := b.2.trans_eq hα
      exact (bot_unique (show b.1 true ≤ (⊥ : D true) from hb true)).symm
  map_rel_iff' := by
    intro b c
    refine ⟨fun h => h false, fun h k => ?_⟩
    cases k
    · exact h
    · exact le_rfl

private theorem relativeProductSupportIso_mass (b : P) :
    let α := J true a
    let j := relativeProductSupportIso a H hH α (relativeProductCompleteEmbedding_support a H hH hP ha true)
    (conditionalScaleSupportMeasure α).mass (j b) = (massP).mass b :=
  (reindex_supportWeight (productJoins_eq a H hH) mass exponent
    (relativeProductVector a H hH hP true a) _).trans (relativeProductAnchor_weight a H hH hP true b)

private theorem relativeProductSupportIso_copy (k : Bool)
    (he : σ (J k a).scalar = first ⊤) (b : Iic (σ a.scalar)) :
    relativeProductSupportIso a H hH (J k a) he (copy k b) = supportEventHom (J k) a ha b := by
  have ha' : 0 ≤ J k a := (J k).map_zero.symm.le.trans ((J k).toLatticeLinearMap.monotone ha)
  apply (supportComponentOrderIso (J k a) ha').injective
  apply Subtype.ext
  change eventProjection (first (copy k b)) (J k a) =
    eventProjection (supportEventHom (J k) a ha b).1 (J k a)
  rw [supportEventHom_projection]
  exact (reindex_projection (productJoins_eq a H hH) mass exponent _ _).trans
    (congrArg (ι) (relativeProductEmbedding_supportEvent a H hH hP ha k b).symm)

private theorem relativeProductSupportIso_ratio (k : Bool) (α : Y) (hα : J k a = α)
    (he : σ α.scalar = first ⊤) (x : X) :
    intrinsicScalarOrderIsoOfBooleanIso (relativeProductSupportIso a H hH α he)
      (supportProductScalarCopy a H hH k (supportRatio a x)) = supportRatio α (J k x) := by
  subst α
  apply IntrinsicRationalScalar.ext
  intro r
  rw [intrinsicScalarOrderIsoOfBooleanIso_cut]
  change relativeProductSupportIso a H hH (J k a) he (copy k ((supportRatio a x).cut r)) = _
  rw [relativeProductSupportIso_copy a H hH hP ha k he,
    supportEventHom_ratioCut (J k) a x ha]

private theorem booleanConditionalLaw_congr_algebra {E : Type*} [CompleteBooleanAlgebra E]
    {μ₀ : BooleanSigmaMeasureData E joins} {hμ₀ : μ₀.mass ⊤ ≠ ∞}
    {H₀ H₁ : BooleanSubalgebra E} {h₀ : IsCountableSupClosed joins H₀} {h₁ : IsCountableSupClosed joins H₁}
    (h : H₀ = H₁) {n : Type*} [Countable n]
    (z : n → IntrinsicRationalScalar E ⊥ ⊤)
    (L : (n → ℝ) → ℝ) (hL : Measurable L) (R : ℝ≥0) (hR : ∀ x, |L x| ≤ (R : ℝ)) :
    booleanConditionalLaw z μ₀ hμ₀ H₀ h₀ L hL R hR =
      booleanConditionalLaw z μ₀ hμ₀ H₁ h₁ L hL R hR := by
  subst H₁
  rfl

set_option maxHeartbeats 1600000 in
/-- The left tuple over the larger right algebra has the smaller-base law
transported through the right copy, on the original support of the common anchor. -/
theorem supportConditionalLaw_relativeProduct (B : Set X) (hHB : H ≤ supportRatioAlgebra B a)
    {n : Type w} [Countable n] (u : n → X) (L : (n → ℝ) → ℝ) (hL : Measurable L)
    (R : ℝ≥0) (hR : ∀ z, |L z| ≤ (R : ℝ)) :
    supportConditionalLaw (J true '' B) (J true a) (fun i => J false (u i)) L hL R hR =
      supportScalarMap (J true) a ha (relativeProductCompleteEmbedding_modular a H hH hP ha true)
        (booleanConditionalLaw (fun i => supportRatio a (u i)) m hm H hH L hL R hR) := by
  let α := J true a
  let hα := relativeProductCompleteEmbedding_anchor a H hH hP ha
  let he := relativeProductCompleteEmbedding_support a H hH hP ha true
  let j := relativeProductSupportIso a H hH α he
  let G := supportRatioAlgebra B a
  let hG := supportRatioAlgebra_countablyClosed B a
  let z := fun i => supportRatio a (u i)
  let lifted := intrinsicScalarOrderIsoOfBooleanIso j
  have hjmass : ∀ b, (conditionalScaleSupportMeasure α).mass (j b) = (massP).mass b :=
    relativeProductSupportIso_mass a H hH hP ha
  let lc := leftScalar m hm H hH
  let rc := rightScalar m hm H hH
  let eR := right m hm H hH
  have hGmap : (G.map eR).map (booleanHomOfOrderIso j) =
      supportRatioAlgebra (J true '' B) α := by
    rw [BooleanSubalgebra.map_map]
    have hmaps : (booleanHomOfOrderIso j).comp eR = supportEventHom (J true) a ha := by
      apply DFunLike.ext
      intro b
      exact relativeProductSupportIso_copy a H hH hP ha true he b
    rw [hmaps]
    exact supportEventHom_map_supportRatioAlgebra (J true) a ha
      (relativeProductCompleteEmbedding_modular a H hH hP ha true) B isCompact_Icc p.full
      (relativeProductCompleteExponent_full a H hH)
  have htransport := booleanConditionalLaw_transport massP (target_finite m hm H hH)
    (G.map eR) (right_image_countableSupClosed m hm H hH G hG)
    (conditionalScaleSupportMeasure α) j hjmass (fun i => lc (z i)) L hL R hR
  have hcopy := conditionalLaw_right_image m hm H hH G hG hHB z L hL R hR
  rw [hcopy] at htransport
  have hleft : (fun i => lifted (lc (z i))) = fun i => supportRatio α (J false (u i)) :=
    funext fun i => relativeProductSupportIso_ratio a H hH hP ha false α hα he (u i)
  have hright (f : IntrinsicRationalScalar (Iic (σ a.scalar)) ⊥ ⊤) :
      lifted (rc f) = supportScalarMap (J true) a ha
        (relativeProductCompleteEmbedding_modular a H hH hP ha true) f := by
    apply IntrinsicRationalScalar.ext
    intro r
    rw [supportScalarMap_cut]
    exact relativeProductSupportIso_copy a H hH hP ha true he (f.cut r)
  rw [hleft, hright] at htransport
  unfold supportConditionalLaw
  exact (booleanConditionalLaw_congr_algebra hGmap.symm _ L hL R hR).trans htransport

/-- The indicator test in the manuscript's relative-product identity. -/
theorem supportConditionalLawIndicator_relativeProduct (B : Set X) (hHB : H ≤ supportRatioAlgebra B a)
    {n : Type w} [Countable n] (u : n → X) (E : Set (n → ℝ)) (hE : MeasurableSet E) :
    supportConditionalLawIndicator (J true '' B) (J true a) (fun i => J false (u i)) E hE =
      supportScalarMap (J true) a ha (relativeProductCompleteEmbedding_modular a H hH hP ha true)
        (booleanConditionalLawIndicator (fun i => supportRatio a (u i)) m hm H hH E hE) := by
  unfold supportConditionalLawIndicator booleanConditionalLawIndicator
  exact supportConditionalLaw_relativeProduct a H hH hP ha B hHB u _ _ _ _

end
end NakanoLattices.BooleanNakanoSpace
