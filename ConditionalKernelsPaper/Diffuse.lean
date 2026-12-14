import NakanoLattices.CanonicalBases.EmbeddedSlices
import NakanoLattices.CanonicalBases.ExponentRegionBases
import NakanoLattices.CanonicalBases.SmallestRealBase
import NakanoLattices.CanonicalBases.NormalizedLebesgueQuantiles

/-! Example 9.10. The singleton-anchor argument is extracted from the manuscript's
ThreeIntervalRealBases. The rest follows NormalizedLebesgueBases. -/

namespace NakanoLattices.BooleanNakanoSpace

open BooleanNakanoSpace ConditionalKernelsNondividing ContinuousLogic ContinuousLogic.CompleteTypeSpace
  GurarijBanachLattice MeasureTheory Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

local notation "joins" => fun f : ℕ → _ => ⨆ n, f n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "eval" => booleanScalarEvaluation joins joinLUB
variable {D : Type} [CompleteBooleanAlgebra D] {μ : BooleanSigmaMeasureData D joins}
  {p : BooleanNakanoExponent (C := D) joins joinLUB} {L : LanguageParameters}
  (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)
local notation "X" => BooleanNakanoSpace μ p
local notation "σ" => fun x : X => booleanScalarSupport joins joinLUB x.scalar
local notation "M" => originalBallStructure (m := μ) (p := p) L hp
local notation "P" => (M).toPrestructure
local notation "Dcl[" T "]" => realBallParameters (definableClosure M T)
variable {κ : Cardinal.{0}}
  (hsat : IsSaturated (originalBallStructure (m := μ) (p := p) L hp).toPrestructure κ)
  (hκ : Cardinal.aleph0 < κ)
  (hhom : IsStronglyHomogeneous (originalBallStructure (m := μ) (p := p) L hp) κ)

private theorem sliceAtAnchor_congr_vector (T : Set X) (b : X) {x y : X}
    (h : x = y) (hx : σ x ≤ σ b) (hy : σ y ≤ σ b)
    (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    conditionalSliceAtAnchor T b x hx t ht₀ ht₁ = conditionalSliceAtAnchor T b y hy t ht₀ ht₁ := by
  subst y
  rfl

include hsat hκ hhom in
set_option maxHeartbeats 400000 in
/-- For a vector in the band of a nonnegative singleton, the chosen slice
can be computed directly at that singleton. -/
theorem paper_singleton_slice {K : CompactNakanoRange}
    (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀) (hModel : (atomlessCompactRangeTheory L K).Models P)
    (hRange : (eval p.scalar).value K.values K.compact.measurableSet = ⊤)
    (b x : X) (hb : 0 ≤ b) (hx : σ x ≤ σ b)
    (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    conditionalSlice (realBallParameters (ballParametersOfVectors ({b} : Set X))) x t ht₀ ht₁ =
      conditionalSliceAtAnchor (realBallParameters (ballParametersOfVectors ({b} : Set X)))
        b x hx t ht₀ ht₁ := by
  let T : ∀ r, Set (ClosedBall X r) := ballParametersOfVectors ({b} : Set X)
  let V : Set X := realBallParameters T
  have hproj : eventProjection (parameterSupport V) x = x := by
    rw [parameterSupport_singletonBallParameters b]
    exact (eventProjection_eq_self_iff _ _).mpr hx
  have hcover : σ (eventProjection (parameterSupport V) x) ≤ σ b :=
    (congrArg σ hproj).trans_le hx
  have hsmall := singletonBallParameters_small (μ := μ) hp hκ b
  have hbD : b ∈ Dcl[T] := by
    obtain ⟨r, hr⟩ := exists_ballRadius_ge ‖b‖
    let x : ClosedBall X r := ⟨b, hr⟩
    have hx : x ∈ T r := mem_singleton b
    exact ⟨⟨r, ⟨x, subset_definableClosure M T r hx⟩⟩, rfl⟩
  have hslice := conditionalSlice_eq_at_definableAnchor (μ := μ) hp T hK hModel hRange
    hsat hhom hκ hsmall b x hb hbD hcover t ht₀ ht₁
  exact hslice.trans (sliceAtAnchor_congr_vector (μ := μ) V b hproj hcover hx t ht₀ ht₁)

end
end NakanoLattices.BooleanNakanoSpace

namespace NakanoLattices.NormalizedLebesgueProduct

open Axioms2 BooleanNakanoSpace ConditionalKernelsNondividing ContinuousLogic
  ContinuousLogic.CompleteTypeSpace GurarijBanachLattice MeasureTheory
  Nakano.Analysis Nakano.ContinuousLogic Set

open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

variable (I : WeightedDefect.ExponentInterval) (hne : I.lower < I.upper)
  {L : LanguageParameters} (hL : (2 : ℝ≥0∞) ^ I.upper ≤ L.k₀)

local notation "K" => Icc I.lower I.upper
local notation "η" => diffuseIntervalMeasure I hne
local notation "ρ" => (η).prod (volume : Measure unitInterval)
local notation "P₁" => exponent ρ I Prod.fst measurable_fst
local notation "Y" => BooleanNakanoSpace (coordinateModelMeasureData ρ) P₁

local instance : CompleteBooleanAlgebra (MeasureAlgebra η) := coordinateModelBooleanAlgebra η
local instance : BooleanAlgebra (MeasureAlgebra η) := (coordinateModelBooleanAlgebra η).toBooleanAlgebra
local instance : CompleteBooleanAlgebra (MeasureAlgebra ρ) := coordinateModelBooleanAlgebra ρ
local instance : BooleanAlgebra (MeasureAlgebra ρ) := (coordinateModelBooleanAlgebra ρ).toBooleanAlgebra
local instance : CompleteLattice (MeasureAlgebra ρ) := (coordinateModelBooleanAlgebra ρ).toCompleteLattice

local notation "joins" => fun f : ℕ → _ => ⨆ n, f n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "eval" => booleanScalarEvaluation joins joinLUB
local notation "σsrc" => fun (x : Y) =>
  booleanScalarSupport (coordinateModelCountableSup ρ) (coordinateModelCountableSup_isLUB ρ) x.scalar

variable {C : Type} [CompleteBooleanAlgebra C] {μ : BooleanSigmaMeasureData C joins}
  {p : BooleanNakanoExponent (C := C) joins joinLUB}
  (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)
  (e : ElementaryEmbedding
    (originalBallStructure (m := coordinateModelMeasureData
      ((diffuseIntervalMeasure I hne).prod (volume : Measure unitInterval)))
      (p := exponent ((diffuseIntervalMeasure I hne).prod (volume : Measure unitInterval))
        I Prod.fst measurable_fst) L hL).toPrestructure
    (originalBallStructure (m := μ) (p := p) L hp).toPrestructure)

local notation "X" => BooleanNakanoSpace μ p
local notation "M" => originalBallStructure (m := μ) (p := p) L hp
local notation "P" => (M).toPrestructure
local notation "Θ" => cutModular (m := μ) (p := p)
local notation "Θ₁" => cutModular (m := coordinateModelMeasureData ρ) (p := P₁)
local notation "bound" => cutModular_toReal_le_modularBound (m := μ) L hp
local notation "bound₁" => cutModular_toReal_le_modularBound (m := coordinateModelMeasureData ρ) L hL
local notation "diffBound" => abs_cutModular_toReal_sub_le_on_ball (m := μ) L hp
local notation "diffBound₁" => abs_cutModular_toReal_sub_le_on_ball (m := coordinateModelMeasureData ρ) L hL
local notation "J" => latticeIsometryOfModularBallEmbedding Θ₁ Θ bound₁ bound diffBound₁ diffBound e.toEmbedding
local notation "a" => productUnit I hne
local notation "A" => ballParametersOfVectors ({J a} : Set X)
local notation "Dcl[" T "]" => realBallParameters (definableClosure M T)
local notation "img" => fun (U : Set K) hU => J (cylinderVector I hne U hU)

variable (hM : (atomlessCompactRangeTheory L (intervalRange I)).Models
    (originalBallStructure (m := μ) (p := p) L hp).toPrestructure)
  (hfull : (booleanScalarEvaluation (fun events : ℕ → C => ⨆ n, events n)
    (fun _ => isLUB_iSup) p.scalar).value (intervalRange I).values
      (intervalRange I).compact.measurableSet = ⊤)
  {κ : Cardinal.{0}}
  (hsat : IsSaturated (originalBallStructure (m := μ) (p := p) L hp).toPrestructure κ)
  (hκ : Cardinal.aleph0 < κ)
  (hhom : IsStronglyHomogeneous (originalBallStructure (m := μ) (p := p) L hp) κ)


section SliceTable

private abbrev productSpace := BooleanNakanoSpace (coordinateModelMeasureData ρ) P₁

variable (j : LatticeLinearIsometry (productSpace I hne) (BooleanNakanoSpace μ p))
  (hj : ∀ x : productSpace I hne, cutModular (j x) = cutModular x)

include hL in
private theorem interval_language_bound : (2 : ℝ≥0∞) ^ (intervalRange I).upper ≤ L.k₀ := by
  simpa only [intervalRange_upper] using hL

include hL hM hfull hsat hκ hhom hj in
set_option maxHeartbeats 450000 in
/-- The identity-slice table is preserved in an original Boolean monster
containing the product by a modular-preserving lattice isometry. -/
theorem halfVector_monster_slices {U : Set K} (hU : MeasurableSet U)
    (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    conditionalSlice (realBallParameters (ballParametersOfVectors ({j a} : Set X)))
        (j (halfVector I hne hU)) t ht₀ ht₁ =
      if t ≤ 1 / 2 then 0 else j (cylinderVector I hne U hU) := by
  let f := halfVector I hne hU
  have hab : 0 ≤ a := productUnit_nonneg I hne
  have hja : 0 ≤ j a := j.map_zero.symm.le.trans (j.toLatticeLinearMap.monotone hab)
  have hx : σsrc f ≤ σsrc a := (productUnit_support I hne).symm ▸ le_top
  have hx' : booleanScalarSupport joins joinLUB (j f).scalar ≤
      booleanScalarSupport joins joinLUB (j a).scalar :=
    (eventProjection_eq_self_iff _ _).mp
      ((map_principalProjection j a f hab).symm.trans
        (congrArg j ((eventProjection_eq_self_iff _ _).mpr hx)))
  calc
    _ = conditionalSliceAtAnchor (realBallParameters (ballParametersOfVectors ({j a} : Set X)))
        (j a) (j f) hx' t ht₀ ht₁ :=
        paper_singleton_slice hp hsat hκ hhom
          (interval_language_bound I hL) hM hfull (j a) (j f) hja hx' t ht₀ ht₁
    _ = j (conditionalSliceAtAnchor ({a} : Set Y) a f hx t ht₀ ht₁) := by
      simpa only [image_singleton, realBallParameters_ballParametersOfVectors] using
        (conditionalSliceAtAnchor_embedding j a hab hj ({a} : Set Y)
          (intervalRange I).compact (P₁).full hfull f hx t ht₀ ht₁).symm
    _ = _ := by
      rw [halfVector_sliceAtProductUnit]
      split_ifs <;> simp

end SliceTable

section LeastBase

variable {W : CompactNakanoRange} (hW : (2 : ℝ≥0∞) ^ W.upper ≤ L.k₀)
  (hModel : (atomlessCompactRangeTheory L W).Models (originalBallStructure (m := μ) (p := p) L hp).toPrestructure)
  (hrange : (booleanScalarEvaluation (fun events : ℕ → C => ⨆ n, events n)
    (fun _ => isLUB_iSup) p.scalar).value W.values W.compact.measurableSet = ⊤)
  (b f c : BooleanNakanoSpace μ p)

local notation "B" => ballParametersOfVectors ({b} : Set X)
local notation "V" => ballParametersOfVectors ({c} : Set X)

variable (table : ∀ (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1),
  conditionalSlice (realBallParameters (ballParametersOfVectors ({b} : Set (BooleanNakanoSpace μ p))))
    f t ht₀ ht₁ = if t ≤ 1 / 2 then 0 else c)

include hsat hκ hhom table in
set_option maxHeartbeats 500000 in
private theorem identitySlice_closure_of_table :
    Dcl[identitySliceParameters B f] = Dcl[V] := by
  let T := identitySliceParameters B f
  have hT : Cardinal.mk (Σ r, LiftedSubsetNames M T r) < κ :=
    (Cardinal.mk_le_aleph0_iff.mpr (countable_identitySliceNames hp B f)).trans_lt hκ
  have hV := singletonBallParameters_small hp hκ c
  have hset : realBallParameters T = ({0, c} : Set X) := by
    let t₀ : {t : ℚ // 0 < (t : ℝ) ∧ (t : ℝ) < 1} := ⟨1 / 4, by norm_num, by norm_num⟩
    let t₁ : {t : ℚ // 0 < (t : ℝ) ∧ (t : ℝ) < 1} := ⟨3 / 4, by norm_num, by norm_num⟩
    have htable (t : {t : ℚ // 0 < (t : ℝ) ∧ (t : ℝ) < 1}) :
        conditionalSlice ({b} : Set X) f (t.1 : ℝ) t.2.1 t.2.2 =
          if (t.1 : ℝ) ≤ 1 / 2 then 0 else c := by
      simpa only [realBallParameters_ballParametersOfVectors] using
        table (t.1 : ℝ) t.2.1 t.2.2
    change realBallParameters (identitySliceParameters B f) = _
    simp only [identitySliceParameters, realBallParameters_ballParametersOfVectors]
    apply Subset.antisymm
    · rintro _ ⟨t, rfl⟩
      change conditionalSlice ({b} : Set X) f (t.1 : ℝ) t.2.1 t.2.2 ∈ ({0, c} : Set X)
      rw [htable t]
      split_ifs <;> simp
    · intro x hx
      simp only [mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact ⟨t₀, (htable t₀).trans (by norm_num [t₀])⟩
      · exact ⟨t₁, (htable t₁).trans (by norm_num [t₁])⟩
  apply congrArg realBallParameters
  have hfix (g : Isomorphism P P) : g.Fixes T ↔ g.Fixes V := by
    let Jg := latticeIsometryOfModularBallEmbedding Θ Θ bound bound diffBound diffBound g.toEmbedding
    have view (W : ∀ r, Set (ClosedBall X r)) :
        g.Fixes W ↔ ∀ x ∈ realBallParameters W, Jg x = x :=
      fixes_iff_fixes_realBallParameters («Θ» := Θ) (hbound := bound) (hdiff := diffBound) g W
    rw [view T, view V, hset, realBallParameters_ballParametersOfVectors]
    simp only [mem_insert_iff, mem_singleton_iff]
    constructor
    · intro h _ hx
      exact h _ (Or.inr hx)
    · intro h x hx
      rcases hx with rfl | rfl
      · exact Jg.map_zero
      · exact h _ rfl
  funext r
  rw [definableClosure_eq_automorphismFixedPoints hsat hhom hκ.le T r hT,
    definableClosure_eq_automorphismFixedPoints hsat hhom hκ.le V r hV]
  ext x
  exact forall_congr' fun g => imp_congr (hfix g) Iff.rfl

include hW hModel hrange hsat hκ hhom table in
set_option maxHeartbeats 550000 in
private theorem leastRealBase_of_identitySliceTable
    (hD : Cardinal.mk (Σ r, LiftedSubsetNames M (definableClosure M B) r) < κ)
    {Γ : Context (nakanoSignature L) 1} (v : (P).Assignment Γ) (hv : (v 0).1 = f) :
    IsLeast {D : Set X | D ⊆ Dcl[B] ∧ Dcl[ballParametersOfVectors D] = D ∧
      DoesNotDivideOverInExtensions (liftedSubsetParameter M (ballParametersOfVectors D))
        (CompleteTypeSpace.realizedType P (liftedSubsetParameter M (definableClosure M B)) v)}
      Dcl[V] := by
  have hsmall := singletonBallParameters_small hp hκ b
  have hleast := isLeast_realDefinablyClosed_nondividingBase hp hW
    hModel hrange hsat hκ hhom hsmall hD v
  have hclosure := (realDefinableClosure_fullTermSliceParameters_eq_rationalLinear hp hW
    hModel hrange hsat hκ hhom hsmall hD v).trans
    (congrArg realBallParameters (definableClosure_rationalLinearSliceParameters_eq_identity
      hp hW hModel hrange hsat hκ hhom hsmall hD v))
  rw [hclosure, hv, identitySlice_closure_of_table hp hsat hκ hhom b f c table] at hleast
  exact hleast

end LeastBase

include hM hfull hsat hκ hhom in
set_option maxHeartbeats 500000 in
/-- The component `a_U` generates the least real definably closed nondividing base
of `f_U` over the definable closure of the constant unit, including null `U`. -/
theorem halfVector_leastRealBase {U : Set K} (hU : MeasurableSet U)
    (hD : Cardinal.mk (Σ r, LiftedSubsetNames M (definableClosure M A) r) < κ)
    {Γ : Context (nakanoSignature L) 1} (v : (P).Assignment Γ)
    (hv : (v 0).1 = J (halfVector I hne hU)) :
    IsLeast {V : Set X | V ⊆ Dcl[A] ∧ Dcl[ballParametersOfVectors V] = V ∧
      DoesNotDivideOverInExtensions (liftedSubsetParameter M (ballParametersOfVectors V))
        (CompleteTypeSpace.realizedType P (liftedSubsetParameter M (definableClosure M A)) v)}
      Dcl[ballParametersOfVectors ({img U hU} : Set X)] := by
  have hmod (x : Y) : Θ (J x) = Θ₁ x :=
    modular_latticeIsometryOfModularBallEmbedding _ _ _ _ _ _ e.toEmbedding
      (fun z => z.finite_modular.ne) (fun z => z.finite_modular.ne) x
  exact leastRealBase_of_identitySliceTable hp hsat hκ hhom (interval_language_bound I hL)
    hM hfull (J a) (J (halfVector I hne hU)) (img U hU)
    (halfVector_monster_slices I hne hL hp hM hfull hsat hκ hhom J hmod hU) hD v hv

set_option maxHeartbeats 800000 in
/-- In any original Boolean elementary extension containing the product, the
image of the half-event has nonalgebraic type over the image of the unit. -/
theorem halfVector_image_nonalgebraic_over_unit {U : Set K} (hU : MeasurableSet U)
    (hpos : 0 < (η) U) :
    e (1 : BallRadius) (halfName I hne L hL hU) ∉ algebraicClosure M A (1 : BallRadius) := by
  letI : CompleteSpace ((M).Carrier (1 : BallRadius)) := by
    change CompleteSpace (ClosedBall X (1 : BallRadius))
    exact (isClosed_le continuous_norm continuous_const).completeSpace_coe
  have hsub (r : BallRadius) : A r ⊆ e.parameterImage (firstSourceImage I hne L hL) r := by
    intro x hx
    have hxval : x.1 = J a := mem_singleton_iff.mp hx
    have hn : ‖unitVector I hne‖ ≤ (r : ℕ) := by
      rw [← (firstIsometry I hne).norm_map, ← productUnit_eq_firstIsometry,
        ← (J).norm_map, ← hxval]
      exact x.2
    let y := (⟨unitVector I hne, hn⟩ :
      (originalBallStructure (m := coordinateModelMeasureData η)
        (p := exponent η I id measurable_id) L hL).Carrier r)
    let z := firstElementaryEmbedding I hne L hL r y
    refine ⟨z, ⟨y, rfl⟩, Subtype.ext ?_⟩
    rw [← latticeIsometryOfModularBallEmbedding_apply_ball _ _ _ _ _ _ e.toEmbedding r z,
      hxval, productUnit_eq_firstIsometry]
    rfl
  exact fun h => halfName_image_not_mem_algebraicClosure I hne L hL e hU hpos
    (algebraicClosure_mono M hsub (1 : BallRadius) h)

end
end NakanoLattices.NormalizedLebesgueProduct
