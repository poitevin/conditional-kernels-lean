import NakanoLattices.ParameterBands.DefinableAlgebraInvariance
import NakanoLattices.ParameterBands.DefinableDenominators
import NakanoLattices.ParameterBands.RelativeProductComponents

/-! The original Boolean algebra of invariant events (Corollary 7.18). -/

namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing ContinuousLogic GurarijBanachLattice MeasureTheory
  Nakano.ContinuousLogic Set
open scoped ENNReal NNReal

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
local notation "χ" => booleanScalarIndicator joins joinLUB
local instance invariantEventsIdeal (e : C) : CompleteBooleanAlgebra (Iic e) :=
  principalIdealCompleteBooleanAlgebra e

private theorem zeroExtend_indicator {e : C} (c : Iic e) :
    intrinsicScalarZeroExtend e (χ c) = χ c.1 := by
  apply IntrinsicRationalScalar.ext
  intro q
  rw [intrinsicScalarZeroExtend_cut, booleanScalarIndicator_cut, booleanScalarIndicator_cut]
  split_ifs with hq hq'
  · change e ⊔ eᶜ = ⊤
    exact sup_compl_eq_top
  · exact sup_bot_eq _
  · exact sup_bot_eq _

private theorem boundedParameterProduct_indicator (S : Set X) (a : X) (h : σ a ≤ parameterSupport S)
    (c : Iic (σ a)) :
    boundedParameterProduct S a (χ (⟨c.1, c.2.trans h⟩ : Iic (parameterSupport S))) 1
      (booleanScalarIndicator_bounded _) = eventProjection c.1 a := by
  apply ext
  change booleanScalarMul joins joinLUB a.scalar
    (intrinsicScalarZeroExtend (parameterSupport S)
      (χ (⟨c.1, c.2.trans h⟩ : Iic (parameterSupport S)))) = _
  rw [zeroExtend_indicator, ← zeroExtend_indicator c]
  change fromSupportScalar a (χ c) = _
  rw [← supportRatio_anchorComponent, fromSupportScalar_supportRatio]
  apply congrArg scalar
  apply (eventProjection_eq_self_iff _ _).mpr
  rw [support_eventProjection]
  exact inf_le_right

/-- An anchor-preserving lattice isometry fixes a component precisely
when its induced map fixes the component's support event. -/
theorem supportComponent_fixed_iff (J : LatticeLinearIsometry X X) (a : X)
    (ha : 0 ≤ a) (hJa : J a = a) (c : Iic (σ a)) :
    J (eventProjection c.1 a) = eventProjection c.1 a ↔ (supportEventHom J a ha c).1 = c.1 := by
  let b := supportEventHom J a ha c
  have hmap := supportEventHom_projection J a ha c
  change eventProjection b.1 (J a) = J (eventProjection c.1 a) at hmap
  have he : eventProjection b.1 a = J (eventProjection c.1 a) :=
    (congrArg (eventProjection b.1) hJa.symm).trans hmap
  constructor
  · intro h
    have hb : b.1 ≤ σ a := b.2.trans_eq (congrArg σ hJa)
    let b' : Iic (σ a) := ⟨b.1, hb⟩
    exact congrArg Subtype.val ((supportComponentOrderIso a ha).injective
      (show supportComponentOrderIso a ha b' = supportComponentOrderIso a ha c from
        Subtype.ext (he.trans h)))
  · intro h
    change b.1 = c.1 at h
    exact he.symm.trans (congrArg (fun e => eventProjection e a) h)

variable {L : LanguageParameters} {K : CompactNakanoRange}
  (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)
  (A : ∀ r, Set (ClosedBall (BooleanNakanoSpace μ p) r))

local notation "M" => originalBallStructure (m := μ) L hp
local notation "P" => (M).toPrestructure
local notation "Aut" => Isomorphism P P
local notation "Θ" => cutModular (m := μ) (p := p)
local notation "hb" => cutModular_toReal_le_modularBound (m := μ) L hp
local notation "hd" => abs_cutModular_toReal_sub_le_on_ball (m := μ) L hp
local notation "S" => realBallParameters A
local notation "D" => realDefinableClosure («Θ» := Θ) (hbound := hb) (hdiff := hd) A
local notation "J" => fun g : Aut => latticeIsometryOfModularBallEmbedding Θ Θ hb hb hd hd g.toEmbedding
local notation "hKval" => K.compact.measurableSet
local notation "H" => parameterRatioAlgebra S hKval

set_option maxHeartbeats 1200000 in
/-- On a nonnegative definable anchor, trace membership, definability of the
component, and invariance under the parameter stabilizer are equivalent. -/
theorem definableAnchor_event_invariance
    (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    (hM : (atomlessCompactRangeTheory L K).Models P)
    (hfull : (eval p.scalar).value K.values hKval = ⊤)
    {κ : Cardinal.{u}} (hsat : IsSaturated P κ) (hhom : IsStronglyHomogeneous M κ)
    (hκ : Cardinal.aleph0 < κ) (hA : Cardinal.mk (Σ r, LiftedSubsetNames M A r) < κ)
    (a : X) (ha : 0 ≤ a) (haD : a ∈ D) (c : Iic (σ a)) :
    let he := mem_eventBand_iff.mp (realDefinableClosure_subset_parameterBand hp hK hM hsat hκ A hhom hA haD)
    (c ∈ restrictBooleanSubalgebra he H ↔ eventProjection c.1 a ∈ D) ∧
      (eventProjection c.1 a ∈ D ↔
        ∀ g : Aut, g.Fixes A → (supportEventHom (J g) a ha c).1 = c.1) := by
  intro he
  constructor
  · constructor
    · rintro ⟨d, hdH, hdc⟩
      obtain ⟨he', haH⟩ := support_mem_parameterRatioAlgebra_of_realDefinableClosure
        hp A hK hM hfull hsat hhom hκ hA a ha haD
      let c' : Iic (parameterSupport S) := ⟨c.1, c.2.trans he⟩
      have hc' : c' ∈ H := by
        have heq : (⟨σ a, he'⟩ : Iic (parameterSupport S)) ⊓ d = c' :=
          Subtype.ext (congrArg (fun b : Iic (σ a) => b.1) hdc)
        rw [← heq]
        exact (H).inf_mem haH hdH
      have hcuts : ∀ q, (χ c').cut q ∈ H := by
        intro q
        rw [booleanScalarIndicator_cut]
        split_ifs
        · exact (H).top_mem
        · exact hc'
        · exact (H).bot_mem
      rw [← boundedParameterProduct_indicator S a he c]
      exact realDefinableClosure_mapsTo_boundedMultiplier hp A hK hM hfull hsat hhom hκ hA
        (χ c') 1 (booleanScalarIndicator_bounded c') hcuts haD
    · intro hc
      have h := supportRatio_cut_mem_of_definableDenominator hp A hK hM hfull hsat hhom hκ hA
        a (eventProjection c.1 a) haD hc 0
      rwa [supportRatio_anchorComponent, booleanScalarIndicator_cut,
        if_neg (lt_irrefl (0 : ℚ)), if_pos (by norm_num : (0 : ℚ) < 1)] at h
  · have hD := realDefinableClosure_eq_fixedRealSublattice hsat hhom hκ.le A hA
    have haFixed := (mem_fixedRealSublattice_iff A a).mp (hD ▸ haD)
    rw [hD]
    change eventProjection c.1 a ∈ fixedRealSublattice («Θ» := Θ) (hbound := hb) (hdiff := hd) A ↔ _
    rw [mem_fixedRealSublattice_iff]
    constructor
    · intro hf g hg
      exact (supportComponent_fixed_iff (J g) a ha (haFixed g hg) c).mp (hf g hg)
    · intro hf g hg
      exact (supportComponent_fixed_iff (J g) a ha (haFixed g hg) c).mpr (hf g hg)

set_option maxHeartbeats 1200000 in
/-- The complete parameter algebra consists exactly of the events whose
restrictions to every positive definable support are invariant there. -/
theorem mem_completeParameterRatioAlgebra_iff_definableAnchor_invariance
    (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    (hM : (atomlessCompactRangeTheory L K).Models P)
    (hfull : (eval p.scalar).value K.values hKval = ⊤)
    {κ : Cardinal.{u}} (hsat : IsSaturated P κ) (hhom : IsStronglyHomogeneous M κ)
    (hκ : Cardinal.aleph0 < κ) (hA : Cardinal.mk (Σ r, LiftedSubsetNames M A r) < κ)
    (c : Iic (parameterSupport S)) :
    c ∈ completeParameterRatioAlgebra S hKval ↔
      ∀ (a : X) (haD : a ∈ D) (ha : 0 < a),
        let he := mem_eventBand_iff.mp
          (realDefinableClosure_subset_parameterBand hp hK hM hsat hκ A hhom hA haD)
        let b := relativeEventRestriction he c
        ∀ g : Aut, g.Fixes A → (supportEventHom (J g) a ha.le b).1 = b.1 := by
  constructor
  · intro hc a haD ha
    dsimp only
    let he := mem_eventBand_iff.mp
      (realDefinableClosure_subset_parameterBand hp hK hM hsat hκ A hhom hA haD)
    let b := relativeEventRestriction he c
    have htrace : b ∈ restrictBooleanSubalgebra he H := by
      rw [(parameterRatioAlgebra_traces_on_supportedVector S hKval hfull a he).1]
      exact ⟨c, hc, rfl⟩
    obtain ⟨hdef, hfix⟩ := definableAnchor_event_invariance hp A hK hM hfull hsat hhom hκ hA
      a ha.le haD b
    exact hfix.mp (hdef.mp htrace)
  · intro h
    apply (mem_completeParameterRatioAlgebra_iff_restrictions S hKval hfull c).mpr
    intro a haS ha ha₀
    have haD := generated_realBallParameters_subset_realDefinableClosure hsat hhom hκ.le A hA haS
    have hpos : 0 < a := lt_of_le_of_ne ha ha₀.symm
    let he := anchorSupport_le_parameterSupport haS
    let b := relativeEventRestriction he c
    obtain ⟨hdef, hfix⟩ := definableAnchor_event_invariance hp A hK hM hfull hsat hhom hκ hA
      a ha haD b
    exact hdef.mpr (hfix.mpr (h a haD hpos))

end
end NakanoLattices.BooleanNakanoSpace
