import ConditionalKernelsPaper.Extension
import ConditionalKernelsPaper.WeightedLaws
import NakanoLattices.Nondividing.ParameterIndependence

/-! Model-theoretic consequences of the weighted Bernoulli laws. -/

namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing ContinuousLogic ContinuousLogic.CompleteTypeSpace
  GurarijBanachLattice MeasureTheory Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

set_option maxHeartbeats 2200000
universe u

variable {C : Type u} [CompleteBooleanAlgebra C]
  {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}
  {L : LanguageParameters} (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)

local notation "X" => BooleanNakanoSpace μ p
local notation "M" => originalBallStructure (m := μ) L hp
local notation "P" => (M).toPrestructure
local notation "Names[" A "]" => LiftedSubsetNames M A
local notation "param[" A "]" => liftedSubsetParameter M A
local notation "s[" A "]" => parameterSupport (realBallParameters A)
local notation "σ" => fun x : X => booleanScalarSupport (fun f : ℕ → C => ⨆ n, f n)
  (fun _ => isLUB_iSup) x.scalar
local notation "Θ" => cutModular (m := μ) (p := p)
local notation "bound" => cutModular_toReal_le_modularBound (m := μ) L hp
local notation "diffBound" => abs_cutModular_toReal_sub_le_on_ball (m := μ) L hp
local notation "dcl[" A "]" => realDefinableClosure («Θ» := Θ) (hbound := bound) (hdiff := diffBound) A
local instance weightedTypesIdeal (e : C) : CompleteBooleanAlgebra (Iic e) := principalIdealCompleteBooleanAlgebra e

variable {K : CompactNakanoRange} (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
  (hM : (atomlessCompactRangeTheory L K).Models (originalBallStructure (m := μ) L hp).toPrestructure)
  (hfull : (booleanScalarEvaluation (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup) p.scalar).value
    K.values K.compact.measurableSet = ⊤)
  {κ : Cardinal.{u}} (hsat : IsSaturated (originalBallStructure (m := μ) L hp).toPrestructure κ)
  (hκ : Cardinal.aleph0 < κ) (hhom : IsStronglyHomogeneous (originalBallStructure (m := μ) L hp) κ)

variable {r : BallRadius} (a : ClosedBall (BooleanNakanoSpace μ p) r) (ha : 0 ≤ a.1)
local notation "evt" => Iic (σ a.1)
local notation "part[" b "]" => eventProjection (b).1 a.1
local notation "names[" V "]" => ballParametersOfVectors V
local notation "base" => names[({a.1} : Set X)]
local notation "single(" v ")" => (show (P).Assignment (fun _ : Fin 1 => r) from fun _ => v)
local notation "tp[" T "](" v ")" => realizedType P (param[T]) single(v)
local notation "nd[" T "](" v ")" => DoesNotDivideOverInExtensions (param[base]) (tp[T](v))
local notation "law[" S "," b "]" => componentProbability S a.1 b

include hK hM hfull hsat hκ hhom ha

/-- Over the singleton, component types are classified by their mass at one. -/
theorem component_type_iff (b e : evt) :
    tp[base](projectBall b.1 a) = tp[base](projectBall e.1 a) ↔
      law[{a.1},b] = law[{a.1},e] := by
  have ht := singletonBallParameters_small hp hκ a.1
  rw [← component_law_iff]
  constructor
  · intro h
    have hxy := realizedCompleteTypeProfile_eq_iff.mp (congrArg Subtype.val h)
    have he := sameSupportLaw_of_parameterizedSameType hp base hK hM hfull hsat hhom hκ ht
      a.1 ha (mem_realDefinableClosure_singleton hp hsat hκ hhom a.1) _ _ hxy
    rw [realBallParameters_ballParametersOfVectors] at he
    exact fun F hF R hR => (he F hF R hR).symm
  · intro h
    apply Subtype.ext
    apply realizedCompleteTypeProfile_eq_iff.mpr
    apply parameterizedSameType_of_sameSupportLaw hp base hM a.1 ha
    · exact fun _ => ⟨(support_eventProjection _ _).trans_le inf_le_right,
        (support_eventProjection _ _).trans_le inf_le_right⟩
    · rw [realBallParameters_ballParametersOfVectors]
      exact fun F hF R hR => (h F hF R hR).symm

/-- Every positive mass on exactly d gives the same least real closed base. -/
theorem weighted_least_base
    (hD : Cardinal.mk (Σ s, Names[definableClosure M base] s) < κ)
    (d b : evt) {t : ℝ} (ht : 0 < t) (h : law[{a.1},b] = bernoulliMass d t) :
    IsLeast {V : Set X | V ⊆ dcl[base] ∧ dcl[names[V]] = V ∧
      DoesNotDivideOverInExtensions (param[names[V]])
        (tp[definableClosure M base](projectBall b.1 a))}
      (dcl[names[({part[d]} : Set X)]]) := by
  have hleast := isLeast_realDefinablyClosed_nondividingBase hp hK hM hfull hsat hκ hhom
    (singletonBallParameters_small hp hκ a.1) hD single(projectBall b.1 a)
  have hbase := realDefinableClosure_fullTermSlices_eq_activeComponent hp hK hM hfull hsat hκ hhom
    a.1 ha single(projectBall b.1 a)
  have he := component_active_event ht h
  rw [hbase] at hleast
  exact he ▸ hleast

/-- At a named positive anchor the intrinsic slice of a component
can be evaluated directly at that anchor, at every level. -/
theorem component_slice_at_anchor (S : Set X) (haS : a.1 ∈ S) (hS : S.Countable) (b : evt)
    (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    conditionalSlice S part[b] t ht ht' =
      conditionalSliceAtAnchor S a.1 part[b] ((support_eventProjection _ _).trans_le inf_le_right)
        t ht ht' := by
  have hs := (Cardinal.mk_le_aleph0_iff.mpr
    (countable_liftedNames_ballParametersOfVectors hp S hS)).trans_lt hκ
  have hd : a.1 ∈ dcl[names[S]] :=
    generated_realBallParameters_subset_realDefinableClosure hsat hhom hκ.le _ hs
      (ClosedBanachSublattice.subset_generated _ (by simpa using haS))
  have hb : σ part[b] ≤ σ a.1 := (support_eventProjection _ _).trans_le inf_le_right
  have hproj := (eventProjection_eq_self_iff (s[names[S]]) part[b]).mpr
    (hb.trans (support_le_parameterSupport (by simpa using haS)))
  have hcover : σ (eventProjection (s[names[S]]) part[b]) ≤ σ a.1 := by rw [hproj]; exact hb
  have h := conditionalSlice_eq_at_definableAnchor hp names[S] hK hM hfull hsat hhom hκ hs a.1
    part[b] ha hd hcover t ht ht'
  have hh (x y : X) (he : x = y) (hx : σ x ≤ σ a.1) (hy : σ y ≤ σ a.1) :
      conditionalSliceAtAnchor (realBallParameters names[S]) a.1 x hx t ht ht' =
      conditionalSliceAtAnchor (realBallParameters names[S]) a.1 y hy t ht ht' := by
    subst y
    rfl
  simpa only [realBallParameters_ballParametersOfVectors] using h.trans (hh _ _ hproj hcover hb)

variable (hD : Cardinal.mk (Σ s, LiftedSubsetNames
    (CountableImaginaryFamily.universalStructure (originalBallStructure (m := μ) L hp))
    (CountableImaginaryFamily.universalAlgebraicBase (originalBallStructure (m := μ) L hp)
      (ballParametersOfVectors ({a.1} : Set (BooleanNakanoSpace μ p)))) s) < κ)
include hD

/-- Both projections fix the component, so nondividing is exactly
preservation of the probability of its defining event. -/
theorem component_nondividing_iff (b : evt) (S : Set X) (haS : a.1 ∈ S) (hS : S.Countable) :
    nd[names[S]](projectBall b.1 a) ↔ law[{a.1},b] = law[S,b] := by
  have hAB (s : BallRadius) : base s ⊆ names[S] s := fun x hx =>
    show x.1 ∈ S from (singleton_subset_iff.mpr haS : ({a.1} : Set X) ⊆ S) hx
  have hsmall := (Cardinal.mk_le_aleph0_iff.mpr
    (countable_liftedNames_ballParametersOfVectors hp S hS)).trans_lt hκ
  have haA : a.1 ∈ ClosedBanachSublattice.generated (realBallParameters base) := by
    rw [realBallParameters_ballParametersOfVectors]
    exact ClosedBanachSublattice.subset_generated _ (mem_singleton _)
  have hs : σ part[b] ≤ σ a.1 := (support_eventProjection _ _).trans_le inf_le_right
  have h₁ := (eventProjection_eq_self_iff (s[base]) part[b]).mpr
    (hs.trans (parameterSupport_singletonBallParameters a.1).ge)
  have h₂ := (eventProjection_eq_self_iff (s[names[S]]) part[b]).mpr
    (hs.trans (support_le_parameterSupport (by simpa using haS)))
  refine (paper_generatedAnchor hp hK hM hfull hsat hκ hhom hAB
    (singletonBallParameters_small hp hκ a.1) hsmall hD single(projectBall b.1 a) a.1 ha haA
    (fun _ => by change σ (eventProjection (s[base]) part[b]) ≤ _; rw [h₁]; exact hs)).trans ?_
  rw [and_iff_right (fun _ => Subtype.ext (h₂.trans h₁.symm))]
  change SupportConditionalLawAgreement (realBallParameters base) (realBallParameters names[S]) a.1
    (fun _ : Fin 1 => eventProjection (s[base]) part[b])
    (fun _ => eventProjection (s[base]) part[b]) ↔ _
  rw [h₁, realBallParameters_ballParametersOfVectors, realBallParameters_ballParametersOfVectors]
  exact component_law_iff

/-- The copy selected by the independent coordinate does not divide. Naming
its equidistributed counterpart makes that counterpart divide. -/
theorem weighted_dividing (d b e : evt) (hd : d ≠ ⊥)
    (hb : law[{a.1},b] = bernoulliMass d (1/2))
    (he : law[{a.1},e] = bernoulliMass d (1/2))
    (he' : law[{part[b],a.1},e] = bernoulliMass d (1/2)) :
    tp[base](projectBall b.1 a) = tp[base](projectBall e.1 a) ∧
    nd[names[({part[b],a.1} : Set X)]](projectBall e.1 a) ∧
    ¬ nd[names[({part[b],a.1} : Set X)]](projectBall b.1 a) := by
  have hc := fun z => component_nondividing_iff hp hK hM hfull hsat hκ hhom a ha hD z
    {part[b],a.1} (by simp) ((countable_singleton _).insert _)
  refine ⟨(component_type_iff hp hK hM hfull hsat hκ hhom a ha b e).mpr (hb.trans he.symm),
    (hc e).mpr (he.trans he'.symm), fun h => ?_⟩
  exact bernoulliMass_half_ne_indicator hd b
    (hb.symm.trans (((hc b).mp h).trans (component_probability_named (by simp))))

/-- §7. A disjoint new parameter leaves the law of v alone, but the larger
projection of v+h sees the new summand. The witness is named in a ball
large enough for the sum. -/
theorem weighted_disjoint_dividing (b e : evt) (h : X) (hne : h ≠ 0)
    (hdisj : eventProjection (σ a.1) h = 0)
    (he : law[{a.1},e] = law[{part[b],a.1},e]) :
    let S : Set X := insert h {part[b],a.1}
    SupportConditionalLawAgreement {a.1} S a.1 (fun _ : Fin 1 => part[e]) (fun _ => part[e]) ∧
    eventProjection (s[base]) (part[e] + h) = part[e] ∧
    eventProjection (s[names[S]]) (part[e] + h) = part[e] + h ∧
    ∃ (t : BallRadius) (w : ClosedBall X t), w.1 = part[e] + h ∧
      ¬ DoesNotDivideOverInExtensions (param[base]) (realizedType P (param[names[S]])
        (show (P).Assignment (fun _ : Fin 1 => t) from fun _ => w)) := by
  intro S
  have hs : σ part[e] ≤ σ a.1 := (support_eventProjection _ _).trans_le inf_le_right
  have h₁ : eventProjection (s[base]) (part[e] + h) = part[e] := by
    rw [parameterSupport_singletonBallParameters, eventProjection_add,
      (eventProjection_eq_self_iff _ _).mpr hs, hdisj, add_zero]
  have h₂ : eventProjection (s[names[S]]) (part[e] + h) = part[e] + h := by
    have hsa : σ a.1 ≤ s[names[S]] := support_le_parameterSupport (by simp [S])
    have hsh : σ h ≤ s[names[S]] := support_le_parameterSupport (by simp [S])
    rw [eventProjection_add, (eventProjection_eq_self_iff _ _).mpr (hs.trans hsa),
      (eventProjection_eq_self_iff _ _).mpr hsh]
  refine ⟨component_law_iff.mpr ?_, h₁, h₂, ?_⟩
  · unfold componentProbability at he ⊢
    simpa only [S, supportRatioAlgebra_insert_of_projection_zero _ _ _ ha le_rfl hdisj] using he
  obtain ⟨t, ht⟩ := exists_ballRadius_ge ‖part[e] + h‖
  let w : ClosedBall X t := ⟨part[e] + h, ht⟩
  refine ⟨t, w, rfl, fun hw => ?_⟩
  have hAB (s : BallRadius) : base s ⊆ names[S] s := fun x hx =>
    show x.1 ∈ S from (show ({a.1} : Set X) ⊆ S by simp [S]) hx
  have hsmall := (Cardinal.mk_le_aleph0_iff.mpr (countable_liftedNames_ballParametersOfVectors hp S
    (((countable_singleton _).insert _).insert _))).trans_lt hκ
  have haA : a.1 ∈ ClosedBanachSublattice.generated (realBallParameters base) := by
    rw [realBallParameters_ballParametersOfVectors]
    exact ClosedBanachSublattice.subset_generated _ (mem_singleton _)
  have hcrit := paper_generatedAnchor hp hK hM hfull hsat hκ hhom hAB
    (singletonBallParameters_small hp hκ a.1) hsmall hD
    (show (P).Assignment (fun _ : Fin 1 => t) from fun _ => w) a.1 ha haA
    (fun _ => by change σ (eventProjection (s[base]) (part[e] + h)) ≤ _; rw [h₁]; exact hs)
  have heq : eventProjection (s[names[S]]) (part[e] + h) = eventProjection (s[base]) (part[e] + h) :=
    congrArg Subtype.val ((hcrit.mp hw).1 0)
  rw [h₁, h₂] at heq
  exact hne (add_left_cancel (heq.trans (add_zero _).symm))

end
end NakanoLattices.BooleanNakanoSpace
