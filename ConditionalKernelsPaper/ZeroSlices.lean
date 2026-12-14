import NakanoLattices.CanonicalBases.SmallestRealBase

/-! Section 9. Zero and a nonzero vector disjoint from the parameters
have the same conditional slices and different complete types. -/
namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing ContinuousLogic ContinuousLogic.CompleteTypeSpace
  GurarijBanachLattice Nakano.ContinuousLogic Nakano.ContinuousLogic.NakanoTheory Set
open scoped ENNReal

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

universe u
variable {C : Type u} [CompleteBooleanAlgebra C]
  {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}
  {L : LanguageParameters} (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)

local notation "X" => BooleanNakanoSpace μ p
local notation "M" => originalBallStructure (m := μ) L hp
local notation "P" => (M).toPrestructure
local notation "names[" A "]" => ballParametersOfVectors A
local notation "param[" A "]" => liftedSubsetParameter M names[A]
local notation "one[" r "," x "]" => (P).singletonAssignment (r : BallRadius) x
local notation "tp[" A "," r "," x "]" => realizedType P param[A] one[r,x]
local notation "slices[" A "," r "," x "]" => fullTermSlice hp names[A] one[r,x]

/-- The unary norm predicate is normalized by the common ball radius. -/
private theorem norm_eq_of_unary_type (A : Set X) {r : BallRadius} {x y : ClosedBall X r}
    (h : ParameterizedTuplesHaveSameType P P param[A] param[A] one[r,x] one[r,y]) :
    ‖x.1‖ = ‖y.1‖ := by
  have he := h.formulaValue_eq ⟨1, Context.singleton r, fun i => .variable (.ofIndex i),
    .predicate (.norm r) (fun _ => .variable (.ofIndex 0))⟩
  have hn : ‖x.1‖ / (r : ℕ) = ‖y.1‖ / (r : ℕ) := congrArg Subtype.val he
  exact (div_left_inj' (by exact_mod_cast r.pos.ne' : ((r : ℕ) : ℝ) ≠ 0)).mp hn

/-- The full family agrees term by term, and both identity slices vanish
at every real level. The norm separates the types even over the empty set. -/
theorem zero_and_disjoint_slices (A : Set X) {r : BallRadius} (x : ClosedBall X r)
    (hx : x.1 ≠ 0) (hd : x.1 ∈ latticeDisjointComplement A) :
    tp[A,r,ballZero r] ≠ tp[A,r,x] ∧
    slices[A,r,ballZero r] = slices[A,r,x] ∧
    ∀ (t : ℝ) (ht : 0 < t) (ht' : t < 1),
      conditionalSlice A 0 t ht ht' = 0 ∧ conditionalSlice A x.1 t ht ht' = 0 := by
  rw [disjointComplement_eq_eventBand, mem_eventBand_iff, le_compl_iff_disjoint_left] at hd
  have hz : eventProjection (parameterSupport A) x.1 = 0 :=
    eventProjection_eq_zero_iff.mpr (disjoint_iff.mp hd)
  refine ⟨?_, ?_, fun t ht ht' => ⟨conditionalSlice_zero_projection A 0
    (eventProjection_zero _) t ht ht', conditionalSlice_zero_projection A _ hz t ht ht'⟩⟩
  · intro he
    have hn := norm_eq_of_unary_type hp A (x := ballZero r) (y := x)
      (realizedCompleteTypeProfile_eq_iff.mp (congrArg Subtype.val he))
    exact hx (norm_eq_zero.mp (hn.symm.trans (norm_zero : ‖(0 : X)‖ = 0)))
  · funext i
    have h : eventProjection (parameterSupport (realBallParameters names[A])) x.1 = 0 := by
      rwa [realBallParameters_ballParametersOfVectors]
    exact (fullTermSlice_eq_zero_of_zero_projection hp (A := names[A]) one[r,ballZero r]
      (fun _ => eventProjection_zero _) i).trans
        (fullTermSlice_eq_zero_of_zero_projection hp (A := names[A]) one[r,x] (fun _ => h) i).symm

variable {K : CompactNakanoRange}
  (hM : (atomlessCompactRangeTheory L K).Models (originalBallStructure (m := μ) L hp).toPrestructure)

include hM in
/-- Section 9, lines 415–416. Equal projected tuples give equal term
projections. The same generated anchor computes each of the two slices. -/
theorem term_slices_of_same_projection (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    (hfull : (booleanScalarEvaluation (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)
      p.scalar).value K.values K.compact.measurableSet = ⊤)
    {κ : Cardinal.{u}} (hsat : IsSaturated P κ) (hκ : Cardinal.aleph0 < κ)
    (hhom : IsStronglyHomogeneous M κ) (A : ∀ r, Set (ClosedBall X r))
    (hA : Cardinal.mk (Σ r, LiftedSubsetNames M A r) < κ)
    {n : ℕ} {Γ : Context (nakanoSignature L) n} (v w : (P).Assignment Γ)
    (he : ∀ i, projectBall (parameterSupport (realBallParameters A)) (v i) =
      projectBall (parameterSupport (realBallParameters A)) (w i)) :
    fullTermSlice hp A v = fullTermSlice hp A w := by
  funext ⟨⟨r, τ⟩, t⟩
  let S := realBallParameters A
  let f := (τ.realize P v).1
  let g := (τ.realize P w).1
  have h : eventProjection (parameterSupport S) f = eventProjection (parameterSupport S) g := by
    rw [eventProjection_realize hp τ, eventProjection_realize hp τ, funext he]
  obtain ⟨a, ha, ha₀, hc, _, hf⟩ := conditionalSlice_exists_generatedAnchor S f t.1 t.2.1 t.2.2
  have hd := generated_realBallParameters_subset_realDefinableClosure hsat hhom hκ.le A hA ha
  have hg := conditionalSlice_eq_at_definableAnchor hp A hK hM hfull hsat hhom hκ hA
    a g ha₀ hd (h ▸ hc) t.1 t.2.1 t.2.2
  refine hf.trans (Eq.trans ?_ hg.symm)
  congr 1

include hM in
/-- A pinning test with error less than one rules out the zero vector. -/
private theorem exists_nonzero_in_unit_ball : ∃ x : ClosedBall X 1, x.1 ≠ 0 := by
  obtain ⟨q, hq⟩ := K.nonempty
  obtain ⟨a, ha⟩ := exists_rat_lt q
  obtain ⟨b, hb⟩ := exists_rat_gt q
  let w : PinningInterval K.enclosingInterval :=
    ⟨a, b, by exact_mod_cast ha.trans hb, ⟨q, (K.subset_enclosingInterval hq).1,
      (K.subset_enclosingInterval hq).2, ha, hb⟩⟩
  have hwin : (compactWindowTheory L K).Models P :=
    fun φ hφ => hM φ (Or.inl (Or.inr hφ))
  obtain ⟨N, tests, _, _⟩ := Axioms2.exists_reciprocalWindowTests 0
  have hw := (models_compactWindowTheory_iff L K P).mp hwin w ⟨q, hq, ha, hb⟩ N 1 tests
  obtain ⟨v, hv⟩ := (pinningCondition_satisfiedBy_iff L w tests P).mp hw 1 zero_lt_one
  have hpos : 0 ≤ rawPinningWindowValue L w tests P v := by
    rw [← pinningWindowFormula_scaledValue]
    exact mul_nonneg (pinningWindowBound_pos L w tests).le
      ((pinningWindowFormula L w tests).realize P v).2.1
  refine ⟨v 0, fun hz => ?_⟩
  unfold rawPinningTargetValue at hv
  rw [originalBallStructure_rawNormValue, originalBallStructure_rawNormValue, hz,
    norm_zero, zero_sub, abs_neg, abs_one] at hv
  exact (not_lt_of_ge ((le_add_of_nonneg_left (norm_nonneg _)).trans
    (le_add_of_nonneg_right hpos))) hv

include hM in
/-- Apply the zero-projection case of the extension theorem from the empty
set to A. It preserves the nonzero norm and gives a disjoint witness. -/
theorem exists_disjoint_same_slices (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    {κ : Cardinal.{u}} (hsat : IsSaturated P κ) (hκ : Cardinal.aleph0 < κ)
    (hhom : IsStronglyHomogeneous M κ) (A : Set X)
    (hA : Cardinal.mk (Σ r, LiftedSubsetNames M names[A] r) < κ) :
    ∃ x : ClosedBall X 1, x.1 ≠ 0 ∧ x.1 ∈ latticeDisjointComplement A ∧
      tp[A,1,ballZero 1] ≠ tp[A,1,x] ∧ slices[A,1,ballZero 1] = slices[A,1,x] := by
  obtain ⟨y, hy⟩ := exists_nonzero_in_unit_ball hp hM
  let E := names[(∅ : Set X)]
  have hE : Cardinal.mk (Σ r, LiftedSubsetNames M E r) < κ :=
    (Cardinal.mk_le_aleph0_iff.mpr
      (countable_liftedNames_ballParametersOfVectors hp ∅ countable_empty)).trans_lt hκ
  have hz (z : X) : eventProjection (parameterSupport (realBallParameters E)) z = 0 := by
    have hs : parameterSupport (∅ : Set X) = (⊥ : C) := iSup_eq_bot.mpr (fun x => x.2.elim)
    rw [show realBallParameters E = ∅ from realBallParameters_ballParametersOfVectors _, hs]
    exact eventProjection_eq_zero_iff.mpr (bot_inf_eq _)
  obtain ⟨v, ht, hv, _⟩ := exists_unique_bandExtension_of_zero_projection hp hK hM hsat hκ hhom
    E names[A] hE hA (fun _ _ h => h.elim) one[1,y] (fun _ => hz _)
  let x : ClosedBall X 1 := v 0
  have hvx : v = one[1,x] := by
    funext i
    fin_cases i
    rfl
  rw [hvx] at ht
  have hx : x.1 ≠ 0 := by
    have he := norm_eq_of_unary_type hp ∅ (x := y) (y := x) ht
    exact fun h => hy (norm_eq_zero.mp (he.trans (by rw [h, norm_zero])))
  have hd : x.1 ∈ latticeDisjointComplement A := by
    have h : eventProjection (parameterSupport (realBallParameters names[A])) x.1 = 0 :=
      (congrArg Subtype.val (hv 0)).trans (hz _)
    rw [realBallParameters_ballParametersOfVectors] at h
    rw [disjointComplement_eq_eventBand, mem_eventBand_iff, le_compl_iff_disjoint_left]
    exact disjoint_iff.mpr (eventProjection_eq_zero_iff.mp h)
  have h := zero_and_disjoint_slices hp A x hx hd
  exact ⟨x, hx, hd, h.1, h.2.1⟩

end
end NakanoLattices.BooleanNakanoSpace
