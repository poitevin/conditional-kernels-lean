import ConditionalKernelsPaper.Thresholds
import ConditionalKernelsPaper.Bernoulli
import NakanoLattices.Conditioning.ConditionalEventAgreement
import NakanoLattices.CanonicalBases.ActiveExponentBases

/-! The Bernoulli calculations of §§5, 6 and 9 on the weighted support. -/

namespace NakanoLattices
open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1400000

universe u
variable {C : Type u} [CompleteBooleanAlgebra C]
local notation "j" => fun f : ℕ → _ => ⨆ n, f n
local notation "lub" => fun _ => isLUB_iSup
local notation "χ" => booleanScalarIndicator j lub
local notation "constS" => booleanScalarConst j lub

/-- Conditional mass r on the exponent event d and zero elsewhere. -/
def bernoulliMass (d : C) (r : ℝ) := booleanScalarMul j lub (χ d) (constS r)

theorem bernoulliMass_cut (d : C) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    (booleanScalarReal j lub (bernoulliMass d r)).cut t =
      if t < 0 then ⊤ else if t < r then d else ⊥ := by
  let β := booleanScalarEvaluation j lub (χ d)
  have hd : β.value (Ioi 0) measurableSet_Ioi = d := by
    simpa [β] using booleanScalarEvaluation_cut j lub (χ d) 0
  have he : χ d = (coordinateScalar β lub ((Ioi 0).indicator (fun _ => (1 : ℝ)))
        (measurable_const.indicator measurableSet_Ioi)).toRational :=
    hd ▸ booleanScalarIndicator_coordinate β _ measurableSet_Ioi
  unfold bernoulliMass
  rw [he, booleanScalarConst_coordinate j lub β, booleanScalarMul_coordinate,
    booleanScalarReal_coordinate]
  let F := fun x : ℝ => (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)) x * r
  have hF : Measurable F := (measurable_const.indicator measurableSet_Ioi).mul_const r
  change β.value (F ⁻¹' Ioi t) (hF measurableSet_Ioi) = _
  split_ifs with h ht
  · have hset : F ⁻¹' Ioi t = univ := by
      ext x
      by_cases hx : 0 < x <;> simp [F, indicator, hx, h, h.trans_le hr]
    rw [← β.map_univ]; congr 1
  · have hset : F ⁻¹' Ioi t = Ioi 0 := by
      ext x
      by_cases hx : 0 < x <;> simp [F, indicator, hx, h, ht]
    exact (show β.value (F ⁻¹' Ioi t) (hF measurableSet_Ioi) = β.value (Ioi 0) measurableSet_Ioi
      by congr 1).trans hd
  · have hset : F ⁻¹' Ioi t = ∅ := by
      ext x
      by_cases hx : 0 < x <;> simp [F, indicator, hx, h, ht]
    rw [← β.map_empty]; congr 1

theorem bernoulliMass_injective {d : C} (hd : d ≠ ⊥) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (h : bernoulliMass d r = bernoulliMass d s) : r = s := by
  have he (t : ℝ) := congrArg (fun f => (booleanScalarReal j lub f).cut t) h
  rcases lt_trichotomy r s with hlt | heq | hgt
  · have hx := he r
    dsimp only at hx
    rw [bernoulliMass_cut d hr, bernoulliMass_cut d hs] at hx
    simp [hr.not_gt, hlt, hd.symm] at hx
  · exact heq
  · have hx := he s
    dsimp only at hx
    rw [bernoulliMass_cut d hr, bernoulliMass_cut d hs] at hx
    simp [hs.not_gt, hgt, hd] at hx

theorem bernoulliMass_half_ne_indicator {d : C} (hd : d ≠ ⊥) (b : C) :
    bernoulliMass d (1/2) ≠ χ b := by
  intro h
  have he (q : ℚ) := congrArg (fun f => (booleanScalarReal j lub f).cut (q : ℝ)) h
  have h₀ := he 0
  have h₁ := he (1/2)
  dsimp only at h₀ h₁
  rw [bernoulliMass_cut d (by norm_num), booleanScalarReal_rat] at h₀ h₁
  norm_num at h₀ h₁
  exact hd (h₀.trans h₁.symm)

variable {ν : BooleanSigmaMeasureData C j} {hν : ν.mass ⊤ ≠ ∞}
  {H G : BooleanSubalgebra C} {hH : IsCountableSupClosed j H} {hG : IsCountableSupClosed j G}

/-- Equality at one determines the complementary mass, even over different algebras. -/
private theorem prob_compl_eq {b e : C}
    (he : booleanEventProbability ν hν H hH b = booleanEventProbability ν hν G hG e) :
    booleanEventProbability ν hν H hH bᶜ = booleanEventProbability ν hν G hG eᶜ := by
  apply IntrinsicRationalScalar.ext
  intro q
  have hc := (booleanEventProbability_compl_comparison ν hν H hH bᶜ q).symm
  have hc' := (booleanEventProbability_compl_comparison ν hν G hG eᶜ q).symm
  rw [compl_compl, he] at hc
  rw [compl_compl] at hc'
  have h := hc.trans hc'.symm
  rw [booleanScalarLEEvent_realConst, booleanScalarLEEvent_realConst] at h
  apply_fun compl at h
  rw [← SigmaBooleanEvaluation.map_compl, ← SigmaBooleanEvaluation.map_compl] at h
  simpa only [compl_Iic, booleanScalarEvaluation_cut] using h

namespace BooleanNakanoSpace
open ConditionalKernelsNondividing ContinuousLogic GurarijBanachLattice Nakano.ContinuousLogic
variable {μ : BooleanSigmaMeasureData C j} {p : BooleanNakanoExponent (C := C) j lub}
local notation "X" => BooleanNakanoSpace μ p
local notation "σ" => fun x : X => booleanScalarSupport j lub x.scalar
local instance weightedIdeal (s : C) : CompleteBooleanAlgebra (Iic s) :=
  principalIdealCompleteBooleanAlgebra s

/-- Conditional probability of a component of a over the indicated vectors. -/
def componentProbability (A : Set X) (a : X) (b : Iic (σ a)) :=
  booleanEventProbability (conditionalScaleSupportMeasure a) (conditionalScaleSupportMeasure_finite a)
    (supportRatioAlgebra A a) (supportRatioAlgebra_countablyClosed A a) b

variable {a : BooleanNakanoSpace μ p} {A B : Set (BooleanNakanoSpace μ p)}
  {b e d : Iic (booleanScalarSupport (fun f : ℕ → C => ⨆ n, f n) lub a.scalar)}
local notation "part[" b "]" => eventProjection (b).1 a

theorem component_law_iff :
    SupportConditionalLawAgreement A B a (fun _ : Fin 1 => part[b]) (fun _ => part[e]) ↔
      componentProbability A a b = componentProbability B a e := by
  constructor
  · intro h
    let D := (Function.eval (0 : Fin 1) : (Fin 1 → ℝ) → ℝ) ⁻¹' Ioi 0
    have hD : MeasurableSet D := measurable_pi_apply 0 measurableSet_Ioi
    have ht (S : Set X) (w : Iic (σ a)) :
        supportConditionalLawIndicator S a (fun _ : Fin 1 => part[w]) D hD =
          componentProbability S a w := by
      unfold supportConditionalLawIndicator componentProbability
      rw [← booleanEventProbability_eq_conditionalLawIndicator]
      congr 1
      simpa [D, supportRatio_anchorComponent] using intrinsicJointBorel_coordinateCut j lub
        (fun _ : Fin 1 => supportRatio a part[w]) 0 0
    exact (ht A b).symm.trans ((h.indicator hD).symm.trans (ht B e))
  · intro h F hF M hM
    unfold supportConditionalLaw
    simp only [supportRatio_anchorComponent, paper_indicator_law]
    unfold componentProbability at h
    rw [h, prob_compl_eq h]

theorem component_probability_named (hb : part[b] ∈ B) :
    componentProbability B a b = χ b := by
  apply booleanEventProbability_fix
  have h : (supportRatio a part[b]).cut 0 ∈ supportRatioAlgebra B a :=
    subset_booleanSigmaClosure (Or.inr ⟨_, hb, 0, rfl⟩)
  simpa [supportRatio_anchorComponent] using h

/-- Threshold tests of every exponent event give the weighted law on d. -/
theorem component_probability_on_region {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hd : d ∈ supportRatioAlgebra A a)
    (hb : ∀ z ∈ supportRatioAlgebra A a, (conditionalScaleSupportMeasure a).mass (z ⊓ b) =
      ENNReal.ofReal r * (conditionalScaleSupportMeasure a).mass z) :
    componentProbability A a (d ⊓ b) = bernoulliMass d r := by
  unfold componentProbability bernoulliMass
  rw [booleanEventProbability_inf_of_mem _ _ _ _ d b hd, paper_constant_probability _ _ _ _ b hr hr' hb]

/-- The lower slice at 3/4 picks out exactly the exponent component. -/
theorem component_slice_three_quarters (h : componentProbability A a b = bernoulliMass d (1/2)) :
    conditionalSliceAtAnchor A a part[b] ((support_eventProjection _ _).trans_le inf_le_right)
      (3/4) (by norm_num) (by norm_num) = part[d] := by
  have hs := conditionalSliceAtAnchor_support_le A a part[b]
    ((support_eventProjection _ _).trans_le inf_le_right) (3/4) (by norm_num) (by norm_num)
  rw [← (eventProjection_eq_self_iff _ _).mpr hs,
    ← (eventProjection_eq_self_iff (σ a) part[d]).mpr
      ((support_eventProjection _ _).trans_le inf_le_right)]
  apply principalProjection_eq_of_supportRatio_eq
  rw [conditionalSliceAtAnchor_ratio, supportRatio_anchorComponent, supportRatio_anchorComponent,
    booleanConditionalLowerQuantile_indicator]
  unfold componentProbability at h
  rw [h, bernoulliMass_cut d (by norm_num)]
  norm_num

/-- Every lower slice of a named component is the component itself. -/
theorem component_slice_named_at (hb : part[b] ∈ B) (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    conditionalSliceAtAnchor B a part[b] ((support_eventProjection _ _).trans_le inf_le_right)
      t ht ht' = part[b] := by
  have hs := conditionalSliceAtAnchor_support_le B a part[b]
    ((support_eventProjection _ _).trans_le inf_le_right) t ht ht'
  refine ((eventProjection_eq_self_iff _ _).mpr hs).symm.trans
    ((principalProjection_eq_of_supportRatio_eq a _ part[b] ?_).trans
      ((eventProjection_eq_self_iff _ _).mpr ((support_eventProjection _ _).trans_le inf_le_right)))
  rw [conditionalSliceAtAnchor_ratio, supportRatio_anchorComponent,
    booleanConditionalLowerQuantile_indicator]
  have h := component_probability_named (b := b) hb
  unfold componentProbability at h
  rw [h]
  have hc : (booleanScalarReal j lub (χ b)).cut (1-t) = b := by
    apply le_antisymm
    · have hle := (booleanScalarReal j lub (χ b)).antitone_cut
        (show ((0:ℚ):ℝ) ≤ 1-t by push_cast; linarith)
      simpa only [booleanScalarReal_rat, booleanScalarIndicator_cut, lt_self_iff_false,
        zero_lt_one, if_false, if_true] using hle
    · obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show 1-t < 1 by linarith)
      have hle := (booleanScalarReal j lub (χ b)).antitone_cut hq.le
      have hq₀ : 0 < q := Rat.cast_pos.mp (by linarith : (0:ℝ) < q)
      have hq₁ : q < 1 := by exact_mod_cast hq'
      rw [booleanScalarReal_rat, booleanScalarIndicator_cut, if_neg hq₀.not_gt, if_pos hq₁] at hle
      exact hle
  rw [hc]

theorem component_slice_named (hb : part[b] ∈ B) :
    conditionalSliceAtAnchor B a part[b] ((support_eventProjection _ _).trans_le inf_le_right)
      (3/4) (by norm_num) (by norm_num) = part[b] :=
  component_slice_named_at hb _ _ _

/-- The least exponent event containing the component is d whenever the
conditional probability is strictly positive there and zero elsewhere. -/
theorem component_active_event {r : ℝ} (hr : 0 < r)
    (h : componentProbability {a} a b = bernoulliMass d r) :
    singletonActiveExponentEvent a (fun _ : Fin 1 => part[b]) = d := by
  have hleast := singletonActiveExponentEvent_isLeast a (fun _ : Fin 1 => part[b])
  have hb : σ part[b] = b.1 :=
    (support_eventProjection b.1 a).trans (inf_eq_left.mpr b.2)
  have hp := (eventProjection_eq_self_iff (σ a) part[b]).mpr (hb.le.trans b.2)
  have hpr : IsLeast {z | z ∈ supportRatioAlgebra {a} a ∧ b ≤ z}
      ((componentProbability {a} a b).cut 0) :=
    booleanEventProbability_support_isLeast _ _ _ _ b
  have hc : (componentProbability {a} a b).cut 0 = d := by
    rw [h, ← booleanScalarReal_rat j lub _ 0, bernoulliMass_cut d hr.le]
    simp [hr]
  rw [hc] at hpr
  dsimp only at hb
  apply hleast.unique
  exact ⟨⟨hpr.1.1, fun i => by dsimp only; rw [hp, hb]; exact hpr.1.2⟩,
    fun z hz => hpr.2 ⟨hz.1, by
      have hz' := hz.2 0
      dsimp only at hz'
      rw [hp, hb] at hz'
      exact hz'⟩⟩

end BooleanNakanoSpace
end
end NakanoLattices
