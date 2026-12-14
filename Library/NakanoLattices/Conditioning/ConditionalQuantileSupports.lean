import NakanoLattices.Conditioning.ConditionalEventSupport

/-! The join of the supports of rational conditional quantiles. -/

namespace NakanoLattices

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joinSeq" => fun a : ℕ → C => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤
local notation "unary" => booleanScalarEvaluation joinSeq joinLUB
local notation "constS" => booleanScalarConst joinSeq joinLUB
local notation "realS" => booleanScalarReal joinSeq joinLUB
local notation "suppS" => booleanScalarSupport joinSeq joinLUB
local notation "negativeCut" => fun f => booleanStrictLowerCut f 0
local notation "Levels" => {t : ℚ // 0 < (t : ℝ) ∧ (t : ℝ) < 1}

variable (μ : BooleanSigmaMeasureData C (fun a : ℕ → C => ⨆ n, a n))
  (hμ : μ.mass ⊤ ≠ ∞) (H : BooleanSubalgebra C)
  (hH : IsCountableSupClosed (fun a : ℕ → C => ⨆ n, a n) H)

local notation "PrH" => booleanEventProbability μ hμ H hH
local notation "Q" => booleanConditionalLowerQuantile μ hμ H hH
local notation "D" => booleanConditionalCDF μ hμ H hH
include μ hμ H hH in
private abbrev rationalQuantile (Z : Scalar) (t : Levels) : Scalar := Q Z (t.1 : ℝ) t.2.1 t.2.2

local notation "quantile" => rationalQuantile μ hμ H hH

private theorem realCut_zero (f : Scalar) : (realS f).cut 0 = f.cut 0 := by
  simpa only [Rat.cast_zero] using booleanScalarReal_rat joinSeq joinLUB f 0

private theorem strictLowerCut_one_eq_iSup (f : Scalar) :
    booleanStrictLowerCut f 1 = ⨆ t : Levels, booleanStrictLowerCut f (t.1 : ℝ) := by
  let A (t : Levels) := Iio (t.1 : ℝ)
  have hA (t : Levels) : MeasurableSet (A t) := measurableSet_Iio
  letI : Nonempty Levels := ⟨⟨1 / 2, by norm_num⟩⟩
  have hset : (⋃ t : Levels, A t) = Iio 1 := by
    ext x
    simp only [mem_iUnion, A, mem_Iio]
    constructor
    · rintro ⟨t, ht⟩
      exact ht.trans t.2.2
    · intro hx
      obtain ⟨t, hxt, ht⟩ := exists_rat_btwn (max_lt hx zero_lt_one)
      exact ⟨⟨t, (le_max_right _ _).trans_lt hxt, ht⟩, (le_max_left _ _).trans_lt hxt⟩
  simp only [booleanStrictLowerCut_value]
  rw [← (coordinate_isLUB_iUnion (unary f) joinLUB A hA).unique isLUB_iSup]
  congr 1
  exact hset.symm

/-- On the original algebra, comparing a complementary conditional
probability with a lower threshold reverses the comparison. -/
theorem booleanEventProbability_compl_comparison (a : C) (s : ℝ) :
    booleanScalarLEEvent (constS (1 - s)) (PrH aᶜ) =
      booleanScalarLEEvent (PrH a) (constS s) := by
  let z : Fin 2 → Scalar := ![PrH a, PrH aᶜ]
  let β := intrinsicJointBorel joinSeq joinLUB z
  let F : (Fin 2 → ℝ) → ℝ := Function.eval 0
  let G : (Fin 2 → ℝ) → ℝ := Function.eval 1
  have hF : Measurable F := measurable_pi_apply 0
  have hG : Measurable G := measurable_pi_apply 1
  have eF : (coordinateScalar β joinLUB F hF).toRational = PrH a := jointCoordinate_eq z 0
  have eG : (coordinateScalar β joinLUB G hG).toRational = PrH aᶜ := jointCoordinate_eq z 1
  let R (x : Fin 2 → ℝ) := F x + G x
  have hR : Measurable R := hF.add hG
  have eR : (coordinateScalar β joinLUB R hR).toRational = constS 1 := by
    have h := booleanScalarAdd_coordinate joinSeq joinLUB β F G hF hG
    change booleanScalarAdd joinSeq joinLUB (coordinateScalar β joinLUB F hF).toRational
      (coordinateScalar β joinLUB G hG).toRational = (coordinateScalar β joinLUB R hR).toRational at h
    rw [eF, eG, booleanEventProbability_add_compl] at h
    exact h.symm
  have eOne : (coordinateScalar β joinLUB (fun _ => (1 : ℝ)) measurable_const).toRational = constS 1 :=
    (booleanScalarConst_coordinate joinSeq joinLUB β 1).symm
  let B := {x | R x ≤ 1}
  let E := {x | 1 ≤ R x}
  have hB : MeasurableSet B := measurableSet_le hR measurable_const
  have hE : MeasurableSet E := measurableSet_le measurable_const hR
  have hfullB : β.value B hB = ⊤ := by
    have h := booleanScalarLEEvent_coordinate β R (fun _ => 1) hR measurable_const
    refine h.symm.trans ?_
    change booleanScalarLEEvent (coordinateScalar β joinLUB R hR).toRational
      (coordinateScalar β joinLUB (fun _ => (1 : ℝ)) measurable_const).toRational = ⊤
    rw [eR, eOne]
    exact (booleanScalarLEEvent_iff _ _).2 le_rfl
  have hfullE : β.value E hE = ⊤ := by
    have h := booleanScalarLEEvent_coordinate β (fun _ => 1) R measurable_const hR
    refine h.symm.trans ?_
    change booleanScalarLEEvent (coordinateScalar β joinLUB (fun _ => (1 : ℝ)) measurable_const).toRational
      (coordinateScalar β joinLUB R hR).toRational = ⊤
    rw [eR, eOne]
    exact (booleanScalarLEEvent_iff _ _).2 le_rfl
  have hfull : β.value (B ∩ E) (hB.inter hE) = ⊤ := by
    rw [β.map_inter joinLUB B E hB hE, hfullB, hfullE, inf_idem]
  rw [← eG, ← eF, booleanScalarConst_coordinate joinSeq joinLUB β (1 - s),
    booleanScalarConst_coordinate joinSeq joinLUB β s, booleanScalarLEEvent_coordinate,
    booleanScalarLEEvent_coordinate]
  let A := {x | 1 - s ≤ G x}
  let J := {x | F x ≤ s}
  have hA : MeasurableSet A := measurableSet_le measurable_const hG
  have hJ : MeasurableSet J := measurableSet_le hF measurable_const
  change β.value A hA = β.value J hJ
  have heq : A ∩ (B ∩ E) = J ∩ (B ∩ E) := by
    ext x
    simp only [mem_inter_iff, A, J, B, E, mem_setOf_eq]
    exact and_congr_left fun ⟨hx, hy⟩ => by
      change F x + G x ≤ 1 at hx
      change 1 ≤ F x + G x at hy
      constructor <;> intro h <;> linarith
  have hv : β.value (A ∩ (B ∩ E)) (hA.inter (hB.inter hE)) =
      β.value (J ∩ (B ∩ E)) (hJ.inter (hB.inter hE)) := by congr 1
  rwa [β.map_inter joinLUB A _ hA (hB.inter hE), β.map_inter joinLUB J _ hJ (hB.inter hE),
    hfull, inf_top_eq, inf_top_eq] at hv

private theorem conditionalProbability_compl_lt_one (a : C) :
    booleanStrictLowerCut (PrH aᶜ) 1 = (PrH a).cut 0 := by
  have h := congrArg compl (booleanEventProbability_compl_comparison μ hμ H hH a 0)
  rw [sub_zero, booleanScalarLEEvent_constReal, compl_compl, booleanScalarLEEvent_realConst] at h
  have he := (unary (PrH a)).map_compl (Iic (0 : ℝ)) measurableSet_Iic
  have hcut : (unary (PrH a)).value (Ioi (0 : ℝ)) measurableSet_Ioi = (PrH a).cut 0 := by
    simpa only [Rat.cast_zero] using booleanScalarEvaluation_cut joinSeq joinLUB (PrH a) 0
  exact h.trans ((by simpa only [compl_Iic] using he.symm : _ = _).trans hcut)

/-- At a rational threshold the closed CDF event is the complement of the
strict rational cut. -/
theorem booleanConditionalCDF_eq_closedCut (Z : Scalar) (r : ℚ) :
    D Z (r : ℝ) = PrH (Z.cut r)ᶜ := by
  unfold booleanConditionalCDF
  congr 1
  simpa only [compl_Ioi, booleanScalarEvaluation_cut] using
    (unary Z).map_compl (Ioi (r : ℝ)) measurableSet_Ioi

/-- The join of the strictly positive quantile events is the positive
conditional probability of the original positive event. -/
theorem booleanConditionalLowerQuantile_iSup_positive (Z : Scalar) :
    (⨆ t : Levels, (quantile Z t).cut 0) = (PrH (Z.cut 0)).cut 0 := by
  simp only [rationalQuantile, booleanConditionalLowerQuantile_cut]
  rw [← strictLowerCut_one_eq_iSup, booleanConditionalCDF_eq_closedCut, conditionalProbability_compl_lt_one]

private def leftOfZero (n : ℕ) : ℚ := -(1 / ((n : ℚ) + 1))

private theorem leftOfZero_cast (n : ℕ) : (leftOfZero n : ℝ) = -(1 / ((n : ℝ) + 1)) := by
  simp [leftOfZero]

private theorem leftOfZero_mono : Monotone leftOfZero := by
  intro i j hij
  apply Rat.cast_le (K := ℝ).mp
  rw [leftOfZero_cast, leftOfZero_cast]
  exact neg_le_neg (one_div_le_one_div_of_le (by positivity)
    (add_le_add (show (i : ℝ) ≤ j by exact_mod_cast hij) le_rfl))

private theorem negativeCut_eq_iSup (f : Scalar) :
    negativeCut f = ⨆ n : ℕ, (f.cut (leftOfZero n))ᶜ := by
  let A (n : ℕ) := Iic (leftOfZero n : ℝ)
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_Iic
  have hset : (⋃ n, A n) = Iio 0 := by
    ext x
    simp only [mem_iUnion, A, mem_Iic, mem_Iio, leftOfZero_cast]
    constructor
    · rintro ⟨n, hn⟩
      exact hn.trans_lt (neg_neg_of_pos (by positivity))
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.mpr hx)
      exact ⟨n, by linarith⟩
  have he (n : ℕ) : (unary f).value (A n) (hA n) = (f.cut (leftOfZero n))ᶜ := by
    simpa only [A, compl_Ioi, booleanScalarEvaluation_cut] using
      (unary f).map_compl (Ioi (leftOfZero n : ℝ)) measurableSet_Ioi
  change booleanStrictLowerCut f 0 = _
  rw [booleanStrictLowerCut_value, ← funext he,
    ← (coordinate_isLUB_iUnion (unary f) joinLUB A hA).unique isLUB_iSup]
  congr 1
  exact hset.symm

/-- The join of the strictly negative quantile events is the positive
conditional probability of the original negative event. -/
theorem booleanConditionalLowerQuantile_iSup_negative (Z : Scalar) :
    (⨆ t : Levels, negativeCut (quantile Z t)) = (PrH (negativeCut Z)).cut 0 := by
  let a (n : ℕ) := (Z.cut (leftOfZero n))ᶜ
  have ha : Monotone a := fun _ _ hij => compl_le_compl (Z.antitone_cut (leftOfZero_mono hij))
  have hPr := booleanEventProbability_isLUB μ hμ H hH a ha
  have hjoin : (⨆ n, a n) = negativeCut Z := (negativeCut_eq_iSup Z).symm
  rw [hjoin] at hPr
  calc
    _ = ⨆ t : Levels, ⨆ n : ℕ, ((quantile Z t).cut (leftOfZero n))ᶜ :=
      congrArg iSup (funext fun _ => negativeCut_eq_iSup _)
    _ = ⨆ n : ℕ, ⨆ t : Levels, ((quantile Z t).cut (leftOfZero n))ᶜ := iSup_comm
    _ = ⨆ n : ℕ, (realS (D Z (leftOfZero n : ℝ))).cut 0 := by
      apply congrArg iSup
      funext n
      exact (booleanConditionalCDF_realCut_eq_iSup_quantileCuts μ hμ H hH Z (leftOfZero n)
        0 le_rfl zero_lt_one).symm
    _ = _ := by
      simp only [booleanConditionalCDF_eq_closedCut]
      have he := booleanScalar_isLUB_realCut joinSeq joinLUB (fun n => PrH (a n)) hPr 0
      simpa only [realCut_zero, a] using he.symm

private theorem support_eq_sup_signs (f : Scalar) : suppS f = f.cut 0 ⊔ negativeCut f := by
  rw [booleanScalarSupport_eq_abs_cut_zero, booleanScalarAbs_cut_eq_sup]
  simp only [booleanStrictLowerCut, neg_zero, realCut_zero]

private theorem conditionalProbability_support_sup (a b : C) :
    (PrH (a ⊔ b)).cut 0 = (PrH a).cut 0 ⊔ (PrH b).cut 0 := by
  simpa only [iSup_bool_eq, Bool.cond_true, Bool.cond_false] using
    booleanEventProbability_support_iSup μ hμ H hH (fun i : Bool => cond i a b)

/-- The scalar case of Lemma 6.10. -/
theorem booleanConditionalLowerQuantile_iSup_support (Z : Scalar) :
    (⨆ t : Levels, suppS (quantile Z t)) = (PrH (suppS Z)).cut 0 := by
  conv_lhs => simp only [support_eq_sup_signs, iSup_sup_eq]
  rw [booleanConditionalLowerQuantile_iSup_positive, booleanConditionalLowerQuantile_iSup_negative,
    support_eq_sup_signs, conditionalProbability_support_sup]

/-- Lemma 6.10, including the empty tuple. The join of the quantile supports
equals the positive cut of the conditional probability of the tuple's
support and is its least cover in the original conditioning algebra. -/
theorem booleanConditionalLowerQuantile_tuple_support {ι : Type*} [Countable ι] (Z : ι → Scalar) :
    let E := ⨆ i, suppS (Z i)
    let S := ⨆ i, ⨆ t : Levels, suppS (quantile (Z i) t)
    S = (PrH E).cut 0 ∧ IsLeast {d | d ∈ H ∧ E ≤ d} S := by
  dsimp only
  have h : (⨆ i, ⨆ t : Levels, suppS (quantile (Z i) t)) = (PrH (⨆ i, suppS (Z i))).cut 0 := by
    rw [booleanEventProbability_support_iSup]
    exact congrArg iSup (funext fun i => booleanConditionalLowerQuantile_iSup_support μ hμ H hH (Z i))
  exact ⟨h, h.symm ▸ booleanEventProbability_support_isLeast μ hμ H hH _⟩

end
end NakanoLattices
