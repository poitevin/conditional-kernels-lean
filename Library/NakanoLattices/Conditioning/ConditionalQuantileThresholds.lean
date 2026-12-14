import NakanoLattices.Conditioning.ConditionalLowerQuantiles
import NakanoLattices.Conditioning.ConditionalProbabilityLocality
import Mathlib.MeasureTheory.Function.Floor

/-! Conditional quantile tests at conditioning-measurable thresholds. -/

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

/-- The original Boolean event that one scalar is at most another. -/
def booleanScalarLEEvent (f g : Scalar) : C :=
  (⨆ r : ℚ, f.cut r ⊓ (g.cut r)ᶜ)ᶜ

section Coordinate

variable {X : Type*} [MeasurableSpace X]
  (β : SigmaBooleanEvaluation X C (fun a : ℕ → C => ⨆ n, a n))

private abbrev condEval (evaluation : SigmaBooleanEvaluation X C joinSeq)
    (f : X → ℝ) (hf : Measurable f) : Scalar :=
  (coordinateScalar evaluation joinLUB f hf).toRational

theorem booleanScalarLEEvent_coordinate (f g : X → ℝ) (hf : Measurable f) (hg : Measurable g) :
    booleanScalarLEEvent (condEval β f hf) (condEval β g hg) =
      β.value {x | f x ≤ g x} (measurableSet_le hf hg) := by
  let A (r : ℚ) := (f ⁻¹' Ioi (r : ℝ)) ∩ (g ⁻¹' Ioi (r : ℝ))ᶜ
  have hA (r : ℚ) : MeasurableSet (A r) :=
    (hf measurableSet_Ioi).inter (hg measurableSet_Ioi).compl
  have hvalue (r : ℚ) :
      β.value (A r) (hA r) = (condEval β f hf).cut r ⊓ ((condEval β g hg).cut r)ᶜ := by
    rw [β.map_inter joinLUB _ _ (hf measurableSet_Ioi) (hg measurableSet_Ioi).compl,
      β.map_compl _ (hg measurableSet_Ioi)]
    rfl
  have hjoin := (coordinate_isLUB_iUnion β joinLUB A hA).unique isLUB_iSup
  rw [booleanScalarLEEvent, ← funext hvalue, ← hjoin, ← β.map_compl]
  congr 1
  ext x
  simp only [mem_compl_iff, mem_iUnion, A, mem_inter_iff, mem_preimage, mem_Ioi, mem_setOf_eq]
  constructor
  · intro h
    by_contra! hgf
    obtain ⟨r, hgr, hrf⟩ := exists_rat_btwn hgf
    exact h ⟨r, hrf, hgr.not_gt⟩
  · rintro h ⟨r, hrf, hgr⟩
    exact hgr (hrf.trans_le h)

end Coordinate

theorem booleanScalarLEEvent_iff (f g : Scalar) :
    booleanScalarLEEvent f g = ⊤ ↔ f ≤ g := by
  rw [booleanScalarLEEvent, compl_eq_top, iSup_eq_bot]
  exact forall_congr' fun r => by rw [← disjoint_iff, disjoint_compl_right_iff]

/-- Agreement with the manuscript's definition by the cut of the difference. -/
theorem booleanScalarLEEvent_eq_compl_sub_cut (f g : Scalar) :
    booleanScalarLEEvent f g = ((booleanScalarSub joinSeq joinLUB f g).cut 0)ᶜ := by
  let u : Fin 2 → Scalar := ![f, g]
  let β := intrinsicJointBorel joinSeq joinLUB u
  let F : (Fin 2 → ℝ) → ℝ := Function.eval 0
  let G : (Fin 2 → ℝ) → ℝ := Function.eval 1
  have hF : Measurable F := measurable_pi_apply 0
  have hG : Measurable G := measurable_pi_apply 1
  have eF : condEval β F hF = f := jointCoordinate_eq u 0
  have eG : condEval β G hG = g := jointCoordinate_eq u 1
  rw [← eF, ← eG, booleanScalarLEEvent_coordinate]
  have hs := booleanScalarSub_coordinate joinSeq joinLUB β F G hF hG
  change booleanScalarSub joinSeq joinLUB (condEval β F hF) (condEval β G hG) =
    condEval β (fun x => F x - G x) (hF.sub hG) at hs
  rw [hs]
  let A := (fun x => F x - G x) ⁻¹' Ioi (0 : ℝ)
  have hA : MeasurableSet A := (hF.sub hG) measurableSet_Ioi
  have hc : (condEval β (fun x => F x - G x) (hF.sub hG)).cut 0 = β.value A hA := by
    simp only [condEval, IntrinsicRealScalar.toRational, coordinateScalar_cut, Rat.cast_zero, A]
  rw [hc, ← β.map_compl]
  congr 1
  ext x
  simp [A]

private theorem scalar_eval_id (f : Scalar) :
    (coordinateScalar (unary f) joinLUB id measurable_id).toRational = f :=
  IntrinsicRationalScalar.ext (booleanScalarEvaluation_cut joinSeq joinLUB f)

theorem booleanScalarLEEvent_realConst (f : Scalar) (r : ℝ) :
    booleanScalarLEEvent f (constS r) = (unary f).value (Iic r) measurableSet_Iic := by
  have he := booleanScalarLEEvent_coordinate (unary f) id (fun _ => r) measurable_id measurable_const
  simp only [condEval] at he
  rw [scalar_eval_id] at he
  rw [booleanScalarConst_coordinate joinSeq joinLUB (unary f) r]
  exact he

theorem booleanScalarLEEvent_constReal (f : Scalar) (r : ℝ) :
    booleanScalarLEEvent (constS r) f = (booleanStrictLowerCut f r)ᶜ := by
  rw [booleanStrictLowerCut_value, ← (unary f).map_compl]
  have he := booleanScalarLEEvent_coordinate (unary f) (fun _ => r) id measurable_const measurable_id
  simp only [condEval] at he
  rw [scalar_eval_id] at he
  rw [booleanScalarConst_coordinate joinSeq joinLUB (unary f) r]
  change booleanScalarLEEvent ((coordinateScalar (unary f) joinLUB (fun _ => r) measurable_const).toRational) f = _
  rw [he]
  congr 1
  ext x
  simp

private theorem inf_LEEvent_eq_of_restrict (d : C) (f g : Scalar) (t : ℝ)
    (h : booleanScalarRestrict d f = booleanScalarRestrict d g) :
    d ⊓ booleanScalarLEEvent (constS t) f = d ⊓ booleanScalarLEEvent (constS t) g := by
  have hc (r : ℚ) : d ⊓ f.cut r = d ⊓ g.cut r :=
    congrArg (fun s => ((s.cut r : Iic d) : C)) h
  have hcompl {a b : C} (he : d ⊓ a = d ⊓ b) : d ⊓ aᶜ = d ⊓ bᶜ := by
    calc
      d ⊓ aᶜ = d ⊓ (d ⊓ a)ᶜ := by rw [compl_inf, inf_sup_left, inf_compl_self, bot_sup_eq]
      _ = d ⊓ bᶜ := by rw [he, compl_inf, inf_sup_left, inf_compl_self, bot_sup_eq]
  apply hcompl
  simp only [inf_iSup_eq]
  congr 1
  funext r
  rw [inf_left_comm d, hcompl (hc r), inf_left_comm d]

variable (μ : BooleanSigmaMeasureData C (fun a : ℕ → C => ⨆ n, a n))
  (hμ : μ.mass ⊤ ≠ ∞) (H : BooleanSubalgebra C)
  (hH : IsCountableSupClosed (fun a : ℕ → C => ⨆ n, a n) H)

local notation "PrH" => booleanEventProbability μ hμ H hH
local notation "Q" => booleanConditionalLowerQuantile μ hμ H hH

/-- An upper bound for a conditional probability gives the complementary
lower bound on the original algebra. -/
theorem booleanEventProbability_compl_ge (a : C) (t : ℝ) (h : PrH a ≤ constS t) :
    constS (1 - t) ≤ PrH aᶜ := by
  let z : Fin 2 → Scalar := ![PrH a, PrH aᶜ]
  let β := intrinsicJointBorel joinSeq joinLUB z
  let f : (Fin 2 → ℝ) → ℝ := Function.eval 0
  let g : (Fin 2 → ℝ) → ℝ := Function.eval 1
  have hf : Measurable f := measurable_pi_apply 0
  have hg : Measurable g := measurable_pi_apply 1
  have ef : condEval β f hf = PrH a := jointCoordinate_eq z 0
  have eg : condEval β g hg = PrH aᶜ := jointCoordinate_eq z 1
  have ek (s : ℝ) : condEval β (fun _ => s) measurable_const = constS s :=
    (booleanScalarConst_coordinate joinSeq joinLUB β s).symm
  have hsum : condEval β (fun x => f x + g x) (hf.add hg) = constS 1 :=
    (booleanScalarAdd_coordinate joinSeq joinLUB β f g hf hg).symm.trans (by
      change booleanScalarAdd joinSeq joinLUB (condEval β f hf) (condEval β g hg) = _
      rw [ef, eg, booleanEventProbability_add_compl])
  let A := {x | f x ≤ t}
  let B := {x | 1 ≤ f x + g x}
  let D := {x | 1 - t ≤ g x}
  have hA : MeasurableSet A := measurableSet_le hf measurable_const
  have hB : MeasurableSet B := measurableSet_le measurable_const (hf.add hg)
  have hD : MeasurableSet D := measurableSet_le measurable_const hg
  have ha : β.value A hA = ⊤ := by
    rw [← booleanScalarLEEvent_coordinate β f (fun _ => t) hf measurable_const, ef, ek]
    exact (booleanScalarLEEvent_iff _ _).mpr h
  have hb : β.value B hB = ⊤ := by
    rw [← booleanScalarLEEvent_coordinate β (fun _ => 1) (fun x => f x + g x)
      measurable_const (hf.add hg), ek, hsum]
    exact (booleanScalarLEEvent_iff _ _).mpr le_rfl
  have hfull : β.value (A ∩ B) (hA.inter hB) = ⊤ := by
    rw [β.map_inter joinLUB A B hA hB, ha, hb, inf_idem]
  apply (booleanScalarLEEvent_iff _ _).mp
  rw [← ek, ← eg, booleanScalarLEEvent_coordinate]
  apply top_unique
  rw [← hfull]
  exact coordinateValue_mono joinSeq joinLUB β (hA.inter hB) hD (by
    rintro x ⟨hx, hx'⟩
    change f x ≤ t at hx
    change 1 ≤ f x + g x at hx'
    change 1 - t ≤ g x
    linarith)

include hμ hH in
theorem conditioning_coordinateValue_mem {X : Type*} [MeasurableSpace X]
    (β : SigmaBooleanEvaluation X C (fun a : ℕ → C => ⨆ n, a n))
    (f : X → ℝ) (hf : Measurable f)
    (h : ∀ r, (coordinateScalar β joinLUB f hf).toRational.cut r ∈ H)
    {A : Set ℝ} (hA : MeasurableSet A) : β.value (f ⁻¹' A) (hf hA) ∈ H := by
  change (β.comap f hf).value A hA ∈ H
  rw [← booleanScalarEvaluation_coordinate β f hf]
  exact conditioning_jointBorelValue_mem μ hμ H hH (fun _ : Fin 1 => condEval β f hf)
    (fun _ => h) (measurable_pi_apply (0 : Fin 1) hA)

private theorem lowerQuantile_constThreshold (Z : Scalar) (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1)
    (r : ℚ) :
    booleanScalarLEEvent (Q Z t ht₀ ht₁) (constS (r : ℝ)) =
      booleanScalarLEEvent (constS t) (PrH ((unary Z).value (Iic (r : ℝ)) measurableSet_Iic)) := by
  rw [booleanScalarLEEvent_realConst, booleanScalarLEEvent_constReal]
  have hc := (unary (Q Z t ht₀ ht₁)).map_compl (Ioi (r : ℝ)) measurableSet_Ioi
  simpa only [compl_Ioi, booleanScalarEvaluation_cut, booleanConditionalLowerQuantile_cut,
    booleanConditionalCDF] using hc

section Fibers

variable {X : Type*} [MeasurableSpace X]
  (β : SigmaBooleanEvaluation X C (fun a : ℕ → C => ⨆ n, a n))

local notation "eval" => condEval β

private theorem compare_on_fiber (f g : X → ℝ) (hf : Measurable f) (hg : Measurable g) (r : ℝ) :
    let A := g ⁻¹' {r}
    let hA := hg (measurableSet_singleton r)
    β.value A hA ⊓ booleanScalarLEEvent (eval f hf) (eval g hg) =
      β.value A hA ⊓ (unary (eval f hf)).value (Iic r) measurableSet_Iic := by
  dsimp only
  rw [booleanScalarLEEvent_coordinate, booleanScalarEvaluation_coordinate]
  let A := g ⁻¹' {r}
  have hA : MeasurableSet A := hg (measurableSet_singleton r)
  change β.value A hA ⊓ β.value {x | f x ≤ g x} (measurableSet_le hf hg) =
    β.value A hA ⊓ β.value (f ⁻¹' Iic r) (hf measurableSet_Iic)
  rw [← β.map_inter joinLUB _ _ hA (measurableSet_le hf hg),
    ← β.map_inter joinLUB _ _ hA (hf measurableSet_Iic)]
  congr 1
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_Iic, mem_setOf_eq, A]
  exact and_congr_right fun hx => by rw [hx]

/-- The variable-threshold identity on a rational partition. Each term is
evaluated on a common value space and the partition lives in the original
conditioning algebra. -/
private theorem lowerQuantile_rationalThreshold (Z : Scalar) (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1)
    (f q g : X → ℝ) (hf : Measurable f) (hq : Measurable q) (hg : Measurable g)
    (hZ : eval f hf = Z) (hQ : eval q hq = Q Z t ht₀ ht₁)
    (hrange : ∀ x, ∃ r : ℚ, (r : ℝ) = g x)
    (hcond : ∀ r : ℚ, β.value (g ⁻¹' {(r : ℝ)}) (hg (measurableSet_singleton _)) ∈ H) :
    booleanScalarLEEvent (Q Z t ht₀ ht₁) (eval g hg) =
      booleanScalarLEEvent (constS t) (PrH (booleanScalarLEEvent Z (eval g hg))) := by
  let A (r : ℚ) := g ⁻¹' {(r : ℝ)}
  have hA (r : ℚ) : MeasurableSet (A r) := hg (measurableSet_singleton _)
  let d (r : ℚ) := β.value (A r) (hA r)
  have hcover : (⋃ r, A r) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨r, hr⟩ := hrange x
    exact mem_iUnion.mpr ⟨r, hr.symm⟩
  have hu : β.value (⋃ r, A r) (MeasurableSet.iUnion hA) = ⊤ := by
    refine (show β.value (⋃ r, A r) (MeasurableSet.iUnion hA) = β.value univ MeasurableSet.univ
      by congr 1).trans β.map_univ
  have htop : (⨆ r, d r) = ⊤ :=
    ((coordinate_isLUB_iUnion β joinLUB A hA).unique isLUB_iSup).symm.trans hu
  have he (r : ℚ) :
      d r ⊓ booleanScalarLEEvent (Q Z t ht₀ ht₁) (eval g hg) =
        d r ⊓ booleanScalarLEEvent (constS t) (PrH (booleanScalarLEEvent Z (eval g hg))) := by
    have hz := compare_on_fiber β f g hf hg (r : ℝ)
    have hq' := compare_on_fiber β q g hq hg (r : ℝ)
    dsimp only at hz hq'
    rw [hZ] at hz
    rw [hQ, ← booleanScalarLEEvent_realConst] at hq'
    have hloc := booleanEventProbability_restrict_eq μ hμ H hH (d r) _ _ (hcond r) hz
    exact hq'.trans ((congrArg (fun a => d r ⊓ a)
      (lowerQuantile_constThreshold μ hμ H hH Z t ht₀ ht₁ r)).trans
        (inf_LEEvent_eq_of_restrict (d r) _ _ t hloc).symm)
  conv_lhs => rw [← top_inf_eq (booleanScalarLEEvent _ _), ← htop, iSup_inf_eq]
  conv_rhs => rw [← top_inf_eq (booleanScalarLEEvent _ _), ← htop, iSup_inf_eq]
  exact congrArg iSup (funext he)

end Fibers

private def dyadicUpper (n : ℕ) (x : ℝ) : ℝ :=
  ((⌊(2 : ℝ) ^ n * x⌋ : ℝ) + 1) / (2 : ℝ) ^ n

private theorem measurable_dyadicUpper (n : ℕ) : Measurable (dyadicUpper n) :=
  (((measurable_of_countable (Int.cast : ℤ → ℝ)).comp
    ((measurable_const.mul measurable_id).floor)).add_const 1).div_const _

private theorem dyadicUpper_rat (n : ℕ) (x : ℝ) : ∃ r : ℚ, (r : ℝ) = dyadicUpper n x := by
  refine ⟨((⌊(2 : ℝ) ^ n * x⌋ : ℚ) + 1) / (2 : ℚ) ^ n, ?_⟩
  simp [dyadicUpper]

private theorem dyadicUpper_bounds (n : ℕ) (x : ℝ) :
    x < dyadicUpper n x ∧ dyadicUpper n x ≤ x + 1 / (2 : ℝ) ^ n := by
  have hpos : 0 < (2 : ℝ) ^ n := by positivity
  constructor
  · rw [dyadicUpper, lt_div_iff₀ hpos, mul_comm x]
    exact Int.lt_floor_add_one _
  · rw [dyadicUpper, div_le_iff₀ hpos, add_mul, div_mul_cancel₀ _ hpos.ne', mul_comm x]
    exact add_le_add (Int.floor_le ((2 : ℝ) ^ n * x)) le_rfl

private theorem dyadicUpper_antitone (x : ℝ) : Antitone (fun n => dyadicUpper n x) := by
  apply antitone_nat_of_succ_le
  intro n
  let a : ℝ := (2 : ℝ) ^ n * x
  have hfloor : ⌊2 * a⌋ < 2 * (⌊a⌋ + 1) := by
    apply Int.floor_lt.mpr
    push_cast
    linarith [Int.lt_floor_add_one a]
  have hle : (↑⌊2 * a⌋ : ℝ) + 1 ≤ 2 * ((↑⌊a⌋ : ℝ) + 1) := by
    exact_mod_cast (show ⌊2 * a⌋ + 1 ≤ 2 * (⌊a⌋ + 1) by omega)
  have hpos : 0 < (2 : ℝ) ^ n := by positivity
  rw [dyadicUpper, dyadicUpper, pow_succ, show (2 : ℝ) ^ n * 2 * x = 2 * a by unfold a; ring,
    div_le_div_iff₀ (by positivity) hpos]
  change ((↑⌊2 * a⌋ : ℝ) + 1) * (2 : ℝ) ^ n ≤
    ((↑⌊a⌋ : ℝ) + 1) * ((2 : ℝ) ^ n * 2)
  nlinarith [mul_le_mul_of_nonneg_right hle hpos.le]

private theorem le_forall_dyadicUpper_iff (x y : ℝ) : (∀ n, x ≤ dyadicUpper n y) ↔ x ≤ y := by
  constructor
  · intro h
    by_contra! hy
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hy) (by norm_num : (1 / 2 : ℝ) < 1)
    rw [div_pow, one_pow] at hn
    linarith [h n, (dyadicUpper_bounds n y).2]
  · exact fun h n => h.trans (dyadicUpper_bounds n y).1.le

private theorem coordinate_value_iInter {X : Type*} [MeasurableSpace X] (β : SigmaBooleanEvaluation X C joinSeq)
    (A : ℕ → Set X) (hA : ∀ n, MeasurableSet (A n)) :
    β.value (⋂ n, A n) (MeasurableSet.iInter hA) = ⨅ n, β.value (A n) (hA n) := by
  let B (n : ℕ) := (A n)ᶜ
  have hB (n : ℕ) : MeasurableSet (B n) := (hA n).compl
  have hc := β.map_compl (⋃ n, B n) (MeasurableSet.iUnion hB)
  have hjoin : β.value (⋃ n, B n) (MeasurableSet.iUnion hB) =
      ⨆ n, (β.value (A n) (hA n))ᶜ := by
    rw [(coordinate_isLUB_iUnion β joinLUB B hB).unique isLUB_iSup]
    exact congrArg iSup (funext fun n => β.map_compl (A n) (hA n))
  rw [hjoin, compl_iSup] at hc
  simpa only [B, compl_iUnion, compl_compl] using hc

private theorem leEvent_constReal_iInf (p : ℕ → Scalar) (P : Scalar) (hP : IsGLB (range p) P)
    (t : ℝ) :
    booleanScalarLEEvent (constS t) P = ⨅ n, booleanScalarLEEvent (constS t) (p n) := by
  simp only [booleanScalarLEEvent_constReal, ← compl_iSup]
  rw [(booleanStrictLowerCut_isLUB_of_isGLB p hP t).unique isLUB_iSup]

/-- Lemma 6.9(2). At any conditioning-measurable scalar threshold, the
quantile comparison is the event that the conditional CDF reaches the level. -/
theorem booleanConditionalLowerQuantile_threshold (Z Y : Scalar) (hY : ∀ r, Y.cut r ∈ H)
    (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    booleanScalarLEEvent (Q Z t ht₀ ht₁) Y =
      booleanScalarLEEvent (constS t) (PrH (booleanScalarLEEvent Z Y)) := by
  let u : Fin 3 → Scalar := ![Z, Q Z t ht₀ ht₁, Y]
  let β := intrinsicJointBorel joinSeq joinLUB u
  let f : (Fin 3 → ℝ) → ℝ := Function.eval 0
  let q : (Fin 3 → ℝ) → ℝ := Function.eval 1
  let y : (Fin 3 → ℝ) → ℝ := Function.eval 2
  have hf : Measurable f := measurable_pi_apply 0
  have hq : Measurable q := measurable_pi_apply 1
  have hy : Measurable y := measurable_pi_apply 2
  have eZ : condEval β f hf = Z := jointCoordinate_eq u 0
  have eQ : condEval β q hq = Q Z t ht₀ ht₁ := jointCoordinate_eq u 1
  have eY : condEval β y hy = Y := jointCoordinate_eq u 2
  let g (n : ℕ) := dyadicUpper n ∘ y
  have hg (n : ℕ) : Measurable (g n) := (measurable_dyadicUpper n).comp hy
  let Yₙ (n : ℕ) := condEval β (g n) (hg n)
  have hcond (n : ℕ) (r : ℚ) : β.value (g n ⁻¹' {(r : ℝ)}) (hg n (measurableSet_singleton _)) ∈ H := by
    let A := dyadicUpper n ⁻¹' {(r : ℝ)}
    have hA : MeasurableSet A := measurable_dyadicUpper n (measurableSet_singleton _)
    exact conditioning_coordinateValue_mem μ hμ H hH β y hy (by
      change ∀ r, (condEval β y hy).cut r ∈ H
      exact eY.symm ▸ hY) hA
  have hstep (n : ℕ) := lowerQuantile_rationalThreshold μ hμ H hH β Z t ht₀ ht₁ f q (g n) hf hq
    (hg n) eZ eQ (fun x => dyadicUpper_rat n (y x)) (hcond n)
  have hinter (b : (Fin 3 → ℝ) → ℝ) (hb : Measurable b) :
      booleanScalarLEEvent (condEval β b hb) Y =
        ⨅ n, booleanScalarLEEvent (condEval β b hb) (Yₙ n) := by
    rw [← eY, booleanScalarLEEvent_coordinate]
    simp only [Yₙ, booleanScalarLEEvent_coordinate]
    let A (n : ℕ) := {x | b x ≤ g n x}
    have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_le hb (hg n)
    rw [← coordinate_value_iInter β A hA]
    congr 1
    ext x
    simp only [mem_setOf_eq, mem_iInter, A]
    exact (le_forall_dyadicUpper_iff (b x) (y x)).symm
  have hanti : Antitone (fun n => booleanScalarLEEvent Z (Yₙ n)) := by
    intro i j hij
    change booleanScalarLEEvent Z (condEval β (g j) (hg j)) ≤
      booleanScalarLEEvent Z (condEval β (g i) (hg i))
    rw [← eZ, booleanScalarLEEvent_coordinate,
      booleanScalarLEEvent_coordinate]
    exact coordinateValue_mono joinSeq joinLUB β (measurableSet_le hf (hg j))
      (measurableSet_le hf (hg i)) (fun x hx => hx.trans (dyadicUpper_antitone (y x) hij))
  have hZ := hinter f hf
  rw [eZ] at hZ
  have hQ := hinter q hq
  rw [eQ] at hQ
  have hP := booleanEventProbability_isGLB μ hμ H hH _ hanti
  rw [← hZ] at hP
  rw [hQ, leEvent_constReal_iInf _ _ hP t]
  exact congrArg iInf (funext hstep)

-- Reflection gives the last dyadic point strictly below the threshold.
private def dyadicLower (n : ℕ) (x : ℝ) : ℝ := -dyadicUpper n (-x)

private theorem le_const_of_geEvent_bot (f : Scalar) (t : ℝ)
    (h : booleanScalarLEEvent (constS t) f = ⊥) : f ≤ constS t := by
  rw [booleanScalarLEEvent_constReal, compl_eq_bot, booleanStrictLowerCut_value] at h
  apply (booleanScalarLEEvent_iff _ _).mp
  rw [booleanScalarLEEvent_realConst]
  exact top_unique (h.symm ▸ coordinateValue_mono joinSeq joinLUB (unary f)
    measurableSet_Iio measurableSet_Iic Iio_subset_Iic_self)

/-- Lemma 6.9(3). The closed and strict lower tails at the quantile have
conditional probability respectively at least and at most the level. -/
theorem booleanConditionalLowerQuantile_tails (Z : Scalar) (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    let Y := Q Z t ht₀ ht₁
    (constS t ≤ PrH (booleanScalarLEEvent Z Y)) ∧
      (PrH (booleanScalarLEEvent Y Z)ᶜ ≤ constS t) := by
  let Y := Q Z t ht₀ ht₁
  have hY := booleanConditionalLowerQuantile_measurable μ hμ H hH Z t ht₀ ht₁
  refine ⟨?_, ?_⟩
  · apply (booleanScalarLEEvent_iff _ _).mp
    rw [← booleanConditionalLowerQuantile_threshold μ hμ H hH Z Y hY t ht₀ ht₁]
    exact (booleanScalarLEEvent_iff Y Y).mpr le_rfl
  · let u : Fin 2 → Scalar := ![Z, Y]
    let β := intrinsicJointBorel joinSeq joinLUB u
    let f : (Fin 2 → ℝ) → ℝ := Function.eval 0
    let q : (Fin 2 → ℝ) → ℝ := Function.eval 1
    have hf : Measurable f := measurable_pi_apply 0
    have hq : Measurable q := measurable_pi_apply 1
    have eZ : condEval β f hf = Z := jointCoordinate_eq u 0
    have eQ : condEval β q hq = Y := jointCoordinate_eq u 1
    let g (n : ℕ) := dyadicLower n ∘ q
    have hstep (n : ℕ) : Measurable (dyadicLower n) :=
      ((measurable_dyadicUpper n).comp measurable_neg).neg
    have hg (n : ℕ) : Measurable (g n) := (hstep n).comp hq
    have hlt (n : ℕ) (x : Fin 2 → ℝ) : g n x < q x := by
      simpa only [g, Function.comp_def, dyadicLower, neg_neg] using
        neg_lt_neg (dyadicUpper_bounds n (-q x)).1
    let A (n : ℕ) := {x | f x ≤ g n x}
    have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_le hf (hg n)
    let e (n : ℕ) := booleanScalarLEEvent Z (condEval β (g n) (hg n))
    have he (n : ℕ) : e n = β.value (A n) (hA n) :=
      (congrArg (fun z => booleanScalarLEEvent z (condEval β (g n) (hg n))) eZ.symm).trans
        (booleanScalarLEEvent_coordinate β f (g n) hf (hg n))
    have hmono : Monotone e := by
      intro i j hij
      rw [he, he]
      exact coordinateValue_mono joinSeq joinLUB β (hA i) (hA j)
        (fun x hx => hx.trans (neg_le_neg (dyadicUpper_antitone (-q x) hij)))
    have hjoin : (⨆ n, e n) = (booleanScalarLEEvent Y Z)ᶜ := by
      simp only [he]
      rw [← (coordinate_isLUB_iUnion β joinLUB A hA).unique isLUB_iSup,
        ← eQ, ← eZ, booleanScalarLEEvent_coordinate, ← β.map_compl]
      congr 1
      ext x
      simp only [A, mem_iUnion, mem_setOf_eq, mem_compl_iff, not_le]
      constructor
      · rintro ⟨n, hn⟩
        exact hn.trans_lt (hlt n x)
      · intro hx
        have hn := (le_forall_dyadicUpper_iff (-f x) (-q x)).not.mpr (by linarith)
        push Not at hn
        obtain ⟨n, hn'⟩ := hn
        refine ⟨n, le_of_lt ?_⟩
        simpa only [g, Function.comp_def, dyadicLower, neg_neg] using neg_lt_neg hn'
    have hp (n : ℕ) : PrH (e n) ≤ constS t := by
      have hcond (r : ℚ) : β.value (g n ⁻¹' {(r : ℝ)}) (hg n (measurableSet_singleton _)) ∈ H :=
        conditioning_coordinateValue_mem μ hμ H hH β q hq (by
            change ∀ r, (condEval β q hq).cut r ∈ H
            exact eQ.symm ▸ hY)
          (hstep n (measurableSet_singleton _))
      have hrat (x : Fin 2 → ℝ) : ∃ r : ℚ, (r : ℝ) = g n x := by
        obtain ⟨r, hr⟩ := dyadicUpper_rat n (-q x)
        exact ⟨-r, by simpa [g, dyadicLower, Function.comp_def] using congrArg Neg.neg hr⟩
      have hb : booleanScalarLEEvent Y (condEval β (g n) (hg n)) = ⊥ := by
        rw [← eQ, booleanScalarLEEvent_coordinate]
        refine (show β.value {x | q x ≤ g n x} (measurableSet_le hq (hg n)) =
          β.value ∅ MeasurableSet.empty by
            congr 1
            exact eq_empty_iff_forall_notMem.mpr fun x => (hlt n x).not_ge).trans β.map_empty
      have h := lowerQuantile_rationalThreshold μ hμ H hH β Z t ht₀ ht₁ f q (g n) hf hq
        (hg n) eZ eQ hrat hcond
      exact le_const_of_geEvent_bot _ t (h.symm.trans hb)
    have h := booleanEventProbability_isLUB μ hμ H hH e hmono
    rw [hjoin] at h
    exact h.2 (by rintro _ ⟨n, rfl⟩; exact hp n)

/-- The closed upper tail at the quantile has probability at least the
complementary level, as used in the moment estimate. -/
theorem booleanConditionalLowerQuantile_upperTail_ge (Z : Scalar) (t : ℝ)
    (ht₀ : 0 < t) (ht₁ : t < 1) :
    constS (1 - t) ≤ PrH (booleanScalarLEEvent (Q Z t ht₀ ht₁) Z) := by
  simpa only [compl_compl] using booleanEventProbability_compl_ge μ hμ H hH _ t
    (booleanConditionalLowerQuantile_tails μ hμ H hH Z t ht₀ ht₁).2

end
end NakanoLattices
