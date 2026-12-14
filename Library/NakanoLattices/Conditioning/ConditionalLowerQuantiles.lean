import NakanoLattices.Conditioning.ConditionalDistributionFunction
import NakanoLattices.Conditioning.ConditionalScale
import NakanoLattices.MeasureAlgebras.BooleanScalarSuprema

/-! Lower conditional quantiles as rounded cuts in the original algebra. -/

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
local notation "negS" => booleanScalarNeg joinSeq joinLUB

/-- The original event on which a scalar is strictly below a real level. -/
def booleanStrictLowerCut (f : Scalar) (t : ℝ) : C := (realS (negS f)).cut (-t)

theorem booleanStrictLowerCut_value (f : Scalar) (t : ℝ) :
    booleanStrictLowerCut f t = (unary f).value (Iio t) measurableSet_Iio := by
  let β := unary f
  have he : (coordinateScalar β joinLUB id measurable_id).toRational = f :=
    IntrinsicRationalScalar.ext (booleanScalarEvaluation_cut joinSeq joinLUB f)
  have hneg := (congrArg negS he.symm).trans (booleanScalarNeg_coordinate joinSeq joinLUB β id measurable_id)
  rw [booleanStrictLowerCut, hneg, booleanScalarReal_coordinate, coordinateScalar_cut]
  congr 1
  ext y
  change -t < -y ↔ y < t
  exact neg_lt_neg_iff

/-- A decreasing infimum becomes an increasing join of strict lower cuts. -/
theorem booleanStrictLowerCut_isLUB_of_isGLB (f : ℕ → Scalar) {g : Scalar}
    (hg : IsGLB (range f) g) (t : ℝ) :
    IsLUB (range fun n => booleanStrictLowerCut (f n) t) (booleanStrictLowerCut g t) := by
  rw [booleanStrictLowerCut, booleanScalar_isLUB_realCut joinSeq joinLUB
    (fun n => negS (f n)) (isLUB_neg_of_isGLB f hg) (-t)]
  exact isLUB_iSup

private theorem strictLower_antitone {f g : Scalar} (h : f ≤ g) (t : ℝ) :
    booleanStrictLowerCut g t ≤ booleanStrictLowerCut f t :=
  booleanScalarReal_cut_le joinSeq joinLUB ((scalar_neg_le_neg_iff g f).mpr h) (-t)

private theorem upperCut_le_compl_lowerCut (f : Scalar) (t : ℝ) :
    (realS f).cut t ≤ (booleanStrictLowerCut f t)ᶜ := by
  rw [booleanStrictLowerCut_value, ← (unary f).map_compl _ measurableSet_Iio]
  exact coordinateValue_mono joinSeq joinLUB (unary f) measurableSet_Ioi measurableSet_Iio.compl
    (fun _ h₁ h₂ => (mem_Ioi.mp h₁).not_gt (mem_Iio.mp h₂))

private theorem strictLowerCut_indicator (a : C) (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    booleanStrictLowerCut (booleanScalarIndicator joinSeq joinLUB a) t = aᶜ := by
  let f := booleanScalarIndicator joinSeq joinLUB a
  let β := unary f
  let D := Ioi (0 : ℝ)
  let J := D.indicator (fun _ => (1 : ℝ))
  have hD : MeasurableSet D := measurableSet_Ioi
  have hJ : Measurable J := measurable_const.indicator hD
  have hv : β.value D hD = a := by
    simpa [β, D, f] using booleanScalarEvaluation_cut joinSeq joinLUB f 0
  have hf : f = (coordinateScalar β joinLUB J hJ).toRational :=
    (congrArg (booleanScalarIndicator joinSeq joinLUB) hv).symm.trans
      (booleanScalarIndicator_coordinate β D hD)
  rw [booleanStrictLowerCut_value]
  change (unary f).value (Iio t) measurableSet_Iio = aᶜ
  rw [hf, booleanScalarEvaluation_coordinate]
  change β.value (J ⁻¹' Iio t) (hJ measurableSet_Iio) = aᶜ
  rw [← hv, ← β.map_compl]
  congr 1
  ext x
  by_cases hx : x ∈ D <;> simp [J, hx, ht₀, ht₁.not_gt]

private theorem constant_value_of_mem (r : ℝ) {D : Set ℝ} (hD : MeasurableSet D) (hr : r ∈ D) :
    (unary (constS r : Scalar)).value D hD = ⊤ := by
  let β := intrinsicJointBorel joinSeq joinLUB (fun i : Fin 0 => Fin.elim0 i : Fin 0 → Scalar)
  rw [booleanScalarConst_coordinate joinSeq joinLUB β, booleanScalarEvaluation_coordinate]
  change β.value ((fun _ : Fin 0 → ℝ => r) ⁻¹' D) (measurable_const hD) = ⊤
  have he : ((fun _ : Fin 0 → ℝ => r) ⁻¹' D) = univ := eq_univ_of_forall fun _ => hr
  exact (show β.value ((fun _ : Fin 0 → ℝ => r) ⁻¹' D) (measurable_const hD) =
    β.value univ MeasurableSet.univ by congr 1).trans β.map_univ

private def rightThreshold (r : ℚ) (n : ℕ) : ℚ := r + 1 / ((n : ℚ) + 1)

private theorem rightThreshold_cast (r : ℚ) (n : ℕ) :
    (rightThreshold r n : ℝ) = (r : ℝ) + 1 / ((n : ℝ) + 1) := by
  simp [rightThreshold]

private theorem lt_rightThreshold (r : ℚ) (n : ℕ) : r < rightThreshold r n := by
  unfold rightThreshold
  exact lt_add_of_pos_right _ (by positivity)

private theorem rightThreshold_antitone (r : ℚ) : Antitone (fun n => (rightThreshold r n : ℝ)) := by
  intro i j hij
  change (rightThreshold r j : ℝ) ≤ (rightThreshold r i : ℝ)
  rw [rightThreshold_cast, rightThreshold_cast]
  apply add_le_add le_rfl
  exact one_div_le_one_div_of_le (by positivity)
    (add_le_add (show (i : ℝ) ≤ (j : ℝ) by exact_mod_cast hij) le_rfl)

private theorem rightThreshold_isGLB (r : ℚ) :
    IsGLB (range fun n => (rightThreshold r n : ℝ)) (r : ℝ) := by
  constructor
  · rintro _ ⟨n, rfl⟩
    change (r : ℝ) ≤ (rightThreshold r n : ℝ)
    exact_mod_cast (lt_rightThreshold r n).le
  · intro y hy
    by_contra! hyr
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hyr)
    have h := hy (mem_range_self n)
    rw [rightThreshold_cast] at h
    linarith

variable (μ : BooleanSigmaMeasureData C (fun a : ℕ → C => ⨆ n, a n))
  (hμ : μ.mass ⊤ ≠ ∞) (H : BooleanSubalgebra C)
  (hH : IsCountableSupClosed (fun a : ℕ → C => ⨆ n, a n) H)
  (Z : IntrinsicRationalScalar C ⊥ ⊤)

local notation "F" => booleanConditionalCDF μ hμ H hH Z

private theorem quantile_cut_rounded (r : ℚ) (t : ℝ) :
    IsLUB (range fun s : {s : ℚ // r < s} => booleanStrictLowerCut (F (s.1 : ℝ)) t)
      (booleanStrictLowerCut (F (r : ℝ)) t) := by
  constructor
  · rintro _ ⟨s, rfl⟩
    exact strictLower_antitone (booleanConditionalCDF_mono μ hμ H hH Z (by exact_mod_cast s.2.le)) t
  · intro b hb
    have hCDF := booleanConditionalCDF_isGLB_of_antitone μ hμ H hH Z
      _ _ (rightThreshold_antitone r) (rightThreshold_isGLB r)
    apply (booleanStrictLowerCut_isLUB_of_isGLB _ hCDF t).2
    rintro _ ⟨n, rfl⟩
    exact hb (mem_range_self (⟨rightThreshold r n, lt_rightThreshold r n⟩ : {s : ℚ // r < s}))

private theorem quantile_cut_finite (t : ℝ) (ht : t < 1) :
    IsGLB (range fun n : ℕ => booleanStrictLowerCut (F (((n : ℕ) + 1 : ℚ) : ℝ)) t) ⊥ := by
  have hCDF := (booleanConditionalCDF_tails μ hμ H hH Z).1
  have hc : (realS (constS 1 : Scalar)).cut t = ⊤ :=
    constant_value_of_mem 1 measurableSet_Ioi ht
  rw [booleanScalar_isLUB_realCut joinSeq joinLUB _ hCDF] at hc
  refine ⟨fun _ _ => bot_le, ?_⟩
  intro b hb
  have hle : (⊤ : C) ≤ bᶜ := by
    rw [← hc]
    apply iSup_le
    intro n
    have hn := hb (mem_range_self n)
    push_cast at hn
    exact (upperCut_le_compl_lowerCut _ t).trans (compl_le_compl hn)
  rw [← compl_top]
  simpa only [compl_compl] using compl_le_compl hle

private theorem quantile_cut_exhaustive (t : ℝ) (ht : 0 < t) :
    IsLUB (range fun n : ℕ => booleanStrictLowerCut (F ((-((n : ℚ) + 1) : ℚ) : ℝ)) t) ⊤ := by
  have hCDF := (booleanConditionalCDF_tails μ hμ H hH Z).2
  have hb := booleanStrictLowerCut_isLUB_of_isGLB _ hCDF t
  rw [booleanStrictLowerCut_value (constS 0) t, constant_value_of_mem 0 measurableSet_Iio ht] at hb
  simpa only [Rat.cast_neg, Rat.cast_add, Rat.cast_natCast, Rat.cast_one] using hb

/-- The lower conditional quantile, constructed from the rational cuts
of the conditional CDF. -/
def booleanConditionalLowerQuantile (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) : Scalar :=
  scalarOfRoundedCuts (fun r => booleanStrictLowerCut (F (r : ℝ)) t)
    (fun r => quantile_cut_rounded μ hμ H hH Z r t)
    (quantile_cut_finite μ hμ H hH Z t ht₁) (quantile_cut_exhaustive μ hμ H hH Z t ht₀)

local notation "Q" => booleanConditionalLowerQuantile μ hμ H hH Z

@[simp] theorem booleanConditionalLowerQuantile_cut (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) (r : ℚ) :
    (Q t ht₀ ht₁).cut r = booleanStrictLowerCut (F (r : ℝ)) t := rfl

theorem booleanConditionalLowerQuantile_measurable (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) (r : ℚ) :
    (Q t ht₀ ht₁).cut r ∈ H := by
  rw [booleanConditionalLowerQuantile_cut, booleanStrictLowerCut_value]
  exact conditioning_jointBorelValue_mem μ hμ H hH (fun _ : Fin 1 => F (r : ℝ))
    (fun _ => booleanConditionalCDF_measurable μ hμ H hH Z (r : ℝ))
    (measurable_pi_apply (0 : Fin 1) measurableSet_Iio)

theorem booleanConditionalLowerQuantile_compl_cut (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) (r : ℚ) :
    ((Q t ht₀ ht₁).cut r)ᶜ = (unary (F (r : ℝ))).value (Ici t) measurableSet_Ici := by
  rw [booleanConditionalLowerQuantile_cut, booleanStrictLowerCut_value,
    ← (unary (F (r : ℝ))).map_compl _ measurableSet_Iio]
  congr 1
  exact compl_Iio

/-- Conditioning fixes the lower quantile of a conditioning-measurable
scalar, at every interior level. -/
theorem booleanConditionalLowerQuantile_fix (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1)
    (hZ : ∀ q, Z.cut q ∈ H) : Q t ht₀ ht₁ = Z := by
  apply IntrinsicRationalScalar.ext
  intro r
  have hmem : (unary Z).value (Iic (r : ℝ)) measurableSet_Iic ∈ H :=
    conditioning_jointBorelValue_mem μ hμ H hH (fun _ : Fin 1 => Z) (fun _ => hZ)
      (measurable_pi_apply (0 : Fin 1) measurableSet_Iic)
  rw [booleanConditionalLowerQuantile_cut, booleanConditionalCDF,
    booleanEventProbability_fix μ hμ H hH _ hmem, strictLowerCut_indicator _ t ht₀ ht₁,
    ← (unary Z).map_compl _ measurableSet_Iic, ← booleanScalarEvaluation_cut joinSeq joinLUB Z r]
  congr 1
  exact compl_Iic

/-- The sixth clause of Lemma 6.9. The conditional CDF is recovered by
joining the corresponding rational level events. -/
theorem booleanConditionalCDF_realCut_eq_iSup_quantileCuts (r : ℚ) (s : ℝ)
    (hs₀ : 0 ≤ s) (hs₁ : s < 1) :
    (realS (F (r : ℝ))).cut s =
      ⨆ t : {t : ℚ // s < (t : ℝ) ∧ (t : ℝ) < 1},
        ((Q t.1 (hs₀.trans_lt t.2.1) t.2.2).cut r)ᶜ := by
  let β := unary (F (r : ℝ))
  let T := {t : ℚ // s < (t : ℝ) ∧ (t : ℝ) < 1}
  obtain ⟨q, hq, hq₁⟩ := exists_rat_btwn hs₁
  letI : Nonempty T := ⟨⟨q, hq, hq₁⟩⟩
  let A (t : T) := Ici (t.1 : ℝ)
  have hA (t : T) : MeasurableSet (A t) := measurableSet_Ici
  have hset : (⋃ t : T, A t) = Ioi s := by
    ext x
    simp only [mem_iUnion, A, mem_Ici, mem_Ioi]
    constructor
    · rintro ⟨t, ht⟩
      exact t.2.1.trans_le ht
    · intro hx
      obtain ⟨t, ht, htx⟩ := exists_rat_btwn (lt_min hx hs₁)
      exact ⟨⟨t, ht, (lt_min_iff.mp htx).2⟩, (lt_min_iff.mp htx).1.le⟩
  have hval : β.value (⋃ t : T, A t) (MeasurableSet.iUnion hA) = β.value (Ioi s) measurableSet_Ioi := by
    congr 1
  have hlub := coordinate_isLUB_iUnion β joinLUB A hA
  rw [hval] at hlub
  change β.value (Ioi s) measurableSet_Ioi = _
  rw [hlub.unique isLUB_iSup]
  apply congrArg iSup
  funext t
  exact (booleanConditionalLowerQuantile_compl_cut μ hμ H hH Z _ _ _ r).symm

end
end NakanoLattices
