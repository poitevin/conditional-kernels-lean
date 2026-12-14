import NakanoLattices.Signatures.BooleanNakanoBalls
import NakanoLattices.Signatures.BooleanExponentLawSupport
import Nakano.ContinuousLogic.PartitionModelTheory

/-! Finite exponent cuts and their modular masses on the original Boolean algebra. -/

namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing GurarijBanachLattice MeasureTheory Set
open Nakano.Analysis.Exponent (uniformBoundary uniformInterval uniformStep)
open Nakano.ContinuousLogic Nakano.ContinuousLogic.NakanoTheory
open scoped BigOperators ENNReal

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

variable {C : Type*} [BooleanAlgebra C] {cSup : (ℕ → C) → C}
  {hcSup : ∀ a, IsLUB (range a) (cSup a)}
  {m : BooleanSigmaMeasureData C cSup} {p : BooleanNakanoExponent cSup hcSup}

local notation "X" => BooleanNakanoSpace m p
local notation "S" => IntrinsicRationalScalar C ⊥ ⊤
local notation "Θ" => cutModular (m := m) (p := p)

private abbrev fields (x : X) : Fin 2 → S := ![x.scalar, p.scalar]
private abbrev pointValue : (Fin 2 → ℝ) → ℝ := Function.eval 0
private abbrev pointExponent : (Fin 2 → ℝ) → ℝ := Function.eval 1

private theorem measurable_pointValue : Measurable pointValue := measurable_pi_apply 0
private theorem measurable_pointExponent : Measurable pointExponent := measurable_pi_apply 1

variable (x : BooleanNakanoSpace m p)

private def cutEvaluation (x : X) : SigmaBooleanEvaluation (Fin 2 → ℝ) C cSup :=
  intrinsicJointBorel cSup hcSup (fields x)

local notation "eval[" z " | " f ", " hf "]" => (coordinateScalar (cutEvaluation z) hcSup f hf).toRational

private theorem eval_pointValue : eval[x | pointValue, measurable_pointValue] = x.scalar := by
  apply IntrinsicRationalScalar.ext
  intro r
  exact intrinsicJointBorel_coordinateCut cSup hcSup (fields x) 0 r

private theorem eval_pointExponent : eval[x | pointExponent, measurable_pointExponent] = p.scalar := by
  apply IntrinsicRationalScalar.ext
  intro r
  exact intrinsicJointBorel_coordinateCut cSup hcSup (fields x) 1 r

private theorem value_exponent_preimage (A : Set ℝ) (hA : MeasurableSet A) :
    (cutEvaluation x).value (pointExponent ⁻¹' A) (measurable_pointExponent hA) =
      (booleanScalarEvaluation cSup hcSup p.scalar).value A hA := by
  exact ((cutEvaluation x).comap pointExponent measurable_pointExponent).value_eq_of_ratUpperCuts
    (booleanScalarEvaluation cSup hcSup p.scalar)
    (fun r => (intrinsicJointBorel_coordinateCut cSup hcSup (fields x) 1 r).trans
      (booleanScalarEvaluation_cut cSup hcSup p.scalar r).symm) hA

private abbrev pieceValue (A : Set ℝ) : (Fin 2 → ℝ) → ℝ :=
  (pointExponent ⁻¹' A).indicator (fun z => |pointValue z|)

private theorem measurable_pieceValue {A : Set ℝ} (hA : MeasurableSet A) :
    Measurable (pieceValue A) :=
  measurable_pointValue.abs.indicator (measurable_pointExponent hA)

private theorem pieceValue_nonneg (A : Set ℝ) (z : Fin 2 → ℝ) : 0 ≤ pieceValue A z :=
  indicator_nonneg (fun _ _ => abs_nonneg _) _

private theorem pieceValue_le (A : Set ℝ) (z : Fin 2 → ℝ) : pieceValue A z ≤ |pointValue z| :=
  indicator_le_self' (fun _ _ => abs_nonneg _) _

private theorem scalar_abs_pieceValue_le {A : Set ℝ} (hA : MeasurableSet A) :
    booleanScalarAbs cSup hcSup (eval[x | pieceValue A, measurable_pieceValue hA]) ≤
      booleanScalarAbs cSup hcSup x.scalar := by
  rw [← eval_pointValue x, booleanScalarAbs_coordinate, booleanScalarAbs_coordinate]
  exact coordinateScalar_le_of_le cSup hcSup (cutEvaluation x) _ _ (measurable_pieceValue hA).abs
    measurable_pointValue.abs fun z => by
      rw [abs_of_nonneg (pieceValue_nonneg A z)]
      exact pieceValue_le A z

/-- Restrict the absolute value of a vector to the original Boolean event
where its exponent lies in a Borel set. -/
def exponentPiece (A : Set ℝ) (hA : MeasurableSet A) : X :=
  ⟨eval[x | pieceValue A, measurable_pieceValue hA],
    (booleanNakanoModular_mono_abs cSup hcSup m _ _ p.scalar
      (scalar_abs_pieceValue_le x hA)).trans_lt x.finite_modular⟩

theorem exponentPiece_nonneg (A : Set ℝ) (hA : MeasurableSet A) :
    0 ≤ exponentPiece x A hA := by
  apply scalar_le_iff.mp
  rw [scalar_zero, booleanScalarConst_coordinate cSup hcSup (cutEvaluation x)]
  exact coordinateScalar_le_of_le cSup hcSup (cutEvaluation x) _ _ measurable_const
    (measurable_pieceValue hA) (pieceValue_nonneg A)

theorem exponentPiece_le_abs (A : Set ℝ) (hA : MeasurableSet A) :
    exponentPiece x A hA ≤ |x| := by
  apply scalar_le_iff.mp
  rw [← abs_of_nonneg (exponentPiece_nonneg x A hA), scalar_abs, scalar_abs]
  exact scalar_abs_pieceValue_le x hA

theorem norm_exponentPiece_le (A : Set ℝ) (hA : MeasurableSet A) :
    ‖exponentPiece x A hA‖ ≤ ‖x‖ :=
  HasSolidNorm.solid (by rw [abs_of_nonneg (exponentPiece_nonneg x A hA)]; exact exponentPiece_le_abs x A hA)

theorem support_exponentPiece_le (A : Set ℝ) (hA : MeasurableSet A) :
    booleanScalarSupport cSup hcSup (exponentPiece x A hA).scalar ≤
      (booleanScalarEvaluation cSup hcSup p.scalar).value A hA := by
  change booleanScalarSupport cSup hcSup (eval[x | pieceValue A, measurable_pieceValue hA]) ≤ _
  rw [booleanScalarSupport_coordinate, ← value_exponent_preimage x A hA]
  apply coordinateValue_mono cSup hcSup (cutEvaluation x)
  intro z hz
  by_contra hn
  exact hz (indicator_of_notMem hn _)

theorem exponentPiece_disjoint {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hdis : Disjoint A B) : LatticeDisjoint (exponentPiece x A hA) (exponentPiece x B hB) := by
  apply latticeDisjoint_of_booleanScalarSupport_inf_eq_bot cSup hcSup (fun z : X => z.scalar)
    (fun _ _ h => scalar_le_iff.mpr h) (fun _ _ h => ext h) scalar_zero scalar_abs
  apply le_bot_iff.mp
  refine (inf_le_inf (support_exponentPiece_le x A hA) (support_exponentPiece_le x B hB)).trans ?_
  let γ := booleanScalarEvaluation cSup hcSup p.scalar
  change γ.value A hA ⊓ γ.value B hB ≤ ⊥
  rw [← γ.map_inter hcSup A B hA hB]
  have h := disjoint_iff_inter_eq_empty.mp hdis
  exact (show γ.value (A ∩ B) (hA.inter hB) = ⊥ by
    calc
      _ = γ.value ∅ MeasurableSet.empty := by congr 1
      _ = ⊥ := γ.map_empty).le

private theorem scalar_sum_exponentPieces {ι : Type*} (A : ι → Set ℝ)
    (hA : ∀ i, MeasurableSet (A i)) (s : Finset ι) :
    (∑ i ∈ s, exponentPiece x (A i) (hA i)).scalar =
      eval[x | fun z => ∑ i ∈ s, pieceValue (A i) z,
        Finset.measurable_sum s fun i _ => measurable_pieceValue (hA i)] := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, scalar_zero]
      exact booleanScalarConst_coordinate cSup hcSup (cutEvaluation x) 0
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi, scalar_add, ih]
      exact booleanScalarAdd_coordinate cSup hcSup (cutEvaluation x) _ _
        (measurable_pieceValue (hA i)) (Finset.measurable_sum s fun j _ => measurable_pieceValue (hA j))

private theorem sum_indicator_eq_of_mem {ι : Type*} [Fintype ι] {A : ι → Set ℝ}
    (hdis : Pairwise fun i j => Disjoint (A i) (A j)) {q : ℝ} (hq : q ∈ ⋃ i, A i)
    {V T : Type*} [AddCommMonoid V] (g : T → V) (u : T → ℝ) (z : T) (hz : u z = q) :
    ∑ i, (u ⁻¹' A i).indicator g z = g z := by
  classical
  obtain ⟨i, hi⟩ := mem_iUnion.mp hq
  rw [Finset.sum_eq_single i]
  · exact indicator_of_mem (s := u ⁻¹' A i) (show u z ∈ A i from hz ▸ hi) _
  · intro j _ hji
    exact indicator_of_notMem (s := u ⁻¹' A j)
      (fun hj => Set.disjoint_left.mp (hdis hji) (show q ∈ A j from hz ▸ hj) hi) _
  · exact fun h => (h (Finset.mem_univ i)).elim

/-- A Borel partition of the Boolean-full exponent interval decomposes the
absolute value into positive disjoint pieces of no larger norm. -/
theorem sum_exponentPieces_eq_abs {ι : Type*} [Fintype ι] (A : ι → Set ℝ)
    (hA : ∀ i, MeasurableSet (A i)) (hdis : Pairwise fun i j => Disjoint (A i) (A j))
    (hcover : Icc p.lower p.upper ⊆ ⋃ i, A i) :
    ∑ i, exponentPiece x (A i) (hA i) = |x| := by
  apply ext
  rw [scalar_sum_exponentPieces, scalar_abs, ← eval_pointValue x, booleanScalarAbs_coordinate]
  unfold cutEvaluation
  apply intrinsicJointBorelApply_eq_of_eqOn cSup hcSup (fields x)
    (measurable_pointExponent measurableSet_Icc)
  · change (cutEvaluation x).value _ _ = ⊤
    rw [value_exponent_preimage]
    exact p.full
  · intro z hz
    exact sum_indicator_eq_of_mem hdis (hcover hz) (fun w => |pointValue w|) pointExponent z rfl

theorem exponentPiece_inf_sub_abs_eq_zero (A : Set ℝ) (hA : MeasurableSet A) :
    exponentPiece x A hA ⊓ (|x| - exponentPiece x A hA) = 0 := by
  let parts : Fin 2 → Set ℝ := ![A, Aᶜ]
  have hparts (i : Fin 2) : MeasurableSet (parts i) := by
    fin_cases i
    · exact hA
    · exact hA.compl
  have hdis : Pairwise (fun i j => Disjoint (parts i) (parts j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [parts, disjoint_compl_right, disjoint_compl_left]
  have hcover : Icc p.lower p.upper ⊆ ⋃ i, parts i := by
    intro z _
    by_cases hz : z ∈ A
    · exact mem_iUnion.mpr ⟨0, hz⟩
    · exact mem_iUnion.mpr ⟨1, hz⟩
  have hsum : exponentPiece x A hA + exponentPiece x Aᶜ hA.compl = |x| := by
    simpa only [Fin.sum_univ_two] using sum_exponentPieces_eq_abs x parts hparts hdis hcover
  rw [← hsum, add_sub_cancel_left]
  have hd := exponentPiece_disjoint x hA hA.compl disjoint_compl_right
  simpa only [LatticeDisjoint, abs_of_nonneg (exponentPiece_nonneg x A hA),
    abs_of_nonneg (exponentPiece_nonneg x Aᶜ hA.compl)] using hd

/-- The original cut modular masses of an exponent partition add to the
whole-vector modular. -/
theorem sum_cutModular_exponentPieces {ι : Type*} [Fintype ι] (A : ι → Set ℝ)
    (hA : ∀ i, MeasurableSet (A i)) (hdis : Pairwise fun i j => Disjoint (A i) (A j))
    (hcover : Icc p.lower p.upper ⊆ ⋃ i, A i) :
    ∑ i, Θ (exponentPiece x (A i) (hA i)) = Θ x := by
  let D := pointExponent ⁻¹' Icc p.lower p.upper
  have hD : MeasurableSet D := measurable_pointExponent measurableSet_Icc
  let μ := coordinateDistribution (cutEvaluation x) hcSup m
  let w (z : Fin 2 → ℝ) := ENNReal.ofReal (|pointValue z| ^ max 1 (pointExponent z))
  have hw : Measurable w := continuous_intrinsicVariablePowerGate.measurable.ennreal_ofReal
  have hfull : ∀ᵐ z ∂μ, z ∈ D := by
    rw [ae_iff]
    change μ Dᶜ = 0
    rw [coordinateDistribution_apply (cutEvaluation x) hcSup m hD.compl, (cutEvaluation x).map_compl D hD,
      value_exponent_preimage x (Icc p.lower p.upper) measurableSet_Icc, p.full, compl_top]
    exact (m.mass_eq_zero_iff ⊥).2 rfl
  have hmod (i : ι) : Θ (exponentPiece x (A i) (hA i)) =
      ∫⁻ z, (pointExponent ⁻¹' A i).indicator w z ∂μ := by
    change booleanNakanoModular cSup hcSup m (eval[x | pieceValue (A i), measurable_pieceValue (hA i)])
      p.scalar = _
    rw [← eval_pointExponent x, booleanNakanoModular_coordinate]
    apply lintegral_congr
    intro z
    by_cases hz : z ∈ pointExponent ⁻¹' A i
    · simp [w, pieceValue, indicator_of_mem hz]
    · simp [pieceValue, indicator_of_notMem hz, Real.zero_rpow (by positivity : max 1 (pointExponent z) ≠ 0)]
  simp_rw [hmod]
  rw [← lintegral_finset_sum _ (fun i _ => hw.indicator (measurable_pointExponent (hA i)))]
  change _ = booleanNakanoModular cSup hcSup m x.scalar p.scalar
  rw [← eval_pointValue x, ← eval_pointExponent x]
  rw [booleanNakanoModular_coordinate]
  apply lintegral_congr_ae
  filter_upwards [hfull] with z hz
  exact sum_indicator_eq_of_mem hdis (hcover hz) w pointExponent z rfl

/-- The short-interval estimate for the modular on the original Boolean
support. The only probability measure used is the normalized exponent law. -/
theorem cutModular_logRatio_defect_le {a b t : ℝ} (ht : 0 < t)
    (hrange : booleanScalarSupport cSup hcSup x.scalar ≤
      (booleanScalarEvaluation cSup hcSup p.scalar).value (Icc a b) measurableSet_Icc) :
    (Θ x).toReal * max (Real.log
        (((Θ (t • x)).toReal / (Θ x).toReal) *
         ((Θ (t⁻¹ • x)).toReal / (Θ x).toReal))) 0 ≤
      (Θ x).toReal * ((b - a) ^ 2 * (Real.log t) ^ 2 / 4) := by
  by_cases hzero : (Θ x).toReal = 0
  · rw [hzero]
    simp
  have hpos : 0 < (Θ x).toReal := ENNReal.toReal_nonneg.lt_of_ne (Ne.symm hzero)
  let E := Icc p.lower p.upper
  let σ := booleanExponentDistribution cSup hcSup m x.scalar p.scalar E
  have h₁ : E ⊆ Ici 1 := fun _ h => p.one_le_lower.trans h.1
  have hσ : σ univ = Θ x :=
    booleanExponentDistribution_univ cSup hcSup m x.scalar p.scalar measurableSet_Icc h₁ p.full
  letI : IsFiniteMeasure σ := ⟨hσ ▸ x.finite_modular⟩
  letI : Nonempty E := ⟨⟨p.lower, left_mem_Icc.mpr p.lower_le_upper⟩⟩
  let ν : FiniteMeasure E := ⟨σ, inferInstance⟩
  have hν : ν ≠ 0 := by
    intro h
    have hz : σ univ = 0 := by
      change (ν : Measure E) univ = 0
      simp [h]
    rw [hσ] at hz
    simp [hz] at hpos

  have hAE := ae_mem_of_support_le_exponentEvent cSup hcSup m x.scalar p.scalar measurableSet_Icc
    p.full measurableSet_Icc hrange
  have hrangeAE : ∀ᵐ q : E ∂(ν.normalize : Measure E), a ≤ (q : ℝ) ∧ (q : ℝ) ≤ b := by
    rw [ν.toMeasure_normalize_eq_of_nonzero hν]
    exact Measure.ae_smul_measure hAE _
  have hmom (u : ℝ) : (∫ q : E, Real.exp (u * (q : ℝ)) ∂(ν.normalize : Measure E)) =
      (Θ (Real.exp u • x)).toReal / (Θ x).toReal := by
    rw [← ν.average_eq_integral_normalize hν, average_eq, measureReal_def]
    change (σ univ).toReal⁻¹ * (∫ q : E, Real.exp (u * (q : ℝ)) ∂σ) = _
    rw [hσ, div_eq_inv_mul]
    congr 1
    change _ = (booleanNakanoModular cSup hcSup m (Real.exp u • x).scalar p.scalar).toReal
    rw [scalar_smul, booleanNakanoModular_smul_toReal_eq_integral cSup hcSup m
      x.scalar p.scalar measurableSet_Icc h₁ p.full (Real.exp_pos u)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun q => Real.exp_mul u (q : ℝ))
  have hlog := Nakano.Analysis.log_integral_exp_add_log_integral_exp_neg_le
    (ν.normalize : Measure E) measurable_subtype_coe.aemeasurable hrangeAE (Real.log t)
  have hmom_pos (u : ℝ) : 0 < ∫ q : E, Real.exp (u * (q : ℝ)) ∂(ν.normalize : Measure E) :=
    integral_exp_pos (Nakano.Analysis.integrable_exp_mul_of_ae_mem_Icc
      (ν.normalize : Measure E) measurable_subtype_coe.aemeasurable hrangeAE u)
  have hf := hmom_pos (Real.log t)
  have hb := hmom_pos (-Real.log t)
  rw [hmom, Real.exp_log ht] at hf
  rw [hmom, Real.exp_neg, Real.exp_log ht] at hb
  rw [hmom, hmom, Real.exp_neg, Real.exp_log ht] at hlog
  apply mul_le_mul_of_nonneg_left _ hpos.le
  rw [Real.log_mul hf.ne' hb.ne']
  exact max_le hlog (by positivity)

/-- The interval for the weighted defect connective is the Boolean-full
bounding interval of the cut exponent. -/
def cutExponentInterval (p : BooleanNakanoExponent cSup hcSup) : WeightedDefect.ExponentInterval :=
  ⟨p.lower, p.upper, p.one_le_lower, p.lower_le_upper⟩

/-- On positive modular mass the global power bounds keep both scaled
ratios in the clamping window. At zero mass the connective is zero. -/
theorem cutModular_weightedDefect_le {a b : ℝ} {t : ℚ} (ht : 0 < t)
    (hrange : booleanScalarSupport cSup hcSup x.scalar ≤
      (booleanScalarEvaluation cSup hcSup p.scalar).value (Icc a b) measurableSet_Icc) :
    WeightedDefect.semanticRaw (WeightedDefect.Window.ofScale (cutExponentInterval p) t ht)
      (Θ x).toReal (Θ ((t : ℝ) • x)).toReal (Θ (((t⁻¹ : ℚ) : ℝ) • x)).toReal ≤
        (Θ x).toReal * ((b - a) ^ 2 * (Real.log (t : ℝ)) ^ 2 / 4) := by
  by_cases hz : (Θ x).toReal = 0
  · simp [hz]
  have hpos : 0 < (Θ x).toReal := ENNReal.toReal_nonneg.lt_of_ne (Ne.symm hz)
  have hf := booleanNakanoModular_toReal_scale_bounds cSup hcSup m p.scalar p.one_le_lower p.full
    x.scalar x.finite_modular (t := (t : ℝ)) (by exact_mod_cast ht)
  have hb := booleanNakanoModular_toReal_scale_bounds cSup hcSup m p.scalar p.one_le_lower p.full
    x.scalar x.finite_modular (t := ((t⁻¹ : ℚ) : ℝ)) (by exact_mod_cast inv_pos.mpr ht)
  rw [WeightedDefect.semanticRaw_eq_of_pos_of_ratio_mem _ hpos
    ((le_div_iff₀ hpos).2 hf.1) ((div_le_iff₀ hpos).2 hf.2)
    ((le_div_iff₀ hpos).2 hb.1) ((div_le_iff₀ hpos).2 hb.2)]
  rw [Rat.cast_inv]
  exact cutModular_logRatio_defect_le x (by exact_mod_cast ht) hrange

/-- The canonical pieces for the finite interval partition are vectors of the
original cut lattice. The last cell also includes the right endpoint. -/
def uniformExponentPiece (pieceTail : ℕ) (i : Fin (pieceTail + 1)) : X :=
  exponentPiece x (uniformInterval p.lower p.upper pieceTail i)
    (Nakano.Analysis.Exponent.measurableSet_uniformInterval p.lower p.upper pieceTail i)

theorem uniformExponentPiece_nonneg (pieceTail : ℕ) (i : Fin (pieceTail + 1)) :
    0 ≤ uniformExponentPiece x pieceTail i :=
  exponentPiece_nonneg x _ _

theorem norm_uniformExponentPiece_le (pieceTail : ℕ) (i : Fin (pieceTail + 1)) :
    ‖uniformExponentPiece x pieceTail i‖ ≤ ‖x‖ :=
  norm_exponentPiece_le x _ _

theorem uniformExponentPiece_pairwise_disjoint (pieceTail : ℕ) :
    Pairwise fun i j => LatticeDisjoint (uniformExponentPiece x pieceTail i)
      (uniformExponentPiece x pieceTail j) :=
  fun _ _ hij => exponentPiece_disjoint x _ _
    (Nakano.Analysis.Exponent.pairwise_disjoint_uniformInterval p.lower_le_upper pieceTail hij)

theorem sum_uniformExponentPiece_eq_abs (pieceTail : ℕ) :
    ∑ i, uniformExponentPiece x pieceTail i = |x| :=
  sum_exponentPieces_eq_abs x _ _
    (Nakano.Analysis.Exponent.pairwise_disjoint_uniformInterval p.lower_le_upper pieceTail)
    (Nakano.Analysis.Exponent.Icc_subset_iUnion_uniformInterval p.lower_le_upper pieceTail)

theorem sum_realCutModular_uniformExponentPiece (pieceTail : ℕ) :
    ∑ i, (Θ (uniformExponentPiece x pieceTail i)).toReal = (Θ x).toReal := by
  rw [← ENNReal.toReal_sum (fun i _ => (uniformExponentPiece x pieceTail i).finite_modular.ne)]
  exact congrArg ENNReal.toReal (sum_cutModular_exponentPieces x _ _
    (Nakano.Analysis.Exponent.pairwise_disjoint_uniformInterval p.lower_le_upper pieceTail)
    (Nakano.Analysis.Exponent.Icc_subset_iUnion_uniformInterval p.lower_le_upper pieceTail))

theorem weightedDefect_uniformExponentPiece_le (pieceTail : ℕ) (i : Fin (pieceTail + 1))
    {t : ℚ} (ht : 0 < t) :
    let y := uniformExponentPiece x pieceTail i
    WeightedDefect.semanticRaw (WeightedDefect.Window.ofScale (cutExponentInterval p) t ht)
      (Θ y).toReal (Θ ((t : ℝ) • y)).toReal (Θ (((t⁻¹ : ℚ) : ℝ) • y)).toReal ≤
        (Θ y).toReal * (uniformStep p.lower p.upper pieceTail ^ 2 * (Real.log (t : ℝ)) ^ 2 / 4) := by
  let A := uniformInterval p.lower p.upper pieceTail i
  let hA := Nakano.Analysis.Exponent.measurableSet_uniformInterval p.lower p.upper pieceTail i
  let a := uniformBoundary p.lower p.upper pieceTail i
  let b := uniformBoundary p.lower p.upper pieceTail (i + 1)
  have hrange : booleanScalarSupport cSup hcSup (uniformExponentPiece x pieceTail i).scalar ≤
      (booleanScalarEvaluation cSup hcSup p.scalar).value (Icc a b) measurableSet_Icc :=
    (support_exponentPiece_le x A hA).trans (coordinateValue_mono cSup hcSup
      (booleanScalarEvaluation cSup hcSup p.scalar) hA measurableSet_Icc
      fun _ hz => Nakano.Analysis.Exponent.mem_uniformInterval_bounds hz)
  have h := cutModular_weightedDefect_le (uniformExponentPiece x pieceTail i) ht hrange
  have hwidth : b - a = uniformStep p.lower p.upper pieceTail :=
    Nakano.Analysis.Exponent.uniformBoundary_succ_sub p.lower p.upper pieceTail i
  simpa only [hwidth] using h

/-- The manuscript's canonical number of exponent pieces gives a total
weighted defect at most the prescribed tolerance at every named scale. -/
theorem sum_weightedDefect_uniformExponentPiece_le (L : LanguageParameters)
    (hL : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀) {n N : BallRadius} {scaleCount : ℕ}
    (scales : PartitionDefect.ScaleFamily n N scaleCount)
    (epsilon : PositiveRational) (x₀ : ClosedBall X n) (scaleIndex : Fin scaleCount) :
    let pieceTail := partitionPieceTail L (cutExponentInterval p) scales epsilon
    let t := scales.scale scaleIndex
    (∑ i : Fin (pieceTail + 1), let y := uniformExponentPiece x₀.1 pieceTail i
      WeightedDefect.semanticRaw
        (WeightedDefect.Window.ofScale (cutExponentInterval p) t (scales.positive scaleIndex))
        (Θ y).toReal (Θ ((t : ℝ) • y)).toReal (Θ (((t⁻¹ : ℚ) : ℝ) • y)).toReal) ≤
      (epsilon.value : ℝ) := by
  let interval := cutExponentInterval p
  let pieceTail := partitionPieceTail L interval scales epsilon
  let t := scales.scale scaleIndex
  let factor := uniformStep p.lower p.upper pieceTail ^ 2 * Real.log (t : ℝ) ^ 2 / 4
  let bound : ℝ := modularBound L n
  have hbound : 0 < bound := by
    dsimp [bound]
    exact_mod_cast modularBound_pos L n
  have hfactor : factor ≤ (epsilon.value : ℝ) / bound :=
    uniformStep_log_sq_div_four_le L interval scales epsilon pieceTail
      (canonicalUniformStep_le_partitionMesh L interval scales epsilon) scaleIndex
  change _ ≤ (epsilon.value : ℝ)
  calc
    _ ≤ ∑ i : Fin (pieceTail + 1), (Θ (uniformExponentPiece x₀.1 pieceTail i)).toReal * factor :=
      Finset.sum_le_sum fun i _ => weightedDefect_uniformExponentPiece_le x₀.1 pieceTail i (scales.positive scaleIndex)
    _ = (Θ x₀.1).toReal * factor := by
      rw [← Finset.sum_mul, sum_realCutModular_uniformExponentPiece]
    _ ≤ bound * factor := mul_le_mul_of_nonneg_right
      (cutModular_toReal_le_modularBound L hL n x₀) (by dsimp [factor]; positivity)
    _ ≤ bound * ((epsilon.value : ℝ) / bound) := mul_le_mul_of_nonneg_left hfactor hbound.le
    _ = (epsilon.value : ℝ) := by field_simp

end
end NakanoLattices.BooleanNakanoSpace
