import NakanoLattices.Reconstruction.ModelOrderBandMoment
import NakanoLattices.Reconstruction.OrderBandAddition
import NakanoLattices.Reconstruction.OrderBandSimpleApproximation
import NakanoLattices.MeasureAlgebras.PartitionedCoordinates
import NakanoLattices.MeasureAlgebras.BooleanNakanoGauge
import NakanoLattices.MeasureAlgebras.BooleanNakanoPowerLimits

/-! The modular identity for finite disjoint sums on the original principal bands. -/

namespace NakanoLattices

open Axioms2 ConditionalKernelsNondividing Filter GurarijBanachLattice MeasureTheory Set
open ContinuousLogic Nakano.ContinuousLogic BanachLatticeTheory
open scoped ENNReal Topology

noncomputable section

universe v

variable {L : LanguageParameters} {I : WeightedDefect.ExponentInterval}
  {M : Structure.{0, 0, 0, v} (nakanoSignature L)}
  (hM : Theory.Models (reconstructionTheory L I) M.toPrestructure)
  [∀ n, CompleteSpace (M.Carrier n)]

local notation "E" => ClosedBallModel.CompletedSeparatedDirectedPoint (modelReduct hM)

local instance : RealBanachLattice E where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

local instance : ConditionallyCompleteLattice E := modelConditionallyCompleteLattice hM

variable (u : ClosedBallModel.CompletedSeparatedDirectedPoint (modelReduct hM)) (hu : 0 ≤ u)
include hM u hu

set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 800000

local notation "U" => (principalBandSublattice u hu).Space
local notation "Θ" => modelPrincipalBandScalingModular hM u hu
local notation "unit" => principalBandUnit u hu
local notation "ν" => modelOrderBandMeasureData hM u hu
local notation "p" => modelOrderBandExponent hM u hu
local notation "joinSeq" => fun a : ℕ → BandEvents U => ⨆ i, a i
local notation "joinLUB" => fun _ => isLUB_iSup

local instance : RealBanachLattice U := (principalBandSublattice u hu).spaceRealBanachLattice

local instance : ConditionallyCompleteLattice U :=
  conditionallyCompleteLatticeOfDisjointSequences
    (principalBand_disjointSequences_normNull (model_disjointSequences_normNull hM) hu)

/-- The rational cuts of a vector as a scalar on the original complete Boolean band algebra. -/
def modelOrderBand_cutScalar (x : U) :
    letI := modelOrderBandAlgebra hM u hu
    IntrinsicRationalScalar (BandEvents U) ⊥ ⊤ :=
  modelOrderBandCoordinates hM u hu x

theorem modelOrderBand_cutScalar_mono : Monotone (modelOrderBand_cutScalar hM u hu) :=
  BandEvents.orderCoordinates_mono unit hu (modelBandUnit_weak hM u hu)

theorem modelOrderBand_cutScalar_add (x y : U) :
    letI := modelOrderBandAlgebra hM u hu
    modelOrderBand_cutScalar hM u hu (x + y) = booleanScalarAdd joinSeq joinLUB
      (modelOrderBand_cutScalar hM u hu x) (modelOrderBand_cutScalar hM u hu y) :=
  BandEvents.cutScalar_add unit hu (modelBandUnit_weak hM u hu) x y

theorem modelOrderBand_cutScalar_sub (x y : U) :
    letI := modelOrderBandAlgebra hM u hu
    modelOrderBand_cutScalar hM u hu (x - y) = booleanScalarSub joinSeq joinLUB
      (modelOrderBand_cutScalar hM u hu x) (modelOrderBand_cutScalar hM u hu y) :=
  BandEvents.cutScalar_sub unit hu (modelBandUnit_weak hM u hu) x y

theorem modelOrderBand_cutScalar_smul_of_pos (x : U) {t : ℝ} (ht : 0 < t) :
    letI := modelOrderBandAlgebra hM u hu
    modelOrderBand_cutScalar hM u hu (t • x) =
      booleanScalarSmul joinSeq joinLUB t (modelOrderBand_cutScalar hM u hu x) :=
  BandEvents.cutScalar_smul_of_pos unit hu (modelBandUnit_weak hM u hu) x ht

/-- The model's original cut coordinates preserve lattice absolute value. -/
theorem modelOrderBand_cutScalar_abs (x : U) :
    letI := modelOrderBandAlgebra hM u hu
    modelOrderBand_cutScalar hM u hu |x| =
      booleanScalarAbs joinSeq joinLUB (modelOrderBand_cutScalar hM u hu x) :=
  BandEvents.cutScalar_abs unit hu (modelBandUnit_weak hM u hu) x

theorem modelOrderBand_cutScalar_zero :
    letI := modelOrderBandAlgebra hM u hu
    modelOrderBand_cutScalar hM u hu 0 = booleanScalarConst joinSeq joinLUB 0 := by
  letI := modelOrderBandAlgebra hM u hu
  exact BandEvents.cutScalar_zero unit hu (modelBandUnit_weak hM u hu)

/-- Supremum in the original model band gives supremum of its cut scalars. -/
theorem modelOrderBand_cutScalar_isLUB {ι : Type*} [Nonempty ι] (x : ι → U) {y : U}
    (hy : IsLUB (range x) y) :
    IsLUB (range (fun i => modelOrderBand_cutScalar hM u hu (x i)))
      (modelOrderBand_cutScalar hM u hu y) :=
  BandEvents.orderCoordinates_isLUB unit hu (modelBandUnit_weak hM u hu) x hy

private theorem modelOrderBand_value_sum {ι : Type*} (a : ι → BandEvents U)
    (hd : letI := modelOrderBandAlgebra hM u hu; Pairwise fun i j => Disjoint (a i) (a j))
    (c : ι → ℝ) (s : Finset ι) :
    (Θ).value (∑ i ∈ s, c i • modelOrderBandIndicator hM u hu (a i)) =
      ∑ i ∈ s, (Θ).value (c i • modelOrderBandIndicator hM u hu (a i)) := by
  letI := modelOrderBandAlgebra hM u hu
  classical
  let b (i : ι) := c i • modelOrderBandIndicator hM u hu (a i)
  have hb (i : ι) : b i ∈ (a i).1 :=
    (a i).2.smul_mem _ ((a i).positiveProjection_spec (x := unit) (by exact hu)).1
  have hmem (i : ι) (s : Finset ι) (hi : i ∉ s) : (∑ j ∈ s, b j) ∈ ((a i)ᶜ).1 := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using ((a i)ᶜ).2.zero_mem
    | @insert j s hj ih =>
      have hji : j ≠ i := by
        intro e
        subst j
        exact hi (Finset.mem_insert_self _ _)
      have hsub : a j ≤ (a i)ᶜ := le_compl_iff_disjoint_right.mpr (hd hji)
      rw [Finset.sum_insert hj]
      exact ((a i)ᶜ).2.add_mem (hsub (hb j)) (ih fun h => hi (Finset.mem_insert_of_mem h))
  change (Θ).value (∑ i ∈ s, b i) = ∑ i ∈ s, (Θ).value (b i)
  induction s using Finset.induction_on with
  | empty => simp [(Θ).eq_zero_iff 0 |>.mpr rfl]
  | @insert i s hi ih =>
    have h := hmem i s hi
    change (∑ j ∈ s, b j) ∈ latticeDisjointComplement (a i).1 at h
    rw [Finset.sum_insert hi, Finset.sum_insert hi, (Θ).disjoint_add (h (hb i)).symm, ih]

private theorem modelOrderBand_indicator_power_integral (A : BandEvents U) (c : ℝ) (hc : 0 ≤ c) :
    (∫⁻ q, ENNReal.ofReal (|c| ^ max 1 q) ∂modelOrderBand_exponentDistribution hM u hu A) =
      ENNReal.ofReal ((Θ).value (c • modelOrderBandIndicator hM u hu A)) := by
  let ρ := modelOrderBand_exponentDistribution hM u hu A
  rcases hc.eq_or_lt with hzero | hpos
  · have hpower (q : ℝ) : (0 : ℝ) ^ max 1 q = 0 :=
      Real.zero_rpow (zero_lt_one.trans_le (le_max_left 1 q)).ne'
    simp [← hzero, hpower, (Θ).eq_zero_iff 0 |>.mpr rfl]
  have he : (∫⁻ q, ENNReal.ofReal (|c| ^ max 1 q) ∂ρ) =
      ∫⁻ q, ENNReal.ofReal (Real.exp (Real.log c * q)) ∂ρ := by
    apply lintegral_congr_ae
    filter_upwards [modelOrderBand_exponentDistribution_ae_mem hM u hu A] with q hq
    rw [abs_of_nonneg hc, max_eq_right (I.one_le_lower.trans hq.1),
      Real.rpow_def_of_pos hpos]
  rw [he, ← ofReal_integral_eq_lintegral_ofReal
    (modelOrderBand_integrable_exp_mul hM u hu A (Real.log c))
    (ae_of_all _ fun _ => Real.exp_nonneg _)]
  change ENNReal.ofReal (modelOrderBand_integralMoment hM u hu A (Real.log c)) = _
  rw [← modelOrderBand_indicatorMoment, exponentialProfile, Real.exp_log hpos]

/-- The original modular agrees with the Boolean integral modular for a
nonnegative simple vector whose indicators form a finite partition. -/
theorem modelOrderBand_simpleModular_of_cover {ι : Type*} [Fintype ι]
    (a : ι → BandEvents U)
    (hd : letI := modelOrderBandAlgebra hM u hu; Pairwise fun i j => Disjoint (a i) (a j))
    (hcover : letI := modelOrderBandAlgebra hM u hu; (⨆ i, a i) = ⊤)
    (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) :
    letI := modelOrderBandAlgebra hM u hu
    let x := ∑ i, c i • modelOrderBandIndicator hM u hu (a i)
    booleanNakanoModular joinSeq joinLUB ν (modelOrderBand_cutScalar hM u hu x) p =
      ENNReal.ofReal ((Θ).value x) := by
  letI := modelOrderBandAlgebra hM u hu
  let x := ∑ i, c i • modelOrderBandIndicator hM u hu (a i)
  let β := booleanScalarEvaluation joinSeq joinLUB p
  let f (i : ι) (q : ℝ) : ℝ × ℝ := (c i, q)
  have hf (i : ι) : Measurable (f i) := measurable_prodMk_left
  let γ := partitionedCoordinateEvaluation β a hd hcover f hf
  have hx : (coordinateScalar γ joinLUB Prod.fst measurable_fst).toRational =
      modelOrderBand_cutScalar hM u hu x := by
    apply IntrinsicRationalScalar.ext
    intro q
    change (⨆ i, a i ⊓ β.value (f i ⁻¹' (Prod.fst ⁻¹' Ioi (q : ℝ)))
      (hf i (measurable_fst measurableSet_Ioi))) = BandEvents.upperCut unit x q
    rw [show BandEvents.upperCut unit x q = ⨆ i, if (q : ℝ) < c i then a i else ⊥ from
      BandEvents.upperCut_sum_indicator_of_cover (u := unit) (by exact hu)
        (modelBandUnit_weak hM u hu) a hd hcover c q]
    apply iSup_congr
    intro i
    by_cases h : (q : ℝ) < c i
    · have he : f i ⁻¹' (Prod.fst ⁻¹' Ioi (q : ℝ)) = univ := by ext z; simp [f, h]
      have hval : β.value (f i ⁻¹' (Prod.fst ⁻¹' Ioi (q : ℝ)))
          (hf i (measurable_fst measurableSet_Ioi)) = β.value univ MeasurableSet.univ := by congr 1
      rw [hval, β.map_univ, inf_top_eq, if_pos h]
    · have he : f i ⁻¹' (Prod.fst ⁻¹' Ioi (q : ℝ)) = ∅ := by ext z; simp [f, h]
      have hval : β.value (f i ⁻¹' (Prod.fst ⁻¹' Ioi (q : ℝ)))
          (hf i (measurable_fst measurableSet_Ioi)) = β.value ∅ MeasurableSet.empty := by congr 1
      rw [hval, β.map_empty, inf_bot_eq, if_neg h]
  have hp : (coordinateScalar γ joinLUB Prod.snd measurable_snd).toRational = p := by
    apply IntrinsicRationalScalar.ext
    intro q
    change (⨆ i, a i ⊓ β.value (Ioi (q : ℝ)) measurableSet_Ioi) = (p).cut q
    rw [← iSup_inf_eq, hcover, top_inf_eq]
    exact booleanScalarEvaluation_cut joinSeq joinLUB p q
  let G (z : ℝ × ℝ) := ENNReal.ofReal (|z.1| ^ max 1 z.2)
  have hcoords : Measurable (fun z : ℝ × ℝ => (![z.1, z.2] : Fin 2 → ℝ)) := by
    apply measurable_pi_iff.mpr
    intro i
    fin_cases i
    · exact measurable_fst
    · exact measurable_snd
  have hG : Measurable G :=
    continuous_intrinsicVariablePowerGate.measurable.ennreal_ofReal.comp hcoords
  change booleanNakanoModular joinSeq joinLUB ν (modelOrderBand_cutScalar hM u hu x) p =
    ENNReal.ofReal ((Θ).value x)
  rw [← hx, ← hp,
    booleanNakanoModular_coordinate joinSeq joinLUB ν γ Prod.fst Prod.snd measurable_fst measurable_snd]
  change (∫⁻ z, G z ∂coordinateDistribution γ joinLUB ν) = _
  rw [coordinateDistribution_partitionedCoordinateEvaluation β ν a hd hcover f hf,
    lintegral_finset_sum_measure]
  have hpiece (i : ι) : (∫⁻ z, G z ∂Measure.map (f i) (coordinateEventDistribution β ν (a i))) =
      ENNReal.ofReal ((Θ).value (c i • modelOrderBandIndicator hM u hu (a i))) := by
    rw [lintegral_map hG (hf i)]
    exact modelOrderBand_indicator_power_integral hM u hu (a i) (c i) (hc i)
  simp_rw [hpiece]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (Θ).nonneg _)]
  exact congrArg ENNReal.ofReal (modelOrderBand_value_sum hM u hu a hd c Finset.univ).symm

/-- The principal-band modular identity for any finite disjoint
nonnegative simple sum. A zero coefficient on the complementary band
accounts for the part outside the support. -/
theorem modelOrderBand_simpleModular {ι : Type*} [Fintype ι]
    (a : ι → BandEvents U)
    (hd : letI := modelOrderBandAlgebra hM u hu; Pairwise fun i j => Disjoint (a i) (a j))
    (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) :
    letI := modelOrderBandAlgebra hM u hu
    let x := ∑ i, c i • modelOrderBandIndicator hM u hu (a i)
    booleanNakanoModular joinSeq joinLUB ν (modelOrderBand_cutScalar hM u hu x) p =
      ENNReal.ofReal ((Θ).value x) := by
  letI := modelOrderBandAlgebra hM u hu
  let b (o : Option ι) := o.elim (⨆ i, a i)ᶜ a
  let d (o : Option ι) := o.elim (0 : ℝ) c
  have hbd : Pairwise fun i j => Disjoint (b i) (b j) := by
    intro i j hij
    cases i with
    | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some j =>
        exact (disjoint_compl_left : Disjoint (⨆ i, a i)ᶜ (⨆ i, a i)).mono_right (le_iSup a j)
    | some i =>
      cases j with
      | none =>
        exact (disjoint_compl_right : Disjoint (⨆ i, a i) (⨆ i, a i)ᶜ).mono_left (le_iSup a i)
      | some j => exact hd (fun e => hij (congrArg Option.some e))
  have hcover : (⨆ i, b i) = ⊤ := by
    rw [iSup_option]
    exact compl_sup_eq_top
  have hdc (o : Option ι) : 0 ≤ d o := by cases o <;> first | exact le_rfl | exact hc _
  have h := modelOrderBand_simpleModular_of_cover hM u hu b hbd hcover d hdc
  simpa only [Fintype.sum_option, b, d, Option.elim_none, Option.elim_some, zero_smul, zero_add] using h

/-- For a nonnegative model band vector, the simple modular identity holds along an
increasing norm approximation whose original cut scalars have the required supremum. -/
theorem modelOrderBand_exists_simpleApproximation {x : U} (hx : 0 ≤ x) :
    letI := modelOrderBandAlgebra hM u hu
    ∃ y : ℕ → U, (∀ n, 0 ≤ y n) ∧ Monotone y ∧ Tendsto y atTop (𝓝 x) ∧
      IsLUB (range (fun n => modelOrderBand_cutScalar hM u hu (y n)))
        (modelOrderBand_cutScalar hM u hu x) ∧
      ∀ n, booleanNakanoModular joinSeq joinLUB ν (modelOrderBand_cutScalar hM u hu (y n)) p =
        ENNReal.ofReal ((Θ).value (y n)) := by
  letI := modelOrderBandAlgebra hM u hu
  obtain ⟨y, hy, hmono, hlim, hsup⟩ := BandEvents.exists_monotone_nonnegativeSimple
    (principalBand_disjointSequences_normNull (model_disjointSequences_normNull hM) hu)
    (u := unit) hu (modelBandUnit_weak hM u hu) hx
  refine ⟨y, fun n => (hy n).nonneg hu, hmono, hlim,
    modelOrderBand_cutScalar_isLUB hM u hu y hsup, fun n => ?_⟩
  obtain ⟨_, a, c, hd, hcover, hc, he⟩ := hy n
  rw [he]
  exact modelOrderBand_simpleModular_of_cover hM u hu a hd hcover c hc

/-- The original modular of a nonnegative vector is the Boolean integral of its
variable power with the recovered exponent. -/
theorem modelOrderBand_modular_nonneg {x : U} (hx : 0 ≤ x) :
    letI := modelOrderBandAlgebra hM u hu
    booleanNakanoModular joinSeq joinLUB ν (modelOrderBand_cutScalar hM u hu x) p =
      ENNReal.ofReal ((Θ).value x) := by
  letI := modelOrderBandAlgebra hM u hu
  obtain ⟨y, hy, hmono, hlim, hsup, hsimple⟩ := modelOrderBand_exists_simpleApproximation hM u hu hx
  have hzero (n : ℕ) : booleanScalarConst joinSeq joinLUB 0 ≤
      modelOrderBand_cutScalar hM u hu (y n) := by
    rw [← modelOrderBand_cutScalar_zero hM u hu]
    exact modelOrderBand_cutScalar_mono hM u hu (hy n)
  have hintegral := booleanNakanoModular_tendsto_of_monotone joinSeq joinLUB ν p
    (fun n => modelOrderBand_cutScalar hM u hu (y n)) hzero
    ((modelOrderBand_cutScalar_mono hM u hu).comp hmono) hsup
  have hsource := ENNReal.tendsto_ofReal (((Θ).continuous.tendsto x).comp hlim)
  exact tendsto_nhds_unique hintegral (hsource.congr fun n => (hsimple n).symm)

/-- The modular on the original model principal band is the Boolean integral
of the absolute value of its cut scalar raised to the recovered exponent. -/
theorem modelOrderBand_modular (x : U) :
    letI := modelOrderBandAlgebra hM u hu
    booleanNakanoModular joinSeq joinLUB ν (modelOrderBand_cutScalar hM u hu x) p =
      ENNReal.ofReal ((Θ).value x) := by
  letI := modelOrderBandAlgebra hM u hu
  have habs : (Θ).value |x| = (Θ).value x := le_antisymm
    ((Θ).monotone_abs (abs_abs x).le) ((Θ).monotone_abs (abs_abs x).symm.le)
  calc
    _ = booleanNakanoModular joinSeq joinLUB ν
        (booleanScalarAbs joinSeq joinLUB (modelOrderBand_cutScalar hM u hu x)) p :=
      (booleanNakanoModular_abs joinSeq joinLUB ν (modelOrderBand_cutScalar hM u hu x) p).symm
    _ = ENNReal.ofReal ((Θ).value |x|) := by
      rw [← modelOrderBand_cutScalar_abs hM u hu x]
      exact modelOrderBand_modular_nonneg hM u hu (abs_nonneg x)
    _ = _ := congrArg ENNReal.ofReal habs

/-- Real-valued form of the original principal-band modular identity. -/
theorem modelOrderBand_modular_toReal (x : U) :
    letI := modelOrderBandAlgebra hM u hu
    (booleanNakanoModular joinSeq joinLUB ν (modelOrderBand_cutScalar hM u hu x) p).toReal =
      (Θ).value x := by
  letI := modelOrderBandAlgebra hM u hu
  rw [modelOrderBand_modular hM u hu x, ENNReal.toReal_ofReal ((Θ).nonneg x)]

/-- At every positive real scale, the Boolean modular sublevel is the original
norm sublevel, using the original cut scalar and recovered exponent. -/
theorem modelOrderBand_norm_le_iff_modular_inv_smul_le_one (x : U) {t : ℝ} (ht : 0 < t) :
    letI := modelOrderBandAlgebra hM u hu
    ‖x‖ ≤ t ↔ booleanNakanoModular joinSeq joinLUB ν
      (booleanScalarSmul joinSeq joinLUB t⁻¹ (modelOrderBand_cutScalar hM u hu x)) p ≤ 1 := by
  letI := modelOrderBandAlgebra hM u hu
  rw [← modelOrderBand_cutScalar_smul_of_pos hM u hu x (inv_pos.mpr ht),
    modelOrderBand_modular hM u hu, ENNReal.ofReal_le_one]
  change ‖x.1‖ ≤ t ↔ modelModular hM (t⁻¹ • x.1) ≤ 1
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), inv_mul_le_one₀ ht] using
    model_norm_le_one_iff_modular_le_one hM (t⁻¹ • x.1)

/-- The original principal-band norm equals the Luxemburg gauge on its Boolean
coordinates, including the zero vector. -/
theorem modelOrderBand_luxemburgGauge_eq_norm (x : U) :
    letI := modelOrderBandAlgebra hM u hu
    booleanNakanoLuxemburgGauge joinSeq joinLUB ν (modelOrderBand_cutScalar hM u hu x) p = ‖x‖ := by
  letI := modelOrderBandAlgebra hM u hu
  let S := {t : ℝ | 0 < t ∧ booleanNakanoModular joinSeq joinLUB ν
    (booleanScalarSmul joinSeq joinLUB t⁻¹ (modelOrderBand_cutScalar hM u hu x)) p ≤ 1}
  have hS (t : ℝ) : t ∈ S ↔ 0 < t ∧ ‖x‖ ≤ t := by
    constructor
    · rintro ⟨ht, hm⟩
      exact ⟨ht, (modelOrderBand_norm_le_iff_modular_inv_smul_le_one hM u hu x ht).mpr hm⟩
    · rintro ⟨ht, hn⟩
      exact ⟨ht, (modelOrderBand_norm_le_iff_modular_inv_smul_le_one hM u hu x ht).mp hn⟩
  change sInf S = ‖x‖
  have hlub : IsGLB S ‖x‖ := by
    refine ⟨fun t ht => ((hS t).mp ht).2, ?_⟩
    intro y hy
    by_contra! hyx
    obtain ⟨r, hxr, hry⟩ := exists_between hyx
    exact hry.not_ge (hy ((hS r).mpr ⟨(norm_nonneg x).trans_lt hxr, hxr.le⟩))
  exact hlub.csInf_eq ⟨‖x‖ + 1, (hS _).mpr ⟨by positivity, le_add_of_nonneg_right zero_le_one⟩⟩

/-- The Luxemburg gauge of the Boolean difference gives the distance of the
original vectors in the principal band. -/
theorem modelOrderBand_luxemburgGauge_sub_eq_dist (x y : U) :
    letI := modelOrderBandAlgebra hM u hu
    booleanNakanoLuxemburgGauge joinSeq joinLUB ν
      (booleanScalarSub joinSeq joinLUB (modelOrderBand_cutScalar hM u hu x)
        (modelOrderBand_cutScalar hM u hu y)) p = dist x y := by
  letI := modelOrderBandAlgebra hM u hu
  rw [← modelOrderBand_cutScalar_sub hM u hu x y,
    modelOrderBand_luxemburgGauge_eq_norm hM u hu]
  change ‖x.1 - y.1‖ = dist x.1 y.1
  exact (dist_eq_norm x.1 y.1).symm

/-- The cut coordinates recover the order of the model principal band. -/
theorem modelOrderBand_cutScalar_le_iff (x y : U) :
    modelOrderBand_cutScalar hM u hu x ≤ modelOrderBand_cutScalar hM u hu y ↔ x ≤ y :=
  BandEvents.cutScalar_le_iff unit hu (modelBandUnit_weak hM u hu) x y

theorem modelOrderBand_cutScalar_injective : Function.Injective (modelOrderBand_cutScalar hM u hu) :=
  fun x y h => le_antisymm ((modelOrderBand_cutScalar_le_iff hM u hu x y).mp h.le)
    ((modelOrderBand_cutScalar_le_iff hM u hu y x).mp h.ge)

end
end NakanoLattices
