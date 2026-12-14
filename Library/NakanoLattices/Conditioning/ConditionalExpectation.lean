import NakanoLattices.Conditioning.BoundedDensity
import NakanoLattices.MeasureAlgebras.BooleanScalarTransport
import NakanoLattices.MeasureAlgebras.FiniteBooleanJoins

/-! Conditional expectation of bounded scalars on the original Boolean measure algebra. -/

namespace NakanoLattices

open Filter MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joinSeq" => fun a : ℕ → C => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "Mass" => BooleanSigmaMeasureData C joinSeq
local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤
local notation "const" => booleanScalarConst joinSeq joinLUB
local notation "weight" => booleanWeightedEventMass joinSeq joinLUB
local notation "sub" => booleanScalarSub joinSeq joinLUB
local notation "neg" => booleanScalarNeg joinSeq joinLUB

/-- The original scalar lies between the two constant bounds. -/
def BooleanScalarBoundedBy (M : ℝ≥0) (f : Scalar) : Prop :=
  const (-(M : ℝ)) ≤ f ∧ f ≤ const (M : ℝ)

/-- Conditioning measurability and equality of integrals on conditioning events. -/
def IsBooleanConditionalExpectation (μ : Mass) (H : BooleanSubalgebra C) (f g : Scalar) : Prop :=
  (∀ q : ℚ, g.cut q ∈ H) ∧
    ∀ a ∈ H, booleanSignedEventIntegral μ g a = booleanSignedEventIntegral μ f a

section Coordinate

variable {Z : Type*} [MeasurableSpace Z]

/-- An inequality almost everywhere for the full value law gives the
corresponding order inequality on the original cuts. -/
theorem coordinateScalar_le_of_ae (μ : Mass)
    (β : SigmaBooleanEvaluation Z C joinSeq) {f g : Z → ℝ} (hf : Measurable f) (hg : Measurable g)
    (h : f ≤ᵐ[coordinateEventDistribution β μ ⊤] g) :
    (coordinateScalar β joinLUB f hf).toRational ≤ (coordinateScalar β joinLUB g hg).toRational := by
  change ∀ᵐ z ∂coordinateEventDistribution β μ ⊤, f z ≤ g z at h
  rw [ae_iff] at h
  simp only [not_le] at h
  rw [coordinateEventDistribution_apply β μ ⊤ (measurableSet_lt hg hf), top_inf_eq] at h
  exact (coordinateScalar_le_iff joinSeq joinLUB β _ _ hf hg).mpr
    ((μ.mass_eq_zero_iff _).mp h)

/-- A bounded scalar is integrable against each original event's value law. -/
theorem eventCoordinate_integrable (μ : Mass) (hμ : μ.mass ⊤ ≠ ∞)
    (β : SigmaBooleanEvaluation Z C joinSeq) (a : C) {f : Z → ℝ} (hf : Measurable f)
    {M : ℝ≥0} (h : BooleanScalarBoundedBy M ((coordinateScalar β joinLUB f hf).toRational)) : Integrable f (coordinateEventDistribution β μ a) := by
  letI := isFiniteMeasure_coordinateEventDistribution β μ hμ a
  have hlo : (fun _ => -(M : ℝ)) ≤ᵐ[coordinateEventDistribution β μ a] f :=
    coordinateEventDistribution_ae_le β μ a measurable_const hf (by
      exact (booleanScalarConst_coordinate joinSeq joinLUB β (-(M : ℝ))).ge.trans h.1)
  have hhi : f ≤ᵐ[coordinateEventDistribution β μ a] (fun _ => (M : ℝ)) :=
    coordinateEventDistribution_ae_le β μ a hf measurable_const (by
      exact h.2.trans (booleanScalarConst_coordinate joinSeq joinLUB β (M : ℝ)).le)
  refine (integrable_const (M : ℝ)).mono' hf.aestronglyMeasurable ?_
  filter_upwards [hlo, hhi] with z hz hw
  exact (Real.norm_eq_abs _).trans_le (abs_le.mpr ⟨hz, hw⟩)

end Coordinate

private theorem coord_id (f : Scalar) :
    (coordinateScalar (booleanScalarEvaluation joinSeq joinLUB f) joinLUB id
      measurable_id).toRational = f :=
  IntrinsicRationalScalar.ext (booleanScalarEvaluation_cut joinSeq joinLUB f)

/-- A scalar upper bound controls the positive-part integral on each event. -/
theorem booleanWeightedEventMass_le (μ : Mass) (f : Scalar) (M : ℝ≥0)
    (h : f ≤ const (M : ℝ)) (a : C) :
    weight μ f a ≤ (M : ℝ≥0∞) * μ.mass a := by
  let β := booleanScalarEvaluation joinSeq joinLUB f
  have hb : id ≤ᵐ[coordinateEventDistribution β μ a] (fun _ => (M : ℝ)) :=
    coordinateEventDistribution_ae_le β μ a measurable_id measurable_const (by
      exact (coord_id f).le.trans (h.trans (booleanScalarConst_coordinate joinSeq joinLUB β (M : ℝ)).le))
  unfold booleanWeightedEventMass
  calc
    _ = ∫⁻ x, ENNReal.ofReal (id x) ∂coordinateEventDistribution β μ a := by
      rw [← booleanPositiveIntegral_on_coordinate β μ a id measurable_id, coord_id]
    _ ≤ ∫⁻ _ : ℝ, (M : ℝ≥0∞) ∂coordinateEventDistribution β μ a := by
      apply lintegral_mono_ae
      filter_upwards [hb] with x hx
      simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hx
    _ = _ := by rw [lintegral_const, coordinateEventDistribution_univ]

private theorem neg_le_bound (μ : Mass) (f : Scalar) (M : ℝ≥0) (h : const (-(M : ℝ)) ≤ f) :
    neg f ≤ const (M : ℝ) := by
  let β := booleanScalarEvaluation joinSeq joinLUB f
  have hb : (fun _ => -(M : ℝ)) ≤ᵐ[coordinateEventDistribution β μ ⊤] id :=
    coordinateEventDistribution_ae_le β μ ⊤ measurable_const measurable_id (by
      exact (booleanScalarConst_coordinate joinSeq joinLUB β (-(M : ℝ))).ge.trans (h.trans (coord_id f).ge))
  rw [← coord_id f, booleanScalarNeg_coordinate, booleanScalarConst_coordinate joinSeq joinLUB β]
  apply coordinateScalar_le_of_ae μ β measurable_id.neg measurable_const
  filter_upwards [hb] with x hx
  change -x ≤ (M : ℝ)
  change -(M : ℝ) ≤ x at hx
  linarith

private theorem boundedSub_of_nonneg (μ : Mass) (x y : Scalar) (M : ℝ≥0)
    (hx : const 0 ≤ x ∧ x ≤ const (M : ℝ)) (hy : const 0 ≤ y ∧ y ≤ const (M : ℝ)) :
    BooleanScalarBoundedBy M (sub x y) := by
  let u : Fin 2 → Scalar := ![x, y]
  let β := intrinsicJointBorel joinSeq joinLUB u
  let F : (Fin 2 → ℝ) → ℝ := Function.eval 0
  let G : (Fin 2 → ℝ) → ℝ := Function.eval 1
  have hF : Measurable F := measurable_pi_apply 0
  have hG : Measurable G := measurable_pi_apply 1
  have heF : (coordinateScalar β joinLUB F hF).toRational = x :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut joinSeq joinLUB u 0)
  have heG : (coordinateScalar β joinLUB G hG).toRational = y :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut joinSeq joinLUB u 1)
  have hlo (V : (Fin 2 → ℝ) → ℝ) (hV : Measurable V)
      (h : const 0 ≤ (coordinateScalar β joinLUB V hV).toRational) :
      0 ≤ᵐ[coordinateEventDistribution β μ ⊤] V :=
    coordinateEventDistribution_ae_le β μ ⊤ measurable_const hV
      ((booleanScalarConst_coordinate joinSeq joinLUB β 0).ge.trans h)
  have hhi (V : (Fin 2 → ℝ) → ℝ) (hV : Measurable V)
      (h : (coordinateScalar β joinLUB V hV).toRational ≤ const (M : ℝ)) :
      V ≤ᵐ[coordinateEventDistribution β μ ⊤] (fun _ => (M : ℝ)) :=
    coordinateEventDistribution_ae_le β μ ⊤ hV measurable_const
      (h.trans (booleanScalarConst_coordinate joinSeq joinLUB β (M : ℝ)).le)
  unfold BooleanScalarBoundedBy
  rw [← heF, ← heG, booleanScalarSub_coordinate, booleanScalarConst_coordinate joinSeq joinLUB β,
    booleanScalarConst_coordinate joinSeq joinLUB β]
  constructor
  · apply coordinateScalar_le_of_ae μ β measurable_const (hF.sub hG)
    filter_upwards [hlo F hF (by rw [heF]; exact hx.1), hhi G hG (by rw [heG]; exact hy.2)] with z hz hw
    change 0 ≤ F z at hz
    linarith
  · apply coordinateScalar_le_of_ae μ β (hF.sub hG) measurable_const
    filter_upwards [hhi F hF (by rw [heF]; exact hx.2), hlo G hG (by rw [heG]; exact hy.1)] with z hz hw
    change 0 ≤ G z at hw
    linarith

private theorem eventIntegral_sub_of_nonneg (μ : Mass) (hμ : μ.mass ⊤ ≠ ∞) (x y : Scalar) (M : ℝ≥0)
    (hx : const 0 ≤ x ∧ x ≤ const (M : ℝ)) (hy : const 0 ≤ y ∧ y ≤ const (M : ℝ)) (a : C) :
    booleanSignedEventIntegral μ (sub x y) a = (weight μ x a).toReal - (weight μ y a).toReal := by
  let u : Fin 2 → Scalar := ![x, y]
  let β := intrinsicJointBorel joinSeq joinLUB u
  let F : (Fin 2 → ℝ) → ℝ := Function.eval 0
  let G : (Fin 2 → ℝ) → ℝ := Function.eval 1
  have hF : Measurable F := measurable_pi_apply 0
  have hG : Measurable G := measurable_pi_apply 1
  have heF : (coordinateScalar β joinLUB F hF).toRational = x :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut joinSeq joinLUB u 0)
  have heG : (coordinateScalar β joinLUB G hG).toRational = y :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut joinSeq joinLUB u 1)
  have hlo (V : (Fin 2 → ℝ) → ℝ) (hV : Measurable V)
      (h : const 0 ≤ (coordinateScalar β joinLUB V hV).toRational) :
      0 ≤ᵐ[coordinateEventDistribution β μ a] V :=
    coordinateEventDistribution_ae_le β μ a measurable_const hV
      ((booleanScalarConst_coordinate joinSeq joinLUB β 0).ge.trans h)
  have hconst : const (-(M : ℝ)) ≤ (const 0 : Scalar) := by
    intro q
    simp only [booleanScalarConst_cut]
    split_ifs with h₁ h₂ h₂
    all_goals try simp
    linarith [M.coe_nonneg]
  have hFI := eventCoordinate_integrable μ hμ β a hF
    (M := M) (by rw [heF]; exact ⟨hconst.trans hx.1, hx.2⟩)
  have hGI := eventCoordinate_integrable μ hμ β a hG
    (M := M) (by rw [heG]; exact ⟨hconst.trans hy.1, hy.2⟩)
  rw [← heF, ← heG, booleanScalarSub_coordinate, booleanSignedEventIntegral_coordinate β μ a
    _ (hF.sub hG) (hFI.sub hGI), integral_sub hFI hGI]
  unfold booleanWeightedEventMass
  rw [booleanPositiveIntegral_on_coordinate β μ a F hF, booleanPositiveIntegral_on_coordinate β μ a G hG,
    integral_eq_lintegral_of_nonneg_ae (hlo F hF (by rw [heF]; exact hx.1)) hF.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (hlo G hG (by rw [heG]; exact hy.1)) hG.aestronglyMeasurable]

section Conditioning

/-- The cuts of scalars measurable over a conditioning algebra generate
their joint Borel values inside that same algebra. -/
theorem conditioning_jointBorelValue_mem (μ : Mass) (hμ : μ.mass ⊤ ≠ ∞)
    (H : BooleanSubalgebra C) (hH : IsCountableSupClosed joinSeq H)
    {ι : Type*} [Countable ι] (f : ι → Scalar) (hf : ∀ i q, (f i).cut q ∈ H)
    {A : Set (ι → ℝ)} (hA : MeasurableSet A) :
    (intrinsicJointBorel joinSeq joinLUB f).value A hA ∈ H := by
  let hSup := sigmaBooleanSubalgebraSup joinSeq H hH
  have hLUB := sigmaBooleanSubalgebraSup_isLUB joinSeq joinLUB H hH
  let ν := sigmaBooleanSubalgebraMeasureData joinSeq μ H hH
  have hj := finiteBoolean_leftOrdContinuous hSup hLUB ν hμ joinSeq joinLUB H.subtype
    (fun _ => rfl)
  let J := intrinsicScalarMap H.subtype hj
  let lift (i : ι) : IntrinsicRationalScalar H ⊥ ⊤ :=
    ⟨fun q => ⟨(f i).cut q, hf i q⟩, (f i).antitone_cut,
      fun q => ⟨fun _ ⟨r, hr⟩ => hr ▸ ((f i).rounded q).1 (mem_range_self r),
        fun b hb => ((f i).rounded q).2 (by rintro _ ⟨r, rfl⟩; exact hb (mem_range_self r))⟩,
      ⟨fun _ _ => le_top, fun b hb =>
        (f i).exhaustive.2 (by rintro _ ⟨r, rfl⟩; exact hb (mem_range_self r))⟩,
      ⟨fun _ _ => bot_le, fun b hb =>
        (f i).finite.2 (by rintro _ ⟨r, rfl⟩; exact hb (mem_range_self r))⟩⟩
  have ht : (fun i => J (lift i)) = f := funext fun _ =>
    IntrinsicRationalScalar.ext fun _ => rfl
  rw [← ht, intrinsicScalarMap_jointBorelValue hSup joinSeq hLUB joinLUB H.subtype hj]
  exact Subtype.property _

/-- Integrating the positive part of a bounded scalar over conditioning events
gives a dominated charge. Its density has its cuts in the conditioning algebra. -/
theorem exists_booleanConditioningPositiveDensity (μ : Mass) (hμ : μ.mass ⊤ ≠ ∞)
    (H : BooleanSubalgebra C) (hH : IsCountableSupClosed joinSeq H) (f : Scalar) (M : ℝ≥0)
    (hf : f ≤ const (M : ℝ)) :
    ∃ g : Scalar, (const 0 ≤ g ∧ g ≤ const (M : ℝ)) ∧
      (∀ q : ℚ, g.cut q ∈ H) ∧ ∀ a ∈ H, weight μ g a = weight μ f a := by
  let hSup := sigmaBooleanSubalgebraSup joinSeq H hH
  have hLUB := sigmaBooleanSubalgebraSup_isLUB joinSeq joinLUB H hH
  let ν := sigmaBooleanSubalgebraMeasureData joinSeq μ H hH
  letI : CompleteBooleanAlgebra H := finiteBooleanComplete hSup hLUB ν hμ
  have heq (u : ℕ → H) : (⨆ n, u n) = hSup u := isLUB_iSup.unique (hLUB u)
  let ν' : BooleanSigmaMeasureData H (fun u : ℕ → H => ⨆ n, u n) :=
    ⟨ν.mass, ν.mass_eq_zero_iff, fun u hu => (congrArg ν.mass (heq u)).trans (ν.mass_disjointSup u hu)⟩
  have hmap (u : ℕ → H) : H.subtype (⨆ n, u n) = ⨆ n, H.subtype (u n) :=
    congrArg Subtype.val (heq u)
  have hj := finiteBoolean_leftOrdContinuous (fun u : ℕ → H => ⨆ n, u n) joinLUB ν' hμ
    joinSeq joinLUB H.subtype hmap
  let J := intrinsicScalarMap H.subtype hj
  have hconst (t : ℝ) : J (booleanScalarConst (fun u : ℕ → H => ⨆ n, u n) joinLUB t) =
      const t := by
    apply IntrinsicRationalScalar.ext
    intro q
    change H.subtype ((booleanScalarConst _ joinLUB t).cut q) = (const t).cut q
    simp only [booleanScalarConst_cut]
    split <;> simp
  let charge (a : H) := weight μ f a.1
  have hzero : charge ⊥ = 0 :=
    (booleanWeightedEventMass_eq_zero_iff joinSeq joinLUB μ f ⊥).mpr (bot_inf_eq _)
  have hadd (u : ℕ → H) (hu : Pairwise fun i j => Disjoint (u i) (u j)) :
      charge (⨆ n, u n) = ∑' n, charge (u n) := by
    change weight μ f (H.subtype (⨆ n, u n)) = _
    rw [hmap]
    exact booleanWeightedEventMass_disjointSup joinSeq joinLUB μ f (fun n => (u n).1)
      (fun i j hij => disjoint_iff.mpr (congrArg Subtype.val (disjoint_iff.mp (hu hij))))
  obtain ⟨g, hg₀, hg₁, hg⟩ := exists_booleanBoundedDensity ν' hμ charge hzero hadd M
    (fun a => booleanWeightedEventMass_le μ f M hf a.1)
  refine ⟨J g, ⟨?_, ?_⟩, fun q => (g.cut q).2, ?_⟩
  · rw [← hconst]
    exact intrinsicScalarMap_monotone H.subtype hj hg₀
  · rw [← hconst]
    exact intrinsicScalarMap_monotone H.subtype hj hg₁
  · intro a ha
    let b : H := ⟨a, ha⟩
    have h := hg b
    rw [booleanWeightedEventMass_eq_lintegral] at h ⊢
    refine (lintegral_congr fun t => ?_).trans h
    rw [intrinsicScalarMap_booleanRealCut _ _ joinLUB joinLUB H.subtype hj]
    rfl

private theorem exists_boundedConditionalExpectation (μ : Mass) (hμ : μ.mass ⊤ ≠ ∞)
    (H : BooleanSubalgebra C) (hH : IsCountableSupClosed joinSeq H) (f : Scalar) (M : ℝ≥0)
    (hf : BooleanScalarBoundedBy M f) :
    ∃ g : Scalar, BooleanScalarBoundedBy M g ∧ IsBooleanConditionalExpectation μ H f g := by
  obtain ⟨x, hx, hxH, hxint⟩ := exists_booleanConditioningPositiveDensity μ hμ H hH f M hf.2
  obtain ⟨y, hy, hyH, hyint⟩ :=
    exists_booleanConditioningPositiveDensity μ hμ H hH (neg f) M (neg_le_bound μ f M hf.1)
  refine ⟨sub x y, boundedSub_of_nonneg μ x y M hx hy, ?_, ?_⟩
  · intro q
    rw [booleanScalarSub, intrinsicJointBorelApply_cut]
    apply conditioning_jointBorelValue_mem μ hμ H hH
    intro i r
    fin_cases i
    · exact hxH r
    · exact hyH r
  · intro a ha
    rw [eventIntegral_sub_of_nonneg μ hμ x y M hx hy, hxint a ha, hyint a ha]
    rfl

end Conditioning

/-- Order between bounded conditioning-measurable scalars is detected by
order between their signed integrals on conditioning events. -/
theorem boundedScalar_le_of_eventTests (μ : Mass) (hμ : μ.mass ⊤ ≠ ∞)
    (H : BooleanSubalgebra C) {f g : Scalar}
    {M N : ℝ≥0} (hf : BooleanScalarBoundedBy M f) (hg : BooleanScalarBoundedBy N g)
    (hfH : ∀ q, f.cut q ∈ H) (hgH : ∀ q, g.cut q ∈ H)
    (htest : ∀ a ∈ H, booleanSignedEventIntegral μ f a ≤ booleanSignedEventIntegral μ g a) :
    f ≤ g := by
  let u : Fin 2 → Scalar := ![f, g]
  let β := intrinsicJointBorel joinSeq joinLUB u
  let F : (Fin 2 → ℝ) → ℝ := Function.eval 0
  let G : (Fin 2 → ℝ) → ℝ := Function.eval 1
  have hF : Measurable F := measurable_pi_apply 0
  have hG : Measurable G := measurable_pi_apply 1
  have heF : (coordinateScalar β joinLUB F hF).toRational = f :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut joinSeq joinLUB u 0)
  have heG : (coordinateScalar β joinLUB G hG).toRational = g :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut joinSeq joinLUB u 1)
  intro q
  apply (f.rounded q).2
  rintro _ ⟨v, rfl⟩
  let a := f.cut v.1 ⊓ (g.cut q)ᶜ
  letI := isFiniteMeasure_coordinateEventDistribution β μ hμ a
  have hFI := eventCoordinate_integrable μ hμ β a hF (by rwa [heF] : BooleanScalarBoundedBy M _)
  have hGI := eventCoordinate_integrable μ hμ β a hG (by rwa [heG] : BooleanScalarBoundedBy N _)
  have hFcut : β.value (F ⁻¹' Ioi (v.1 : ℝ)) (hF measurableSet_Ioi) = f.cut v.1 :=
    intrinsicJointBorel_coordinateCut joinSeq joinLUB u 0 v.1
  have hGcut : β.value (G ⁻¹' Ioi (q : ℝ)) (hG measurableSet_Ioi) = g.cut q :=
    intrinsicJointBorel_coordinateCut joinSeq joinLUB u 1 q
  have hFlo : (fun _ => (v.1 : ℝ)) ≤ᵐ[coordinateEventDistribution β μ a] F :=
    (ae_mem_coordinateEventDistribution β μ (hF measurableSet_Ioi)
      (show a ≤ _ by rw [hFcut]; exact inf_le_left)).mono fun _ hz => hz.le
  have hGhi : G ≤ᵐ[coordinateEventDistribution β μ a] (fun _ => (q : ℝ)) :=
    (ae_mem_coordinateEventDistribution β μ (hG measurableSet_Ioi).compl
      (show a ≤ _ by rw [β.map_compl _ (hG measurableSet_Ioi), hGcut]; exact inf_le_right)).mono fun _ hz =>
        le_of_not_gt hz
  have hlo := integral_mono_ae (integrable_const (v.1 : ℝ)) hFI hFlo
  have hhi := integral_mono_ae hGI (integrable_const (q : ℝ)) hGhi
  have hI := htest a (H.inf_mem (hfH v.1) (H.compl_mem (hgH q)))
  rw [← heF, ← heG, booleanSignedEventIntegral_coordinate β μ a F hF hFI,
    booleanSignedEventIntegral_coordinate β μ a G hG hGI] at hI
  rw [integral_const, Measure.real, coordinateEventDistribution_univ, smul_eq_mul] at hlo hhi
  have hzero : a = ⊥ := (booleanMass_toReal_eq_zero_iff μ hμ a).mp <| by
    by_contra hn
    have hpos : 0 < (μ.mass a).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hn)
    have hv : (q : ℝ) < (v.1 : ℝ) := by exact_mod_cast v.2
    exact (mul_lt_mul_of_pos_left hv hpos).not_ge (hlo.trans (hI.trans hhi))
  exact disjoint_compl_right_iff.mp (disjoint_iff.mpr hzero)

/-- The event tests determine a bounded scalar whose cuts belong to the
conditioning algebra. The two candidate bounds can be different. -/
theorem booleanConditionalExpectation_unique (μ : Mass) (hμ : μ.mass ⊤ ≠ ∞)
    {H : BooleanSubalgebra C}
    {f g₁ g₂ : Scalar} {M N : ℝ≥0}
    (hg₁ : BooleanScalarBoundedBy M g₁) (hg₂ : BooleanScalarBoundedBy N g₂)
    (h₁ : IsBooleanConditionalExpectation μ H f g₁)
    (h₂ : IsBooleanConditionalExpectation μ H f g₂) : g₁ = g₂ := by
  have h (a : C) (ha : a ∈ H) :
      booleanSignedEventIntegral μ g₁ a = booleanSignedEventIntegral μ g₂ a :=
    (h₁.2 a ha).trans (h₂.2 a ha).symm
  exact le_antisymm
    (boundedScalar_le_of_eventTests μ hμ H hg₁ hg₂ h₁.1 h₂.1 (fun a ha => (h a ha).le))
    (boundedScalar_le_of_eventTests μ hμ H hg₂ hg₁ h₂.1 h₁.1 (fun a ha => (h a ha).ge))

/-- Conditional expectation as a scalar on the original Boolean algebra. -/
def booleanConditionalExpectation (μ : Mass) (hμ : μ.mass ⊤ ≠ ∞)
    (H : BooleanSubalgebra C) (hH : IsCountableSupClosed joinSeq H) (f : Scalar) (M : ℝ≥0) (hf : BooleanScalarBoundedBy M f) :
    Scalar :=
  (exists_boundedConditionalExpectation μ hμ H hH f M hf).choose

theorem booleanConditionalExpectation_spec (μ : Mass) (hμ : μ.mass ⊤ ≠ ∞)
    (H : BooleanSubalgebra C) (hH : IsCountableSupClosed joinSeq H) (f : Scalar) (M : ℝ≥0) (hf : BooleanScalarBoundedBy M f) :
    BooleanScalarBoundedBy M (booleanConditionalExpectation μ hμ H hH f M hf) ∧
      IsBooleanConditionalExpectation μ H f (booleanConditionalExpectation μ hμ H hH f M hf) :=
  (exists_boundedConditionalExpectation μ hμ H hH f M hf).choose_spec

/-- Definition 6.1, including existence with the input bound and
uniqueness among all bounded conditioning-measurable scalars. -/
theorem existsUnique_booleanConditionalExpectation (μ : Mass) (hμ : μ.mass ⊤ ≠ ∞)
    (H : BooleanSubalgebra C) (hH : IsCountableSupClosed joinSeq H) (f : Scalar) (M : ℝ≥0)
    (hf : BooleanScalarBoundedBy M f) :
    ∃! g : Scalar, (∃ N : ℝ≥0, BooleanScalarBoundedBy N g) ∧
      IsBooleanConditionalExpectation μ H f g := by
  let g := booleanConditionalExpectation μ hμ H hH f M hf
  have hg := booleanConditionalExpectation_spec μ hμ H hH f M hf
  exact ⟨g, ⟨⟨M, hg.1⟩, hg.2⟩, fun _ ⟨⟨_, hbound⟩, htest⟩ =>
    booleanConditionalExpectation_unique μ hμ hbound hg.1 htest hg.2⟩

end
end NakanoLattices
