import NakanoLattices.Conditioning.ConditionalExpectationRules

/-! Ordered limits of bounded conditional expectations on the original cuts. -/

namespace NakanoLattices

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

noncomputable section

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joinSeq" => fun a : ℕ → C => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "Mass" => BooleanSigmaMeasureData C joinSeq
local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤
local notation "addS" => booleanScalarAdd joinSeq joinLUB
local notation "negS" => booleanScalarNeg joinSeq joinLUB
local notation "constS" => booleanScalarConst joinSeq joinLUB
local notation "realS" => booleanScalarReal joinSeq joinLUB
local notation "posI" => booleanPositiveIntegral joinSeq joinLUB
local notation "eventI" => booleanSignedEventIntegral

private theorem const_boundedBy (μ : Mass) (M : ℝ≥0) :
    BooleanScalarBoundedBy M (constS (M : ℝ)) := by
  let β := intrinsicJointBorel joinSeq joinLUB (fun i : Fin 0 => Fin.elim0 i)
  rw [booleanScalarConst_coordinate joinSeq joinLUB β]
  exact coordinate_boundedBy_of_ae μ β measurable_const
    (Eventually.of_forall fun _ => (abs_of_nonneg M.coe_nonneg).le)

private theorem shift_nonneg (μ : Mass) (M : ℝ≥0) {f : Scalar} (hf : BooleanScalarBoundedBy M f) :
    constS 0 ≤ addS f (constS (M : ℝ)) := by
  let x : Fin 1 → Scalar := fun _ => f
  let β := intrinsicJointBorel joinSeq joinLUB x
  let F : (Fin 1 → ℝ) → ℝ := Function.eval 0
  have hF : Measurable F := measurable_pi_apply 0
  have hFf : (coordinateScalar β joinLUB F hF).toRational = f := jointCoordinate_eq x 0
  have h := eventCoordinate_ae_abs_le μ β ⊤ hF (by rwa [hFf] : BooleanScalarBoundedBy M _)
  rw [← hFf, booleanScalarConst_coordinate joinSeq joinLUB β (M : ℝ),
    booleanScalarConst_coordinate joinSeq joinLUB β 0, booleanScalarAdd_coordinate]
  apply coordinateScalar_le_of_ae μ β measurable_const (hF.add measurable_const)
  filter_upwards [h] with z hz
  linarith [(abs_le.mp hz).1]

private theorem shift_realCut (f : Scalar) (r t : ℝ) :
    (realS (addS f (constS r))).cut t = (realS f).cut (t - r) := by
  let x : Fin 1 → Scalar := fun _ => f
  let β := intrinsicJointBorel joinSeq joinLUB x
  let F : (Fin 1 → ℝ) → ℝ := Function.eval 0
  have hF : Measurable F := measurable_pi_apply 0
  have hFf : (coordinateScalar β joinLUB F hF).toRational = f := jointCoordinate_eq x 0
  rw [← hFf, booleanScalarConst_coordinate joinSeq joinLUB β r, booleanScalarAdd_coordinate,
    booleanScalarReal_coordinate, booleanScalarReal_coordinate, coordinateScalar_cut, coordinateScalar_cut]
  congr 1
  ext z
  change t < F z + r ↔ t - r < F z
  exact (sub_lt_iff_lt_add).symm

private theorem eventIntegral_nonneg_eq_positive (μ : Mass) (hμ : μ.mass ⊤ ≠ ∞)
    (f : Scalar) (M : ℝ≥0) (hb : BooleanScalarBoundedBy M f) (hf : constS 0 ≤ f) (a : C) :
    eventI μ f a = (posI μ (booleanScalarPositivePartOn a f)).toReal := by
  let x : Fin 1 → Scalar := fun _ => f
  let β := intrinsicJointBorel joinSeq joinLUB x
  let F : (Fin 1 → ℝ) → ℝ := Function.eval 0
  have hF : Measurable F := measurable_pi_apply 0
  have hFf : (coordinateScalar β joinLUB F hF).toRational = f := jointCoordinate_eq x 0
  have hpos : 0 ≤ᵐ[coordinateEventDistribution β μ a] F :=
    coordinateEventDistribution_ae_le β μ a measurable_const hF (by
      exact (booleanScalarConst_coordinate joinSeq joinLUB β 0).ge.trans (hf.trans hFf.ge))
  have hi := eventCoordinate_integrable μ hμ β a hF (by rwa [hFf] : BooleanScalarBoundedBy M _)
  rw [← hFf, booleanSignedEventIntegral_coordinate β μ a F hF hi,
    booleanPositiveIntegral_on_coordinate β μ a F hF,
    integral_eq_lintegral_of_nonneg_ae hpos hF.aestronglyMeasurable]

theorem booleanScalarBoundedBy_of_isLUB {f : ℕ → Scalar} {g : Scalar} (M : ℝ≥0)
    (hf : ∀ n, BooleanScalarBoundedBy M (f n)) (hg : IsLUB (range f) g) :
    BooleanScalarBoundedBy M g := by
  exact ⟨(hf 0).1.trans (hg.1 (mem_range_self 0)), hg.2 (by
    rintro _ ⟨n, rfl⟩
    exact (hf n).2)⟩

/-- Signed monotone convergence on an original event follows by adding a
common upper bound and applying positive monotone convergence on cuts. -/
theorem tendsto_booleanSignedEventIntegral_of_monotone (μ : Mass) (hμ : μ.mass ⊤ ≠ ∞)
    (f : ℕ → Scalar) (g : Scalar) (M : ℝ≥0) (hf : Monotone f)
    (hb : ∀ n, BooleanScalarBoundedBy M (f n)) (hg : IsLUB (range f) g) (a : C) :
    Tendsto (fun n => eventI μ (f n) a) atTop (𝓝 (eventI μ g a)) := by
  let k : Scalar := constS (M : ℝ)
  let P (x : Scalar) := booleanScalarPositivePartOn a (addS x k)
  have hk : BooleanScalarBoundedBy M k := const_boundedBy μ M
  have heq (x : Scalar) (hx : BooleanScalarBoundedBy M x) :
      (posI μ (P x)).toReal - eventI μ k a = eventI μ x a := by
    have h₁ := eventIntegral_nonneg_eq_positive μ hμ (addS x k) (M + M)
      (booleanScalarBoundedBy_add μ hx hk) (shift_nonneg μ M hx) a
    rw [booleanSignedEventIntegral_add μ hμ hx hk] at h₁
    dsimp [P]
    linarith
  have hcut (x : Scalar) (q : ℚ) :
      (addS x k).cut q = (realS x).cut ((q : ℝ) - (M : ℝ)) := by
    rw [← booleanScalarReal_rat joinSeq joinLUB (addS x k) q]
    exact shift_realCut x (M : ℝ) q
  have hm : Monotone (fun n => P (f n)) := by
    intro i j hij q
    change (if q < 0 then ⊤ else a ⊓ (addS (f i) k).cut q) ≤
      (if q < 0 then ⊤ else a ⊓ (addS (f j) k).cut q)
    split_ifs
    · exact le_rfl
    · rw [hcut, hcut]
      exact inf_le_inf_left _ (booleanScalarReal_cut_le joinSeq joinLUB (hf hij) _)
  have hcuts (q : ℚ) : (P g).cut q = ⨆ n, (P (f n)).cut q := by
    change (if q < 0 then ⊤ else a ⊓ (addS g k).cut q) =
      ⨆ n, if q < 0 then ⊤ else a ⊓ (addS (f n) k).cut q
    by_cases hq : q < 0
    · simp [hq]
    · simp only [if_neg hq, hcut]
      rw [booleanScalar_isLUB_realCut joinSeq joinLUB f hg, inf_iSup_eq]
  have hlub : IsLUB (range fun n => P (f n)) (P g) := by
    constructor
    · rintro _ ⟨n, rfl⟩ q
      rw [hcuts]
      exact le_iSup (fun i => (P (f i)).cut q) n
    · intro x hx q
      rw [hcuts]
      exact iSup_le fun n => hx (mem_range_self n) q
  have hbg := booleanScalarBoundedBy_of_isLUB M hb hg
  have hfinite : posI μ (P g) ≠ ∞ := by
    change booleanWeightedEventMass joinSeq joinLUB μ (addS g k) a ≠ ∞
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (booleanMass_ne_top μ hμ a))
      (booleanWeightedEventMass_le μ (addS g k) (M + M) (booleanScalarBoundedBy_add μ hbg hk).2 a)
  have hconv := tendsto_atTop_iSup
    (show Monotone (fun n => posI μ (P (f n))) from fun _ _ hij =>
      booleanPositiveIntegral_mono joinSeq joinLUB μ (hm hij))
  rw [← booleanPositiveIntegral_monotone_isLUB joinSeq joinLUB μ _ hm hlub] at hconv
  have h := ((ENNReal.tendsto_toReal hfinite).comp hconv).sub
    (tendsto_const_nhds (x := eventI μ k a))
  rw [heq g hbg] at h
  exact h.congr fun n => heq (f n) (hb n)

/-- Conditional expectation commutes with increasing bounded suprema. -/
theorem booleanConditionalExpectation_monotone_isLUB (μ : Mass) (hμ : μ.mass ⊤ ≠ ∞)
    (H : BooleanSubalgebra C) (hH : IsCountableSupClosed joinSeq H)
    (f : ℕ → Scalar) (g : Scalar) (M : ℝ≥0)
    (hf : Monotone f) (hb : ∀ n, BooleanScalarBoundedBy M (f n)) (hg : IsLUB (range f) g) :
    let u n := booleanConditionalExpectation μ hμ H hH (f n) M (hb n)
    Monotone u ∧ IsLUB (range u) (booleanConditionalExpectation μ hμ H hH g M
      (booleanScalarBoundedBy_of_isLUB M hb hg)) := by
  intro u
  have hU n := booleanConditionalExpectation_spec μ hμ H hH (f n) M (hb n)
  have hu : Monotone u := fun i j hij =>
    booleanConditionalExpectation_mono μ hμ H hH M M (hb i) (hb j) (hf hij)
  obtain ⟨U, hULUB, hcuts⟩ := exists_booleanScalar_isLUB joinSeq joinLUB u (constS (M : ℝ))
    (fun n => (hU n).1.2)
  have hbound := booleanScalarBoundedBy_of_isLUB M (fun n => (hU n).1) hULUB
  have htest : IsBooleanConditionalExpectation μ H g U := by
    refine ⟨?_, ?_⟩
    · intro q
      rw [hcuts]
      exact hH _ fun n => (hU n).2.1 q
    · intro a ha
      have huI := tendsto_booleanSignedEventIntegral_of_monotone μ hμ u U M hu
        (fun n => (hU n).1) hULUB a
      have hfI := tendsto_booleanSignedEventIntegral_of_monotone μ hμ f g M hf hb hg a
      exact tendsto_nhds_unique (huI.congr fun n => (hU n).2.2 a ha) hfI
  have hce := booleanConditionalExpectation_spec μ hμ H hH g M
    (booleanScalarBoundedBy_of_isLUB M hb hg)
  have he := booleanConditionalExpectation_unique μ hμ hbound hce.1 htest hce.2
  exact ⟨hu, he ▸ hULUB⟩

theorem scalar_neg_le_neg_iff (f g : Scalar) : negS f ≤ negS g ↔ g ≤ f := by
  let x : Fin 2 → Scalar := ![f, g]
  let β := intrinsicJointBorel joinSeq joinLUB x
  let F : (Fin 2 → ℝ) → ℝ := Function.eval 0
  let G : (Fin 2 → ℝ) → ℝ := Function.eval 1
  have hF : Measurable F := measurable_pi_apply 0
  have hG : Measurable G := measurable_pi_apply 1
  have hFf : (coordinateScalar β joinLUB F hF).toRational = f := jointCoordinate_eq x 0
  have hGg : (coordinateScalar β joinLUB G hG).toRational = g := jointCoordinate_eq x 1
  rw [← hFf, ← hGg, booleanScalarNeg_coordinate, booleanScalarNeg_coordinate,
    coordinateScalar_le_iff joinSeq joinLUB β _ _ hF.neg hG.neg,
    coordinateScalar_le_iff joinSeq joinLUB β _ _ hG hF]
  simp only [neg_lt_neg_iff]

private theorem scalar_neg_neg (f : Scalar) : negS (negS f) = f := by
  let x : Fin 1 → Scalar := fun _ => f
  let β := intrinsicJointBorel joinSeq joinLUB x
  let F : (Fin 1 → ℝ) → ℝ := Function.eval 0
  have hF : Measurable F := measurable_pi_apply 0
  have hFf : (coordinateScalar β joinLUB F hF).toRational = f := jointCoordinate_eq x 0
  rw [← hFf, booleanScalarNeg_coordinate, booleanScalarNeg_coordinate]
  simp only [neg_neg]

private theorem scalar_neg_one_smul (f : Scalar) : booleanScalarSmul joinSeq joinLUB (-1) f = negS f := by
  let x : Fin 1 → Scalar := fun _ => f
  let β := intrinsicJointBorel joinSeq joinLUB x
  let F : (Fin 1 → ℝ) → ℝ := Function.eval 0
  have hF : Measurable F := measurable_pi_apply 0
  have hFf : (coordinateScalar β joinLUB F hF).toRational = f := jointCoordinate_eq x 0
  rw [← hFf, booleanScalarSmul_coordinate, booleanScalarNeg_coordinate]
  simp only [neg_one_mul]

theorem booleanScalarBoundedBy_neg (μ : Mass) {f : Scalar} {M : ℝ≥0}
    (hf : BooleanScalarBoundedBy M f) : BooleanScalarBoundedBy M (negS f) := by
  simpa only [scalar_neg_one_smul, nnnorm_neg, nnnorm_one, one_mul] using
    booleanScalarBoundedBy_smul μ (-1) hf

private theorem eventIntegral_neg (μ : Mass) (f : Scalar) (a : C) :
    eventI μ (negS f) a = -eventI μ f a := by
  simp only [booleanSignedEventIntegral, scalar_neg_neg, neg_sub]

theorem booleanConditionalExpectation_neg (μ : Mass) (hμ : μ.mass ⊤ ≠ ∞)
    (H : BooleanSubalgebra C) (hH : IsCountableSupClosed joinSeq H)
    (f : Scalar) (M : ℝ≥0) (hf : BooleanScalarBoundedBy M f) :
    booleanConditionalExpectation μ hμ H hH (negS f) M (booleanScalarBoundedBy_neg μ hf) =
      negS (booleanConditionalExpectation μ hμ H hH f M hf) := by
  have hF := booleanConditionalExpectation_spec μ hμ H hH f M hf
  have hneg := booleanConditionalExpectation_spec μ hμ H hH (negS f) M (booleanScalarBoundedBy_neg μ hf)
  refine booleanConditionalExpectation_unique μ hμ hneg.1
    (booleanScalarBoundedBy_neg μ hF.1) hneg.2 ⟨?_, ?_⟩
  · intro q
    rw [booleanScalarNeg, intrinsicJointBorelApply_cut]
    exact conditioning_jointBorelValue_mem μ hμ H hH _ (fun _ r => hF.2.1 r) _
  · intro a ha
    rw [eventIntegral_neg, eventIntegral_neg, hF.2.2 a ha]

theorem booleanScalarBoundedBy_of_isGLB {f : ℕ → Scalar} {g : Scalar} (M : ℝ≥0)
    (hf : ∀ n, BooleanScalarBoundedBy M (f n)) (hg : IsGLB (range f) g) :
    BooleanScalarBoundedBy M g := by
  exact ⟨hg.2 (by rintro _ ⟨n, rfl⟩; exact (hf n).1),
    (hg.1 (mem_range_self 0)).trans (hf 0).2⟩

theorem isLUB_neg_of_isGLB (f : ℕ → Scalar) {g : Scalar} (hg : IsGLB (range f) g) :
    IsLUB (range fun n => negS (f n)) (negS g) := by
  constructor
  · rintro _ ⟨n, rfl⟩
    exact (scalar_neg_le_neg_iff _ _).mpr (hg.1 (mem_range_self n))
  · intro b hb
    have hb' : negS b ≤ g := hg.2 (by
      rintro _ ⟨n, rfl⟩
      simpa only [scalar_neg_neg] using
        (scalar_neg_le_neg_iff b (negS (f n))).mpr (hb (mem_range_self n)))
    simpa only [scalar_neg_neg] using (scalar_neg_le_neg_iff (g) (negS b)).mpr hb'

private theorem isGLB_of_isLUB_neg (f : ℕ → Scalar) {g : Scalar}
    (hg : IsLUB (range fun n => negS (f n)) (negS g)) :
    IsGLB (range f) g := by
  constructor
  · rintro _ ⟨n, rfl⟩
    exact (scalar_neg_le_neg_iff _ _).mp (hg.1 (mem_range_self n))
  · intro b hb
    apply (scalar_neg_le_neg_iff _ _).mp
    apply hg.2
    rintro _ ⟨n, rfl⟩
    exact (scalar_neg_le_neg_iff _ _).mpr (hb (mem_range_self n))

/-- Conditional expectation commutes with decreasing bounded infima. -/
theorem booleanConditionalExpectation_antitone_isGLB (μ : Mass) (hμ : μ.mass ⊤ ≠ ∞)
    (H : BooleanSubalgebra C) (hH : IsCountableSupClosed joinSeq H)
    (f : ℕ → Scalar) (g : Scalar) (M : ℝ≥0)
    (hf : Antitone f) (hb : ∀ n, BooleanScalarBoundedBy M (f n)) (hg : IsGLB (range f) g) :
    let u n := booleanConditionalExpectation μ hμ H hH (f n) M (hb n)
    Antitone u ∧ IsGLB (range u) (booleanConditionalExpectation μ hμ H hH g M
      (booleanScalarBoundedBy_of_isGLB M hb hg)) := by
  intro u
  have hb' (n : ℕ) := booleanScalarBoundedBy_neg μ (hb n)
  have hg' := isLUB_neg_of_isGLB f hg
  have hm : Monotone (fun n => negS (f n)) := fun _ _ hij => (scalar_neg_le_neg_iff _ _).mpr (hf hij)
  have h := booleanConditionalExpectation_monotone_isLUB μ hμ H hH
    (fun n => negS (f n)) (negS g) M hm hb' hg'
  have heq : (fun n => booleanConditionalExpectation μ hμ H hH (negS (f n)) M (hb' n)) =
      fun n => negS (u n) := funext fun n =>
    booleanConditionalExpectation_neg μ hμ H hH (f n) M (hb n)
  have heqg := booleanConditionalExpectation_neg μ hμ H hH g M
    (booleanScalarBoundedBy_of_isGLB M hb hg)
  change Monotone _ ∧ IsLUB _ _ at h
  rw [heq, heqg] at h
  exact ⟨fun _ _ hij => (scalar_neg_le_neg_iff _ _).mp (h.1 hij), isGLB_of_isLUB_neg u h.2⟩

end
end NakanoLattices
