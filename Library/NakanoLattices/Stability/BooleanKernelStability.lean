import NakanoFoundations.StableRelationLimits
import NakanoLattices.Stability.BooleanMinStability
import NakanoLattices.Stability.FiniteConnectives
import NakanoLattices.Stability.HomogeneousKernelApproximation

/-! Transfer the finite hinge approximation to the positive integral on cuts. -/

namespace NakanoLattices

open ContinuousLogic Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {C : Type*} [BooleanAlgebra C] {joins : (ℕ → C) → C}
  {hjoins : ∀ u, IsLUB (range u) (joins u)} {mass : BooleanSigmaMeasureData C joins}

local notation "S" => IntrinsicRationalScalar C ⊥ ⊤
local notation "I" => booleanPositiveIntegral joins hjoins mass
local notation "gate" => intrinsicJointBorelApply joins hjoins

/-- Realize a Borel function of two scalar tuples on their joint cuts. -/
def pairGate {n m : ℕ} (f : Fin n → S) (g : Fin m → S)
    (H : (Fin n → ℝ) × (Fin m → ℝ) → ℝ) (hH : Measurable H) : S :=
  gate (Sum.elim f g) (fun z => H (z ∘ Sum.inl, z ∘ Sum.inr))
    (hH.comp ((measurable_pi_iff.mpr fun i => measurable_pi_apply (Sum.inl i)).prodMk
      (measurable_pi_iff.mpr fun j => measurable_pi_apply (Sum.inr j))))

theorem pairGate_zero_right {n m : ℕ} (f : Fin n → S)
    (H : (Fin n → ℝ) × (Fin m → ℝ) → ℝ) (hH : Measurable H) :
    pairGate (hjoins := hjoins) f (fun _ => booleanScalarConst joins hjoins 0) H hH =
      gate f (fun x => H (x, 0)) (hH.comp (measurable_id.prodMk measurable_const)) := by
  let γ := intrinsicJointBorel joins hjoins f
  let F : Fin n ⊕ Fin m → (Fin n → ℝ) → ℝ := Sum.elim Function.eval (fun _ _ => 0)
  have hF (i) : Measurable (F i) := by cases i with
    | inl i => exact measurable_pi_apply i
    | inr _ => exact measurable_const
  have h (i) : (coordinateScalar γ hjoins (F i) (hF i)).toRational =
      Sum.elim f (fun _ : Fin m => booleanScalarConst joins hjoins 0) i := by
    cases i with
    | inl i => exact IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut joins hjoins f i)
    | inr _ => exact (booleanScalarConst_coordinate joins hjoins γ 0).symm
  unfold pairGate
  rw [← funext h, intrinsicJointBorelApply_of_coordinate]
  rfl

theorem pairGate_zero_left {n m : ℕ} (g : Fin m → S)
    (H : (Fin n → ℝ) × (Fin m → ℝ) → ℝ) (hH : Measurable H) :
    pairGate (hjoins := hjoins) (fun _ => booleanScalarConst joins hjoins 0) g H hH =
      gate g (fun y => H (0, y)) (hH.comp (measurable_const.prodMk measurable_id)) := by
  let γ := intrinsicJointBorel joins hjoins g
  let F : Fin n ⊕ Fin m → (Fin m → ℝ) → ℝ := Sum.elim (fun _ _ => 0) Function.eval
  have hF (i) : Measurable (F i) := by cases i with
    | inl _ => exact measurable_const
    | inr i => exact measurable_pi_apply i
  have h (i) : (coordinateScalar γ hjoins (F i) (hF i)).toRational =
      Sum.elim (fun _ : Fin n => booleanScalarConst joins hjoins 0) g i := by
    cases i with
    | inl _ => exact (booleanScalarConst_coordinate joins hjoins γ 0).symm
    | inr i => exact IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut joins hjoins g i)
  unfold pairGate
  rw [← funext h, intrinsicJointBorelApply_of_coordinate]
  rfl

private theorem integrable_of_finiteIntegral {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    {F : Z → ℝ} (hF : Measurable F) (hF₀ : ∀ z, 0 ≤ F z)
    (hInt : (∫⁻ z, ENNReal.ofReal (F z) ∂μ) ≠ ∞) : Integrable F μ := by
  refine ⟨hF.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hF₀ _)] using hInt.lt_top

private theorem isStableRelation_left {A B : Type*} (f : A → TruthValue) :
    IsStableRelation (fun a (_ : B) => f a) := by
  intro l u h
  refine ⟨2, ?_⟩
  rintro ⟨a, _, hlow, hhigh⟩
  exact h.not_ge ((hhigh 1 0 (by decide)).trans (hlow 1 1 le_rfl))

private theorem isStableRelation_right {A B : Type*} (g : B → TruthValue) :
    IsStableRelation (fun (_ : A) b => g b) := by
  intro l u h
  refine ⟨2, ?_⟩
  rintro ⟨_, b, hlow, hhigh⟩
  exact h.not_ge ((hhigh 1 0 (by decide)).trans (hlow 0 0 le_rfl))

/-- View a real integral with absolute bound `R` in the truth interval. -/
def normalizePositiveIntegral (R : ℝ) (hR : 0 < R) (f : S)
    (hf : I f ≤ ENNReal.ofReal R) : TruthValue :=
  ⟨(I f).toReal / R, div_nonneg ENNReal.toReal_nonneg hR.le, (div_le_one hR).mpr (by
    simpa only [ENNReal.toReal_ofReal hR.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hf)⟩

set_option maxHeartbeats 1000000 in
/-- Integrating a nonnegative continuous homogeneous kernel of two cut
tuples gives a stable relation on uniformly bounded inputs. -/
theorem isStableRelation_normalizedPairGate {A B : Type*} {n m : ℕ}
    (f : A → Fin n → S) (g : B → Fin m → S)
    (H : (Fin n → ℝ) × (Fin m → ℝ) → ℝ) (hH : Continuous H)
    (hH₀ : ∀ z, 0 ≤ H z)
    (hhom : ∀ t : ℝ, 0 ≤ t → ∀ x : Fin n → ℝ, ∀ y : Fin m → ℝ, H (t • x, t • y) = t * H (x, y))
    (B₀ R : ℝ) (hB₀ : 0 < B₀) (hR : 0 < R)
    (hleft : ∀ a, I (gate (f a) norm continuous_norm.measurable) ≤ ENNReal.ofReal B₀)
    (hright : ∀ b, I (gate (g b) norm continuous_norm.measurable) ≤ ENNReal.ofReal B₀)
    (hL : ∀ a, I (gate (f a) (fun x => H (x, 0)) (hH.measurable.comp
      (measurable_id.prodMk measurable_const))) ≤ ENNReal.ofReal R)
    (hQ : ∀ b, I (gate (g b) (fun y => H (0, y)) (hH.measurable.comp
      (measurable_const.prodMk measurable_id))) ≤ ENNReal.ofReal R)
    (hpair : ∀ a b, I (pairGate (hjoins := hjoins) (f a) (g b) H hH.measurable) ≤ ENNReal.ofReal R) :
    IsStableRelation (fun a b => normalizePositiveIntegral R hR
      (pairGate (hjoins := hjoins) (f a) (g b) H hH.measurable) (hpair a b)) := by
  classical
  apply IsStableRelation.of_uniform_approximations
  intro ε hε
  let η := (ε * R) / (4 * B₀)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨s, c, P, Q, M, hM, hPQ, happ⟩ := exists_homogeneous_min_approximation H hH hhom hη
  let W := M * B₀
  have hW : 0 < W := mul_pos hM hB₀
  let Pcut (k : s) (a : A) := gate (f a) (P k) (hPQ k k.property).1
  let Qcut (k : s) (b : B) := gate (g b) (Q k) (hPQ k k.property).2.1
  have hbnd {k : ℕ} (v : Fin k → S) (hV : I (gate v norm continuous_norm.measurable) ≤ ENNReal.ofReal B₀)
      (G : (Fin k → ℝ) → ℝ) (hG : Measurable G) (hGle : ∀ x, G x ≤ M * ‖x‖) :
      I (gate v G hG) ≤ ENNReal.ofReal W := by
    unfold intrinsicJointBorelApply
    rw [booleanPositiveIntegral_coordinate]
    calc
      _ ≤ ∫⁻ z, ENNReal.ofReal (M * ‖z‖)
          ∂coordinateDistribution (intrinsicJointBorel joins hjoins v) hjoins mass := by
        apply lintegral_mono
        exact fun z => ENNReal.ofReal_le_ofReal (hGle z)
      _ ≤ _ := by
        simp_rw [ENNReal.ofReal_mul hM.le]
        rw [lintegral_const_mul _ continuous_norm.measurable.ennreal_ofReal]
        have hV' := hV
        unfold intrinsicJointBorelApply at hV'
        rw [booleanPositiveIntegral_coordinate] at hV'
        change _ ≤ ENNReal.ofReal (M * B₀)
        rw [ENNReal.ofReal_mul hM.le]
        gcongr
  have hpC (k : s) (a : A) : I (Pcut k a) ≤ ENNReal.ofReal W :=
    hbnd _ (hleft a) _ _ (fun x => ((hPQ k k.property).2.2.1 x).2)
  have hqC (k : s) (b : B) : I (Qcut k b) ≤ ENNReal.ofReal W :=
    hbnd _ (hright b) _ _ (fun y => ((hPQ k k.property).2.2.2 y).2)
  let Lcut (a : A) := gate (f a) (fun x => H (x, 0)) (hH.measurable.comp
    (measurable_id.prodMk measurable_const))
  let Rcut (b : B) := gate (g b) (fun y => H (0, y)) (hH.measurable.comp
    (measurable_const.prodMk measurable_id))
  let values : Fin 2 ⊕ s → A → B → TruthValue :=
    Sum.elim (fun i a b => if i = 0 then normalizePositiveIntegral R hR (Lcut a) (hL a)
      else normalizePositiveIntegral R hR (Rcut b) (hQ b))
      (fun k a b => normalizedBooleanMinIntegral W hW (Pcut k a) (Qcut k b) (hpC k a))
  have hstable (k : Fin 2 ⊕ s) : IsStableRelation (values k) := by
    cases k with
    | inl i =>
      by_cases hi : i = 0
      · simpa [values, hi] using isStableRelation_left (B := B)
          (fun a => normalizePositiveIntegral R hR (Lcut a) (hL a))
      · simpa [values, hi] using isStableRelation_right (A := A)
          (fun b => normalizePositiveIntegral R hR (Rcut b) (hQ b))
    | inr k => exact isStableRelation_normalizedBooleanMinIntegral W hW _ _ (hpC k) (hqC k)
  let F (z : Fin 2 ⊕ s → TruthValue) : TruthValue := projIcc 0 1 zero_le_one
    ((R * (z (.inl 0) : ℝ) + R * (z (.inl 1) : ℝ) + ∑ k : s, c k * (W * (z (.inr k) : ℝ))) / R)
  have hcont : Continuous F := by
    unfold F
    apply continuous_projIcc.comp
    fun_prop
  refine ⟨fun a b => F (fun k => values k a b),
    isStableRelation_finiteConnective values hstable F hcont, ?_⟩
  intro a b
  let v := Sum.elim (f a) (g b)
  let γ := intrinsicJointBorel joins hjoins v
  let μ := coordinateDistribution γ hjoins mass
  let x (z : Fin n ⊕ Fin m → ℝ) : Fin n → ℝ := z ∘ Sum.inl
  let y (z : Fin n ⊕ Fin m → ℝ) : Fin m → ℝ := z ∘ Sum.inr
  have hx : Measurable x := measurable_pi_iff.mpr fun i => measurable_pi_apply (Sum.inl i)
  have hy : Measurable y := measurable_pi_iff.mpr fun j => measurable_pi_apply (Sum.inr j)
  have he (i : Fin n ⊕ Fin m) :
      (coordinateScalar γ hjoins (Function.eval i) (measurable_pi_apply i)).toRational = v i :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut joins hjoins v i)
  have hleftEval (G : (Fin n → ℝ) → ℝ) (hG : Measurable G) :
      gate (f a) G hG = (coordinateScalar γ hjoins (G ∘ x) (hG.comp hx)).toRational := by
    rw [← show (fun i => (coordinateScalar γ hjoins (Function.eval (Sum.inl i))
      (measurable_pi_apply (Sum.inl i))).toRational) = f a from funext (fun i => he (.inl i)),
      intrinsicJointBorelApply_of_coordinate]
    rfl
  have hrightEval (G : (Fin m → ℝ) → ℝ) (hG : Measurable G) :
      gate (g b) G hG = (coordinateScalar γ hjoins (G ∘ y) (hG.comp hy)).toRational := by
    rw [← show (fun i => (coordinateScalar γ hjoins (Function.eval (Sum.inr i))
      (measurable_pi_apply (Sum.inr i))).toRational) = g b from funext (fun i => he (.inr i)),
      intrinsicJointBorelApply_of_coordinate]
    rfl
  let U z := H (x z, y z)
  let V z := H (x z, 0)
  let Z z := H (0, y z)
  let D (k : s) z := min (P k (x z)) (Q k (y z))
  have hU : Measurable U := hH.measurable.comp (hx.prodMk hy)
  have hV : Measurable V := hH.measurable.comp (hx.prodMk measurable_const)
  have hZ : Measurable Z := hH.measurable.comp (measurable_const.prodMk hy)
  have hD (k : s) : Measurable (D k) :=
    ((hPQ k k.property).1.comp hx).min ((hPQ k k.property).2.1.comp hy)
  have eU : I (pairGate (hjoins := hjoins) (f a) (g b) H hH.measurable) = ∫⁻ z, ENNReal.ofReal (U z) ∂μ := by
    unfold pairGate intrinsicJointBorelApply
    exact booleanPositiveIntegral_coordinate _ _ _ _ _ _
  have eV : I (Lcut a) = ∫⁻ z, ENNReal.ofReal (V z) ∂μ := by
    dsimp only [Lcut]
    rw [hleftEval, booleanPositiveIntegral_coordinate]
    rfl
  have eZ : I (Rcut b) = ∫⁻ z, ENNReal.ofReal (Z z) ∂μ := by
    dsimp only [Rcut]
    rw [hrightEval, booleanPositiveIntegral_coordinate]
    rfl
  have eD (k : s) : I (booleanScalarInf joins hjoins (Pcut k a) (Qcut k b)) =
      ∫⁻ z, ENNReal.ofReal (D k z) ∂μ := by
    dsimp only [Pcut, Qcut]
    rw [hleftEval, hrightEval, booleanScalarInf_coordinate, booleanPositiveIntegral_coordinate]
    rfl
  have eX : I (gate (f a) norm continuous_norm.measurable) =
      ∫⁻ z, ENNReal.ofReal ‖x z‖ ∂μ := by rw [hleftEval, booleanPositiveIntegral_coordinate]; rfl
  have eY : I (gate (g b) norm continuous_norm.measurable) =
      ∫⁻ z, ENNReal.ofReal ‖y z‖ ∂μ := by rw [hrightEval, booleanPositiveIntegral_coordinate]; rfl
  have hnX := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((eX ▸ hleft a))
  have hnY := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((eY ▸ hright b))
  have iX := integrable_of_finiteIntegral (μ := μ) (continuous_norm.measurable.comp hx) (fun _ => norm_nonneg _) hnX
  have iY := integrable_of_finiteIntegral (μ := μ) (continuous_norm.measurable.comp hy) (fun _ => norm_nonneg _) hnY
  have iU := integrable_of_finiteIntegral hU (fun z => hH₀ _) (eU ▸ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hpair a b))
  have iV := integrable_of_finiteIntegral hV (fun z => hH₀ _) (eV ▸ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hL a))
  have iZ := integrable_of_finiteIntegral hZ (fun z => hH₀ _) (eZ ▸ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hQ b))
  have hD₀ (k : s) (z) : 0 ≤ D k z :=
    le_min ((hPQ k k.property).2.2.1 (x z)).1 ((hPQ k k.property).2.2.2 (y z)).1
  have iD (k : s) : Integrable (D k) μ := by
    apply (iX.const_mul M).mono' (hD k).aestronglyMeasurable
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (hD₀ k z)]
    exact (min_le_left _ _).trans ((hPQ k k.property).2.2.1 (x z)).2
  let J z := V z + Z z + ∑ k : s, c k * D k z
  have iJ : Integrable J μ :=
    (iV.add iZ).add (integrable_finset_sum _ (fun k _ => (iD k).const_mul (c k)))
  have hdiff : |(∫ z, U z ∂μ) - ∫ z, J z ∂μ| ≤ η * (B₀ + B₀) := by
    have hdiff₀ (z) : |U z - J z| ≤ η * (‖x z‖ + ‖y z‖) := by
      have hsum := Finset.sum_coe_sort s (fun k => c k * min (P k (x z)) (Q k (y z)))
      change |U z - (V z + Z z + ∑ k : s, c k * min (P k (x z)) (Q k (y z)))| ≤ _
      rw [hsum]
      exact happ (x z) (y z)
    rw [← integral_sub iU iJ]
    rw [← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    have hdom := (iX.add iY).const_mul η
    have hlin := integral_mono_ae (iU.sub iJ).norm hdom (Eventually.of_forall fun z => hdiff₀ z)
    refine hlin.trans ?_
    rw [integral_const_mul]
    have hsum : (∫ z, ‖x z‖ + ‖y z‖ ∂μ) = (∫ z, ‖x z‖ ∂μ) + ∫ z, ‖y z‖ ∂μ :=
      integral_add iX iY
    change η * (∫ z, ‖x z‖ + ‖y z‖ ∂μ) ≤ _
    rw [hsum]
    apply mul_le_mul_of_nonneg_left _ hη.le
    apply add_le_add
    · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => norm_nonneg (x z)) iX.1, ← eX]
      simpa only [ENNReal.toReal_ofReal hB₀.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top (hleft a)
    · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => norm_nonneg (y z)) iY.1, ← eY]
      simpa only [ENNReal.toReal_ofReal hB₀.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top (hright b)
  have intU : ∫ z, U z ∂μ = (I (pairGate (hjoins := hjoins) (f a) (g b) H hH.measurable)).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => hH₀ _) hU.aestronglyMeasurable, ← eU]
  have intV : ∫ z, V z ∂μ = (I (Lcut a)).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => hH₀ _) hV.aestronglyMeasurable, ← eV]
  have intZ : ∫ z, Z z ∂μ = (I (Rcut b)).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => hH₀ _) hZ.aestronglyMeasurable, ← eZ]
  have intD (k : s) : ∫ z, D k z ∂μ = (I (booleanScalarInf joins hjoins (Pcut k a) (Qcut k b))).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (hD₀ k)) (hD k).aestronglyMeasurable, ← eD]
  let zU := normalizePositiveIntegral R hR (pairGate (hjoins := hjoins) (f a) (g b) H hH.measurable) (hpair a b)
  let zJ := (∫ z, J z ∂μ) / R
  have iSum : Integrable (fun z => ∑ k : s, c k * D k z) μ :=
    integrable_finset_sum _ (fun k _ => (iD k).const_mul (c k))
  have intJ : (∫ z, J z ∂μ) = (∫ z, V z ∂μ) + (∫ z, Z z ∂μ) +
      ∑ k : s, c k * ∫ z, D k z ∂μ := calc
    _ = (∫ z, V z + Z z ∂μ) + ∫ z, ∑ k : s, c k * D k z ∂μ :=
      integral_add (iV.add iZ) iSum
    _ = _ := by
      rw [integral_add iV iZ, integral_finset_sum _ (fun k _ => (iD k).const_mul (c k))]
      simp only [integral_const_mul]
  have hF : F (fun k => values k a b) = projIcc 0 1 zero_le_one zJ := by
    apply congrArg (projIcc 0 1 zero_le_one)
    change (R * (values (.inl 0) a b : ℝ) + R * (values (.inl 1) a b : ℝ) +
      ∑ k : s, c k * (W * (values (.inr k) a b : ℝ))) / R = _
    dsimp only [zJ]
    rw [intJ, intV, intZ]
    simp only [values, Sum.elim_inl, Sum.elim_inr, if_true, if_neg (by decide : (1 : Fin 2) ≠ 0),
      normalizePositiveIntegral, normalizedBooleanMinIntegral, intD,
      mul_div_cancel₀ _ hR.ne', mul_div_cancel₀ _ hW.ne']
  have hzU : (∫ z, U z ∂μ) / R = (zU : ℝ) := by
    rw [intU]
    rfl
  change dist zU (F (fun k => values k a b)) < ε
  have hpU : projIcc 0 1 zero_le_one (zU : ℝ) = zU := projIcc_of_mem zero_le_one zU.property
  rw [hF, ← hpU]
  change |(projIcc 0 1 zero_le_one (zU : ℝ) : ℝ) - (projIcc 0 1 zero_le_one zJ : ℝ)| < ε
  apply (abs_projIcc_sub_projIcc zero_le_one).trans_lt
  rw [← hzU, show zJ = (∫ z, J z ∂μ) / R from rfl, ← sub_div, abs_div, abs_of_pos hR]
  apply (div_lt_iff₀ hR).mpr (hdiff.trans_lt ?_)
  dsimp [η]
  have heq : ε * R / (4 * B₀) * (B₀ + B₀) = (ε * R) / 2 := by field_simp; ring
  rw [heq]
  exact half_lt_self (mul_pos hε hR)

end
end NakanoLattices
