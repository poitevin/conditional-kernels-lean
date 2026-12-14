import NakanoLattices.MeasureAlgebras.BooleanNakanoModular

/-! The weighted exponent law from the joint Boolean values of a scalar and an exponent. -/

namespace NakanoLattices

open MeasureTheory Set
open scoped Classical ENNReal

noncomputable section

variable {C : Type*} [BooleanAlgebra C]
  (cSup : (ℕ → C) → C) (hcSup : ∀ a, IsLUB (range a) (cSup a))
  (m : BooleanSigmaMeasureData C cSup)

local notation "S" => IntrinsicRationalScalar C ⊥ ⊤

private theorem jointValue_preimage_coordinate {ι : Type*} [Countable ι]
    (f : ι → S) (i : ι) {s : Set ℝ} (hs : MeasurableSet s) :
    (intrinsicJointBorel cSup hcSup f).value ((Function.eval i) ⁻¹' s) (measurable_pi_apply i hs) =
      (booleanScalarEvaluation cSup hcSup (f i)).value s hs := by
  let β := (intrinsicJointBorel cSup hcSup f).comap (Function.eval i) (measurable_pi_apply i)
  exact β.value_eq_of_ratUpperCuts (booleanScalarEvaluation cSup hcSup (f i))
    (fun q => (intrinsicJointBorel_coordinateCut cSup hcSup f i q).trans
      (booleanScalarEvaluation_cut cSup hcSup (f i) q).symm) hs

private def exponentWeight (z : Fin 2 → ℝ) : ℝ≥0∞ := ENNReal.ofReal (intrinsicVariablePowerGate z)

private theorem measurable_exponentWeight : Measurable exponentWeight :=
  continuous_intrinsicVariablePowerGate.measurable.ennreal_ofReal

/-- Weight the joint coordinate distribution by `|f|^p`, then take its exponent marginal.
The global gate uses `max 1 p` and hence agrees with `|f|^p` when the exponent is at least one. -/
def booleanExponentDistribution (f p : S) (K : Set ℝ) : Measure K := by
  let u : Fin 2 → S := ![f, p]
  let ν := coordinateDistribution (intrinsicJointBorel cSup hcSup u) hcSup m
  exact Measure.comap (Subtype.val : K → ℝ) (Measure.map (Function.eval (1 : Fin 2))
    (ν.withDensity exponentWeight))

private def indicatorEvaluation (a : C) : SigmaBooleanEvaluation ℝ C cSup where
  value U _ := (if (0 : ℝ) ∈ U then aᶜ else ⊥) ⊔ (if (1 : ℝ) ∈ U then a else ⊥)
  map_empty := by simp
  map_compl U _ := by
    by_cases h₀ : (0 : ℝ) ∈ U <;> by_cases h₁ : (1 : ℝ) ∈ U <;> simp [h₀, h₁]
  map_iUnion U _ := by
    refine ((hcSup _).unique ⟨?_, ?_⟩).symm
    · rintro _ ⟨i, rfl⟩
      apply sup_le_sup
      · by_cases h : (0 : ℝ) ∈ U i
        · simp [h, mem_iUnion.mpr ⟨i, h⟩]
        · simp [h]
      · by_cases h : (1 : ℝ) ∈ U i
        · simp [h, mem_iUnion.mpr ⟨i, h⟩]
        · simp [h]
    · intro b hb
      have hpart (x : ℝ) (d : C)
          (hpart_le : ∀ i, x ∈ U i → d ≤ (if (0 : ℝ) ∈ U i then aᶜ else ⊥) ⊔
            (if (1 : ℝ) ∈ U i then a else ⊥)) :
          (if x ∈ ⋃ i, U i then d else ⊥) ≤ b := by
        split_ifs with hx
        · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
          exact (hpart_le i hi).trans (hb (mem_range_self i))
        · exact bot_le
      exact sup_le (hpart 0 aᶜ fun i hi => by simp [hi]) (hpart 1 a fun i hi => by simp [hi])

/-- The scalar which is one on `a` and zero on its Boolean complement. -/
def booleanScalarIndicator (a : C) : S :=
  (coordinateScalar (indicatorEvaluation cSup hcSup a) hcSup id measurable_id).toRational

@[simp] theorem booleanScalarIndicator_cut (a : C) (q : ℚ) :
    (booleanScalarIndicator cSup hcSup a).cut q = if q < 0 then ⊤ else if q < 1 then a else ⊥ := by
  change ((if (q : ℝ) < 0 then aᶜ else ⊥) ⊔ (if (q : ℝ) < 1 then a else ⊥)) = _
  have h₁ : ((q : ℝ) < 1) ↔ q < 1 := by norm_cast
  simp only [Rat.cast_lt_zero, h₁]
  by_cases h₀ : q < 0
  · simp [h₀, h₀.trans zero_lt_one]
  · simp [h₀]

private theorem booleanScalarEvaluation_indicator (a : C) {U : Set ℝ} (hU : MeasurableSet U) :
    (booleanScalarEvaluation cSup hcSup (booleanScalarIndicator cSup hcSup a)).value U hU =
      (indicatorEvaluation cSup hcSup a).value U hU := by
  apply SigmaBooleanEvaluation.value_eq_of_ratUpperCuts _ _ _ hU
  intro q
  rw [booleanScalarEvaluation_cut]
  rfl

@[simp] theorem booleanScalarSupport_indicator (a : C) :
    booleanScalarSupport cSup hcSup (booleanScalarIndicator cSup hcSup a) = a := by
  rw [booleanScalarSupport, booleanScalarEvaluation_indicator]
  simp [indicatorEvaluation]

/-- The original indicator has modular equal to the original mass of its event. -/
theorem booleanNakanoModular_indicator (a : C) (p : S) :
    booleanNakanoModular cSup hcSup m (booleanScalarIndicator cSup hcSup a) p = m.mass a := by
  let f := booleanScalarIndicator cSup hcSup a
  let β := indicatorEvaluation cSup hcSup a
  let U : Set ℝ := {x | x = 0 ∨ x = 1}
  have hU : MeasurableSet U := (measurableSet_singleton (0 : ℝ)).union (measurableSet_singleton 1)
  have hUtop : β.value U hU = ⊤ := by simp [β, indicatorEvaluation, U]
  have hfull : (intrinsicJointBorel cSup hcSup ![f, p]).value
      ((Function.eval 0) ⁻¹' U) (measurable_pi_apply (0 : Fin 2) hU) = ⊤ :=
    (jointValue_preimage_coordinate cSup hcSup ![f, p] 0 hU).trans
      ((booleanScalarEvaluation_indicator cSup hcSup a hU).trans hUtop)
  have hpower := intrinsicJointBorelApply_eq_of_eqOn cSup hcSup ![f, p]
    (measurable_pi_apply (0 : Fin 2) hU) hfull continuous_intrinsicVariablePowerGate.measurable
    (measurable_pi_apply 0) (by
      intro z hz
      change z 0 = 0 ∨ z 0 = 1 at hz
      rcases hz with hz | hz
      · simp [intrinsicVariablePowerGate, hz,
          Real.zero_rpow (zero_lt_one.trans_le (le_max_left 1 (z 1))).ne']
      · simp [intrinsicVariablePowerGate, hz])
  have hrec : intrinsicJointBorelApply cSup hcSup ![f, p] (Function.eval 0) (measurable_pi_apply 0) = f :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut cSup hcSup ![f, p] 0)
  rw [booleanNakanoModular, hpower, hrec]
  change booleanPositiveIntegral cSup hcSup m (coordinateScalar β hcSup id measurable_id).toRational = _
  rw [booleanPositiveIntegral_coordinate]
  let ν := coordinateDistribution β hcSup m
  have hUae : ∀ᵐ x ∂ν, x ∈ U := by
    rw [ae_iff]
    change coordinateDistribution β hcSup m Uᶜ = 0
    rw [coordinateDistribution_apply β hcSup m hU.compl, β.map_compl _ hU, hUtop, compl_top]
    exact (m.mass_eq_zero_iff _).2 rfl
  change (∫⁻ x, ENNReal.ofReal x ∂ν) = _
  calc
    _ = ∫⁻ x, ({1} : Set ℝ).indicator (fun _ => 1) x ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [hUae] with x hx
      rcases hx with rfl | rfl <;> simp
    _ = m.mass a := by
      rw [lintegral_indicator_const (measurableSet_singleton _), one_mul,
        coordinateDistribution_apply β hcSup m (measurableSet_singleton _)]
      simp [β, indicatorEvaluation]

variable {K : Set ℝ}

/-- Evaluate a Borel test of the exponent and multiply by the coordinate weight.
The test is extended by zero outside its domain. -/
def exponentTestGate (H : K → ℝ) (z : Fin 2 → ℝ) : ℝ :=
  Function.extend (Subtype.val : K → ℝ) H (fun _ => 0) (z 1) * intrinsicVariablePowerGate z

theorem measurable_exponentTestGate (hK : MeasurableSet K) {H : K → ℝ} (hH : Measurable H) :
    Measurable (exponentTestGate H) :=
  (((MeasurableEmbedding.subtype_coe hK).measurable_extend hH measurable_const).comp
    (measurable_pi_apply 1)).mul continuous_intrinsicVariablePowerGate.measurable

theorem booleanExponentDistribution_apply_eq_lintegral (f p : S) (hK : MeasurableSet K)
    {s : Set K} (hs : MeasurableSet s) :
    booleanExponentDistribution cSup hcSup m f p K s =
      ∫⁻ z in (Function.eval (1 : Fin 2)) ⁻¹' ((Subtype.val : K → ℝ) '' s),
        ENNReal.ofReal (intrinsicVariablePowerGate z)
        ∂coordinateDistribution (intrinsicJointBorel cSup hcSup ![f, p]) hcSup m := by
  let hi := MeasurableEmbedding.subtype_coe hK
  rw [booleanExponentDistribution, hi.comap_apply, Measure.map_apply (measurable_pi_apply 1)
    (hi.measurableSet_image' hs), withDensity_apply _ (measurable_pi_apply 1 (hi.measurableSet_image' hs))]
  rfl

/-- The exponent law of an indicator is the original mass of the meet
of its event with the tested exponent event. -/
theorem booleanExponentDistribution_indicator_apply (a : C) (p : S) (hK : MeasurableSet K)
    {s : Set K} (hs : MeasurableSet s) :
    booleanExponentDistribution cSup hcSup m (booleanScalarIndicator cSup hcSup a) p K s =
      m.mass (a ⊓ (booleanScalarEvaluation cSup hcSup p).value (Subtype.val '' s)
        ((MeasurableEmbedding.subtype_coe hK).measurableSet_image' hs)) := by
  let f := booleanScalarIndicator cSup hcSup a
  let u : Fin 2 → S := ![f, p]
  let β := intrinsicJointBorel cSup hcSup u
  let ν := coordinateDistribution β hcSup m
  let A : Set (Fin 2 → ℝ) := (Function.eval 1) ⁻¹' ((Subtype.val : K → ℝ) '' s)
  have hA : MeasurableSet A := measurable_pi_apply (1 : Fin 2)
    ((MeasurableEmbedding.subtype_coe hK).measurableSet_image' hs)
  let D : Set (Fin 2 → ℝ) := (Function.eval 0) ⁻¹' ({1} : Set ℝ)
  have hD : MeasurableSet D := measurable_pi_apply (0 : Fin 2) (measurableSet_singleton _)
  let U : Set ℝ := {x | x = 0 ∨ x = 1}
  have hU : MeasurableSet U := (measurableSet_singleton (0 : ℝ)).union (measurableSet_singleton 1)
  let T : Set (Fin 2 → ℝ) := (Function.eval 0) ⁻¹' U
  have hT : MeasurableSet T := measurable_pi_apply (0 : Fin 2) hU
  have hTfull : β.value T hT = ⊤ := by
    rw [show β.value T hT = _ from jointValue_preimage_coordinate cSup hcSup u 0 hU]
    change (booleanScalarEvaluation cSup hcSup f).value U hU = _
    rw [booleanScalarEvaluation_indicator]
    simp [indicatorEvaluation, U]
  have hTae : ∀ᵐ z ∂ν, z ∈ T := by
    rw [ae_iff]
    change coordinateDistribution β hcSup m Tᶜ = 0
    rw [coordinateDistribution_apply _ hcSup m hT.compl, β.map_compl T hT, hTfull, compl_top]
    exact (m.mass_eq_zero_iff _).2 rfl
  rw [booleanExponentDistribution_apply_eq_lintegral cSup hcSup m _ _ hK hs]
  change (∫⁻ z in A, ENNReal.ofReal (intrinsicVariablePowerGate z) ∂ν) = _
  calc
    _ = ∫⁻ z in A, D.indicator (fun _ => 1) z ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_of_ae hTae] with z hz
      change z 0 = 0 ∨ z 0 = 1 at hz
      rcases hz with hz | hz
      · simp [D, Function.eval, intrinsicVariablePowerGate, hz,
          Real.zero_rpow (zero_lt_one.trans_le (le_max_left 1 (z 1))).ne']
      · simp [D, Function.eval, intrinsicVariablePowerGate, hz]
    _ = ν (D ∩ A) := by
      rw [lintegral_indicator_const hD, one_mul, Measure.restrict_apply hD]
    _ = _ := by
      rw [coordinateDistribution_apply β hcSup m (hD.inter hA), β.map_inter hcSup D A hD hA]
      rw [show β.value D hD = _ from jointValue_preimage_coordinate cSup hcSup u 0 (measurableSet_singleton 1),
        show β.value A hA = _ from jointValue_preimage_coordinate cSup hcSup u 1
          ((MeasurableEmbedding.subtype_coe hK).measurableSet_image' hs)]
      change m.mass ((booleanScalarEvaluation cSup hcSup f).value {1} (measurableSet_singleton 1) ⊓
        (booleanScalarEvaluation cSup hcSup p).value (Subtype.val '' s)
          ((MeasurableEmbedding.subtype_coe hK).measurableSet_image' hs)) = _
      rw [booleanScalarEvaluation_indicator]
      simp [indicatorEvaluation]

/-- The law assigns a Borel set the integral of the original power scalar on its exponent event. -/
theorem booleanExponentDistribution_apply_eq_positiveIntegral (f p : S) (hK : MeasurableSet K)
    {s : Set K} (hs : MeasurableSet s) :
    let A : Set (Fin 2 → ℝ) := (Function.eval 1) ⁻¹' ((Subtype.val : K → ℝ) '' s)
    let hA := measurable_pi_apply (1 : Fin 2) ((MeasurableEmbedding.subtype_coe hK).measurableSet_image' hs)
    booleanExponentDistribution cSup hcSup m f p K s =
      booleanPositiveIntegral cSup hcSup m (intrinsicJointBorelApply cSup hcSup ![f, p]
        (A.indicator intrinsicVariablePowerGate) (continuous_intrinsicVariablePowerGate.measurable.indicator hA)) := by
  dsimp only
  rw [booleanExponentDistribution_apply_eq_lintegral cSup hcSup m f p hK hs,
    intrinsicJointBorelApply, booleanPositiveIntegral_coordinate cSup hcSup m]
  rw [← lintegral_indicator (measurable_pi_apply (1 : Fin 2)
    ((MeasurableEmbedding.subtype_coe hK).measurableSet_image' hs))]
  apply lintegral_congr
  intro z
  by_cases hz : z 1 ∈ (Subtype.val : K → ℝ) '' s <;> simp [hz]

private theorem booleanExponentDistribution_coordinate_apply
    {Z : Type*} [MeasurableSpace Z] (β : SigmaBooleanEvaluation Z C cSup)
    (x q : Z → ℝ) (hx : Measurable x) (hq : Measurable q) (hK : MeasurableSet K)
    {s : Set K} (hs : MeasurableSet s) :
    booleanExponentDistribution cSup hcSup m (coordinateScalar β hcSup x hx).toRational
      (coordinateScalar β hcSup q hq).toRational K s =
        ∫⁻ z in q ⁻¹' (Subtype.val '' s), exponentWeight ![x z, q z]
          ∂coordinateDistribution β hcSup m := by
  let u : Fin 2 → Z → ℝ := ![x, q]
  have hu (i : Fin 2) : Measurable (u i) := by fin_cases i <;> assumption
  have htuple : (fun i => (coordinateScalar β hcSup (u i) (hu i)).toRational) =
      ![(coordinateScalar β hcSup x hx).toRational, (coordinateScalar β hcSup q hq).toRational] := by
    funext i
    fin_cases i <;> rfl
  have hB : MeasurableSet (q ⁻¹' (Subtype.val '' s)) :=
    hq ((MeasurableEmbedding.subtype_coe hK).measurableSet_image' hs)
  rw [booleanExponentDistribution_apply_eq_positiveIntegral cSup hcSup m _ _ hK hs]
  rw [← htuple, intrinsicJointBorelApply_of_coordinate, booleanPositiveIntegral_coordinate,
    ← lintegral_indicator hB]
  apply lintegral_congr
  intro z
  by_cases hz : q z ∈ (Subtype.val '' s : Set ℝ) <;> simp [u, exponentWeight, intrinsicVariablePowerGate, hz]

/-- In given Borel coordinates the original law integrates the power weight
over the inverse image of the exponent event. -/
theorem booleanExponentDistribution_apply_of_coordinate
    {Z : Type*} [MeasurableSpace Z] (β : SigmaBooleanEvaluation Z C cSup)
    (x q : Z → ℝ) (hx : Measurable x) (hq : Measurable q) (hK : MeasurableSet K)
    {s : Set K} (hs : MeasurableSet s) :
    booleanExponentDistribution cSup hcSup m (coordinateScalar β hcSup x hx).toRational
      (coordinateScalar β hcSup q hq).toRational K s =
        ∫⁻ z in q ⁻¹' (Subtype.val '' s), ENNReal.ofReal (|x z| ^ max 1 (q z))
          ∂coordinateDistribution β hcSup m :=
  booleanExponentDistribution_coordinate_apply cSup hcSup m β x q hx hq hK hs

/-- The weighted exponent laws add for scalars with disjoint original Boolean
supports. The proof restricts the power integrands to each Borel exponent event. -/
theorem booleanExponentDistribution_add_of_support_inf_eq_bot (f g p : S) (hK : MeasurableSet K)
    (hdis : booleanScalarSupport cSup hcSup f ⊓ booleanScalarSupport cSup hcSup g = ⊥) :
    booleanExponentDistribution cSup hcSup m (booleanScalarAdd cSup hcSup f g) p K =
      booleanExponentDistribution cSup hcSup m f p K +
        booleanExponentDistribution cSup hcSup m g p K := by
  let u : Fin 3 → S := ![f, g, p]
  let β := intrinsicJointBorel cSup hcSup u
  let ν := coordinateDistribution β hcSup m
  let x : (Fin 3 → ℝ) → ℝ := Function.eval 0
  let y : (Fin 3 → ℝ) → ℝ := Function.eval 1
  let q : (Fin 3 → ℝ) → ℝ := Function.eval 2
  have hx : Measurable x := measurable_pi_apply 0
  have hy : Measurable y := measurable_pi_apply 1
  have hq : Measurable q := measurable_pi_apply 2
  have hfx : (coordinateScalar β hcSup x hx).toRational = f :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut cSup hcSup u 0)
  have hgy : (coordinateScalar β hcSup y hy).toRational = g :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut cSup hcSup u 1)
  have hpq : (coordinateScalar β hcSup q hq).toRational = p :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut cSup hcSup u 2)
  have hxy : ∀ᵐ z ∂ν, x z = 0 ∨ y z = 0 := by
    let A := {z | x z ≠ 0}
    let D := {z | y z ≠ 0}
    have hA : MeasurableSet A := hx (measurableSet_singleton (0 : ℝ)).compl
    have hD : MeasurableSet D := hy (measurableSet_singleton (0 : ℝ)).compl
    have hset : {z | ¬ (x z = 0 ∨ y z = 0)} = A ∩ D := by
      ext z
      simp [A, D, not_or]
    rw [ae_iff, hset, coordinateDistribution_apply β hcSup m (hA.inter hD),
      β.map_inter hcSup A D hA hD, ← booleanScalarSupport_coordinate cSup hcSup β x hx,
      ← booleanScalarSupport_coordinate cSup hcSup β y hy]
    dsimp only
    rw [hfx, hgy, hdis]
    exact (m.mass_eq_zero_iff _).2 rfl
  ext1 s hs
  rw [Measure.add_apply _ _ s, ← hfx, ← hgy, ← hpq, booleanScalarAdd_coordinate cSup hcSup β,
    booleanExponentDistribution_coordinate_apply cSup hcSup m β _ _ _ _ hK hs,
    booleanExponentDistribution_coordinate_apply cSup hcSup m β _ _ _ _ hK hs,
    booleanExponentDistribution_coordinate_apply cSup hcSup m β _ _ _ _ hK hs]
  have hw : Measurable (fun z => exponentWeight (![x z, q z])) := by
    apply measurable_exponentWeight.comp
    exact measurable_pi_iff.mpr fun i => by fin_cases i <;> assumption
  rw [← lintegral_add_left hw]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae hxy] with z hz
  have hpos : max 1 (q z) ≠ 0 := (zero_lt_one.trans_le (le_max_left _ _)).ne'
  rcases hz with hz | hz <;> simp [exponentWeight, intrinsicVariablePowerGate, hz, Real.zero_rpow hpos]

private theorem exponentTestGate_eq (H : K → ℝ) (z : Fin 2 → ℝ) :
    exponentTestGate H z =
      if hz : z 1 ∈ K then H ⟨z 1, hz⟩ * intrinsicVariablePowerGate z else 0 := by
  classical
  by_cases hz : z 1 ∈ K
  · rw [dif_pos hz]
    exact congrArg (fun v => v * intrinsicVariablePowerGate z)
      (Subtype.val_injective.extend_apply H (fun _ => 0) ⟨z 1, hz⟩)
  · rw [dif_neg hz, exponentTestGate,
      Function.extend_apply' H (fun _ => 0) (z 1) (fun ⟨q, hq⟩ => hz (hq ▸ q.property)),
      zero_mul]

private theorem intrinsicVariablePowerGate_nonneg (z : Fin 2 → ℝ) :
    0 ≤ intrinsicVariablePowerGate z :=
  Real.rpow_nonneg (abs_nonneg _) _

/-- The nonnegative test identity follows from Borel event masses, finite sums,
and monotone convergence in the original scalar order. -/
private theorem lintegral_booleanExponentDistribution_of_finite (f p : S) (hK : MeasurableSet K)
    {H : K → ℝ≥0∞} (hH : Measurable H) (hfinite : ∀ q, H q ≠ ∞) :
    (∫⁻ q, H q ∂booleanExponentDistribution cSup hcSup m f p K) =
      booleanPositiveIntegral cSup hcSup m
        (intrinsicJointBorelApply cSup hcSup ![f, p] (exponentTestGate fun q => (H q).toReal)
          (measurable_exponentTestGate hK hH.ennreal_toReal)) := by
  let β := intrinsicJointBorel cSup hcSup (![f, p] : Fin 2 → S)
  let law := booleanExponentDistribution cSup hcSup m f p K
  let gate (G : K → ℝ≥0∞) := exponentTestGate fun q => (G q).toReal
  let hgate {G : K → ℝ≥0∞} (hG : Measurable G) : Measurable (gate G) :=
    measurable_exponentTestGate hK hG.ennreal_toReal
  let scalar (G : K → ℝ≥0∞) (hG : Measurable G) :=
    (coordinateScalar β hcSup (gate G) (hgate hG)).toRational
  change (∫⁻ q, H q ∂law) = booleanPositiveIntegral cSup hcSup m (scalar H hH)
  refine Measurable.ennreal_induction (motive := fun G => ∀ (hG : Measurable G), (∀ q, G q ≠ ∞) →
    (∫⁻ q, G q ∂law) = booleanPositiveIntegral cSup hcSup m (scalar G hG)) ?_ ?_ ?_ hH hH hfinite
  · intro c s hs _ hfinite
    let A : Set (Fin 2 → ℝ) := (Function.eval (1 : Fin 2)) ⁻¹' ((Subtype.val : K → ℝ) '' s)
    have hA : MeasurableSet A :=
      measurable_pi_apply 1 ((MeasurableEmbedding.subtype_coe hK).measurableSet_image' hs)
    rw [lintegral_indicator_const hs, booleanExponentDistribution_apply_eq_positiveIntegral cSup hcSup m f p hK hs]
    change c * booleanPositiveIntegral cSup hcSup m
        ((coordinateScalar β hcSup (A.indicator intrinsicVariablePowerGate)
          (continuous_intrinsicVariablePowerGate.measurable.indicator hA)).toRational) = _
    dsimp only [scalar]
    rw [booleanPositiveIntegral_coordinate cSup hcSup m β,
      booleanPositiveIntegral_coordinate cSup hcSup m β]
    rw [← lintegral_const_mul c
      (continuous_intrinsicVariablePowerGate.measurable.indicator hA).ennreal_ofReal]
    apply lintegral_congr
    intro z
    dsimp only [gate]
    by_cases hz : z 1 ∈ K
    · let q : K := ⟨z 1, hz⟩
      have hmem : z ∈ A ↔ q ∈ s := by
        change (q : ℝ) ∈ Subtype.val '' s ↔ q ∈ s
        exact Subtype.val_injective.mem_set_image
      by_cases hq : q ∈ s
      · have hc : c ≠ ∞ := by simpa [hq] using hfinite q
        rw [indicator_of_mem (hmem.mpr hq), exponentTestGate_eq, dif_pos hz,
          indicator_of_mem hq, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hc]
      · rw [indicator_of_notMem (hmem.not.mpr hq), exponentTestGate_eq, dif_pos hz,
          indicator_of_notMem hq]
        simp
    · have hzA : z ∉ A := by
        rintro ⟨q, _, hq⟩
        change (q : ℝ) = z 1 at hq
        exact hz (hq ▸ q.property)
      rw [indicator_of_notMem hzA, exponentTestGate_eq, dif_neg hz, ENNReal.ofReal_zero, mul_zero]
  · intro G J _ hG hJ ihG ihJ _ hfinite
    have hGfin q : G q ≠ ∞ := (ENNReal.add_ne_top.mp (hfinite q)).1
    have hJfin q : J q ≠ ∞ := (ENNReal.add_ne_top.mp (hfinite q)).2
    have hnonneg (L : K → ℝ≥0∞) (hL : Measurable L) :
        booleanScalarConst cSup hcSup 0 ≤ scalar L hL := by
      rw [booleanScalarConst_coordinate cSup hcSup β]
      apply coordinateScalar_le_of_le cSup hcSup β
      intro z
      by_cases hz : z 1 ∈ K
      · simpa only [gate, exponentTestGate_eq, dif_pos hz] using
          mul_nonneg ENNReal.toReal_nonneg (intrinsicVariablePowerGate_nonneg z)
      · simp [gate, exponentTestGate_eq, hz]
    have hsum : gate (G + J) = fun z => gate G z + gate J z := by
      funext z
      by_cases hz : z 1 ∈ K <;>
        simp [gate, exponentTestGate_eq, hz, ENNReal.toReal_add (hGfin _) (hJfin _), add_mul]
    have hscalar : scalar (G + J) (hG.add hJ) =
        booleanScalarAdd cSup hcSup (scalar G hG) (scalar J hJ) := by
      dsimp only [scalar]
      rw [booleanScalarAdd_coordinate cSup hcSup β]
      exact IntrinsicRationalScalar.ext fun q => by simp only [hsum]
    change (∫⁻ q, G q + J q ∂law) = _
    rw [lintegral_add_left hG, ihG hG hGfin, ihJ hJ hJfin, hscalar,
      booleanPositiveIntegral_add cSup hcSup m (hnonneg G hG) (hnonneg J hJ)]
  · intro G hG hmono ih _ hfinite
    have hGfin (n : ℕ) (q : K) : G n q ≠ ∞ :=
      ne_top_of_le_ne_top (hfinite q) (le_iSup (fun n => G n q) n)
    have hpoint (z : Fin 2 → ℝ) :
        IsLUB (range fun n => gate (G n) z) (gate (fun q => ⨆ n, G n q) z) := by
      by_cases hz : z 1 ∈ K
      · let q : K := ⟨z 1, hz⟩
        simp only [gate, exponentTestGate_eq, dif_pos hz]
        change IsLUB (range fun n => (G n q).toReal * intrinsicVariablePowerGate z)
          ((⨆ n, G n q).toReal * intrinsicVariablePowerGate z)
        have hbound : BddAbove (range fun n => (G n q).toReal) :=
          ⟨(⨆ n, G n q).toReal, by
            rintro _ ⟨n, rfl⟩
            exact ENNReal.toReal_mono (hfinite q) (le_iSup (fun n => G n q) n)⟩
        rw [ENNReal.toReal_iSup (fun n => hGfin n q)]
        simpa only [← range_comp'] using (isLUB_ciSup hbound).mul_right (intrinsicVariablePowerGate_nonneg z)
      · simp [gate, exponentTestGate_eq, hz, range_const, isLUB_singleton]
    have hscalar : Monotone (fun n => scalar (G n) (hG n)) := by
      intro i j hij
      apply coordinateScalar_le_of_le cSup hcSup β
      intro z
      by_cases hz : z 1 ∈ K
      · simp only [gate, exponentTestGate_eq, dif_pos hz]
        exact mul_le_mul_of_nonneg_right (ENNReal.toReal_mono (hGfin j _) (hmono hij _))
          (intrinsicVariablePowerGate_nonneg z)
      · simp [gate, exponentTestGate_eq, hz]
    rw [lintegral_iSup hG hmono,
      booleanPositiveIntegral_monotone_isLUB cSup hcSup m _ hscalar
        (coordinateScalar_isLUB cSup hcSup β _ _ (fun n => hgate (hG n)) _ hpoint)]
    simp only [fun n => ih n (hG n) (hGfin n)]

/-- The positive part of any real Borel test satisfies the weighted cut-integral identity. -/
theorem lintegral_booleanExponentDistribution (f p : S) (hK : MeasurableSet K)
    {H : K → ℝ} (hH : Measurable H) :
    (∫⁻ q, ENNReal.ofReal (H q) ∂booleanExponentDistribution cSup hcSup m f p K) =
      booleanPositiveIntegral cSup hcSup m
        (intrinsicJointBorelApply cSup hcSup ![f, p] (exponentTestGate H)
          (measurable_exponentTestGate hK hH)) := by
  rw [lintegral_booleanExponentDistribution_of_finite cSup hcSup m f p hK hH.ennreal_ofReal
    (fun _ => ENNReal.ofReal_ne_top)]
  simp only [intrinsicJointBorelApply, booleanPositiveIntegral_coordinate cSup hcSup m]
  apply lintegral_congr
  intro z
  by_cases hz : z 1 ∈ K
  · simp only [exponentTestGate_eq, dif_pos hz,
      ENNReal.ofReal_mul' (intrinsicVariablePowerGate_nonneg z), ENNReal.ofReal_toReal ENNReal.ofReal_ne_top]
  · simp [exponentTestGate_eq, hz]

/-- An integrable test against the exponent law pulls back to the signed integral
of an integrable scalar on the original Boolean measure algebra. -/
theorem integral_booleanExponentDistribution (f p : S) (hK : MeasurableSet K)
    {H : K → ℝ} (hH : Measurable H)
    (hHi : Integrable H (booleanExponentDistribution cSup hcSup m f p K)) :
    let z := intrinsicJointBorelApply cSup hcSup ![f, p] (exponentTestGate H) (measurable_exponentTestGate hK hH)
    (∫ q, H q ∂booleanExponentDistribution cSup hcSup m f p K) =
        booleanSignedIntegral cSup hcSup m z ∧
      booleanPositiveIntegral cSup hcSup m (booleanScalarAbs cSup hcSup z) < ∞ := by
  dsimp only
  have hneg : exponentTestGate (fun q => -H q) = fun z => -exponentTestGate H z := by
    funext z
    by_cases hz : z 1 ∈ K <;> simp [exponentTestGate_eq, hz]
  have habs : exponentTestGate (fun q => |H q|) = fun z => |exponentTestGate H z| := by
    funext z
    by_cases hz : z 1 ∈ K <;>
      simp [exponentTestGate_eq, hz, abs_mul, abs_of_nonneg (intrinsicVariablePowerGate_nonneg z)]
  constructor
  · rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hHi,
      lintegral_booleanExponentDistribution cSup hcSup m f p hK hH,
      lintegral_booleanExponentDistribution cSup hcSup m f p hK hH.neg, booleanSignedIntegral,
      intrinsicJointBorelApply, booleanScalarNeg_coordinate cSup hcSup]
    congr 3
    exact IntrinsicRationalScalar.ext fun q => by simp only [intrinsicJointBorelApply, hneg]
  · rw [intrinsicJointBorelApply, booleanScalarAbs_coordinate cSup hcSup]
    have he := lintegral_booleanExponentDistribution cSup hcSup m f p hK hH.abs
    rw [intrinsicJointBorelApply] at he
    simp only [booleanPositiveIntegral_coordinate cSup hcSup m, habs] at he ⊢
    rw [← he]
    simpa only [Real.norm_eq_abs] using (hasFiniteIntegral_iff_norm H).mp hHi.2

private theorem measurable_rpow_test {t : ℝ} (ht : 0 < t) :
    Measurable (fun q : K => t ^ (q : ℝ)) :=
  ((Real.continuous_const_rpow ht.ne').comp continuous_subtype_val).measurable

private def scaleFirstCoordinate (t : ℝ) (z : Fin 2 → ℝ) : Fin 2 → ℝ := ![t * z 0, z 1]

private theorem measurable_scaleFirstCoordinate (t : ℝ) : Measurable (scaleFirstCoordinate t) := by
  apply measurable_pi_iff.mpr
  intro i
  fin_cases i
  · exact measurable_const.mul (measurable_pi_apply (0 : Fin 2))
  · exact measurable_pi_apply (1 : Fin 2)

private theorem intrinsicJointBorelApply_smul (f p : S) (t : ℝ)
    {G : (Fin 2 → ℝ) → ℝ} (hG : Measurable G) :
    intrinsicJointBorelApply cSup hcSup ![booleanScalarSmul cSup hcSup t f, p]
      G hG = intrinsicJointBorelApply cSup hcSup ![f, p] (G ∘ scaleFirstCoordinate t)
      (hG.comp (measurable_scaleFirstCoordinate t)) := by
  have hH (i : Fin 2) := (measurable_pi_iff.mp (measurable_scaleFirstCoordinate t)) i
  have htuple : (fun i => intrinsicJointBorelApply cSup hcSup ![f, p]
      (fun z => scaleFirstCoordinate t z i) (hH i)) =
      ![booleanScalarSmul cSup hcSup t f, p] := by
    funext i
    apply IntrinsicRationalScalar.ext
    intro q
    fin_cases i
    · have hmul : Measurable (fun x : ℝ => t * x) := measurable_const.mul measurable_id
      exact jointValue_preimage_coordinate cSup hcSup ![f, p] 0 (hmul measurableSet_Ioi)
    · exact intrinsicJointBorel_coordinateCut cSup hcSup ![f, p] 1 q
  rw [← htuple, intrinsicJointBorelApply_comp]
  rfl

private theorem intrinsicVariablePowerGate_smul (t : ℝ) (z : Fin 2 → ℝ) (hp : 1 ≤ z 1) :
    intrinsicVariablePowerGate (scaleFirstCoordinate t z) = |t| ^ z 1 * intrinsicVariablePowerGate z := by
  change |t * z 0| ^ max 1 (z 1) = |t| ^ z 1 * |z 0| ^ max 1 (z 1)
  rw [max_eq_right hp, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]

/-- On the Boolean-full exponent range the test `q ↦ t ^ q` gives the power
integrand of the rescaled scalar, including where the scalar vanishes. -/
private theorem rpow_test_eq_scaled_power (f p : S) (hK : MeasurableSet K)
    (hK₁ : K ⊆ Ici 1) (hfull : (booleanScalarEvaluation cSup hcSup p).value K hK = ⊤)
    {t : ℝ} (ht : 0 < t) :
    intrinsicJointBorelApply cSup hcSup ![f, p] (exponentTestGate (fun q : K => t ^ (q : ℝ)))
      (measurable_exponentTestGate hK (measurable_rpow_test ht)) =
    intrinsicJointBorelApply cSup hcSup ![booleanScalarSmul cSup hcSup t f, p]
      intrinsicVariablePowerGate continuous_intrinsicVariablePowerGate.measurable := by
  rw [intrinsicJointBorelApply_smul]
  apply intrinsicJointBorelApply_eq_of_eqOn cSup hcSup ![f, p] (measurable_pi_apply (1 : Fin 2) hK)
    ((jointValue_preimage_coordinate cSup hcSup ![f, p] 1 hK).trans hfull)
  intro z hz
  change z 1 ∈ K at hz
  rw [exponentTestGate_eq, dif_pos hz, Function.comp_apply, intrinsicVariablePowerGate_smul t z (hK₁ hz),
    abs_of_pos ht]

/-- The scaling formula on the original Boolean measure algebra, with extended
nonnegative values even when the initial scalar has infinite modular. -/
theorem booleanNakanoModular_smul_eq_lintegral (f p : S) (hK : MeasurableSet K)
    (hK₁ : K ⊆ Ici 1) (hfull : (booleanScalarEvaluation cSup hcSup p).value K hK = ⊤)
    {t : ℝ} (ht : 0 < t) :
    booleanNakanoModular cSup hcSup m (booleanScalarSmul cSup hcSup t f) p =
      ∫⁻ q, ENNReal.ofReal (t ^ (q : ℝ)) ∂booleanExponentDistribution cSup hcSup m f p K := by
  rw [lintegral_booleanExponentDistribution cSup hcSup m f p hK (measurable_rpow_test ht),
    rpow_test_eq_scaled_power cSup hcSup f p hK hK₁ hfull ht, booleanNakanoModular]

/-- The real-valued scaling formula for the original Boolean cut modular. -/
theorem booleanNakanoModular_smul_toReal_eq_integral (f p : S) (hK : MeasurableSet K)
    (hK₁ : K ⊆ Ici 1) (hfull : (booleanScalarEvaluation cSup hcSup p).value K hK = ⊤)
    {t : ℝ} (ht : 0 < t) :
    (booleanNakanoModular cSup hcSup m (booleanScalarSmul cSup hcSup t f) p).toReal =
      ∫ q, t ^ (q : ℝ) ∂booleanExponentDistribution cSup hcSup m f p K := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => Real.rpow_nonneg ht.le _)
    (measurable_rpow_test ht).aestronglyMeasurable,
    booleanNakanoModular_smul_eq_lintegral cSup hcSup m f p hK hK₁ hfull ht]

/-- Scale one gives the total mass of the original exponent law. -/
theorem booleanExponentDistribution_univ (f p : S) (hK : MeasurableSet K)
    (hK₁ : K ⊆ Ici 1) (hfull : (booleanScalarEvaluation cSup hcSup p).value K hK = ⊤) :
    booleanExponentDistribution cSup hcSup m f p K univ = booleanNakanoModular cSup hcSup m f p := by
  simpa only [booleanScalarSmul_one, Real.one_rpow, ENNReal.ofReal_one, lintegral_one] using
    (booleanNakanoModular_smul_eq_lintegral cSup hcSup m f p hK hK₁ hfull (t := 1) zero_lt_one).symm

/-- If the exponent is bounded above by `R`, doubling is bounded by
`2^R` on the original cut scalars. -/
theorem booleanNakanoModular_deltaTwo (f p : S) (hK : MeasurableSet K)
    {R : ℝ} (hKR : K ⊆ Icc 1 R)
    (hfull : (booleanScalarEvaluation cSup hcSup p).value K hK = ⊤) :
    booleanNakanoModular cSup hcSup m (booleanScalarSmul cSup hcSup 2 f) p ≤
      (2 : ℝ≥0∞) ^ R * booleanNakanoModular cSup hcSup m f p := by
  have hK₁ : K ⊆ Ici 1 := fun _ h => (hKR h).1
  rw [booleanNakanoModular_smul_eq_lintegral cSup hcSup m f p hK hK₁ hfull (by norm_num),
    ← booleanExponentDistribution_univ cSup hcSup m f p hK hK₁ hfull,
    ← lintegral_one (μ := booleanExponentDistribution cSup hcSup m f p K),
    ← lintegral_const_mul _ measurable_const]
  apply lintegral_mono
  intro q
  change ENNReal.ofReal ((2 : ℝ) ^ (q : ℝ)) ≤ (2 : ℝ≥0∞) ^ R * 1
  rw [mul_one, ← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2),
    show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num]
  exact ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (hKR q.property).2

/-- Multiplying the scalar by a nonzero real reweights its exponent law by
`q ↦ |t| ^ q`. The Borel mass formula follows by testing with `1_s(q) |t| ^ q`. -/
theorem booleanExponentDistribution_smul (f p : S) (hK : MeasurableSet K) (hK₁ : K ⊆ Ici 1)
    {t : ℝ} (ht : t ≠ 0) :
    booleanExponentDistribution cSup hcSup m (booleanScalarSmul cSup hcSup t f) p K =
      (booleanExponentDistribution cSup hcSup m f p K).withDensity
        (fun q => ENNReal.ofReal (|t| ^ (q : ℝ))) := by
  ext1 s hs
  let H : K → ℝ := fun q => |t| ^ (q : ℝ)
  have hH : Measurable H := measurable_rpow_test (abs_pos.mpr ht)
  rw [withDensity_apply _ hs, ← lintegral_indicator hs]
  have htest : (s.indicator fun q : K => ENNReal.ofReal (H q)) =
      fun q => ENNReal.ofReal (s.indicator H q) := by
    funext q
    by_cases hq : q ∈ s <;> simp [hq]
  change _ = ∫⁻ q, (s.indicator fun q => ENNReal.ofReal (H q)) q
    ∂booleanExponentDistribution cSup hcSup m f p K
  rw [htest, lintegral_booleanExponentDistribution cSup hcSup m f p hK (hH.indicator hs),
    booleanExponentDistribution_apply_eq_positiveIntegral cSup hcSup m _ p hK hs]
  rw [intrinsicJointBorelApply_smul]
  congr 1
  let A : Set (Fin 2 → ℝ) := (Function.eval 1) ⁻¹' ((Subtype.val : K → ℝ) '' s)
  have hgate : (A.indicator intrinsicVariablePowerGate) ∘ scaleFirstCoordinate t =
      exponentTestGate (s.indicator H) := by
    funext z
    rw [Function.comp_apply, exponentTestGate_eq]
    by_cases hz : z 1 ∈ K
    · let q : K := ⟨z 1, hz⟩
      have hmem : scaleFirstCoordinate t z ∈ A ↔ q ∈ s := by
        change (q : ℝ) ∈ Subtype.val '' s ↔ q ∈ s
        exact Subtype.val_injective.mem_set_image
      rw [dif_pos hz]
      by_cases hq : q ∈ s
      · rw [indicator_of_mem (hmem.mpr hq), indicator_of_mem hq,
          intrinsicVariablePowerGate_smul t z (hK₁ hz)]
      · rw [indicator_of_notMem (hmem.not.mpr hq), indicator_of_notMem hq, zero_mul]
    · have hzA : scaleFirstCoordinate t z ∉ A := by
        rintro ⟨q, _, hq⟩
        change (q : ℝ) = z 1 at hq
        exact hz (hq ▸ q.property)
      rw [indicator_of_notMem hzA, dif_neg hz]
  dsimp only [A] at hgate
  exact IntrinsicRationalScalar.ext fun q => by simp only [intrinsicJointBorelApply_cut, hgate]

/-- A Borel exponent event has zero law mass exactly when it misses the original support. -/
theorem booleanExponentDistribution_apply_eq_zero_iff (f p : S) (hK : MeasurableSet K)
    {s : Set K} (hs : MeasurableSet s) :
    booleanExponentDistribution cSup hcSup m f p K s = 0 ↔
      (booleanScalarEvaluation cSup hcSup p).value (Subtype.val '' s)
        ((MeasurableEmbedding.subtype_coe hK).measurableSet_image' hs) ⊓
        (booleanScalarEvaluation cSup hcSup f).value {x | x ≠ 0}
          (measurableSet_singleton (0 : ℝ)).compl = ⊥ := by
  let A : Set (Fin 2 → ℝ) := (Function.eval 1) ⁻¹' ((Subtype.val : K → ℝ) '' s)
  have hA : MeasurableSet A := measurable_pi_apply (1 : Fin 2)
    ((MeasurableEmbedding.subtype_coe hK).measurableSet_image' hs)
  let T : Set (Fin 2 → ℝ) := (Function.eval 0) ⁻¹' {x : ℝ | x ≠ 0}
  have hT : MeasurableSet T := measurable_pi_apply (0 : Fin 2) (measurableSet_singleton (0 : ℝ)).compl
  have hweight : {z | exponentWeight z ≠ 0} = T := by
    ext z
    change ENNReal.ofReal (|z 0| ^ max 1 (z 1)) ≠ 0 ↔ z 0 ≠ 0
    constructor
    · intro h hz
      exact h (by rw [hz, abs_zero, Real.zero_rpow (by positivity), ENNReal.ofReal_zero])
    · intro hz
      exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hz) _)).ne'
  rw [booleanExponentDistribution, (MeasurableEmbedding.subtype_coe hK).comap_apply,
    Measure.map_apply (measurable_pi_apply 1) ((MeasurableEmbedding.subtype_coe hK).measurableSet_image' hs),
    withDensity_apply_eq_zero measurable_exponentWeight, hweight, inter_comm T A,
    coordinateDistribution_apply _ hcSup m (hA.inter hT), m.mass_eq_zero_iff,
    (intrinsicJointBorel cSup hcSup (![f, p] : Fin 2 → S)).map_inter hcSup A T hA hT,
    jointValue_preimage_coordinate cSup hcSup (![f, p] : Fin 2 → S) 1,
    jointValue_preimage_coordinate cSup hcSup (![f, p] : Fin 2 → S) 0]
  rfl

/-- The weighted exponent law gives mass zero to any Borel set with zero exponent event. -/
theorem booleanExponentDistribution_preimage_eq_zero (f p : S) (hK : MeasurableSet K)
    {A : Set ℝ} (hA : MeasurableSet A) (hzero : (booleanScalarEvaluation cSup hcSup p).value A hA = ⊥) :
    booleanExponentDistribution cSup hcSup m f p K (Subtype.val ⁻¹' A) = 0 := by
  let β := booleanScalarEvaluation cSup hcSup p
  let s : Set K := Subtype.val ⁻¹' A
  have hs : MeasurableSet s := hA.preimage measurable_subtype_coe
  let T : Set ℝ := Subtype.val '' s
  have hT : MeasurableSet T := (MeasurableEmbedding.subtype_coe hK).measurableSet_image' hs
  have hTA : T ⊆ A := image_preimage_subset Subtype.val A
  have hzeroT : β.value T hT = ⊥ := calc
    _ = β.value (T ∩ A) (hT.inter hA) := by congr 1; exact (inter_eq_left.mpr hTA).symm
    _ = _ := by rw [β.map_inter hcSup T A hT hA, hzero, inf_bot_eq]
  apply (booleanExponentDistribution_apply_eq_zero_iff cSup hcSup m f p hK hs).mpr
  change β.value T hT ⊓ _ = ⊥
  rw [hzeroT, bot_inf_eq]

/-- With a Boolean-full exponent range, an ambient Borel set has zero law mass
exactly when its exponent event misses the vector's support. -/
theorem booleanExponentDistribution_preimage_eq_zero_iff (f p : S) (hK : MeasurableSet K)
    (hfull : (booleanScalarEvaluation cSup hcSup p).value K hK = ⊤)
    {A : Set ℝ} (hA : MeasurableSet A) :
    booleanExponentDistribution cSup hcSup m f p K (Subtype.val ⁻¹' A) = 0 ↔
      (booleanScalarEvaluation cSup hcSup p).value A hA ⊓ booleanScalarSupport cSup hcSup f = ⊥ := by
  let β := booleanScalarEvaluation cSup hcSup p
  let s : Set K := Subtype.val ⁻¹' A
  have hs : MeasurableSet s := hA.preimage measurable_subtype_coe
  have himage : Subtype.val '' s = K ∩ A := by
    ext q
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.property, hz⟩
    · rintro ⟨hqK, hqA⟩
      exact ⟨⟨q, hqK⟩, hqA, rfl⟩
  have hvalue :
      β.value (Subtype.val '' s) ((MeasurableEmbedding.subtype_coe hK).measurableSet_image' hs) =
        β.value A hA := calc
    _ = β.value (K ∩ A) (hK.inter hA) := by congr 1
    _ = _ := by rw [β.map_inter hcSup K A hK hA, hfull, top_inf_eq]
  rw [booleanExponentDistribution_apply_eq_zero_iff cSup hcSup m f p hK hs, hvalue]
  rfl

/-- A Borel set containing the exponent on the original Boolean support
has full measure for the weighted exponent law. -/
theorem ae_mem_of_support_le_exponentEvent (f p : S) (hK : MeasurableSet K)
    (hfull : (booleanScalarEvaluation cSup hcSup p).value K hK = ⊤)
    {A : Set ℝ} (hA : MeasurableSet A)
    (hsupport : booleanScalarSupport cSup hcSup f ≤ (booleanScalarEvaluation cSup hcSup p).value A hA) :
    ∀ᵐ q : K ∂booleanExponentDistribution cSup hcSup m f p K, (q : ℝ) ∈ A := by
  rw [ae_iff]
  change booleanExponentDistribution cSup hcSup m f p K (Subtype.val ⁻¹' Aᶜ) = 0
  apply (booleanExponentDistribution_preimage_eq_zero_iff cSup hcSup m f p hK hfull hA.compl).2
  let β := booleanScalarEvaluation cSup hcSup p
  change β.value Aᶜ hA.compl ⊓ booleanScalarSupport cSup hcSup f = ⊥
  rw [β.map_compl A hA]
  exact le_bot_iff.mp ((inf_le_inf_left _ hsupport).trans_eq compl_inf_eq_bot)

end
end NakanoLattices
