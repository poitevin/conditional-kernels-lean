import NakanoLattices.ParameterBands.DefinableMeasurableProducts

/-! Bounded parameter multipliers approximate every measurable ratio on an anchor. -/

namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing Filter GurarijBanachLattice MeasureTheory Set
open scoped ENNReal NNReal Topology

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joins" => fun f : ℕ → _ => ⨆ n, f n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "eval" => booleanScalarEvaluation joins joinLUB
local notation "σ" => booleanScalarSupport joins joinLUB
local notation "mul" => booleanScalarMul joins joinLUB

local instance productApproximationIdeal (b : C) : CompleteBooleanAlgebra (Iic b) :=
  principalIdealCompleteBooleanAlgebra b

private def clip (M : ℝ≥0) (x : ℝ) : ℝ := min (max (-(M : ℝ)) x) M

private theorem measurable_clip (M : ℝ≥0) : Measurable (clip M) :=
  (measurable_const.max measurable_id).min measurable_const

private def clipScalar (M : ℝ≥0) (f : IntrinsicRationalScalar C ⊥ ⊤) :
    IntrinsicRationalScalar C ⊥ ⊤ :=
  intrinsicJointBorelApply joins joinLUB (fun _ : Fin 1 => f)
    (fun z => clip M (z 0)) ((measurable_clip M).comp (measurable_pi_apply 0))

private theorem clipScalar_cut (M : ℝ≥0) (f : IntrinsicRationalScalar C ⊥ ⊤) (r : ℚ) :
    (clipScalar M f).cut r =
      if (r : ℝ) < -(M : ℝ) then ⊤ else if (r : ℝ) < M then f.cut r else ⊥ := by
  let β := intrinsicJointBorel joins joinLUB (fun _ : Fin 1 => f)
  rw [clipScalar, intrinsicJointBorelApply_cut]
  by_cases h₀ : (r : ℝ) < -(M : ℝ)
  · have h₁ := h₀.trans_le (neg_le_self M.2)
    rw [if_pos h₀]
    change β.value _ _ = _
    calc
      _ = β.value univ MeasurableSet.univ := by
        congr 1
        ext z
        simp only [clip, mem_preimage, mem_Ioi, lt_min_iff, lt_max_iff, h₀, h₁, true_or, and_self, mem_univ]
      _ = ⊤ := β.map_univ
  · rw [if_neg h₀]
    by_cases h₁ : (r : ℝ) < M
    · rw [if_pos h₁]
      change β.value _ _ = _
      rw [← intrinsicJointBorel_coordinateCut joins joinLUB (fun _ : Fin 1 => f) 0 r]
      congr 1
      ext z
      simp only [clip, mem_preimage, mem_Ioi, lt_min_iff, lt_max_iff, h₀, h₁, false_or, and_true]
    · rw [if_neg h₁]
      change β.value _ _ = _
      calc
        _ = β.value ∅ MeasurableSet.empty := by
          congr 1
          ext z
          simp only [clip, mem_preimage, mem_Ioi, lt_min_iff, h₁, and_false, notMem_empty]
        _ = ⊥ := β.map_empty

private theorem clipScalar_bounded (M : ℝ≥0) (f : IntrinsicRationalScalar C ⊥ ⊤) :
    BooleanScalarBoundedBy M (clipScalar M f) := by
  constructor
  · intro r
    rw [booleanScalarConst_cut, clipScalar_cut]
    split_ifs <;> simp
  · intro r
    rw [booleanScalarConst_cut, clipScalar_cut]
    have h (hr : (r : ℝ) < -(M : ℝ)) : (r : ℝ) < (M : ℝ) :=
      hr.trans_le (neg_le_self M.2)
    split_ifs <;> simp_all

private theorem abs_clip_sub_le (M : ℝ≥0) (x : ℝ) : |clip M x - x| ≤ |x| := by
  unfold clip
  have hm : 0 ≤ (M : ℝ) := M.2
  by_cases hlo : x < -(M : ℝ)
  · rw [max_eq_left hlo.le, min_eq_left (neg_le_self hm),
      abs_of_nonneg (sub_nonneg.mpr hlo.le), abs_of_nonpos (hlo.le.trans (neg_nonpos.mpr hm))]
    linarith only [hm]
  · rw [max_eq_right (le_of_not_gt hlo)]
    by_cases hhi : (M : ℝ) < x
    · rw [min_eq_right hhi.le, abs_of_nonpos (sub_nonpos.mpr hhi.le),
        abs_of_nonneg (hm.trans hhi.le)]
      linarith only [hm]
    · rw [min_eq_left (le_of_not_gt hhi), sub_self, abs_zero]
      exact abs_nonneg _

variable {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}

local notation "X" => BooleanNakanoSpace μ p
local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤
local notation "Θ" => cutModular (m := μ) (p := p)

private theorem tendsto_clippedRatioProduct (a f : X) (hf : f ∈ principalBand a) :
    let g := intrinsicScalarZeroExtend (σ a.scalar) (supportRatio a f)
    Tendsto (fun n : ℕ => boundedScalarProduct a (clipScalar (n : ℝ≥0) g) (n : ℝ≥0)
      (clipScalar_bounded (n : ℝ≥0) g)) atTop (𝓝 f) := by
  let g := intrinsicScalarZeroExtend (σ a.scalar) (supportRatio a f)
  let approx (n : ℕ) := boundedScalarProduct a (clipScalar (n : ℝ≥0) g) (n : ℝ≥0)
    (clipScalar_bounded (n : ℝ≥0) g)
  change Tendsto approx atTop (𝓝 f)
  have hproj : eventProjection (σ a.scalar) f = f := by
    rw [principalBand_eq_supportBand, mem_eventBand_iff] at hf
    exact (eventProjection_eq_self_iff _ _).mpr hf
  have hmul : mul a.scalar g = f.scalar := by
    rw [show mul a.scalar g = fromSupportScalar a (supportRatio a f) from rfl,
      fromSupportScalar_supportRatio, hproj]
  let u : Fin 3 → Scalar := ![a.scalar, g, p.scalar]
  let β := intrinsicJointBorel joins joinLUB u
  let Z := Fin 3 → ℝ
  let A : Z → ℝ := Function.eval 0
  let G : Z → ℝ := Function.eval 1
  let P : Z → ℝ := Function.eval 2
  have hA : Measurable A := measurable_pi_apply 0
  have hG : Measurable G := measurable_pi_apply 1
  have hP : Measurable P := measurable_pi_apply 2
  have ea : (coordinateScalar β joinLUB A hA).toRational = a.scalar := jointCoordinate_eq u 0
  have eg : (coordinateScalar β joinLUB G hG).toRational = g := jointCoordinate_eq u 1
  have ep : (coordinateScalar β joinLUB P hP).toRational = p.scalar := jointCoordinate_eq u 2
  let U (z : Z) := A z * G z
  have hU : Measurable U := hA.mul hG
  have ef : f.scalar = (coordinateScalar β joinLUB U hU).toRational := by
    rw [← hmul, ← ea, ← eg, booleanScalarMul_coordinate]
  let V (n : ℕ) (z : Z) := A z * clip (n : ℝ≥0) (G z)
  have hV (n : ℕ) : Measurable (V n) := hA.mul ((measurable_clip _).comp hG)
  have ev (n : ℕ) : (approx n).scalar = (coordinateScalar β joinLUB (V n) (hV n)).toRational := by
    have hc : clipScalar (n : ℝ≥0) g =
        (coordinateScalar β joinLUB (fun z => clip (n : ℝ≥0) (G z))
          ((measurable_clip _).comp hG)).toRational := by
      rw [clipScalar, ← eg]
      exact intrinsicJointBorelApply_of_coordinate joins joinLUB β
        (fun _ : Fin 1 => G) (fun _ => hG) _ _
    change mul a.scalar (clipScalar (n : ℝ≥0) g) = _
    rw [← ea, hc, booleanScalarMul_coordinate]
  let power (F : Z → ℝ) (z : Z) := |F z| ^ max 1 (P z)
  have hpower (F : Z → ℝ) (hF : Measurable F) : Measurable (power F) :=
    hF.abs.pow (measurable_const.max hP)
  have hmod (F : Z → ℝ) (hF : Measurable F) :
      booleanPositiveIntegral joins joinLUB μ (coordinateScalar β joinLUB (power F) (hpower F hF)).toRational =
        booleanNakanoModular joins joinLUB μ (coordinateScalar β joinLUB F hF).toRational p.scalar := by
    rw [← ep, booleanPositiveIntegral_coordinate, booleanNakanoModular_coordinate]
  have hfin : booleanPositiveIntegral joins joinLUB μ
      (coordinateScalar β joinLUB (power U) (hpower U hU)).toRational < ∞ := by
    rw [hmod U hU, ← ef]
    exact f.finite_modular
  have hdom (n : ℕ) (z : Z) : power (V n - U) z ≤ power U z := by
    apply Real.rpow_le_rpow (abs_nonneg _) _ (zero_le_one.trans (le_max_left _ _))
    change |A z * clip (n : ℝ≥0) (G z) - A z * G z| ≤ |A z * G z|
    rw [← mul_sub, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_clip_sub_le _ _) (abs_nonneg _)
  have hlim (z : Z) : Tendsto (fun n => power (V n - U) z) atTop (𝓝 0) := by
    obtain ⟨N, hN⟩ := exists_nat_ge |G z|
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_ge_atTop N] with n hn
    have h : |G z| ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
    obtain ⟨hl, hr⟩ := abs_le.mp h
    have hc : clip (n : ℝ≥0) (G z) = G z := by
      change min (max (-(n : ℝ)) (G z)) (n : ℝ) = G z
      rw [max_eq_right hl, min_eq_left hr]
    change |A z * clip (n : ℝ≥0) (G z) - A z * G z| ^ max 1 (P z) = 0
    rw [hc, sub_self, abs_zero, Real.zero_rpow (lt_max_of_lt_left zero_lt_one).ne']
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply norm_tendsto_zero_of_cutModular_tendsto_zero
  apply (booleanPositiveIntegral_tendsto_zero_of_nonnegative_coordinate joins joinLUB β μ
    (fun n => power (V n - U)) (fun n => hpower _ ((hV n).sub hU)) (power U) (hpower U hU)
    (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) hdom hfin hlim).congr
  intro n
  rw [hmod (V n - U) ((hV n).sub hU), cutModular, scalar_sub, ev n, ef, booleanScalarSub_coordinate]
  rfl

/-- Truncate the ratio at each integer and extend it by zero to the parameter
support. The resulting bounded measurable multiples of the anchor converge in norm. -/
theorem exists_boundedParameterProducts_tendsto_of_measurable_ratio
    (S : Set X) {K : Set ℝ} (hK : MeasurableSet K) (hp : (eval p.scalar).value K hK = ⊤)
    (a f : X) (ha : a ∈ ClosedBanachSublattice.generated S) (hf : f ∈ principalBand a)
    (hcuts : ∀ r, (supportRatio a f).cut r ∈ restrictBooleanSubalgebra
      (anchorSupport_le_parameterSupport ha) (parameterRatioAlgebra S hK)) :
    ∃ (ψ : ℕ → IntrinsicRationalScalar (Iic (parameterSupport S)) ⊥ ⊤)
      (hbound : ∀ n : ℕ, BooleanScalarBoundedBy (n : ℝ≥0) (ψ n)),
      (∀ n r, (ψ n).cut r ∈ parameterRatioAlgebra S hK) ∧
      Tendsto (fun n => boundedParameterProduct S a (ψ n) (n : ℝ≥0) (hbound n)) atTop (𝓝 f) := by
  let s := parameterSupport S
  let e := σ a.scalar
  let g := intrinsicScalarZeroExtend e (supportRatio a f)
  let H := parameterRatioAlgebra S hK
  have he : e ≤ s := anchorSupport_le_parameterSupport ha
  let d : Iic s := ⟨e, he⟩
  have hd : d ∈ H := support_mem_parameterRatioAlgebra S hK hp ha
  have hraw (r : ℚ) : (intrinsicScalarRestrict s g).cut r ∈ H := by
    obtain ⟨b, hb, hbr⟩ := hcuts r
    have heq : (intrinsicScalarRestrict s g).cut r = (b ⊓ d) ⊔ if r < 0 then dᶜ else ⊥ := by
      apply Subtype.ext
      change g.cut r ⊓ s = (((b ⊓ d) ⊔ if r < 0 then dᶜ else ⊥ : Iic s) : C)
      have hval : e ⊓ b.1 = ((supportRatio a f).cut r).1 := congrArg Subtype.val hbr
      have hle : e ⊓ b.1 ≤ s := inf_le_left.trans he
      rw [intrinsicScalarZeroExtend_cut, ← hval, inf_sup_right,
        inf_eq_left.mpr hle]
      by_cases hr : r < 0
      · rw [if_pos hr, if_pos hr]
        change (e ⊓ b.1) ⊔ (eᶜ ⊓ s) = _
        rw [inf_comm e b.1, inf_comm eᶜ s]
        rfl
      · rw [if_neg hr, if_neg hr]
        change (e ⊓ b.1) ⊔ (⊥ ⊓ s) = (b.1 ⊓ e) ⊔ ⊥
        rw [inf_comm e b.1, bot_inf_eq]
    rw [heq]
    exact H.sup_mem (H.inf_mem hb hd) (by split_ifs; exacts [H.compl_mem hd, H.bot_mem])
  let ψ (n : ℕ) := intrinsicScalarRestrict s (clipScalar (n : ℝ≥0) g)
  have hψcut (n : ℕ) (r : ℚ) : (ψ n).cut r =
      if (r : ℝ) < -(n : ℝ) then ⊤ else
        if (r : ℝ) < (n : ℝ) then (intrinsicScalarRestrict s g).cut r else ⊥ := by
    apply Subtype.ext
    change (clipScalar (n : ℝ≥0) g).cut r ⊓ s = _
    rw [clipScalar_cut]
    push_cast
    split_ifs <;> simp [intrinsicScalarRestrict_cut]
  have hψbounded (n : ℕ) : BooleanScalarBoundedBy (n : ℝ≥0) (ψ n) := by
    constructor
    · intro r
      rw [booleanScalarConst_cut, hψcut]
      push_cast
      split_ifs <;> simp
    · intro r
      rw [booleanScalarConst_cut, hψcut]
      push_cast
      have h (hr : (r : ℝ) < -(n : ℝ)) : (r : ℝ) < (n : ℝ) :=
        hr.trans_le (neg_le_self (Nat.cast_nonneg n))
      split_ifs <;> simp_all
  have hzero (n : ℕ) : intrinsicScalarZeroExtend s (ψ n) = clipScalar (n : ℝ≥0) g := by
    apply (intrinsicScalarZeroExtend_restrict_eq_iff s _).mpr
    intro r
    have hle : sᶜ ≤ eᶜ := compl_le_compl he
    have hgOutside : g.cut r ⊓ sᶜ = if r < 0 then sᶜ else ⊥ := by
      calc
        g.cut r ⊓ sᶜ = (g.cut r ⊓ eᶜ) ⊓ sᶜ := by rw [inf_assoc, inf_eq_right.mpr hle]
        _ = _ := by
          rw [intrinsicScalarZeroExtend_cut_inf_compl]
          split_ifs <;> simp [inf_eq_right.mpr hle]
    rw [clipScalar_cut]
    push_cast
    by_cases hlo : (r : ℝ) < -(n : ℝ)
    · have hr : r < 0 := Rat.cast_lt_zero.mp (hlo.trans_le (neg_nonpos.mpr (Nat.cast_nonneg n)))
      simp [hlo, hr]
    · by_cases hhi : (r : ℝ) < (n : ℝ)
      · simp only [if_neg hlo, if_pos hhi, hgOutside]
      · have hr : ¬ r < 0 := fun h => hhi ((Rat.cast_lt_zero.mpr h).trans_le (Nat.cast_nonneg n))
        simp [hlo, hhi, hr]
  refine ⟨ψ, hψbounded, ?_, ?_⟩
  · intro n r
    rw [hψcut]
    split_ifs
    · exact H.top_mem
    · exact hraw r
    · exact H.bot_mem
  · apply (tendsto_clippedRatioProduct a f hf).congr
    intro n
    apply ext
    change mul a.scalar (clipScalar (n : ℝ≥0) g) = mul a.scalar (intrinsicScalarZeroExtend s (ψ n))
    rw [hzero]

end
end NakanoLattices.BooleanNakanoSpace
