import NakanoLattices.Conditioning.ConditionalScale

/-! The two-scale measurability criterion on the original Boolean algebra. -/

namespace NakanoLattices

open Filter MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joinSeq" => fun a : ℕ → C => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤
local notation "unary" => booleanScalarEvaluation joinSeq joinLUB
local notation "mulS" => booleanScalarMul joinSeq joinLUB
local notation "powTwo" => fun P => booleanScalarConstRpow P 2 (by norm_num)
local notation "powFour" => fun P => booleanScalarConstRpow P 4 (by norm_num)

private theorem powTwo_mul_powTwo (P : Scalar) : mulS (powTwo P) (powTwo P) = powFour P := by
  unfold booleanScalarConstRpow
  rw [booleanScalarMul_coordinate]
  have hfun : (fun q : ℝ => (2 : ℝ) ^ q * (2 : ℝ) ^ q) = fun q => (4 : ℝ) ^ q := by
    funext q
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  apply IntrinsicRationalScalar.ext
  intro r
  simp only [IntrinsicRealScalar.toRational, coordinateScalar_cut, hfun]

/-- Recover an original rational exponent cut from the strictly increasing
power function by testing at the corresponding real threshold. -/
private theorem powTwo_upperCut (P : Scalar) (q : ℚ) :
    (unary (powTwo P)).value (Ioi ((2 : ℝ) ^ (q : ℝ))) measurableSet_Ioi = P.cut q := by
  unfold booleanScalarConstRpow
  rw [booleanScalarEvaluation_coordinate, ← booleanScalarEvaluation_cut joinSeq joinLUB P q]
  have hpre := (Real.continuous_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).measurable
    (measurableSet_Ioi (a := (2 : ℝ) ^ (q : ℝ)))
  change (unary P).value ((fun r : ℝ => (2 : ℝ) ^ r) ⁻¹' Ioi ((2 : ℝ) ^ (q : ℝ))) hpre = _
  congr 1
  ext r
  exact Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)

variable (μ : BooleanSigmaMeasureData C (fun a : ℕ → C => ⨆ n, a n))
  (hμ : μ.mass ⊤ ≠ ∞)

include hμ in
/-- The expanded square has zero integral when the second moments and
the mixed moment agree. The value law is obtained from the original cuts. -/
private theorem boundedScalar_eq_of_square_integrals (f u : Scalar) (M : ℝ≥0)
    (hf : BooleanScalarBoundedBy M f) (hu : BooleanScalarBoundedBy M u)
    (hsq : booleanSignedEventIntegral μ (mulS f f) ⊤ = booleanSignedEventIntegral μ (mulS u u) ⊤)
    (hcross : booleanSignedEventIntegral μ (mulS u f) ⊤ = booleanSignedEventIntegral μ (mulS u u) ⊤) :
    f = u := by
  let w : Fin 2 → Scalar := ![f, u]
  let β := intrinsicJointBorel joinSeq joinLUB w
  let F : (Fin 2 → ℝ) → ℝ := Function.eval 0
  let U : (Fin 2 → ℝ) → ℝ := Function.eval 1
  have hF : Measurable F := measurable_pi_apply 0
  have hU : Measurable U := measurable_pi_apply 1
  have hFf : (coordinateScalar β joinLUB F hF).toRational = f := jointCoordinate_eq w 0
  have hUu : (coordinateScalar β joinLUB U hU).toRational = u := jointCoordinate_eq w 1
  let ρ := coordinateEventDistribution β μ ⊤
  have hmul (A B : (Fin 2 → ℝ) → ℝ) (hA : Measurable A) (hB : Measurable B)
      (ha : BooleanScalarBoundedBy M (coordinateScalar β joinLUB A hA).toRational)
      (hb : BooleanScalarBoundedBy M (coordinateScalar β joinLUB B hB).toRational) :
      Integrable (fun z => A z * B z) ρ ∧
      booleanSignedEventIntegral μ (mulS (coordinateScalar β joinLUB A hA).toRational
        (coordinateScalar β joinLUB B hB).toRational) ⊤ = ∫ z, A z * B z ∂ρ := by
    have he := booleanScalarMul_coordinate joinSeq joinLUB β A B hA hB
    have hi := eventCoordinate_integrable μ hμ β ⊤ (hA.mul hB)
      (he ▸ booleanScalarBoundedBy_mul μ ha hb)
    exact ⟨hi, (congrArg (fun v => booleanSignedEventIntegral μ v ⊤) he).trans
      (booleanSignedEventIntegral_coordinate β μ ⊤ _ (hA.mul hB) hi)⟩
  have hbF : BooleanScalarBoundedBy M (coordinateScalar β joinLUB F hF).toRational := hFf.symm ▸ hf
  have hbU : BooleanScalarBoundedBy M (coordinateScalar β joinLUB U hU).toRational := hUu.symm ▸ hu
  obtain ⟨hiFF, hFF⟩ := hmul F F hF hF hbF hbF
  obtain ⟨hiUF, hUF⟩ := hmul U F hU hF hbU hbF
  obtain ⟨hiUU, hUU⟩ := hmul U U hU hU hbU hbU
  rw [hFf] at hFF
  rw [hUu, hFf] at hUF
  rw [hUu] at hUU
  have hpoly : (fun z => F z * F z - 2 * (U z * F z) + U z * U z) =ᵐ[ρ]
      (fun z => (F z - U z) ^ 2) := Eventually.of_forall fun _ => by ring
  have hi := ((hiFF.sub (hiUF.const_mul 2)).add hiUU).congr hpoly
  have hzero : (∫ z, (F z - U z) ^ 2 ∂ρ) = 0 := by
    rw [← integral_congr_ae hpoly]
    calc
      _ = (∫ z, F z * F z - 2 * (U z * F z) ∂ρ) + ∫ z, U z * U z ∂ρ :=
        integral_add (hiFF.sub (hiUF.const_mul 2)) hiUU
      _ = 0 := by
        have hd := integral_sub hiFF (hiUF.const_mul 2)
        change (∫ z, F z * F z - 2 * (U z * F z) ∂ρ) = _ at hd
        rw [hd, integral_const_mul, ← hFF, ← hUF, ← hUU, hsq, hcross]
        ring
  have hz := (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg (F z - U z)) hi).mp hzero
  have heq : F =ᵐ[ρ] U := hz.mono fun z hz => sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
  rw [← hFf, ← hUu]
  exact le_antisymm (coordinateScalar_le_of_ae μ β hF hU heq.le)
    (coordinateScalar_le_of_ae μ β hU hF heq.symm.le)

variable (H : BooleanSubalgebra C)
  (hH : IsCountableSupClosed (fun a : ℕ → C => ⨆ n, a n) H)

local notation "scale" => fun P => booleanConditionalScale P μ hμ H hH

/-- The tests at scales 2 and 4 determine the exponent. Its cuts then
belong to the conditioning algebra, and every scale agrees with the
unconditioned power of that exponent. -/
theorem booleanConditionalScale_eq_of_twoScales (P Q : Scalar) {K : Set ℝ}
    (hK : IsCompact K) (hP : (unary P).value K hK.measurableSet = ⊤)
    (h₂ : scale P hK hP 2 (by norm_num) = powTwo Q)
    (h₄ : scale P hK hP 4 (by norm_num) = powFour Q) :
    P = Q ∧ (∀ r : ℚ, P.cut r ∈ H) ∧ ∀ (t : ℝ) (ht : 0 < t),
      scale P hK hP t ht = booleanScalarConstRpow Q t ht := by
  let f := powTwo P
  let u := scale P hK hP 2 (by norm_num)
  obtain ⟨M, hf, hu, hCE⟩ := booleanConditionalScale_spec P μ hμ H hH hK hP 2 (by norm_num)
  have hsq : booleanSignedEventIntegral μ (mulS f f) ⊤ = booleanSignedEventIntegral μ (mulS u u) ⊤ := by
    change booleanSignedEventIntegral μ (mulS (powTwo P) (powTwo P)) ⊤ =
      booleanSignedEventIntegral μ (mulS (scale P hK hP 2 (by norm_num)) (scale P hK hP 2 (by norm_num))) ⊤
    rw [powTwo_mul_powTwo, h₂, powTwo_mul_powTwo, ← h₄]
    exact (booleanConditionalScale_eventIntegral P μ hμ H hH hK hP 4
      (by norm_num) ⊤ H.top_mem).symm
  have hcross := booleanSignedEventIntegral_mul_of_conditioning μ hμ H hH
    u f u M M hu hf hu hCE.1 hCE ⊤ H.top_mem
  have he := boundedScalar_eq_of_square_integrals μ hμ f u M hf hu hsq hcross.symm
  have hpow : powTwo P = powTwo Q := he.trans h₂
  have hPQ : P = Q := by
    apply IntrinsicRationalScalar.ext
    intro r
    rw [← powTwo_upperCut P r, ← powTwo_upperCut Q r, hpow]
  have hmeas (r : ℚ) : P.cut r ∈ H := by
    rw [← powTwo_upperCut P r, show powTwo P = u from he]
    exact conditioning_jointBorelValue_mem μ hμ H hH (fun _ : Fin 1 => u) (fun _ => hCE.1)
      (measurable_pi_apply (0 : Fin 1) measurableSet_Ioi)
  exact ⟨hPQ, hmeas, fun t ht =>
    (booleanConditionalScale_fix P μ hμ H hH hK hP t ht hmeas).trans
      (congrArg (fun v => booleanScalarConstRpow v t ht) hPQ)⟩

/-- The second clause of Proposition 6.8. The two scale identities are
equivalent to measurability of the exponent over the original subalgebra. -/
theorem booleanConditionalScale_measurable_iff_twoScales (P : Scalar) {K : Set ℝ}
    (hK : IsCompact K) (hP : (unary P).value K hK.measurableSet = ⊤) :
    (∀ r : ℚ, P.cut r ∈ H) ↔
      ∃ Q : Scalar, (∀ r : ℚ, Q.cut r ∈ H) ∧
        scale P hK hP 2 (by norm_num) = powTwo Q ∧
        scale P hK hP 4 (by norm_num) = powFour Q := by
  constructor
  · intro hm
    exact ⟨P, hm, booleanConditionalScale_fix P μ hμ H hH hK hP 2 (by norm_num) hm,
      booleanConditionalScale_fix P μ hμ H hH hK hP 4 (by norm_num) hm⟩
  · rintro ⟨Q, _, h₂, h₄⟩
    exact (booleanConditionalScale_eq_of_twoScales μ hμ H hH P Q hK hP h₂ h₄).2.1

end
end NakanoLattices
