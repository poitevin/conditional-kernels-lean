import GurarijBanachLattice.Foundations.DyadicLatticeTerm
import NakanoLattices.Stability.SignedPowerContinuity
import NakanoLattices.Stability.WeightedCoordinates

/-! Uniform comparison of scaled term modulars on the original Boolean algebra (§5.3). -/

namespace NakanoLattices

open GurarijBanachLattice MeasureTheory Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section

namespace BooleanNakanoSpace

variable {C : Type*} [BooleanAlgebra C] {cSup : (ℕ → C) → C}
  {hcSup : ∀ u, IsLUB (range u) (cSup u)} {m : BooleanSigmaMeasureData C cSup}
  {p q : BooleanNakanoExponent cSup hcSup} {n : ℕ}

/-- Numerical lattice terms give continuous functions on real tuples. -/
theorem continuous_realTerm (term : NumericalRealLatticeTerm n) :
    Continuous (fun z : Fin n → ℝ => term.eval z) := by
  induction term with
  | «variable» i => exact continuous_apply i
  | zero => exact continuous_const
  | neg _ ih => exact ih.neg
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | smul c _ ih => exact ih.const_smul c
  | latticeSup _ _ ih₁ ih₂ => exact ih₁.sup ih₂
  | latticeInf _ _ ih₁ ih₂ => exact ih₁.inf ih₂
  | latticeAbs _ ih => exact ih.abs

/-- Numerical lattice terms are positively homogeneous. -/
theorem realTerm_eval_mul (term : NumericalRealLatticeTerm n) {a : ℝ} (ha : 0 ≤ a)
    (z : Fin n → ℝ) : term.eval (a • z) = a * term.eval z := by
  induction term with
  | «variable» i => rfl
  | zero => simp
  | neg _ ih => simp [ih]
  | add _ _ ih₁ ih₂ => simp [ih₁, ih₂, mul_add]
  | smul _ _ ih => simp [ih, smul_eq_mul, mul_left_comm]
  | latticeSup u v ihu ihv => simpa [ihu, ihv, smul_eq_mul] using
      (smul_max_of_nonneg ha (u.eval z) (v.eval z)).symm
  | latticeInf u v ihu ihv => simpa [ihu, ihv, smul_eq_mul] using
      (smul_min_of_nonneg ha (u.eval z) (v.eval z)).symm
  | latticeAbs _ ih => simp [ih, abs_mul, abs_of_nonneg ha]

section Coordinates

variable {Z : Type*} [MeasurableSpace Z] (β : SigmaBooleanEvaluation Z C cSup)

local notation "Q" => fun h hh => IntrinsicRealScalar.toRational (coordinateScalar β hcSup h hh)
local notation "μ" => coordinateDistribution β hcSup m
local notation "X" => BooleanNakanoSpace m p

private theorem scalar_inf_in_coordinates (f g : X) {x y : Z → ℝ}
    (hx : Measurable x) (hy : Measurable y) (hfx : f.scalar = Q x hx) (hgy : g.scalar = Q y hy) :
    (f ⊓ g).scalar = Q (fun z => min (x z) (y z)) (hx.min hy) := by
  apply IntrinsicRationalScalar.ext
  intro t
  rw [scalar_inf, booleanScalarInf_cut, hfx, hgy]
  change β.value (x ⁻¹' Ioi (t : ℝ)) (hx measurableSet_Ioi) ⊓
      β.value (y ⁻¹' Ioi (t : ℝ)) (hy measurableSet_Ioi) =
    β.value ((fun z => min (x z) (y z)) ⁻¹' Ioi (t : ℝ)) ((hx.min hy) measurableSet_Ioi)
  rw [← β.map_inter hcSup _ _ (hx measurableSet_Ioi) (hy measurableSet_Ioi)]
  congr 1
  ext z
  change ((t : ℝ) < x z ∧ (t : ℝ) < y z) ↔ (t : ℝ) < min (x z) (y z)
  exact lt_min_iff.symm

/-- Term evaluation on cuts agrees with pointwise evaluation in joint Borel coordinates. -/
theorem scalar_term_eval_coordinate (term : NumericalRealLatticeTerm n) (f : Fin n → X)
    (F : Fin n → Z → ℝ) (hF : ∀ i, Measurable (F i)) (hscalar : ∀ i, (f i).scalar = Q (F i) (hF i)) :
    (term.eval f).scalar = Q (fun z => term.eval (fun i => F i z))
      ((continuous_realTerm term).measurable.comp (measurable_pi_iff.mpr hF)) := by
  induction term with
  | «variable» i => exact hscalar i
  | zero => exact booleanScalarConst_coordinate cSup hcSup β 0
  | neg u ih =>
      simp only [NumericalRealLatticeTerm.eval, scalar_neg, ih, booleanScalarNeg_coordinate]
  | add u v ihu ihv =>
      simp only [NumericalRealLatticeTerm.eval, scalar_add, ihu, ihv, booleanScalarAdd_coordinate]
  | smul r u ih =>
      simp only [NumericalRealLatticeTerm.eval, scalar_smul, ih, booleanScalarSmul_coordinate, smul_eq_mul]
  | latticeSup u v ihu ihv => exact scalar_sup_in_coordinates β _ _ _ _ ihu ihv
  | latticeInf u v ihu ihv => exact scalar_inf_in_coordinates β _ _ _ _ ihu ihv
  | latticeAbs u ih =>
      simp only [NumericalRealLatticeTerm.eval, scalar_abs, ih, booleanScalarAbs_coordinate]

private theorem ae_le_of_scalar_le {F G : Z → ℝ} (hF : Measurable F) (hG : Measurable G)
    (h : Q F hF ≤ Q G hG) : ∀ᵐ z ∂μ, F z ≤ G z := by
  rw [ae_iff]
  change μ {z | ¬F z ≤ G z} = 0
  simp only [not_le]
  rw [coordinateDistribution_apply _ _ _ (measurableSet_lt hG hF),
    (coordinateScalar_le_iff cSup hcSup β F G hF hG).mp h]
  exact (m.mass_eq_zero_iff _).mpr rfl

private theorem ae_exponent_mem_Icc (F : Z → ℝ) (hF : Measurable F) (hp : p.scalar = Q F hF)
    {s : ℝ} (hs : p.upper ≤ s) : ∀ᵐ z ∂μ, F z ∈ Icc 1 s := by
  have he : β.value (F ⁻¹' Icc p.lower p.upper) (hF measurableSet_Icc) = ⊤ := by
    let γ := β.comap F hF
    change γ.value (Icc p.lower p.upper) measurableSet_Icc = ⊤
    rw [γ.value_eq_of_ratUpperCuts (booleanScalarEvaluation cSup hcSup p.scalar) (fun t => by
      rw [booleanScalarEvaluation_cut, hp]; rfl) measurableSet_Icc]
    exact p.full
  have ha : ∀ᵐ z ∂μ, F z ∈ Icc p.lower p.upper := by
    rw [ae_iff]
    change μ (F ⁻¹' Icc p.lower p.upper)ᶜ = 0
    rw [coordinateDistribution_apply _ _ _ (hF measurableSet_Icc).compl,
      β.map_compl _ (hF measurableSet_Icc), he, compl_top]
    exact (m.mass_eq_zero_iff _).mpr rfl
  exact ha.mono fun z hz => ⟨p.one_le_lower.trans hz.1, hz.2.trans hs⟩

private theorem scaledTermModular_eq_lintegral (term : NumericalRealLatticeTerm n) (f : Fin n → X)
    (F : Fin n → Z → ℝ) (hF : ∀ i, Measurable (F i)) (hscalar : ∀ i, (f i).scalar = Q (F i) (hF i))
    (P : Z → ℝ) (hP : Measurable P) (hp : p.scalar = Q P hP)
    (A W : Z → ℝ) (hA : Measurable A) (hW : Measurable W)
    (hfactor : ∀ᵐ z ∂μ, term.eval (fun i => F i z) = A z * W z) (t : ℝ) :
    booleanNakanoModular cSup hcSup m (t • term.eval f).scalar p.scalar =
      ∫⁻ z, ENNReal.ofReal (|t * W z| ^ max 1 (P z)) ∂(μ).withDensity
        (fun z => ENNReal.ofReal (|A z| ^ max 1 (P z))) := by
  rw [hp, scalar_smul, scalar_term_eval_coordinate β term f F hF hscalar,
    booleanScalarSmul_coordinate, booleanNakanoModular_coordinate,
    lintegral_withDensity_eq_lintegral_mul _ (hA.abs.pow (measurable_const.max hP)).ennreal_ofReal
      (((measurable_const.mul hW).abs.pow (measurable_const.max hP)).ennreal_ofReal)]
  apply lintegral_congr_ae
  filter_upwards [hfactor] with z hz
  change ENNReal.ofReal (|t * term.eval (fun i => F i z)| ^ max 1 (P z)) =
    ENNReal.ofReal (|A z| ^ max 1 (P z)) * ENNReal.ofReal (|t * W z| ^ max 1 (P z))
  rw [hz, mul_left_comm t, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
    ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _)]

end Coordinates

private theorem abs_lintegral_toReal_sub_le {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    {F G : Z → ℝ} {κ : ℝ} (hκ : 0 ≤ κ) (hF₀ : ∀ z, 0 ≤ F z) (hG₀ : ∀ z, 0 ≤ G z)
    (hclose : ∀ᵐ z ∂ν, |F z - G z| ≤ κ)
    (hF : (∫⁻ z, ENNReal.ofReal (F z) ∂ν) ≠ ∞) (hG : (∫⁻ z, ENNReal.ofReal (G z) ∂ν) ≠ ∞)
    (hmass : ν univ ≤ n) :
    |(∫⁻ z, ENNReal.ofReal (F z) ∂ν).toReal - (∫⁻ z, ENNReal.ofReal (G z) ∂ν).toReal| ≤ κ * n := by
  have hconst : ENNReal.ofReal κ * ν univ ≤ ENNReal.ofReal (κ * n) := by
    rw [ENNReal.ofReal_mul hκ, ENNReal.ofReal_natCast]
    gcongr
  have one_side (u v : Z → ℝ) (hv : ∀ z, 0 ≤ v z) (hvfin : (∫⁻ z, ENNReal.ofReal (v z) ∂ν) ≠ ∞)
      (huv : ∀ᵐ z ∂ν, u z ≤ v z + κ) :
      (∫⁻ z, ENNReal.ofReal (u z) ∂ν).toReal ≤ (∫⁻ z, ENNReal.ofReal (v z) ∂ν).toReal + κ * n := by
    have hle : (∫⁻ z, ENNReal.ofReal (u z) ∂ν) ≤
        (∫⁻ z, ENNReal.ofReal (v z) ∂ν) + ENNReal.ofReal (κ * n) := calc
      _ ≤ ∫⁻ z, ENNReal.ofReal (v z) + ENNReal.ofReal κ ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [huv] with z hz
        rw [← ENNReal.ofReal_add (hv z) hκ]
        exact ENNReal.ofReal_le_ofReal hz
      _ = (∫⁻ z, ENNReal.ofReal (v z) ∂ν) + ENNReal.ofReal κ * ν univ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const]
      _ ≤ _ := add_le_add le_rfl hconst
    have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hvfin, ENNReal.ofReal_ne_top⟩) hle
    rw [ENNReal.toReal_add hvfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (mul_nonneg hκ (Nat.cast_nonneg _))] at hreal
    exact hreal
  rw [abs_sub_le_iff]
  exact ⟨sub_le_iff_le_add'.mpr (one_side F G hG₀ hG (hclose.mono fun _ hz => by
    have := le_trans (le_abs_self _) hz
    linarith)), sub_le_iff_le_add'.mpr (one_side G F hF₀ hF (hclose.mono fun _ hz => by
    have := le_trans (neg_le_abs _) hz
    linarith))⟩

private theorem term_eval_factor (term : NumericalRealLatticeTerm n) (radii : Fin n → BallRadius)
    {a : ℝ} {x z : Fin n → ℝ} (ha : 0 ≤ a) (hx : ∀ i, x i = a * z i) :
    term.eval (fun i => ((radii i : ℕ) : ℝ) * x i) = a * term.eval (fun i => ((radii i : ℕ) : ℝ) * z i) := by
  have h : (fun i => ((radii i : ℕ) : ℝ) * x i) = a • (fun i => ((radii i : ℕ) : ℝ) * z i) := by
    funext i
    change ((radii i : ℕ) : ℝ) * x i = a * (((radii i : ℕ) : ℝ) * z i)
    rw [hx i, mul_left_comm]
  rw [h, realTerm_eval_mul term ha]

private theorem scaledTermModular_estimate (term : NumericalRealLatticeTerm n) (radii : Fin n → BallRadius)
    (s : ℝ) (hp : p.upper ≤ s) (hq : q.upper ≤ s) {η κ : ℝ} (hκ : 0 ≤ κ)
    (hpq : booleanScalarAbs cSup hcSup (booleanScalarSub cSup hcSup p.scalar q.scalar) ≤
      booleanScalarConst cSup hcSup η)
    (f : ∀ i, ClosedBall (BooleanNakanoSpace m p) (radii i)) (t : ℝ)
    (hdelta : ∀ (z : Fin n → ℝ) (a b : ℝ), (∀ i, |z i| ≤ 1) →
      a ∈ Icc 1 s → b ∈ Icc 1 s → |a-b| ≤ η →
        signedPowerDelta (fun x => term.eval (fun i => ((radii i : ℕ) : ℝ) * x i)) (z, a, b, t) ≤ κ) :
    |(booleanNakanoModular cSup hcSup m (t • term.eval (fun i => (f i).1)).scalar p.scalar).toReal -
      (booleanNakanoModular cSup hcSup m
        (t • term.eval (fun i => radiusExponentChange p q (radii i) (f i).1)).scalar q.scalar).toReal| ≤ κ * n := by
  let g := normalizedCoordinate radii f
  let a := tupleAnchor radii f
  let b := exponentChange p q a
  let e := booleanScalarSupport cSup hcSup a.scalar
  letI := principalIdealBooleanAlgebra e
  let Z := (Fin n ⊕ Fin 3) → ℝ
  let u : Fin n ⊕ Fin 3 → IntrinsicRationalScalar C ⊥ ⊤ :=
    Sum.elim (fun i => (g i).scalar) ![a.scalar, p.scalar, q.scalar]
  let β := intrinsicJointBorel cSup hcSup u
  let μ := coordinateDistribution β hcSup m
  let βe := booleanEvaluationRestrict cSup hcSup e β
  let joinsLUB := principalIdealCountableSup_isLUB cSup hcSup e
  let ν := coordinateDistribution βe joinsLUB (weightOn a (e := e) le_rfl)
  let G (i : Fin n) : Z → ℝ := Function.eval (Sum.inl i)
  let A : Z → ℝ := Function.eval (Sum.inr 0)
  let P : Z → ℝ := Function.eval (Sum.inr 1)
  let T : Z → ℝ := Function.eval (Sum.inr 2)
  let SChange (v : Z → ℝ) (z : Z) := signedExponentPower (max 1 (P z) / max 1 (T z)) (v z)
  let B := SChange A
  have hG (i : Fin n) : Measurable (G i) := measurable_pi_apply _
  have hA : Measurable A := measurable_pi_apply _
  have hP : Measurable P := measurable_pi_apply _
  have hT : Measurable T := measurable_pi_apply _
  have hChange (v : Z → ℝ) (hv : Measurable v) : Measurable (SChange v) :=
    measurable_signedExponentPower ((measurable_const.max hP).div (measurable_const.max hT)) hv
  have hcoord (i : Fin n ⊕ Fin 3) :
      (coordinateScalar β hcSup (Function.eval i) (measurable_pi_apply i)).toRational = u i :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut cSup hcSup u i)
  have hgc (i : Fin n) : (g i).scalar = (coordinateScalar β hcSup (G i) (hG i)).toRational :=
    (hcoord (Sum.inl i)).symm
  have hac : a.scalar = (coordinateScalar β hcSup A hA).toRational := (hcoord (Sum.inr 0)).symm
  have hpc : p.scalar = (coordinateScalar β hcSup P hP).toRational := (hcoord (Sum.inr 1)).symm
  have hqc : q.scalar = (coordinateScalar β hcSup T hT).toRational := (hcoord (Sum.inr 2)).symm
  have hbc : b.scalar = (coordinateScalar β hcSup B (hChange _ hA)).toRational := by
    rw [show b.scalar = booleanSignedExponentChange cSup hcSup a.scalar p.scalar q.scalar from rfl,
      hac, hpc, hqc, booleanSignedExponentChange_coordinate]
  have hνp : ν = μ.withDensity (fun z => ENNReal.ofReal (|A z| ^ max 1 (P z))) := by
    apply coordinateDistribution_weightOn_coordinate cSup hcSup m β a rfl _ _
      (fun _ => Real.rpow_nonneg (abs_nonneg _) _)
    rw [hac, hpc, booleanNakanoPower_coordinate]
  obtain ⟨hcommon, hmass⟩ := tupleAnchor_commonWeight radii q f
  have hνq : ν = μ.withDensity (fun z => ENNReal.ofReal (|B z| ^ max 1 (T z))) := by
    have he : e = booleanScalarSupport cSup hcSup b.scalar := (exponentChange_support (q := q) a).symm
    calc
      ν = coordinateDistribution βe joinsLUB (weightOn b he.le) :=
        congrArg (coordinateDistribution βe joinsLUB) hcommon.symm
      _ = _ := by
        apply coordinateDistribution_weightOn_coordinate cSup hcSup m β b he _ _
          (fun _ => Real.rpow_nonneg (abs_nonneg _) _)
        rw [hbc, hqc, booleanNakanoPower_coordinate]
  have hνmass : ν univ ≤ n := (coordinateDistribution_univ βe joinsLUB _).trans_le hmass
  have hA₀ : ∀ᵐ z ∂μ, 0 ≤ A z := by
    apply ae_le_of_scalar_le β measurable_const hA
    calc
      _ = booleanScalarConst cSup hcSup 0 := (booleanScalarConst_coordinate cSup hcSup β 0).symm
      _ ≤ a.scalar := scalar_le_iff.mpr (tupleAnchor_nonneg radii f)
      _ = _ := hac
  have hdom : ∀ᵐ z ∂μ, ∀ i, |G i z| ≤ A z := by
    apply ae_all_iff.mpr
    intro i
    apply ae_le_of_scalar_le β (hG i).abs hA
    calc
      _ = booleanScalarAbs cSup hcSup (g i).scalar :=
        (booleanScalarAbs_coordinate cSup hcSup β (G i) (hG i)).symm.trans
          (congrArg (booleanScalarAbs cSup hcSup) (hgc i).symm)
      _ = |g i|.scalar := (scalar_abs _).symm
      _ ≤ a.scalar := scalar_le_iff.mpr (abs_normalizedCoordinate_le_tupleAnchor radii f i)
      _ = _ := hac
  let R (z : Z) (i : Fin n) := G i z / A z
  let U (z : Fin n → ℝ) := term.eval (fun i => ((radii i : ℕ) : ℝ) * z i)
  let F (i : Fin n) (z : Z) := ((radii i : ℕ) : ℝ) * G i z
  let H (i : Fin n) (z : Z) := ((radii i : ℕ) : ℝ) * SChange (G i) z
  have hR (i : Fin n) : Measurable (fun z => R z i) := (hG i).div hA
  have hU : Continuous U := (continuous_realTerm term).comp
    (continuous_pi fun i => continuous_const.mul (continuous_apply i))
  have hUR : Measurable (fun z => U (R z)) := hU.measurable.comp (measurable_pi_iff.mpr hR)
  have hURS : Measurable (fun z => U (fun i => SChange (fun z => R z i) z)) :=
    hU.measurable.comp (measurable_pi_iff.mpr fun i => hChange _ (hR i))
  have hF (i : Fin n) : Measurable (F i) := measurable_const.mul (hG i)
  have hH (i : Fin n) : Measurable (H i) := measurable_const.mul (hChange _ (hG i))
  have hfc (i : Fin n) : (f i).1.scalar = (coordinateScalar β hcSup (F i) (hF i)).toRational := by
    have hr : (0 : ℝ) < (radii i : ℕ) := by exact_mod_cast (radii i).pos
    have hrescale : ((radii i : ℕ) : ℝ) • g i = (f i).1 := by
      rw [show g i = (((radii i : ℕ) : ℝ)⁻¹) • (f i).1 from rfl, smul_smul,
        mul_inv_cancel₀ hr.ne', one_smul]
    rw [← hrescale, scalar_smul, hgc i, booleanScalarSmul_coordinate]
  have hhc (i : Fin n) : (radiusExponentChange p q (radii i) (f i).1).scalar =
      (coordinateScalar β hcSup (H i) (hH i)).toRational := by
    rw [show radiusExponentChange p q (radii i) (f i).1 = ((radii i : ℕ) : ℝ) • exponentChange p q (g i) from rfl,
      scalar_smul, exponentChange_scalar, hgc i, hpc, hqc, booleanSignedExponentChange_coordinate,
      booleanScalarSmul_coordinate]
  have hfactorP : ∀ᵐ z ∂μ, term.eval (fun i => F i z) = A z * U (R z) := by
    filter_upwards [hA₀, hdom] with z ha hd
    exact term_eval_factor term radii ha (fun i => (ratio_mul_of_domination (hd i)).symm)
  have hfactorQ : ∀ᵐ z ∂μ, term.eval (fun i => H i z) = B z * U (fun i => SChange (fun z => R z i) z) := by
    filter_upwards [hA₀, hdom] with z ha hd
    have hB : B z = (A z) ^ (max 1 (P z) / max 1 (T z)) := by
      simp [B, SChange, signedExponentPower, not_lt_of_ge ha, abs_of_nonneg ha]
    have hB₀ : 0 ≤ B z := hB.symm ▸ Real.rpow_nonneg ha _
    have hc : 0 < max 1 (P z) / max 1 (T z) := by positivity
    apply term_eval_factor term radii hB₀
    intro i
    change signedExponentPower _ (G i z) = B z * signedExponentPower _ (R z i)
    rw [hB, ← signedExponentPower_mul_nonneg hc ha, ratio_mul_of_domination (hd i)]
  let Jp (z : Z) := |t * U (R z)| ^ max 1 (P z)
  let Jq (z : Z) := |t * U (fun i => SChange (fun z => R z i) z)| ^ max 1 (T z)
  have hIp : booleanNakanoModular cSup hcSup m (t • term.eval (fun i => (f i).1)).scalar p.scalar =
      ∫⁻ z, ENNReal.ofReal (Jp z) ∂ν := by
    rw [hνp]
    exact scaledTermModular_eq_lintegral β term _ F hF hfc P hP hpc A _ hA hUR hfactorP t
  have hIq : booleanNakanoModular cSup hcSup m
      (t • term.eval (fun i => radiusExponentChange p q (radii i) (f i).1)).scalar q.scalar =
      ∫⁻ z, ENNReal.ofReal (Jq z) ∂ν := by
    rw [hνq]
    exact scaledTermModular_eq_lintegral β term _ H hH hhc T hT hqc B _ (hChange _ hA) hURS hfactorQ t
  have hnear : ∀ᵐ z ∂μ, |P z - T z| ≤ η := by
    apply ae_le_of_scalar_le β (hP.sub hT).abs measurable_const
    have hsub : booleanScalarSub cSup hcSup p.scalar q.scalar =
        (coordinateScalar β hcSup (fun z => P z - T z) (hP.sub hT)).toRational := by
      rw [hpc, hqc, booleanScalarSub_coordinate]
    calc
      _ = booleanScalarAbs cSup hcSup (booleanScalarSub cSup hcSup p.scalar q.scalar) :=
        (booleanScalarAbs_coordinate cSup hcSup β (fun z => P z - T z) (hP.sub hT)).symm.trans
          (congrArg (booleanScalarAbs cSup hcSup) hsub.symm)
      _ ≤ booleanScalarConst cSup hcSup η := hpq
      _ = _ := booleanScalarConst_coordinate cSup hcSup β η
  have herror : ∀ᵐ z ∂ν, |Jp z - Jq z| ≤ κ := by
    rw [hνp]
    apply (withDensity_absolutelyContinuous _ _).ae_le
    filter_upwards [hA₀, hdom, ae_exponent_mem_Icc β P hP hpc hp,
      ae_exponent_mem_Icc β T hT hqc hq, hnear] with z ha hd hzP hzT hclose
    apply hdelta (R z) (P z) (T z) _ hzP hzT hclose
    intro i
    change |G i z / A z| ≤ 1
    rw [abs_div, abs_of_nonneg ha]
    by_cases h : A z = 0
    · simp [h]
    · exact (div_le_one (lt_of_le_of_ne ha (Ne.symm h))).mpr (hd i)
  rw [hIp, hIq]
  exact abs_lintegral_toReal_sub_le hκ (fun _ => Real.rpow_nonneg (abs_nonneg _) _)
    (fun _ => Real.rpow_nonneg (abs_nonneg _) _) herror (hIp ▸ (finite_modular _).ne)
    (hIq ▸ (finite_modular _).ne) hνmass

/-- One exponent tolerance gives the scaled term-modular estimate on every
original Boolean algebra, uniformly over the prescribed balls and `[0,L]`. -/
theorem exists_uniform_scaledTermModular (radii : Fin n → BallRadius) (term : NumericalRealLatticeTerm n)
    (s L : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ {D : Type*} [BooleanAlgebra D]
      (joins : (ℕ → D) → D) (hjoins : ∀ u, IsLUB (range u) (joins u))
      (mass : BooleanSigmaMeasureData D joins) (p q : BooleanNakanoExponent joins hjoins),
    p.upper ≤ s → q.upper ≤ s →
    booleanScalarAbs joins hjoins (booleanScalarSub joins hjoins p.scalar q.scalar) ≤
      booleanScalarConst joins hjoins η →
    ∀ (f : ∀ i, ClosedBall (BooleanNakanoSpace mass p) (radii i)) (t : ℝ), t ∈ Icc 0 L →
    |(booleanNakanoModular joins hjoins mass (t • term.eval (fun i => (f i).1)).scalar p.scalar).toReal -
      (booleanNakanoModular joins hjoins mass
        (t • term.eval (fun i => radiusExponentChange p q (radii i) (f i).1)).scalar q.scalar).toReal| < ε := by
  let U (z : Fin n → ℝ) := term.eval (fun i => ((radii i : ℕ) : ℝ) * z i)
  let κ := ε / (2 * ((n : ℝ) + 1))
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hU : Continuous U := (continuous_realTerm term).comp
    (continuous_pi fun i => continuous_const.mul (continuous_apply i))
  obtain ⟨η, hη, hdelta⟩ := exists_uniform_signedPowerDelta hU s L hκ
  refine ⟨η, hη, ?_⟩
  intro D inst joins hjoins mass p q hp hq hpq f t ht
  refine (scaledTermModular_estimate term radii s hp hq hκ.le hpq f t
    (fun z a b hz ha hb hab => (hdelta z a b t hz ha hb ht hab).le)).trans_lt ?_
  calc
    κ * (n : ℝ) ≤ κ * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_left (by linarith) hκ.le
    _ = ε / 2 := by dsimp [κ]; field_simp
    _ < ε := half_lt_self hε

end BooleanNakanoSpace
end
end NakanoLattices
