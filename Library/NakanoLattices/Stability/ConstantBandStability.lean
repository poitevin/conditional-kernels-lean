import NakanoLattices.Stability.BooleanKernelStability
import NakanoLattices.Stability.FiniteBandDecomposition
import NakanoLattices.Stability.QuantifierFreeEstimate

/-! Point-free stability of lattice term norms on a constant-exponent band. -/

namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing ContinuousLogic GurarijBanachLattice MeasureTheory Set
open Nakano.ContinuousLogic
open scoped ENNReal

noncomputable section

set_option quotPrecheck false

variable {C : Type*} [BooleanAlgebra C] {cSup : (ℕ → C) → C}
  {hcSup : ∀ u, IsLUB (range u) (cSup u)} {m : BooleanSigmaMeasureData C cSup}
  {p : BooleanNakanoExponent cSup hcSup}

local notation "S" => IntrinsicRationalScalar C ⊥ ⊤
local notation "X" => BooleanNakanoSpace m p
local notation "I" => booleanPositiveIntegral cSup hcSup m
local notation "Θ" => cutModular (m := m) (p := p)
local notation "gate" => intrinsicJointBorelApply cSup hcSup

private theorem continuous_signedPower (d : ℝ) (hd : 0 < d) :
    Continuous (signedExponentPower d) := by
  apply continuousOn_univ.mp
  exact continuousOn_signedExponentPower.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun _ _ => hd)

private def powerCut (d : ℝ) (hd : 0 < d) (u : S) : S :=
  gate (fun _ : Fin 1 => u) (fun z => signedExponentPower d (z 0))
    ((continuous_signedPower d hd).measurable.comp (measurable_pi_apply 0))

section Coordinates

variable {Z : Type*} [MeasurableSpace Z] (γ : SigmaBooleanEvaluation Z C cSup)

local notation "Q" => fun F hF => IntrinsicRealScalar.toRational (coordinateScalar γ hcSup F hF)
local notation "ν" => coordinateDistribution γ hcSup m

private theorem powerCut_coordinate (d : ℝ) (hd : 0 < d) (F : Z → ℝ) (hF : Measurable F) :
    powerCut (hcSup := hcSup) d hd (Q F hF) =
      Q (fun z => signedExponentPower d (F z)) ((continuous_signedPower d hd).measurable.comp hF) := by
  rw [powerCut, show (fun _ : Fin 1 => Q F hF) = (fun i : Fin 1 => Q ((fun _ : Fin 1 => F) i) hF)
    from rfl, intrinsicJointBorelApply_of_coordinate]

private theorem exponentLevel_coordinate (P : Z → ℝ) (hP : Measurable P)
    (hp : p.scalar = Q P hP) (d : ℝ) :
    exponentLevel p d = γ.value (P ⁻¹' {d}) (hP (measurableSet_singleton d)) := by
  let β := γ.comap P hP
  exact (booleanScalarEvaluation cSup hcSup p.scalar).value_eq_of_ratUpperCuts β
    (fun q => by rw [booleanScalarEvaluation_cut, hp]; rfl) (measurableSet_singleton d)

/-- For vectors on the original level event, the ordinary power with that
exponent gives the modular in every joint Borel evaluation. -/
theorem modular_eq_lintegral_rpow_on_exponentLevel (u : X) (d : ℝ) (hd : 1 ≤ d)
    (hu : booleanScalarSupport cSup hcSup u.scalar ≤ exponentLevel p d)
    (F P : Z → ℝ) (hF : Measurable F) (hP : Measurable P)
    (hf : u.scalar = Q F hF) (hp : p.scalar = Q P hP) :
    Θ u = ∫⁻ z, ENNReal.ofReal (|F z| ^ d) ∂ν := by
  let A : Set Z := {z | F z ≠ 0}
  let B : Set Z := P ⁻¹' {d}
  have hA : MeasurableSet A := hF (measurableSet_singleton (0 : ℝ)).compl
  have hB : MeasurableSet B := hP (measurableSet_singleton d)
  rw [hf, booleanScalarSupport_coordinate, exponentLevel_coordinate γ P hP hp d] at hu
  have hzero : ν (A ∩ Bᶜ) = 0 := by
    rw [coordinateDistribution_apply _ _ _ (hA.inter hB.compl), γ.map_inter hcSup _ _ hA hB.compl,
      γ.map_compl _ hB]
    exact (m.mass_eq_zero_iff _).mpr (le_bot_iff.mp ((inf_le_inf_right _ hu).trans_eq inf_compl_eq_bot))
  rw [cutModular, hf, hp, booleanNakanoModular_coordinate]
  apply lintegral_congr_ae
  have hgood : ∀ᵐ z ∂ν, z ∉ A ∩ Bᶜ := by
    rw [ae_iff]
    simpa only [not_not, setOf_mem_eq] using hzero
  filter_upwards [hgood] with z hz
  by_cases hz₀ : F z = 0
  · rw [hz₀, abs_zero, Real.zero_rpow (by positivity : max 1 (P z) ≠ 0),
      Real.zero_rpow (zero_lt_one.trans_le hd).ne']
  · have hzd : P z = d := by
      by_contra h
      exact hz ⟨hz₀, h⟩
    rw [hzd, max_eq_right hd]

end Coordinates

private def powerTerm {n m : ℕ} (t : NumericalRealLatticeTerm (n + m))
    (d : ℝ) (z : (Fin n → ℝ) × (Fin m → ℝ)) : ℝ :=
  |t.eval (fun i => signedExponentPower d⁻¹ (Fin.addCases z.1 z.2 i))| ^ d

private theorem continuous_powerTerm {n m : ℕ} (t : NumericalRealLatticeTerm (n + m))
    (d : ℝ) (hd : 0 < d) : Continuous (powerTerm t d) := by
  unfold powerTerm
  apply Continuous.rpow_const _ (fun _ => Or.inr hd.le)
  apply Continuous.abs
  apply (continuous_realTerm t).comp
  apply continuous_pi
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.addCases_left]
    exact (continuous_signedPower d⁻¹ (inv_pos.mpr hd)).comp ((continuous_apply _).comp continuous_fst)
  · simp only [Fin.addCases_right]
    exact (continuous_signedPower d⁻¹ (inv_pos.mpr hd)).comp ((continuous_apply _).comp continuous_snd)

private theorem powerTerm_homogeneous {n m : ℕ} (t : NumericalRealLatticeTerm (n + m))
    (d : ℝ) (hd : 0 < d) (r : ℝ) (hr : 0 ≤ r) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    powerTerm t d (r • x, r • y) = r * powerTerm t d (x, y) := by
  unfold powerTerm
  have hsmul : (fun i => signedExponentPower d⁻¹ (Fin.addCases (r • x) (r • y) i)) =
      r ^ d⁻¹ • (fun i => signedExponentPower d⁻¹ (Fin.addCases x y i)) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.addCases_left, Pi.smul_apply, smul_eq_mul] using
        signedExponentPower_mul_nonneg (inv_pos.mpr hd) hr (x j)
    · simpa only [Fin.addCases_right, Pi.smul_apply, smul_eq_mul] using
        signedExponentPower_mul_nonneg (inv_pos.mpr hd) hr (y j)
  rw [hsmul, realTerm_eval_mul _ (Real.rpow_nonneg hr _), abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hr _), Real.mul_rpow (Real.rpow_nonneg hr _) (abs_nonneg _),
    ← Real.rpow_mul hr, inv_mul_cancel₀ hd.ne', Real.rpow_one]

private theorem powerCut_zero (d : ℝ) (hd : 0 < d) :
    powerCut (hcSup := hcSup) d hd (booleanScalarConst cSup hcSup 0) = booleanScalarConst cSup hcSup 0 := by
  let γ := booleanScalarEvaluation cSup hcSup (booleanScalarConst cSup hcSup 0)
  rw [booleanScalarConst_coordinate cSup hcSup γ, powerCut_coordinate]
  simp only [signedExponentPower_zero hd]

private theorem modular_powerPairGate {n m : ℕ} (term : NumericalRealLatticeTerm (n + m))
    (d : ℝ) (hd : 1 ≤ d) (f : Fin n → X) (g : Fin m → X)
    (hs : booleanScalarSupport cSup hcSup (term.eval (Fin.addCases f g)).scalar ≤ exponentLevel p d) :
    I (pairGate (hjoins := hcSup) (fun i => powerCut (hcSup := hcSup) d (zero_lt_one.trans_le hd) (f i).scalar)
      (fun i => powerCut (hcSup := hcSup) d (zero_lt_one.trans_le hd) (g i).scalar) (powerTerm term d)
      (continuous_powerTerm term d (zero_lt_one.trans_le hd)).measurable) =
      Θ (term.eval (Fin.addCases f g)) := by
  let u : Fin (n + m) → X := Fin.addCases f g
  let v : Fin (n + m) ⊕ Unit → S := Sum.elim (fun i => (u i).scalar) (fun _ => p.scalar)
  let γ := intrinsicJointBorel cSup hcSup v
  let x (i : Fin (n + m)) : (Fin (n + m) ⊕ Unit → ℝ) → ℝ := Function.eval (.inl i)
  let q : (Fin (n + m) ⊕ Unit → ℝ) → ℝ := Function.eval (.inr ())
  have hx (i : Fin (n + m)) : Measurable (x i) := measurable_pi_apply _
  have hq : Measurable q := measurable_pi_apply _
  have he (i : Fin (n + m)) :
      (coordinateScalar γ hcSup (x i) (hx i)).toRational = (u i).scalar :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut cSup hcSup v (.inl i))
  have hep : (coordinateScalar γ hcSup q hq).toRational = p.scalar :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut cSup hcSup v (.inr ()))
  have hterm := scalar_term_eval_coordinate γ term u x hx (fun i => (he i).symm)
  rw [modular_eq_lintegral_rpow_on_exponentLevel γ _ d hd hs _ q _ hq hterm hep.symm]
  have hd₀ := zero_lt_one.trans_le hd
  let F (i : Fin n ⊕ Fin m) z := signedExponentPower d
    (x (Sum.elim (fun i => i.castAdd m) (fun j => j.natAdd n) i) z)
  have hF (i : Fin n ⊕ Fin m) : Measurable (F i) :=
    (continuous_signedPower d hd₀).measurable.comp (hx _)
  have heq : (fun i => (coordinateScalar γ hcSup (F i) (hF i)).toRational) =
      Sum.elim (fun i => powerCut (hcSup := hcSup) d hd₀ (f i).scalar) (fun i => powerCut (hcSup := hcSup) d hd₀ (g i).scalar) := by
    funext i
    cases i with
    | inl i =>
      change (coordinateScalar γ hcSup (F (.inl i)) (hF (.inl i))).toRational =
        powerCut (hcSup := hcSup) d hd₀ (f i).scalar
      have h : (coordinateScalar γ hcSup (x (i.castAdd m)) (hx (i.castAdd m))).toRational =
          (f i).scalar := by simpa only [u, Fin.addCases_left] using he (i.castAdd m)
      rw [← h, powerCut_coordinate]
      rfl
    | inr i =>
      change (coordinateScalar γ hcSup (F (.inr i)) (hF (.inr i))).toRational =
        powerCut (hcSup := hcSup) d hd₀ (g i).scalar
      have h : (coordinateScalar γ hcSup (x (i.natAdd n)) (hx (i.natAdd n))).toRational =
          (g i).scalar := by simpa only [u, Fin.addCases_right] using he (i.natAdd n)
      rw [← h, powerCut_coordinate]
      rfl
  unfold pairGate
  rw [← heq, intrinsicJointBorelApply_of_coordinate, booleanPositiveIntegral_coordinate]
  apply lintegral_congr
  intro z
  apply congrArg ENNReal.ofReal
  unfold powerTerm
  apply congrArg (fun v : Fin (n + m) → ℝ => |term.eval v| ^ d)
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [Fin.addCases_left, Fin.addCases_right, F, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
      signedExponentPower_comp hd₀ (inv_pos.mpr hd₀), mul_inv_cancel₀ hd₀.ne', signedExponentPower_one]

private theorem powerTuple_integral_bound {k : ℕ} (d : ℝ) (hd : 1 ≤ d) (f : Fin k → X)
    (hs : ∀ i, booleanScalarSupport cSup hcSup (f i).scalar ≤ exponentLevel p d) :
    I (gate (fun i => powerCut (hcSup := hcSup) d (zero_lt_one.trans_le hd) (f i).scalar) norm
      continuous_norm.measurable) ≤ ∑ i, Θ (f i) := by
  let v : Fin k ⊕ Unit → S := Sum.elim (fun i => (f i).scalar) (fun _ => p.scalar)
  let γ := intrinsicJointBorel cSup hcSup v
  let x (i : Fin k) : (Fin k ⊕ Unit → ℝ) → ℝ := Function.eval (.inl i)
  let q : (Fin k ⊕ Unit → ℝ) → ℝ := Function.eval (.inr ())
  have hx (i : Fin k) : Measurable (x i) := measurable_pi_apply _
  have hq : Measurable q := measurable_pi_apply _
  have he (i : Fin k) : (coordinateScalar γ hcSup (x i) (hx i)).toRational = (f i).scalar :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut cSup hcSup v (.inl i))
  have hep : (coordinateScalar γ hcSup q hq).toRational = p.scalar :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut cSup hcSup v (.inr ()))
  let G (i : Fin k) z := signedExponentPower d (x i z)
  have hG (i : Fin k) : Measurable (G i) := (continuous_signedPower d (zero_lt_one.trans_le hd)).measurable.comp (hx i)
  have hcoords : (fun i => (coordinateScalar γ hcSup (G i) (hG i)).toRational) =
      fun i => powerCut (hcSup := hcSup) d (zero_lt_one.trans_le hd) (f i).scalar := by
    funext i
    rw [← he i, powerCut_coordinate]
  rw [← hcoords, intrinsicJointBorelApply_of_coordinate, booleanPositiveIntegral_coordinate]
  have heval (i : Fin k) : Θ (f i) = ∫⁻ z, ENNReal.ofReal (|x i z| ^ d)
      ∂coordinateDistribution γ hcSup m :=
    modular_eq_lintegral_rpow_on_exponentLevel γ (f i) d hd (hs i) _ q _ hq (he i).symm hep.symm
  simp_rw [heval]
  rw [← lintegral_finset_sum Finset.univ
    (f := fun i z => ENNReal.ofReal (|x i z| ^ d)) (fun i _ => ((hx i).abs.pow_const _).ennreal_ofReal)]
  apply lintegral_mono
  intro z
  change ENNReal.ofReal ‖fun i => G i z‖ ≤ ∑ i, ENNReal.ofReal (|x i z| ^ d)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => Real.rpow_nonneg (abs_nonneg _) _)]
  apply ENNReal.ofReal_le_ofReal
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _)).mpr
  intro i
  rw [Real.norm_eq_abs, abs_signedExponentPower]
  exact Finset.single_le_sum (f := fun j => |x j z| ^ d)
    (fun j _ => Real.rpow_nonneg (abs_nonneg (x j z)) _) (Finset.mem_univ i)

section TypedTerms

variable {L : LanguageParameters} (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)
  {n m₀ : ℕ} {Γ : Context (nakanoSignature L) (n + m₀)} {r : BallRadius}

local notation "M" => Structure.toPrestructure (originalBallStructure (m := m) L hp)
local notation "Left" => ∀ i : Fin n, ClosedBall X (Γ (Fin.castAdd m₀ i))
local notation "Right" => ∀ j : Fin m₀, ClosedBall X (Γ (Fin.natAdd n j))

/-- Keep the original sorts when joining the projected object and parameter tuples. -/
def projectedAssignment (e : C) (f : Left) (g : Right) : ∀ i, ClosedBall X (Γ i) :=
  Fin.addCases (fun i => projectBall e (f i)) (fun j => projectBall e (g j))

set_option maxHeartbeats 1400000 in
/-- Term norms on a Boolean band of constant exponent are stable for all
finite typed splits, including exponent one. No atomlessness assumption
is needed for the term-norm argument. -/
theorem isStableRelation_constantBand_termNorm
    (e : C) (d : ℝ) (hd : 1 ≤ d) (he : e ≤ exponentLevel p d)
    (t : Term (nakanoSignature L) Γ r) :
    IsStableRelation (fun (f : Left) (g : Right) =>
      normalizedNormPredicate r (t.realize M (projectedAssignment e f g))) := by
  let hd₀ := zero_lt_one.trans_le hd
  let τ := eraseBallTerm t
  let H := powerTerm τ d
  have hH : Continuous H := continuous_powerTerm τ d hd₀
  let A (f : Left) (i : Fin n) := eventProjection e (f i).1
  let B (g : Right) (j : Fin m₀) := eventProjection e (g j).1
  let fcut (f : Left) (i : Fin n) := powerCut (hcSup := hcSup) d hd₀ (A f i).scalar
  let gcut (g : Right) (j : Fin m₀) := powerCut (hcSup := hcSup) d hd₀ (B g j).scalar
  let out (f : Left) (g : Right) := t.realize M (projectedAssignment e f g)
  have hA (f : Left) (i : Fin n) : booleanScalarSupport cSup hcSup (A f i).scalar ≤ e :=
    (support_eventProjection e _).trans_le inf_le_left
  have hB (g : Right) (j : Fin m₀) : booleanScalarSupport cSup hcSup (B g j).scalar ≤ e :=
    (support_eventProjection e _).trans_le inf_le_left
  have hfixed (f : Left) (g : Right) (i : Fin (n + m₀)) :
      (projectBall e (projectedAssignment e f g i)) = projectedAssignment e f g i := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [projectedAssignment, Fin.addCases_left, Fin.addCases_right] <;>
      exact Subtype.ext (eventProjection_idempotent e _)
  have hsupport (f : Left) (g : Right) :
      booleanScalarSupport cSup hcSup (out f g).1.scalar ≤ exponentLevel p d := by
    apply le_trans _ he
    apply (eventProjection_eq_self_iff e _).mp
    change eventProjection e (t.realize M (projectedAssignment e f g)).1 = _
    rw [eventProjection_realize hp t, show (fun i => projectBall e (projectedAssignment e f g i)) =
      projectedAssignment e f g from funext (hfixed f g)]
  have hval (f : Left) (g : Right) :
      τ.eval (Fin.addCases (A f) (B g)) = (out f g).1 := by
    rw [show Fin.addCases (A f) (B g) = (fun i => (projectedAssignment e f g i).1) by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
        simp only [projectedAssignment, Fin.addCases_left, Fin.addCases_right] <;> rfl]
    exact eraseBallTerm_eval hp (projectedAssignment e f g) t
  have hmod (f : Left) (g : Right) :
      I (pairGate (hjoins := hcSup) (fcut f) (gcut g) H hH.measurable) =
        ENNReal.ofReal (‖(out f g).1‖ ^ d) := by
    have hset : booleanScalarSupport cSup hcSup (τ.eval (Fin.addCases (A f) (B g))).scalar ≤
        exponentLevel p d := by rw [hval]; exact hsupport f g
    rw [modular_powerPairGate τ d hd (A f) (B g) hset, hval f g,
      modular_eq_norm_rpow_of_support_le_exponentLevel _ hd (hsupport f g)]
  let R : ℝ := ((r : ℕ) : ℝ) ^ d
  have hr : (0 : ℝ) < (r : ℕ) := by exact_mod_cast r.pos
  have hR : 0 < R := Real.rpow_pos_of_pos hr _
  have hpair (f : Left) (g : Right) :
      I (pairGate (hjoins := hcSup) (fcut f) (gcut g) H hH.measurable) ≤ ENNReal.ofReal R := by
    rw [hmod f g]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) (out f g).2 hd₀.le)
  let rL (i : Fin n) : BallRadius := Γ (Fin.castAdd m₀ i)
  let rR (j : Fin m₀) : BallRadius := Γ (Fin.natAdd n j)
  let aBound : ℝ := ∑ i, ((rL i : ℕ) : ℝ) ^ d
  let bBound : ℝ := ∑ j, ((rR j : ℕ) : ℝ) ^ d
  have haBound : 0 ≤ aBound := Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (by positivity) _
  have hbBound : 0 ≤ bBound := Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (by positivity) _
  let B₀ := 1 + aBound + bBound
  have hB₀ : 0 < B₀ := by dsimp [B₀]; linarith
  have hleft (f : Left) :
      I (gate (fcut f) norm continuous_norm.measurable) ≤ ENNReal.ofReal B₀ := by
    apply (powerTuple_integral_bound d hd (A f) (fun i => (hA f i).trans he)).trans
    have hbound (i : Fin n) : ‖A f i‖ ≤ (rL i : ℕ) := (projectBall e (f i)).2
    simp_rw [modular_eq_norm_rpow_of_support_le_exponentLevel _ hd ((hA f _).trans he)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)]
    apply ENNReal.ofReal_le_ofReal
    have hh := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
      Real.rpow_le_rpow (norm_nonneg _) (hbound i) hd₀.le)
    exact hh.trans (by dsimp [B₀]; linarith)
  have hright (g : Right) :
      I (gate (gcut g) norm continuous_norm.measurable) ≤ ENNReal.ofReal B₀ := by
    apply (powerTuple_integral_bound d hd (B g) (fun j => (hB g j).trans he)).trans
    have hbound (j : Fin m₀) : ‖B g j‖ ≤ (rR j : ℕ) := (projectBall e (g j)).2
    simp_rw [modular_eq_norm_rpow_of_support_le_exponentLevel _ hd ((hB g _).trans he)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)]
    apply ENNReal.ofReal_le_ofReal
    have hh := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) =>
      Real.rpow_le_rpow (norm_nonneg _) (hbound j) hd₀.le)
    exact hh.trans (by dsimp [B₀]; linarith)
  let zeroL : Left := fun i => ballZero _
  let zeroR : Right := fun j => ballZero _
  have hzeroL : fcut zeroL = fun _ => booleanScalarConst cSup hcSup 0 := by
    funext i
    change powerCut (hcSup := hcSup) d hd₀ (eventProjection e (0 : X)).scalar = _
    rw [eventProjection_zero, scalar_zero, powerCut_zero]
  have hzeroR : gcut zeroR = fun _ => booleanScalarConst cSup hcSup 0 := by
    funext i
    change powerCut (hcSup := hcSup) d hd₀ (eventProjection e (0 : X)).scalar = _
    rw [eventProjection_zero, scalar_zero, powerCut_zero]
  have hL (f : Left) : I (gate (fcut f) (fun x => H (x, 0))
      (hH.measurable.comp (measurable_id.prodMk measurable_const))) ≤ ENNReal.ofReal R := by
    simpa only [hzeroR, pairGate_zero_right] using hpair f zeroR
  have hQ (g : Right) : I (gate (gcut g) (fun y => H (0, y))
      (hH.measurable.comp (measurable_const.prodMk measurable_id))) ≤ ENNReal.ofReal R := by
    simpa only [hzeroL, pairGate_zero_left] using hpair zeroL g
  let v (f : Left) (g : Right) :=
    normalizePositiveIntegral R hR (pairGate (hjoins := hcSup) (fcut f) (gcut g) H hH.measurable) (hpair f g)
  have hv : IsStableRelation v := isStableRelation_normalizedPairGate fcut gcut H hH
    (fun z => Real.rpow_nonneg (abs_nonneg _) _) (powerTerm_homogeneous τ d hd₀)
    B₀ R hB₀ hR hleft hright hL hQ hpair
  let F (z : Fin 1 → TruthValue) : TruthValue := projIcc 0 1 zero_le_one ((z 0 : ℝ) ^ d⁻¹)
  have hF : Continuous F := continuous_projIcc.comp
    ((Real.continuous_rpow_const (inv_nonneg.mpr hd₀.le)).comp (continuous_subtype_val.comp
      (continuous_apply 0)))
  have hst := isStableRelation_finiteConnective (fun _ : Fin 1 => v) (fun _ => hv) F hF
  have hnorm : (fun f g => F (fun _ => v f g)) = fun f g => normalizedNormPredicate r (out f g) := by
    funext f g
    have h : (v f g : ℝ) = (‖(out f g).1‖ / (r : ℕ)) ^ d := by
      change (I (pairGate (hjoins := hcSup) (fcut f) (gcut g) H hH.measurable)).toReal / R = _
      rw [hmod f g, ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _),
        Real.div_rpow (norm_nonneg _) hr.le]
    change projIcc 0 1 zero_le_one ((v f g : ℝ) ^ d⁻¹) = normalizedNormPredicate r (out f g)
    rw [h, Real.rpow_rpow_inv (div_nonneg (norm_nonneg _) hr.le) hd₀.ne']
    exact projIcc_of_mem zero_le_one (normalizedNormPredicate r (out f g)).property
  rw [← hnorm]
  exact hst

end TypedTerms

end
end NakanoLattices.BooleanNakanoSpace
