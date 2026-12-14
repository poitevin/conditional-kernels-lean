import NakanoLattices.Signatures.BooleanNakanoBalls
import NakanoLattices.Signatures.BooleanModularRigidity
import Nakano.ContinuousLogic.LuxemburgModelTheory

/-! Quantitative monotonicity and Luxemburg guards on the intrinsic modular balls. -/

namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing ContinuousLogic GurarijBanachLattice MeasureTheory Set
  Nakano.ContinuousLogic Nakano.ContinuousLogic.NakanoTheory
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

variable {C : Type*} [BooleanAlgebra C] {cSup : (ℕ → C) → C}
  {hcSup : ∀ a, IsLUB (range a) (cSup a)}
  {m : BooleanSigmaMeasureData C cSup} {p : BooleanNakanoExponent cSup hcSup}

local notation "X" => BooleanNakanoSpace m p
local notation "Θ" => cutModular (m := m) (p := p)

private abbrev realCutModular (x : X) : ℝ := (Θ x).toReal

local notation "F" => realCutModular (m := m) (p := p)

private theorem realCutModular_abs (x : X) : F |x| = F x := by
  unfold realCutModular cutModular
  rw [scalar_abs, booleanNakanoModular_abs]

private theorem realCutModular_mono_abs {x y : X} (h : |x| ≤ |y|) : F x ≤ F y := by
  have habs := scalar_le_iff.mpr h
  rw [scalar_abs, scalar_abs] at habs
  exact ENNReal.toReal_mono y.finite_modular.ne
    (booleanNakanoModular_mono_abs cSup hcSup m x.scalar y.scalar p.scalar habs)

private theorem realCutModular_unit (x : X) : F x ≤ 1 ↔ ‖x‖ ≤ 1 := by
  rw [norm_le_one_iff_modular_le_one, ← ENNReal.toReal_one]
  exact ENNReal.toReal_le_toReal x.finite_modular.ne ENNReal.one_ne_top

section Coordinates

variable {Z : Type*} [MeasurableSpace Z] (β : SigmaBooleanEvaluation Z C cSup)

local notation "eval[" f ", " hf "]" => (coordinateScalar β hcSup f hf).toRational

private theorem coordinate_inf (a b : Z → ℝ) (ha : Measurable a) (hb : Measurable b) :
    booleanScalarInf cSup hcSup (eval[a, ha]) (eval[b, hb]) =
      eval[fun z => a z ⊓ b z, ha.inf hb] := by
  let u : Fin 2 → Z → ℝ := ![a, b]
  have hu (i : Fin 2) : Measurable (u i) := by fin_cases i <;> assumption
  have he : (fun i => eval[u i, hu i]) = ![eval[a, ha], eval[b, hb]] := by
    funext i
    fin_cases i <;> rfl
  unfold booleanScalarInf
  rw [← he]
  exact intrinsicJointBorelApply_of_coordinate cSup hcSup β u hu _ _

private theorem coordinate_abs_le (a b : Z → ℝ) (ha : Measurable a) (hb : Measurable b)
    (hle : ∀ z, |a z| ≤ |b z|) :
    booleanScalarAbs cSup hcSup (eval[a, ha]) ≤ booleanScalarAbs cSup hcSup (eval[b, hb]) := by
  rw [booleanScalarAbs_coordinate, booleanScalarAbs_coordinate]
  exact coordinateScalar_le_of_le cSup hcSup β _ _ ha.abs hb.abs hle

end Coordinates

/-- Restrict each vector to the event where it dominates the other in absolute value.
The discarded values are bounded in absolute value by the common part. -/
private theorem exists_disjoint_restrictions (x y : X) :
    ∃ u v : X, ‖u‖ ≤ ‖x‖ ∧ ‖v‖ ≤ ‖y‖ ∧
      ‖x - u‖ ≤ ‖|x| ⊓ |y|‖ ∧ ‖y - v‖ ≤ ‖|x| ⊓ |y|‖ ∧ F (u + v) = F u + F v := by
  let fields : Fin 2 → IntrinsicRationalScalar C ⊥ ⊤ := ![x.scalar, y.scalar]
  let β := intrinsicJointBorel cSup hcSup fields
  let a : (Fin 2 → ℝ) → ℝ := Function.eval 0
  let b : (Fin 2 → ℝ) → ℝ := Function.eval 1
  have ha : Measurable a := measurable_pi_apply 0
  have hb : Measurable b := measurable_pi_apply 1
  let H := {z | |b z| < |a z|}
  have hH : MeasurableSet H := measurableSet_lt hb.abs ha.abs
  let a₀ := H.indicator a
  let b₀ := Hᶜ.indicator b
  have ha₀ : Measurable a₀ := ha.indicator hH
  have hb₀ : Measurable b₀ := hb.indicator hH.compl
  have hx : (coordinateScalar β hcSup a ha).toRational = x.scalar :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut cSup hcSup fields 0)
  have hy : (coordinateScalar β hcSup b hb).toRational = y.scalar :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut cSup hcSup fields 1)
  have hcutA := coordinate_abs_le (hcSup := hcSup) β a₀ a ha₀ ha fun z => by
    by_cases hz : z ∈ H <;> simp [a₀, hz]
  have hcutB := coordinate_abs_le (hcSup := hcSup) β b₀ b hb₀ hb fun z => by
    by_cases hz : z ∈ Hᶜ <;> simp [b₀, hz]
  rw [hx] at hcutA
  rw [hy] at hcutB
  let u : X := ⟨(coordinateScalar β hcSup a₀ ha₀).toRational,
    (booleanNakanoModular_mono_abs cSup hcSup m _ _ p.scalar hcutA).trans_lt x.finite_modular⟩
  let v : X := ⟨(coordinateScalar β hcSup b₀ hb₀).toRational,
    (booleanNakanoModular_mono_abs cSup hcSup m _ _ p.scalar hcutB).trans_lt y.finite_modular⟩
  let d : X := |x| ⊓ |y|
  have hu : (coordinateScalar β hcSup a₀ ha₀).toRational = u.scalar := rfl
  have hv : (coordinateScalar β hcSup b₀ hb₀).toRational = v.scalar := rfl
  have hnorm {z t : X} (hle : booleanScalarAbs cSup hcSup z.scalar ≤ booleanScalarAbs cSup hcSup t.scalar) :
      ‖z‖ ≤ ‖t‖ := HasSolidNorm.solid (scalar_le_iff.mp (by simpa only [scalar_abs] using hle))
  have hd : d.scalar = (coordinateScalar β hcSup (fun z => |a z| ⊓ |b z|) (ha.abs.inf hb.abs)).toRational := by
    simp only [d, scalar_inf, scalar_abs, ← hx, ← hy, booleanScalarAbs_coordinate, coordinate_inf]
  refine ⟨u, v, hnorm hcutA, hnorm hcutB, hnorm ?_, hnorm ?_, ?_⟩
  · rw [hd, scalar_sub, ← hx, ← hu, booleanScalarSub_coordinate]
    apply coordinate_abs_le
    intro z
    by_cases hz : z ∈ H
    · simp [a₀, hz, abs_nonneg]
    · have hle : |a z| ≤ |b z| := le_of_not_gt hz
      simp [a₀, hz, inf_eq_left.mpr hle]
  · rw [hd, scalar_sub, ← hy, ← hv, booleanScalarSub_coordinate]
    apply coordinate_abs_le
    intro z
    by_cases hz : z ∈ H
    · have hle : |b z| ≤ |a z| := le_of_lt hz
      simp [b₀, hz, inf_eq_right.mpr hle]
    · simp [b₀, hz, abs_nonneg]
  · have hdis : LatticeDisjoint u v := by
      change |u| ⊓ |v| = 0
      apply ext
      simp only [scalar_inf, scalar_abs, ← hu, ← hv, booleanScalarAbs_coordinate, coordinate_inf, scalar_zero,
        booleanScalarConst_coordinate cSup hcSup β]
      have hzero : (fun z => |a₀ z| ⊓ |b₀ z|) = fun _ => (0 : ℝ) := by
        funext z
        by_cases hz : z ∈ H
        · simp [a₀, b₀, hz]
        · simp [a₀, b₀, hz]
      apply IntrinsicRationalScalar.ext
      intro t
      simp only [IntrinsicRealScalar.toRational, coordinateScalar, hzero]
    have hd := (latticeDisjoint_iff_booleanScalarSupport_inf_eq_bot cSup hcSup
      (fun z : X => z.scalar) (fun _ _ h => scalar_le_iff.mpr h) (fun _ _ h => ext h)
      scalar_zero scalar_abs scalar_inf u v).mp hdis
    unfold realCutModular cutModular
    rw [scalar_add, booleanNakanoModular_add_of_support_inf_eq_bot cSup hcSup m _ _ _ hd,
      ENNReal.toReal_add u.finite_modular.ne v.finite_modular.ne]

variable (L : LanguageParameters) (hL : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)

local notation "P" => (originalBallStructure (m := m) L hL).toPrestructure
local notation "lip[" n "]" => ((modularBound L (n + n) : ℝ) / (n : ℕ))

include hL in
private theorem abs_realCutModular_sub_le (n : BallRadius) (x y : X)
    (hx : ‖x‖ ≤ (n : ℕ)) (hy : ‖y‖ ≤ (n : ℕ)) :
    |F x - F y| ≤ lip[n] * ‖x - y‖ :=
  abs_cutModular_toReal_sub_le_on_ball (m := m) (p := p) L hL n ⟨x, hx⟩ ⟨y, hy⟩

include hL in
/-- The cut modular's excess is bounded by the norm of the positive-part guard. -/
theorem realCutModular_le_add_posPart (n : BallRadius) (x y : X) (hx : ‖x‖ ≤ (n : ℕ)) :
    F x ≤ F y + lip[n] * ‖(|x| - |y|) ⊔ 0‖ := by
  let z := |x| ⊓ |y|
  have hz : 0 ≤ z := le_inf (abs_nonneg _) (abs_nonneg _)
  have hznorm : ‖z‖ ≤ ‖x‖ := norm_le_norm_of_abs_le_abs (by rw [abs_of_nonneg hz]; exact inf_le_left)
  have hzm : F z ≤ F y := realCutModular_mono_abs (by rw [abs_of_nonneg hz]; exact inf_le_right)
  have hsub : |x| - z = (|x| - |y|) ⊔ 0 := by simp only [z, sub_inf, sub_self, sup_comm]
  have h := abs_realCutModular_sub_le L hL n |x| z (by simpa only [norm_abs_eq_norm] using hx)
    (hznorm.trans hx)
  rw [realCutModular_abs, hsub] at h
  calc
    F x ≤ F z + lip[n] * ‖(|x| - |y|) ⊔ 0‖ := by
      linarith [(le_abs_self (F x - F z)).trans h]
    _ ≤ F y + lip[n] * ‖(|x| - |y|) ⊔ 0‖ := add_le_add hzm le_rfl

theorem originalBallStructure_models_monotonicityTheory :
    Theory.Models (monotonicityTheory L (standardMonotonicityGuardSchedule L)) P := by
  rintro _ ⟨⟨n, ρ⟩, rfl⟩
  rw [MonotonicityAxiom.condition_satisfiedBy_iff]
  intro assignment hguard
  let x := (assignment 0).1
  let y := (assignment 1).1
  have hterm : ((monotonicityGuardTerm L n).realize P assignment).1 = (|x| - |y|) ⊔ 0 := by
    rw [monotonicityGuardTerm, BanachLatticeTerm.realize_toNakano]
    change
      ((BanachLatticeTerm.sup
        (BanachLatticeTerm.sub
          (BanachLatticeTerm.abs (.variable (.ofIndex 0) : Term banachLatticeSignature
            (BanachLatticeTheory.binaryContext n) n))
          (BanachLatticeTerm.abs (.variable (.ofIndex 1) : Term banachLatticeSignature
            (BanachLatticeTheory.binaryContext n) n)))
        (.func (.zero (n + n)) nofun)).realize
          (standardBanachLatticeStructure (E := X)).toPrestructure assignment).1 = _
    simp
    rfl
  rw [originalBallStructure_rawNormValue, hterm] at hguard
  change ‖(|x| - |y|) ⊔ 0‖ < (standardMonotonicityGuardRadius L n ρ).value at hguard
  simp only [originalBallStructure_rawModularValue]
  refine (realCutModular_le_add_posPart L hL n x y (assignment 0).2).trans (add_le_add le_rfl ?_)
  exact (mul_le_mul_of_nonneg_left hguard.le (by unfold modularBound; positivity)).trans
    (monotonicityCoefficient_mul_standardGuardRadius_le L n ρ)

include hL in
private theorem realCutModular_le_one_add_of_norm_le (n : BallRadius) (x : X) {t : ℝ}
    (ht : 0 < t) (hx : ‖x‖ ≤ (n : ℕ)) (hnorm : ‖x‖ ≤ 1 + t) : F x ≤ 1 + lip[n] * t := by
  let c := (1 + t)⁻¹
  let y := c • x
  have ht₀ : 0 < 1 + t := add_pos one_pos ht
  have hc : 0 < c := inv_pos.mpr ht₀
  have hc₁ : c ≤ 1 := (inv_le_one₀ ht₀).mpr (by linarith)
  have hy : ‖y‖ ≤ 1 := by
    rw [show y = c • x from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    exact (mul_le_mul_of_nonneg_left hnorm hc.le).trans_eq (inv_mul_cancel₀ ht₀.ne')
  have hyb : ‖y‖ ≤ (n : ℕ) := hy.trans (by exact_mod_cast n.one_le)
  have hsub : x - y = (1 - c) • x := by rw [sub_smul, one_smul]
  have hc₀ : 0 ≤ 1 - c := sub_nonneg.mpr hc₁
  have hdiff : ‖x - y‖ ≤ t := by
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc₀]
    refine (mul_le_mul_of_nonneg_left hnorm hc₀).trans_eq ?_
    rw [sub_mul, one_mul, show c * (1 + t) = 1 from inv_mul_cancel₀ ht₀.ne']
    ring
  calc
    F x ≤ F y + |F x - F y| := by linarith [le_abs_self (F x - F y)]
    _ ≤ 1 + lip[n] * ‖x - y‖ := add_le_add ((realCutModular_unit y).mpr hy)
      (abs_realCutModular_sub_le L hL n x y hx hyb)
    _ ≤ 1 + lip[n] * t := add_le_add le_rfl (mul_le_mul_of_nonneg_left hdiff (by positivity))

private theorem norm_le_of_realCutModular_le {x : X} {t : ℝ} (ht : 1 ≤ t) (hx : F x ≤ t) : ‖x‖ ≤ t := by
  by_contra hn
  have hn₁ : 1 ≤ ‖x‖ := ht.trans (lt_of_not_ge hn).le
  have hnorm := (booleanNakanoLuxemburgGauge_modular_bounds cSup hcSup m p.scalar p.one_le_lower
    p.lower_le_upper p.full x.scalar x.finite_modular).1
  rw [← norm_eq_gauge] at hnorm
  have hpow := le_min (Real.self_le_rpow_of_one_le hn₁ p.one_le_lower)
    (Real.self_le_rpow_of_one_le hn₁ (p.one_le_lower.trans p.lower_le_upper))
  have hle := (ENNReal.ofReal_le_ofReal hpow).trans hnorm
  have hg : ‖x‖ ≤ F x := by
    simpa only [ENNReal.toReal_ofReal (norm_nonneg x), realCutModular] using
      (ENNReal.toReal_mono x.finite_modular.ne hle)
  exact hn (hg.trans hx)

theorem originalBallStructure_models_luxemburgGaugeTheory :
    Theory.Models (luxemburgGaugeTheory L (standardLuxemburgGuardSchedule L)) P := by
  rintro _ ⟨⟨direction, scale, n, k, hscale, ρ⟩, rfl⟩
  cases direction with
  | forward =>
    rw [LuxemburgGaugeAxiom.forward_condition_satisfiedBy_iff]
    intro assignment hguard
    let x := (assignment 0).1
    let a : ℝ := scale.value
    let σ : ℝ := (standardLuxemburgForwardGuardRadius L scale n k ρ).value
    have ha : 0 < a := by
      change (0 : ℝ) < (scale.value : ℝ)
      exact_mod_cast scale.value_pos
    have hσ : 0 < σ := (standardLuxemburgForwardGuardRadius L scale n k ρ).realValue_pos
    rw [originalBallStructure_rawNormValue] at hguard
    have hraw : ‖x‖ < a + σ := hguard
    have hterm : ((luxemburgScaledTerm L scale hscale).realize P assignment).1 = a⁻¹ • x := by
      change (((scale.value⁻¹ : ℚ) : ℝ) • x) = _
      rw [Rat.cast_inv]
    have hball : ‖a⁻¹ • x‖ ≤ (k : ℕ) := hterm ▸ ((luxemburgScaledTerm L scale hscale).realize P assignment).2
    have hscaled : ‖a⁻¹ • x‖ ≤ 1 + σ / a := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), inv_mul_eq_div]
      refine (div_le_div_of_nonneg_right hraw.le ha.le).trans_eq ?_
      rw [add_div, div_self ha.ne']
    rw [originalBallStructure_rawModularValue, hterm]
    change F (a⁻¹ • x) ≤ 1 + (ρ.value : ℝ)
    exact (realCutModular_le_one_add_of_norm_le L hL k (a⁻¹ • x) (div_pos hσ ha) hball hscaled).trans_eq
      (congrArg (1 + ·) (luxemburgForwardCoefficient_mul_standardGuardRatio L scale n k ρ))
  | reverse =>
    rw [LuxemburgGaugeAxiom.reverse_condition_satisfiedBy_iff]
    intro assignment hguard
    let x := (assignment 0).1
    let a : ℝ := scale.value
    have ha : 0 < a := by
      change (0 : ℝ) < (scale.value : ℝ)
      exact_mod_cast scale.value_pos
    have hterm : ((luxemburgScaledTerm L scale hscale).realize P assignment).1 = a⁻¹ • x := by
      change (((scale.value⁻¹ : ℚ) : ℝ) • x) = _
      rw [Rat.cast_inv]
    rw [originalBallStructure_rawModularValue, hterm] at hguard
    have hraw : F (a⁻¹ • x) <
        1 + ((standardLuxemburgReverseGuardRadius scale n k ρ).value : ℝ) := hguard
    rw [standardLuxemburgReverseGuardRadius_realValue] at hraw
    change F (a⁻¹ • x) < 1 + (ρ.value : ℝ) / a at hraw
    have hscaled := norm_le_of_realCutModular_le (x := a⁻¹ • x)
      (le_add_of_nonneg_right (div_pos ρ.realValue_pos ha).le) hraw.le
    rw [originalBallStructure_rawNormValue]
    change ‖x‖ ≤ a + (ρ.value : ℝ)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), inv_mul_eq_div,
      div_le_iff₀ ha] at hscaled
    refine hscaled.trans_eq ?_
    field_simp [ha.ne']

include hL in
theorem abs_realCutModular_add_defect_le (n : BallRadius) (x y : X)
    (hx : ‖x‖ ≤ (n : ℕ)) (hy : ‖y‖ ≤ (n : ℕ)) :
    |F (x + y) - F x - F y| ≤
      Nakano.Analysis.Exponent.disjointAdditivityCoefficient L n * ‖|x| ⊓ |y|‖ := by
  obtain ⟨u, v, hu, hv, hxu, hyv, hmod⟩ := exists_disjoint_restrictions x y
  let d := ‖|x| ⊓ |y|‖
  have hu' := hu.trans hx
  have hv' := hv.trans hy
  have hlip : ∀ r : BallRadius, 0 ≤ lip[r] := by intro; positivity
  have hxy : ‖x + y‖ ≤ ((n + n : BallRadius) : ℕ) :=
    (norm_add_le _ _).trans (by exact_mod_cast add_le_add hx hy)
  have huv : ‖u + v‖ ≤ ((n + n : BallRadius) : ℕ) :=
    (norm_add_le _ _).trans (by exact_mod_cast add_le_add hu' hv')
  have hs : ‖(x + y) - (u + v)‖ ≤ 2 * d := by
    rw [show (x + y) - (u + v) = (x - u) + (y - v) by abel, two_mul]
    exact (norm_add_le _ _).trans (add_le_add hxu hyv)
  have hsum := (abs_realCutModular_sub_le L hL (n + n) _ _ hxy huv).trans
    (mul_le_mul_of_nonneg_left hs (hlip (n + n)))
  have hleft := (abs_realCutModular_sub_le L hL n x u hx hu').trans
    (mul_le_mul_of_nonneg_left hxu (hlip n))
  have hright := (abs_realCutModular_sub_le L hL n y v hy hv').trans
    (mul_le_mul_of_nonneg_left hyv (hlip n))
  rw [show F (x + y) - F x - F y = (F (x + y) - F (u + v)) - (F x - F u) - (F y - F v) by
    rw [hmod]; ring]
  calc
    _ ≤ |F (x + y) - F (u + v)| + |F x - F u| + |F y - F v| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ lip[n + n] * (2 * d) + lip[n] * d + lip[n] * d :=
      add_le_add (add_le_add hsum hleft) hright
    _ = _ := by
      let A := lip[n]
      let B := lip[n + n]
      change B * (2 * d) + A * d + A * d = (2 * A + 2 * B) * d
      ring

theorem originalBallStructure_models_disjointAdditivityTheory :
    Theory.Models (disjointAdditivityTheory L (standardDisjointAdditivityGuardSchedule L)) P := by
  rintro _ ⟨⟨n, k, h, ρ⟩, rfl⟩
  rw [DisjointAdditivityAxiom.condition_satisfiedBy_iff]
  intro assignment hguard
  let x := (assignment 0).1
  let y := (assignment 1).1
  have hguardTerm : ((disjointnessGuardTerm L n).realize P assignment).1 = |x| ⊓ |y| := by
    rw [disjointnessGuardTerm, BanachLatticeTerm.realize_toNakano]
    change ((BanachLatticeTerm.inf
      (BanachLatticeTerm.abs (.variable (.ofIndex 0) : Term banachLatticeSignature
        (BanachLatticeTheory.binaryContext n) n))
      (BanachLatticeTerm.abs (.variable (.ofIndex 1) : Term banachLatticeSignature
        (BanachLatticeTheory.binaryContext n) n))).realize
        (standardBanachLatticeStructure (E := X)).toPrestructure assignment).1 = _
    simp [x, y]
  have haddTerm : ((disjointAdditivitySumTerm L h).realize P assignment).1 = x + y := by
    rw [disjointAdditivitySumTerm, BanachLatticeTerm.realize_toNakano]
    change ((BanachLatticeTerm.inclusion h (BanachLatticeTerm.add
      (.variable (.ofIndex 0) : Term banachLatticeSignature (BanachLatticeTheory.binaryContext n) n)
      (.variable (.ofIndex 1) : Term banachLatticeSignature (BanachLatticeTheory.binaryContext n) n))).realize
        (standardBanachLatticeStructure (E := X)).toPrestructure assignment).1 = _
    simp [x, y]
  rw [originalBallStructure_rawNormValue, hguardTerm] at hguard
  simp only [originalBallStructure_rawModularValue, haddTerm]
  refine (abs_realCutModular_add_defect_le L hL n x y (assignment 0).2 (assignment 1).2).trans ?_
  have hc : 0 ≤ Nakano.Analysis.Exponent.disjointAdditivityCoefficient L n := by
    unfold Nakano.Analysis.Exponent.disjointAdditivityCoefficient
    positivity
  exact (mul_le_mul_of_nonneg_left hguard.le hc).trans_eq
    (disjointAdditivityCoefficient_mul_standardGuardRadius L n k ρ)

/-- The three standard guard schedules extend the unguarded core on the original balls. -/
theorem originalBallStructure_models_orliczCore :
    Theory.Models (sigmaNakanoScheduledOrliczCore L
      ⟨p.lower, p.upper, p.one_le_lower, p.lower_le_upper⟩
      (standardMonotonicityGuardSchedule L) (standardDisjointAdditivityGuardSchedule L)
      (standardLuxemburgGuardSchedule L)) P := by
  rw [models_sigmaNakanoScheduledOrliczCore_iff, models_sigmaNakanoScheduledMonotonicityCore_iff]
  exact ⟨⟨originalBallStructure_models_nonanalyticCore L hL, originalBallStructure_models_monotonicityTheory L hL⟩,
    originalBallStructure_models_disjointAdditivityTheory L hL, originalBallStructure_models_luxemburgGaugeTheory L hL⟩

end
end NakanoLattices.BooleanNakanoSpace
