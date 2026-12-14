import NakanoLattices.MeasureAlgebras.BooleanCoordinateConvergence
import NakanoLattices.ParameterBands.Support
import NakanoLattices.Stability.BooleanMinStability

/-! Positive truncations and transport of principal-band projections (Lemma 7.7). -/

namespace NakanoLattices.BooleanNakanoSpace

open Filter GurarijBanachLattice MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joins" => fun u : ℕ → _ => ⨆ n, u n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤

variable {μ : BooleanSigmaMeasureData C (fun u : ℕ → C => ⨆ n, u n)}
  {p : BooleanNakanoExponent (fun u : ℕ → C => ⨆ n, u n) (fun _ => isLUB_iSup)}

local notation "X" => BooleanNakanoSpace μ p
local notation "σ" => fun x : X => booleanScalarSupport joins joinLUB x.scalar

/-- The projection onto a support is the projection onto the anchor's principal band. -/
theorem principalBand_eq_supportBand (a : X) :
    principalBand a = (eventBand (μ := μ) (p := p) (σ a) : Set X) := by
  change latticeDisjointComplement (latticeDisjointComplement ({a} : Set X)) = _
  have h : parameterSupport ({a} : Set X) = σ a := by
    apply le_antisymm
    · apply iSup_le
      rintro ⟨b, hb⟩
      change σ b ≤ σ a
      rw [mem_singleton_iff.mp hb]
    · exact support_le_parameterSupport (mem_singleton a)
  rw [doubleDisjointComplement_eq_eventBand, h]

/-- Modular convergence to zero gives norm convergence by the norm–modular bounds. -/
theorem norm_tendsto_zero_of_cutModular_tendsto_zero (f : ℕ → X)
    (h : Tendsto (fun n => cutModular (f n)) atTop (𝓝 0)) :
    Tendsto (fun n => ‖f n‖) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let r := min (ε ^ p.lower) (ε ^ p.upper)
  have hr : 0 < r := lt_min (Real.rpow_pos_of_pos hε _) (Real.rpow_pos_of_pos hε _)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (h.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hr)))
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  by_contra! hlarge
  have hbound := (booleanNakanoLuxemburgGauge_modular_bounds joins joinLUB μ p.scalar
    p.one_le_lower p.lower_le_upper p.full (f n).scalar (f n).finite_modular).1
  rw [← norm_eq_gauge] at hbound
  have hmin : r ≤ min (‖f n‖ ^ p.lower) (‖f n‖ ^ p.upper) :=
    min_le_min (Real.rpow_le_rpow hε.le hlarge (zero_le_one.trans p.one_le_lower))
      (Real.rpow_le_rpow hε.le hlarge ((zero_le_one.trans p.one_le_lower).trans p.lower_le_upper))
  exact (not_le_of_gt (hN n hn)) ((ENNReal.ofReal_le_ofReal hmin).trans hbound)

set_option maxHeartbeats 800000 in
/-- For a nonnegative vector, the errors of its positive anchor truncations
have modular tending to zero by the original Boolean dominated convergence theorem. -/
theorem cutModular_sub_truncation_tendsto (a x : X) (ha : 0 ≤ a) (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ => cutModular ((x ⊓ (n : ℝ) • a) - eventProjection (σ a) x))
      atTop (𝓝 0) := by
  let u : Fin 3 → Scalar := ![x.scalar, a.scalar, p.scalar]
  let β := intrinsicJointBorel joins joinLUB u
  let Z := Fin 3 → ℝ
  let U (z : Z) := |z 0|
  let A (z : Z) := |z 1|
  let P : Z → ℝ := Function.eval 2
  have hU : Measurable U := (measurable_pi_apply (0 : Fin 3)).abs
  have hA : Measurable A := (measurable_pi_apply (1 : Fin 3)).abs
  have hP : Measurable P := measurable_pi_apply 2
  have eU : (coordinateScalar β joinLUB U hU).toRational = x.scalar := by
    have he := booleanScalarAbs_coordinate joins joinLUB β (Function.eval (0 : Fin 3))
      (measurable_pi_apply 0)
    change booleanScalarAbs joins joinLUB
      (coordinateScalar β joinLUB (Function.eval (0 : Fin 3)) (measurable_pi_apply 0)).toRational =
      (coordinateScalar β joinLUB U hU).toRational at he
    rw [jointCoordinate_eq u 0] at he
    change booleanScalarAbs joins joinLUB x.scalar = _ at he
    rw [← scalar_abs, abs_of_nonneg hx] at he
    exact he.symm
  have eA : (coordinateScalar β joinLUB A hA).toRational = a.scalar := by
    have he := booleanScalarAbs_coordinate joins joinLUB β (Function.eval (1 : Fin 3))
      (measurable_pi_apply 1)
    change booleanScalarAbs joins joinLUB
      (coordinateScalar β joinLUB (Function.eval (1 : Fin 3)) (measurable_pi_apply 1)).toRational =
      (coordinateScalar β joinLUB A hA).toRational at he
    rw [jointCoordinate_eq u 1] at he
    change booleanScalarAbs joins joinLUB a.scalar = _ at he
    rw [← scalar_abs, abs_of_nonneg ha] at he
    exact he.symm
  have eP : (coordinateScalar β joinLUB P hP).toRational = p.scalar :=
    jointCoordinate_eq u 2
  let E : Set Z := A ⁻¹' Ioi 0
  have hE : MeasurableSet E := hA measurableSet_Ioi
  have eE : β.value E hE = σ a := by
    change β.value E hE = booleanScalarSupport joins joinLUB a.scalar
    rw [← eA, booleanScalarSupport_coordinate]
    congr 1
    ext z
    exact ⟨fun hz => ne_of_gt hz, fun hz => lt_of_le_of_ne (abs_nonneg _) hz.symm⟩
  let g := E.indicator U
  have hg : Measurable g := hU.indicator hE
  have eg : (eventProjection (σ a) x).scalar = (coordinateScalar β joinLUB g hg).toRational := by
    rw [scalar_eventProjection, ← eE, ← eU, booleanScalarOnEvent_coordinate]
  let v (n : ℕ) (z : Z) := min (U z) ((n : ℝ) * A z)
  have hv (n : ℕ) : Measurable (v n) := hU.min (hA.const_mul _)
  have ev (n : ℕ) :
      (x ⊓ (n : ℝ) • a).scalar = (coordinateScalar β joinLUB (v n) (hv n)).toRational := by
    rw [scalar_inf, scalar_smul, ← eU, ← eA, booleanScalarSmul_coordinate,
      booleanScalarInf_coordinate]
  let d (n : ℕ) (z : Z) := v n z - g z
  have hd (n : ℕ) : Measurable (d n) := (hv n).sub hg
  have hdz (n : ℕ) (z : Z) : |d n z| ≤ U z := by
    by_cases hz : 0 < A z
    · have he : z ∈ E := hz
      have hv₀ : 0 ≤ v n z := le_min (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
      have hvU : v n z ≤ U z := min_le_left _ _
      change |v n z - E.indicator U z| ≤ U z
      rw [indicator_of_mem he, abs_of_nonpos (sub_nonpos.mpr hvU)]
      linarith
    · have hz₀ : A z = 0 := le_antisymm (le_of_not_gt hz) (abs_nonneg _)
      have he : z ∉ E := hz
      change |min (U z) ((n : ℝ) * A z) - E.indicator U z| ≤ U z
      rw [indicator_of_notMem he, hz₀, mul_zero, min_eq_right (abs_nonneg _), sub_zero, abs_zero]
      exact abs_nonneg _
  have hdz₀ (z : Z) : ∀ᶠ n in atTop, d n z = 0 := by
    by_cases hz : 0 < A z
    · have he : z ∈ E := hz
      obtain ⟨N, hN⟩ := exists_nat_ge (U z / A z)
      filter_upwards [eventually_ge_atTop N] with n hn
      have hvU : U z ≤ (n : ℝ) * A z :=
        (div_le_iff₀ hz).mp (hN.trans (Nat.cast_le.mpr hn))
      change min (U z) ((n : ℝ) * A z) - E.indicator U z = 0
      rw [indicator_of_mem he, min_eq_left hvU, sub_self]
    · have hz₀ : A z = 0 := le_antisymm (le_of_not_gt hz) (abs_nonneg _)
      have he : z ∉ E := hz
      exact Eventually.of_forall fun n => by
        change min (U z) ((n : ℝ) * A z) - E.indicator U z = 0
        rw [indicator_of_notMem he, hz₀, mul_zero, min_eq_right (abs_nonneg _), sub_zero]
  let power (f : Z → ℝ) (z : Z) := |f z| ^ max 1 (P z)
  have hpower (f : Z → ℝ) (hf : Measurable f) : Measurable (power f) :=
    hf.abs.pow (measurable_const.max hP)
  have hmodal (f : Z → ℝ) (hf : Measurable f) :
      booleanPositiveIntegral joins joinLUB μ (coordinateScalar β joinLUB (power f) (hpower f hf)).toRational =
        booleanNakanoModular joins joinLUB μ (coordinateScalar β joinLUB f hf).toRational p.scalar := by
    rw [← eP, booleanPositiveIntegral_coordinate, booleanNakanoModular_coordinate]
  have hfinite : booleanPositiveIntegral joins joinLUB μ
      (coordinateScalar β joinLUB (power U) (hpower U hU)).toRational < ∞ := by
    rw [hmodal U hU, eU]
    exact x.finite_modular
  have ht (z : Z) : Tendsto (fun n => power (d n) z) atTop (𝓝 0) := by
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [hdz₀ z] with n hn
    simp only [power, hn, abs_zero, Real.zero_rpow (lt_max_of_lt_left zero_lt_one).ne']
  apply (booleanPositiveIntegral_tendsto_zero_of_nonnegative_coordinate joins joinLUB β μ
    (fun n => power (d n)) (fun n => hpower _ (hd n)) (power U) (hpower U hU)
    (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
    (fun n z => Real.rpow_le_rpow (abs_nonneg _)
      (by simpa only [abs_of_nonneg (show 0 ≤ U z from abs_nonneg _)] using hdz n z)
      (zero_le_one.trans (le_max_left _ _))) hfinite ht).congr
  intro n
  rw [hmodal (d n) (hd n), cutModular, scalar_sub, ev, eg, booleanScalarSub_coordinate]

/-- Positive truncations converge to the original principal-band projection in norm. -/
theorem tendsto_truncation_principalProjection (a x : X) (ha : 0 ≤ a) (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ => x ⊓ (n : ℝ) • a) atTop (𝓝 (eventProjection (σ a) x)) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr
    (norm_tendsto_zero_of_cutModular_tendsto_zero _
      (cutModular_sub_truncation_tendsto a x ha hx))

/-- The supremum of the increasing positive truncations is computed in the original lattice. -/
theorem isLUB_truncation_principalProjection (a x : X) (ha : 0 ≤ a) (hx : 0 ≤ x) :
    IsLUB (range fun n : ℕ => x ⊓ (n : ℝ) • a) (eventProjection (σ a) x) := by
  have hlim := tendsto_truncation_principalProjection a x ha hx
  refine ⟨?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact ge_of_tendsto hlim ((eventually_ge_atTop n).mono fun k hnk =>
      inf_le_inf_left x (smul_le_smul_of_nonneg_right (Nat.cast_le.mpr hnk) ha))
  · intro b hb
    exact le_of_tendsto' hlim fun n => hb (mem_range_self n)

theorem truncation_mem_principalBand (a x : X) (ha : 0 ≤ a) (hx : 0 ≤ x) (k : ℕ) :
    x ⊓ (k : ℝ) • a ∈ principalBand a := by
  rw [principalBand_eq_supportBand, mem_eventBand_iff]
  have hle := (isLUB_truncation_principalProjection a x ha hx).1 (mem_range_self k)
  have hk : 0 ≤ x ⊓ (k : ℝ) • a := le_inf hx (smul_nonneg (Nat.cast_nonneg k) ha)
  have habs : |x ⊓ (k : ℝ) • a| ≤ |eventProjection (σ a) x| := by
    rwa [abs_of_nonneg hk, abs_of_nonneg (hk.trans hle)]
  have h := support_le_of_abs_le habs
  exact h.trans ((support_eventProjection (σ a) x).trans_le inf_le_left)

section Transport

variable {D : Type*} [CompleteBooleanAlgebra D]
  {ν : BooleanSigmaMeasureData D (fun u : ℕ → D => ⨆ n, u n)}
  {q : BooleanNakanoExponent (fun u : ℕ → D => ⨆ n, u n) (fun _ => isLUB_iSup)}

local notation "Y" => BooleanNakanoSpace ν q
local notation "τ" => fun y : Y => booleanScalarSupport joins joinLUB y.scalar

private theorem map_principalProjection_of_nonneg
    (J : LatticeLinearIsometry X Y) (a x : X) (ha : 0 ≤ a) (hx : 0 ≤ x) :
    J (eventProjection (σ a) x) = eventProjection (τ (J a)) (J x) := by
  have ha' : 0 ≤ J a := J.map_zero.symm.le.trans (J.toLatticeLinearMap.monotone ha)
  have hx' : 0 ≤ J x := J.map_zero.symm.le.trans (J.toLatticeLinearMap.monotone hx)
  have h := J.toLinearIsometry.continuous.continuousAt.tendsto.comp
    (tendsto_truncation_principalProjection a x ha hx)
  have h' : Tendsto (fun n : ℕ => J x ⊓ (n : ℝ) • J a) atTop
      (𝓝 (J (eventProjection (σ a) x))) := by
    change Tendsto (fun n : ℕ => J (x ⊓ (n : ℝ) • a)) atTop
      (𝓝 (J (eventProjection (σ a) x))) at h
    simpa only [J.map_inf, J.map_smul] using h
  exact tendsto_nhds_unique h' (tendsto_truncation_principalProjection (J a) (J x) ha' hx')

/-- Lattice-linear isometries commute with the principal-band projections,
including for signed vectors. -/
theorem map_principalProjection (J : LatticeLinearIsometry X Y) (a x : X) (ha : 0 ≤ a) :
    J (eventProjection (σ a) x) = eventProjection (τ (J a)) (J x) := by
  calc
    _ = J (eventProjection (σ a) x⁺) - J (eventProjection (σ a) x⁻) := by
      rw [← J.map_sub, ← eventProjection_sub, posPart_sub_negPart]
    _ = eventProjection (τ (J a)) (J x⁺) - eventProjection (τ (J a)) (J x⁻) := by
      rw [map_principalProjection_of_nonneg J a x⁺ ha (posPart_nonneg x),
        map_principalProjection_of_nonneg J a x⁻ ha (negPart_nonneg x)]
    _ = _ := by rw [← eventProjection_sub, ← J.map_sub, posPart_sub_negPart]

end Transport
end
end NakanoLattices.BooleanNakanoSpace
