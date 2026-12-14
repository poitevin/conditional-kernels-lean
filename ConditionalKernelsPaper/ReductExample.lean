import ConditionalKernelsPaper.ReductBands
import NakanoLattices.MetricImaginaries.BinaryProductComponents

/-! Section 2.4. Use the product model already constructed for the
imaginary sorts. Each value of the dense exponent sequence has positive
mass and its level can be bisected inside the Boolean algebra. -/
namespace NakanoLattices.MetricImaginaries.BinaryProduct
open BooleanNakanoSpace ConditionalKernelsNondividing ContinuousLogic GurarijBanachLattice
  MeasureTheory Nakano.ContinuousLogic NormReduct Set
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1600000

variable (K : CompactNakanoRange)
attribute [local instance] productComplete productBoolean productLattice
local notation "joins" => coordinateModelCountableSup (μ K)
local notation "hj" => coordinateModelCountableSup_isLUB (μ K)
local notation "massData" => coordinateModelMeasureData (μ K)
local notation "X" => Space K
local notation "σ" => booleanScalarSupport joins hj
local notation "Θ" => cutModular (m := massData) (p := exponent K)
local notation "R" => (standardBanachLatticeStructure (E := X)).toPrestructure
local notation "val[" x "]" => (splitFormula.realize R (fun _ => x) : ℝ)

private theorem level_nonempty (i : ℕ) : exponentLevel (exponent K) (q K i : ℝ) ≠ ⊥ := by
  intro hz
  have h : (ρ K).map Subtype.val {(q K i : ℝ)} = 0 := by
    rw [← scalar_distribution K, coordinateDistribution_apply _ _ _ (measurableSet_singleton _)]
    exact ((massData).mass_eq_zero_iff _).mpr hz
  rw [Measure.map_apply measurable_subtype_coe (measurableSet_singleton _),
    law_apply K _ (measurable_subtype_coe (measurableSet_singleton _))] at h
  refine (ne_of_gt (lt_of_lt_of_le ?_ (ENNReal.le_tsum i))) h
  rw [indicator_of_mem (show q K i ∈ Subtype.val ⁻¹' {(q K i : ℝ)} from rfl), mul_one]
  exact pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top))

private theorem norm_power (d : ℝ) (hd : 1 ≤ d) (e : Events K)
    (hs : e ≤ exponentLevel (exponent K) d) : ‖ind K e‖ ^ d = mass K e := by
  have h := modular_eq_norm_rpow_of_support_le_exponentLevel (ind K e) hd
    ((support_ind K e).trans_le hs)
  rw [modular_ind] at h
  unfold mass
  rw [h, ENNReal.toReal_ofReal (by positivity)]

/-- A normalized indicator on the d-level has modular 2^d after doubling.
The best balanced split has both norms (1/2)^(1/d). -/
theorem level_witness (i : ℕ) :
    ∃ x : ClosedBall X 1, 0 ≤ x.1 ∧ ‖x.1‖ = 1 ∧
      σ x.1.scalar = exponentLevel (exponent K) (q K i : ℝ) ∧
      Θ ((2 : ℝ) • x.1) = ENNReal.ofReal ((2 : ℝ) ^ (q K i : ℝ)) ∧
      val[x] = halfNorm (q K i : ℝ) / 4 := by
  let d : ℝ := q K i
  have hd : 1 ≤ d := K.one_le (q K i).2
  let b := exponentLevel (exponent K) d
  have hb : b ≠ ⊥ := level_nonempty K i
  obtain ⟨t, _, ht, hc⟩ := bisect K b hb
  have hn : 0 < ‖ind K b‖ := norm_pos_iff.mpr (by
    intro h
    apply hb
    rw [← support_ind K b, h, booleanScalarSupport_eq_abs_cut_zero,
      ← scalar_abs, abs_zero, scalar_zero, booleanScalarConst_cut]
    simp)
  let z := ‖ind K b‖⁻¹ • ind K b
  have hnz : ‖z‖ = 1 := by
    unfold z
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_cancel₀ hn.ne']
  have hz : 0 ≤ z := smul_nonneg (inv_nonneg.mpr hn.le) (component K b).1
  have hs : σ z.scalar = b := by
    unfold z
    rw [scalar_smul, booleanScalarSupport_smul_of_ne_zero _ _ (inv_ne_zero hn.ne'), support_ind]
  let x : ClosedBall X 1 := ⟨z, by simp [hnz]⟩
  refine ⟨x, hz, hnz, hs, ?_, split_value x hz _ (split_bound hd z hnz hs.le) ?_⟩
  · change Θ ((2 : ℝ) • z) = _
    rw [modular_eq_norm_rpow_of_support_le_exponentLevel _ hd (by
      rw [scalar_smul, booleanScalarSupport_smul_of_ne_zero _ _ (by norm_num : (2 : ℝ) ≠ 0), hs]),
      norm_smul, hnz, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_one]
  · have half (e : Events K) (he : (massData).mass (b ⊓ e) = (massData).mass b / 2) :
        ‖eventProjection e z‖ = halfNorm d := by
      have hm : mass K (b ⊓ e) = mass K b / 2 := by
        unfold mass
        rw [he, ENNReal.toReal_div, ENNReal.toReal_ofNat]
      have hd₀ := zero_lt_one.trans_le hd
      have hp : 0 ≤ halfNorm d := Real.rpow_nonneg (by norm_num) _
      have hr : ‖ind K (b ⊓ e)‖ = ‖ind K b‖ * halfNorm d := by
        apply Real.rpow_left_injOn hd₀.ne' (norm_nonneg _) (mul_nonneg (norm_nonneg _) hp)
        dsimp only
        rw [norm_power K d hd _ (show b ⊓ e ≤ b from inf_le_left),
          Real.mul_rpow (norm_nonneg _) hp, norm_power K d hd b le_rfl,
          show halfNorm d ^ d = 1/2 from Real.rpow_inv_rpow (by norm_num) hd₀.ne', hm]
        ring
      have heq : eventProjection e (ind K b) = ind K (b ⊓ e) := by
        rw [ind_projection K b, eventProjection_comp_nonneg (unit_nonneg K),
          inf_comm e b, ind_projection K (b ⊓ e)]
      unfold z
      rw [eventProjection_smul, heq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
        hr, ← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul]
    have hpos (e : Events K) : 0 ≤ eventProjection e z := by
      have h := congrArg (eventProjection e) (inf_eq_left.mpr hz)
      rwa [eventProjection_inf, eventProjection_zero, inf_eq_left] at h
    have sub (e : Events K) : z - eventProjection e z = eventProjection eᶜ z :=
      sub_eq_iff_eq_add.mpr (by rw [add_comm, eventProjection_add_compl])
    refine ⟨eventProjection (cut K t) z, hpos _, sub_nonneg.mp ?_, half _ ht, ?_⟩
    · change 0 ≤ z - _
      rw [sub]
      exact hpos _
    · change ‖z - _‖ = _
      rw [sub]
      exact half _ hc

/-- Two positive unit vectors agree on every quantifier-free formula.
Their doubles have different modulars, and the split formula already
separates the vectors in the reduct. -/
theorem reduct_witnesses (hK : K.lower < K.upper) :
    ∃ x y : ClosedBall X 1, 0 ≤ x.1 ∧ 0 ≤ y.1 ∧ ‖x.1‖ = 1 ∧ ‖y.1‖ = 1 ∧
      (∀ φ : Formula banachLatticeSignature (fun _ : Fin 1 => (1 : BallRadius)),
        φ.IsQuantifierFree → φ.realize R (fun _ => x) = φ.realize R (fun _ => y)) ∧
      Θ ((2 : ℝ) • x.1) < Θ ((2 : ℝ) • y.1) ∧ val[x] < val[y] := by
  obtain ⟨d, h₁, h₂⟩ := exists_between hK
  obtain ⟨i, hi⟩ := (dense_q K).exists_mem_open
    ((isOpen_Iio (a := d)).preimage continuous_subtype_val) ⟨⟨K.lower, K.isLeast_lower.1⟩, h₁⟩
  obtain ⟨j, hj'⟩ := (dense_q K).exists_mem_open
    ((isOpen_Ioi (a := d)).preimage continuous_subtype_val) ⟨⟨K.upper, K.isGreatest_upper.1⟩, h₂⟩
  have hlt : (q K i : ℝ) < (q K j : ℝ) := lt_trans (show (q K i : ℝ) < d from hi) hj'
  obtain ⟨x, hx, nx, _, mx, sx⟩ := level_witness K i
  obtain ⟨y, hy, ny, _, my, sy⟩ := level_witness K j
  refine ⟨x, y, hx, hy, nx, ny, positive_qf x y hx hy (nx.trans ny.symm), ?_, ?_⟩
  · rw [mx, my, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
  · rw [sx, sy]
    exact div_lt_div_of_pos_right (halfNorm_strict (K.one_le (q K i).2) hlt) (by norm_num)

variable {L : LanguageParameters} (hL : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
local notation "M" => (originalBallStructure (m := massData) (p := exponent K) L hL).toPrestructure

/-- A model of the prescribed atomless theory whose Banach-lattice
reduct fails uniform quantifier elimination. -/
theorem reduct_no_qe (hK : K.lower < K.upper) :
    (atomlessCompactRangeTheory L K).Models M ∧
    ¬ Theory.HasUniformQuantifierElimination.{0,0,0,0}
      (Theory.completeTheory (banachLatticeReduct L M)) := by
  refine ⟨models K hL, ?_⟩
  have hr : banachLatticeReduct L M = R := by
    unfold banachLatticeReduct
    congr 1
  rw [hr]
  intro qe
  obtain ⟨x, y, _, _, _, _, hqf, _, hlt⟩ := reduct_witnesses K hK
  obtain ⟨φ, hφ, hclose⟩ := qe splitFormula (half_pos (sub_pos.mpr hlt))
  have h₁ := (abs_lt.mp (hclose R (Theory.models_completeTheory R) (fun _ => x))).2
  have h₂ := (abs_lt.mp (hclose R (Theory.models_completeTheory R) (fun _ => y))).1
  rw [hqf φ hφ] at h₁
  linarith

end
end NakanoLattices.MetricImaginaries.BinaryProduct
