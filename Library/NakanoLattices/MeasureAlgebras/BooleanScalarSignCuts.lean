import NakanoLattices.MeasureAlgebras.BooleanScalarOrder

/-! Rational cuts of negation, absolute value and positive multiples. -/

namespace NakanoLattices

open MeasureTheory Set

variable {C : Type*} [BooleanAlgebra C]
  (cSup : (ℕ → C) → C) (hcSup : ∀ a, IsLUB (range a) (cSup a))

local notation "S" => IntrinsicRationalScalar C ⊥ ⊤

/-- The strict lower cut at `-q` joins the complements of strict upper cuts
at rational levels strictly below `-q`. -/
theorem booleanScalarNeg_cut_isLUB (f : S) (q : ℚ) :
    IsLUB (range (fun r : {r : ℚ // r < -q} => (f.cut r.1)ᶜ))
      ((booleanScalarNeg cSup hcSup f).cut q) := by
  let x : (Fin 1 → ℝ) → ℝ := Function.eval 0
  let u : Fin 1 → S := fun _ => f
  let β := intrinsicJointBorel cSup hcSup u
  have hx : Measurable x := measurable_pi_apply 0
  let L (r : {r : ℚ // r < -q}) := (x ⁻¹' Ioi (r.1 : ℝ))ᶜ
  have hL (r : {r : ℚ // r < -q}) : MeasurableSet (L r) := (hx measurableSet_Ioi).compl
  letI : Nonempty {r : ℚ // r < -q} := ⟨⟨-q - 1, sub_lt_self _ zero_lt_one⟩⟩
  have hevent : (⋃ r, L r) = (fun z => -x z) ⁻¹' Ioi (q : ℝ) := by
    ext z
    simp only [L, mem_iUnion, mem_compl_iff, mem_preimage, mem_Ioi, not_lt]
    constructor
    · rintro ⟨r, hr⟩
      have hr' : (r.1 : ℝ) < -(q : ℝ) := by exact_mod_cast r.2
      linarith [hr.trans_lt hr']
    · intro hz
      have hz' : x z < -(q : ℝ) := by linarith
      obtain ⟨r, hzr, hrq⟩ := exists_rat_btwn hz'
      exact ⟨⟨r, by exact_mod_cast hrq⟩, hzr.le⟩
  have hvals (r : {r : ℚ // r < -q}) : β.value (L r) (hL r) = (f.cut r.1)ᶜ := by
    change β.value (x ⁻¹' Ioi (r.1 : ℝ))ᶜ (hx measurableSet_Ioi).compl = _
    rw [β.map_compl _ (hx measurableSet_Ioi)]
    exact congrArg compl (intrinsicJointBorel_coordinateCut cSup hcSup u 0 r.1)
  have h := coordinate_isLUB_iUnion β hcSup L hL
  rw [funext hvals] at h
  change IsLUB _ (β.value ((fun z => -x z) ⁻¹' Ioi (q : ℝ)) (hx.neg measurableSet_Ioi))
  simpa only [← hevent] using h

/-- The strict upper cut of an absolute value is the join of the two signed cuts. -/
theorem booleanScalarAbs_cut_eq_sup (f : S) (q : ℚ) :
    (booleanScalarAbs cSup hcSup f).cut q = f.cut q ⊔ (booleanScalarNeg cSup hcSup f).cut q := by
  let x : (Fin 1 → ℝ) → ℝ := Function.eval 0
  let u : Fin 1 → S := fun _ => f
  let β := intrinsicJointBorel cSup hcSup u
  have hx : Measurable x := measurable_pi_apply 0
  have heq : (fun z => |x z|) ⁻¹' Ioi (q : ℝ) =
      (x ⁻¹' Ioi (q : ℝ)) ∪ ((fun z => -x z) ⁻¹' Ioi (q : ℝ)) := by
    ext z
    change (q : ℝ) < |x z| ↔ (q : ℝ) < x z ∨ (q : ℝ) < -x z
    exact lt_abs
  change β.value _ (hx.abs measurableSet_Ioi) = f.cut q ⊔ β.value _ (hx.neg measurableSet_Ioi)
  calc
    _ = β.value _ ((hx measurableSet_Ioi).union (hx.neg measurableSet_Ioi)) := by congr 1
    _ = β.value _ (hx measurableSet_Ioi) ⊔ β.value _ (hx.neg measurableSet_Ioi) :=
      β.map_union hcSup _ _ (hx measurableSet_Ioi) (hx.neg measurableSet_Ioi)
    _ = _ := congrArg (· ⊔ _) (intrinsicJointBorel_coordinateCut cSup hcSup u 0 q)

/-- Positive scalar multiplication divides the cut threshold by the scalar.
The resulting threshold may be any real number. -/
theorem booleanScalarSmul_cut_of_pos (f : S) {t : ℝ} (ht : 0 < t) (q : ℚ) :
    (booleanScalarSmul cSup hcSup t f).cut q =
      (booleanScalarReal cSup hcSup f).cut ((q : ℝ) / t) := by
  let x : (Fin 1 → ℝ) → ℝ := Function.eval 0
  let β := intrinsicJointBorel cSup hcSup (fun _ : Fin 1 => f)
  have hx : Measurable x := measurable_pi_apply 0
  change β.value ((fun z => t * x z) ⁻¹' Ioi (q : ℝ)) ((hx.const_mul t) measurableSet_Ioi) =
    β.value (x ⁻¹' Ioi ((q : ℝ) / t)) (hx measurableSet_Ioi)
  congr 1
  ext z
  change (q : ℝ) < t * x z ↔ (q : ℝ) / t < x z
  simpa only [mul_comm (x z) t] using (div_lt_iff₀ ht : (q : ℝ) / t < x z ↔ (q : ℝ) < x z * t).symm

end NakanoLattices
