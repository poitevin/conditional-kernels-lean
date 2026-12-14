import ConditionalKernelsNondividing.IntrinsicScalarZeroExtension
import ConditionalKernelsNondividing.IntrinsicScalarOperations
import ConditionalKernelsNondividing.BooleanScalarIndicators
import ConditionalKernelsNondividing.IntrinsicBorelBoxes

/-! ORIGINAL intrinsic supports, event indicators and zero-off-support
division, coupled to their actual measurable representatives. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Nakano.Analysis Set

noncomputable section

variable {Ω C : Type*} [MeasurableSpace Ω] [BooleanAlgebra C]
  (μ : Measure Ω) (e : C ≃o MeasureAlgebra μ)
  (he0 : e ⊥ = MeasureAlgebra.ofSet μ ∅ MeasurableSet.empty)
  (he1 : e ⊤ = MeasureAlgebra.ofSet μ univ MeasurableSet.univ)

local notation "R" => intrinsicScalarRepresentation μ e he0 he1

/-- The ORIGINAL Boolean support is the strict zero cut of the ORIGINAL abs. -/
def intrinsicScalarSupport (f : IntrinsicRationalScalar C ⊥ ⊤) : C :=
  (intrinsicScalarAbs μ e he0 he1 f).cut 0

theorem intrinsicScalarSupport_rep (f : IntrinsicRationalScalar C ⊥ ⊤) :
    e (intrinsicScalarSupport μ e he0 he1 f) =
      MeasureAlgebra.ofSet μ {ω | R f ω ≠ 0}
        ((R f).measurable (measurableSet_singleton (0 : ℝ))).compl := by
  rw [intrinsicScalarSupport, intrinsicScalarRepresentation_cut μ e he0 he1
    (intrinsicScalarAbs μ e he0 he1 f) 0]
  apply (MeasureAlgebra.ofSet_eq_iff μ _ _).mpr
  have ha : (R (intrinsicScalarAbs μ e he0 he1 f) : Ω → ℝ) =ᵐ[μ]
      fun ω => |R f ω| := by
    rw [intrinsicScalarAbs_rep]
    exact AEEqFun.coeFn_abs _
  filter_upwards [ha] with ω hω
  apply propext
  simp only [Rat.cast_zero]
  change (0 : ℝ) < R (intrinsicScalarAbs μ e he0 he1 f) ω ↔ R f ω ≠ 0
  rw [hω, abs_pos]

/-- The actual intrinsic finite scalar equal to one on the ORIGINAL event. -/
def intrinsicScalarIndicator (a : C) : IntrinsicRationalScalar C ⊥ ⊤ :=
  (R).symm (aeIndicator (MeasureAlgebra.representative μ (e a)).1
    (MeasureAlgebra.representative μ (e a)).2 (1 : Ω →ₘ[μ] ℝ))

theorem intrinsicScalarIndicator_rep (a : C) :
    R (intrinsicScalarIndicator μ e he0 he1 a) =
      aeIndicator (MeasureAlgebra.representative μ (e a)).1
        (MeasureAlgebra.representative μ (e a)).2 (1 : Ω →ₘ[μ] ℝ) :=
  (R).apply_symm_apply _

theorem intrinsicScalarIndicator_coe (a : C) :
    (R (intrinsicScalarIndicator μ e he0 he1 a) : Ω → ℝ) =ᵐ[μ]
      (MeasureAlgebra.representative μ (e a)).1.indicator (fun _ => 1) := by
  rw [intrinsicScalarIndicator_rep]
  exact aeIndicator_one_coe _ _

/-- All ORIGINAL cuts of chi_a, including the negative and endpoint cuts. -/
theorem intrinsicScalarIndicator_cut (a : C) (r : ℚ) :
    (intrinsicScalarIndicator μ e he0 he1 a).cut r =
      if r < 0 then ⊤ else if r < 1 then a else ⊥ := by
  have h := intrinsicScalarRepresentation_cut μ e he0 he1
    (intrinsicScalarIndicator μ e he0 he1 a) r
  rw [intrinsicScalarIndicator_rep, aeIndicator_one_upperEvent] at h
  by_cases hr0 : r < 0
  · have hr0' : (r : ℝ) < 0 := by exact_mod_cast hr0
    rw [if_pos hr0, if_pos hr0'] at *
    exact e.injective (h.trans he1.symm)
  · have hr0' : ¬ (r : ℝ) < 0 := by exact_mod_cast hr0
    rw [if_neg hr0, if_neg hr0'] at *
    by_cases hr1 : r < 1
    · have hr1' : (r : ℝ) < 1 := by exact_mod_cast hr1
      rw [if_pos hr1, if_pos hr1'] at *
      exact e.injective (h.trans (MeasureAlgebra.ofSet_representative μ (e a)))
    · have hr1' : ¬ (r : ℝ) < 1 := by exact_mod_cast hr1
      rw [if_neg hr1, if_neg hr1'] at *
      exact e.injective (h.trans he0.symm)

theorem intrinsicScalarIndicator_mul_rep (a : C) (f : IntrinsicRationalScalar C ⊥ ⊤) :
    R (intrinsicScalarMul μ e he0 he1 (intrinsicScalarIndicator μ e he0 he1 a) f) =
      aeIndicator (MeasureAlgebra.representative μ (e a)).1
        (MeasureAlgebra.representative μ (e a)).2 (R f) := by
  rw [intrinsicScalarMul_rep]
  apply AEEqFun.ext
  filter_upwards [AEEqFun.coeFn_mul (R (intrinsicScalarIndicator μ e he0 he1 a)) (R f),
    intrinsicScalarIndicator_coe μ e he0 he1 a,
    aeIndicator_coeFn (MeasureAlgebra.representative μ (e a)).1
      (MeasureAlgebra.representative μ (e a)).2 (R f)] with ω hm hi hind
  rw [hm, Pi.mul_apply, hi, hind]
  by_cases hω : ω ∈ (MeasureAlgebra.representative μ (e a)).1 <;> simp [hω]

/-- Borel division uses the ordinary REAL division gate, whose value at zero is zero. -/
def intrinsicScalarDiv (f g : IntrinsicRationalScalar C ⊥ ⊤) :
    IntrinsicRationalScalar C ⊥ ⊤ :=
  intrinsicBorelApply μ e he0 he1 ![f, g] (fun z => z 0 / z 1)
    ((measurable_pi_apply (0 : Fin 2)).div (measurable_pi_apply (1 : Fin 2)))

theorem intrinsicScalarDiv_rep (f g : IntrinsicRationalScalar C ⊥ ⊤) :
    (R (intrinsicScalarDiv μ e he0 he1 f g) : Ω → ℝ) =ᵐ[μ]
      fun ω => R f ω / R g ω := by
  change (R ((R).symm _) : Ω → ℝ) =ᵐ[μ] _
  rw [(R).apply_symm_apply]
  exact AEEqFun.coeFn_mk _ _

theorem intrinsicScalarDiv_support_le (f g : IntrinsicRationalScalar C ⊥ ⊤) :
    intrinsicScalarSupport μ e he0 he1 (intrinsicScalarDiv μ e he0 he1 f g) ≤
      intrinsicScalarSupport μ e he0 he1 g := by
  apply e.le_iff_le.mp
  rw [intrinsicScalarSupport_rep, intrinsicScalarSupport_rep, MeasureAlgebra.ofSet_le_iff]
  filter_upwards [intrinsicScalarDiv_rep μ e he0 he1 f g] with ω hω
  intro hdiv hg
  exact hdiv (by rw [hω, hg, div_zero])

/-- Zero on the complement of the ACTUAL ORIGINAL denominator support event. -/
theorem intrinsicScalarDiv_zero_off_support (f g : IntrinsicRationalScalar C ⊥ ⊤) :
    ∀ᵐ ω ∂μ, ω ∉ (MeasureAlgebra.representative μ
      (e (intrinsicScalarSupport μ e he0 he1 g))).1 →
        R (intrinsicScalarDiv μ e he0 he1 f g) ω = 0 := by
  have hs := (MeasureAlgebra.ofSet_eq_iff μ _ _).mp
    ((MeasureAlgebra.ofSet_representative μ (e (intrinsicScalarSupport μ e he0 he1 g))).trans
      (intrinsicScalarSupport_rep μ e he0 he1 g))
  filter_upwards [hs, intrinsicScalarDiv_rep μ e he0 he1 f g] with ω hsω hdiv
  intro hω
  have hg : R g ω = 0 := by
    by_contra hn
    exact hω ((Iff.of_eq hsω).mpr hn)
  rw [hdiv, hg, div_zero]

variable (cSup : (ℕ → C) → C) (hcSup : ∀ c, IsLUB (range c) (cSup c))

theorem intrinsicScalarSupport_eq_borelValue (f : IntrinsicRationalScalar C ⊥ ⊤) :
    intrinsicScalarSupport μ e he0 he1 f =
      (intrinsicUnaryBorelEvaluation μ e he0 he1 cSup hcSup
        (intrinsicScalarAbs μ e he0 he1 f)).value (Ioi 0) measurableSet_Ioi := by
  apply e.injective
  change e ((intrinsicScalarAbs μ e he0 he1 f).cut 0) = e (e.symm _)
  rw [e.apply_symm_apply]
  simpa only [Rat.cast_zero] using
    intrinsicScalarRepresentation_cut μ e he0 he1 (intrinsicScalarAbs μ e he0 he1 f) 0

private theorem intrinsicScalar_cut_eq_event_of_ae (f : IntrinsicRationalScalar C ⊥ ⊤)
    (F : Ω → ℝ) (hF : Measurable F) (hf : (R f : Ω → ℝ) =ᵐ[μ] F) (r : ℚ) :
    f.cut r = e.symm (MeasureAlgebra.ofSet μ (F ⁻¹' Ioi (r : ℝ)) (hF measurableSet_Ioi)) := by
  apply e.injective
  rw [e.apply_symm_apply, intrinsicScalarRepresentation_cut μ e he0 he1 f r]
  apply (MeasureAlgebra.ofSet_eq_iff μ _ _).mpr
  exact hf.mono fun _ h => congrArg (fun t : ℝ => t ∈ Ioi (r : ℝ)) h

include cSup hcSup in
/-- The actual chi_a product has the EXACT cuts of original restriction
and zero extension, on arbitrary measures and arbitrary sigma Boolean C. -/
theorem intrinsicScalarIndicator_mul_cut (a : C) (f : IntrinsicRationalScalar C ⊥ ⊤) (r : ℚ) :
    (intrinsicScalarMul μ e he0 he1 (intrinsicScalarIndicator μ e he0 he1 a) f).cut r =
      (f.cut r ⊓ a) ⊔ if r < 0 then aᶜ else ⊥ := by
  let s := MeasureAlgebra.representative μ (e a)
  let F : Ω → ℝ := s.1.indicator (R f : Ω → ℝ)
  have hF : Measurable F := (R f).measurable.indicator s.2
  let beta := representedSigmaBooleanEvaluation μ e he0 he1 cSup hcSup id measurable_id
  have ha : beta.value s.1 s.2 = a := by
    change e.symm (MeasureAlgebra.ofSet μ s.1 s.2) = a
    simp only [s, MeasureAlgebra.ofSet_representative, e.symm_apply_apply]
  have hfc : beta.value ((R f : Ω → ℝ) ⁻¹' Ioi (r : ℝ))
      ((R f).measurable measurableSet_Ioi) = f.cut r := by
    change e.symm (MeasureAlgebra.ofSet μ ((R f : Ω → ℝ) ⁻¹' Ioi (r : ℝ))
      ((R f).measurable measurableSet_Ioi)) = f.cut r
    rw [← intrinsicScalarRepresentation_cut μ e he0 he1 f r, e.symm_apply_apply]
  have hp : (R (intrinsicScalarMul μ e he0 he1 (intrinsicScalarIndicator μ e he0 he1 a) f)
      : Ω → ℝ) =ᵐ[μ] F := by
    rw [intrinsicScalarIndicator_mul_rep]
    exact aeIndicator_coeFn s.1 s.2 (R f)
  have hcut := intrinsicScalar_cut_eq_event_of_ae μ e he0 he1 _ F hF hp r
  change (intrinsicScalarMul μ e he0 he1 (intrinsicScalarIndicator μ e he0 he1 a) f).cut r =
    beta.value (F ⁻¹' Ioi (r : ℝ)) (hF measurableSet_Ioi) at hcut
  rw [hcut]
  by_cases hr : r < 0
  · have hr' : (r : ℝ) < 0 := by exact_mod_cast hr
    have hset : F ⁻¹' Ioi (r : ℝ) =
        ((R f : Ω → ℝ) ⁻¹' Ioi (r : ℝ)) ∩ s.1 ∪ s.1ᶜ := by
      ext ω
      by_cases hω : ω ∈ s.1 <;> simp [F, hω, hr']
    have hevent : beta.value (F ⁻¹' Ioi (r : ℝ)) (hF measurableSet_Ioi) =
        beta.value (((R f : Ω → ℝ) ⁻¹' Ioi (r : ℝ)) ∩ s.1 ∪ s.1ᶜ)
          ((((R f).measurable measurableSet_Ioi).inter s.2).union s.2.compl) := by
      congr 1
    rw [if_pos hr, hevent,
      beta.map_union hcSup _ _ (((R f).measurable measurableSet_Ioi).inter s.2) s.2.compl,
      beta.map_inter hcSup _ _ ((R f).measurable measurableSet_Ioi) s.2,
      beta.map_compl s.1 s.2, hfc, ha]
  · have hr' : ¬ (r : ℝ) < 0 := by exact_mod_cast hr
    have hset : F ⁻¹' Ioi (r : ℝ) = ((R f : Ω → ℝ) ⁻¹' Ioi (r : ℝ)) ∩ s.1 := by
      ext ω
      by_cases hω : ω ∈ s.1 <;> simp [F, hω, hr']
    have hevent : beta.value (F ⁻¹' Ioi (r : ℝ)) (hF measurableSet_Ioi) =
        beta.value (((R f : Ω → ℝ) ⁻¹' Ioi (r : ℝ)) ∩ s.1)
          (((R f).measurable measurableSet_Ioi).inter s.2) := by
      congr 1
    rw [if_neg hr, sup_bot_eq, hevent,
      beta.map_inter hcSup _ _ ((R f).measurable measurableSet_Ioi) s.2, hfc, ha]

include cSup hcSup in
/-- The SAME pure original restriction/zero extension is literally chi_a*f. -/
theorem intrinsicScalarZeroExtend_restrict_eq_indicator_mul
    (a : C) (f : IntrinsicRationalScalar C ⊥ ⊤) :
    intrinsicScalarZeroExtend a (intrinsicScalarRestrict a f) =
      intrinsicScalarMul μ e he0 he1 (intrinsicScalarIndicator μ e he0 he1 a) f := by
  apply IntrinsicRationalScalar.ext
  intro r
  rw [intrinsicScalarZeroExtend_restrict_cut,
    intrinsicScalarIndicator_mul_cut μ e he0 he1 cSup hcSup a f r]

variable {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) (d : C ≃o MeasureAlgebra ν)
  (hd0 : d ⊥ = MeasureAlgebra.ofSet ν ∅ MeasurableSet.empty)
  (hd1 : d ⊤ = MeasureAlgebra.ofSet ν univ MeasurableSet.univ)

/-- The ORIGINAL indicator is independent of the space and event representation. -/
theorem intrinsicScalarIndicator_independent (a : C) :
    intrinsicScalarIndicator μ e he0 he1 a = intrinsicScalarIndicator ν d hd0 hd1 a := by
  apply IntrinsicRationalScalar.ext
  intro r
  rw [intrinsicScalarIndicator_cut, intrinsicScalarIndicator_cut]

include cSup hcSup in
theorem intrinsicScalarSupport_independent (f : IntrinsicRationalScalar C ⊥ ⊤) :
    intrinsicScalarSupport μ e he0 he1 f = intrinsicScalarSupport ν d hd0 hd1 f := by
  unfold intrinsicScalarSupport
  apply congrArg (fun k : IntrinsicRationalScalar C ⊥ ⊤ => k.cut 0)
  unfold intrinsicScalarAbs intrinsicScalarUnary
  exact intrinsicBorelApply_independent μ ν e d he0 he1 hd0 hd1 cSup hcSup _ _ _

include cSup hcSup in
theorem intrinsicScalarDiv_independent (f g : IntrinsicRationalScalar C ⊥ ⊤) :
    intrinsicScalarDiv μ e he0 he1 f g = intrinsicScalarDiv ν d hd0 hd1 f g := by
  unfold intrinsicScalarDiv
  exact intrinsicBorelApply_independent μ ν e d he0 he1 hd0 hd1 cSup hcSup _ _ _

end

noncomputable section

variable {C : Type*} [BooleanAlgebra C]
  (cSup : (ℕ → C) → C) (hcSup : ∀ c, IsLUB (range c) (cSup c))
  (m : BooleanSigmaMeasureData C cSup)

local notation "μ" => booleanStoneMeasure cSup hcSup m
local notation "e" => booleanStoneEventOrderIso cSup hcSup m
local notation "he0" => booleanStoneEventOrderIso_bot cSup hcSup m
local notation "he1" => booleanStoneEventOrderIso_top cSup hcSup m

/-- Canonical applications construct ALL representation inputs from original mass. -/
abbrev booleanStoneScalarIndicator (a : C) := intrinsicScalarIndicator μ e he0 he1 a

abbrev booleanStoneScalarSupport (f : IntrinsicRationalScalar C ⊥ ⊤) :=
  intrinsicScalarSupport μ e he0 he1 f

abbrev booleanStoneScalarDiv (f g : IntrinsicRationalScalar C ⊥ ⊤) :=
  intrinsicScalarDiv μ e he0 he1 f g

theorem booleanStoneScalarZeroExtend_restrict_eq_indicator_mul
    (a : C) (f : IntrinsicRationalScalar C ⊥ ⊤) :
    intrinsicScalarZeroExtend a (intrinsicScalarRestrict a f) =
      intrinsicScalarMul μ e he0 he1 (booleanStoneScalarIndicator cSup hcSup m a) f :=
  intrinsicScalarZeroExtend_restrict_eq_indicator_mul μ e he0 he1 cSup hcSup a f

end
end ConditionalKernelsNondividing
