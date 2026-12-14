import ConditionalKernelsNondividing.IntrinsicConstantLp

/-! ORIGINAL distribution-defined L1 and signed integrals on arbitrary
measure algebras, including infinite total mass. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Set Nakano.Analysis
open scoped ENNReal

noncomputable section

variable {Ω C : Type*} [MeasurableSpace Ω] [BooleanAlgebra C]
  (μ : Measure Ω) (e : C ≃o MeasureAlgebra μ)
  (he0 : e ⊥ = MeasureAlgebra.ofSet μ ∅ MeasurableSet.empty)
  (he1 : e ⊤ = MeasureAlgebra.ofSet μ univ MeasurableSet.univ)
  (mass : C → ℝ≥0∞)

local notation "R" => intrinsicScalarRepresentation μ e he0 he1

abbrev intrinsicScalarPositiveIntegral (f : IntrinsicRationalScalar C ⊥ ⊤) : ℝ≥0∞ :=
  intrinsicPositiveIntegral mass (intrinsicRealScalar μ e he0 he1 f)

/-- The manuscript's L1 predicate, using the LITERAL original distribution of abs f. -/
def IntrinsicScalarIntegrable (f : IntrinsicRationalScalar C ⊥ ⊤) : Prop :=
  intrinsicScalarPositiveIntegral μ e he0 he1 mass (intrinsicScalarAbs μ e he0 he1 f) < ∞

def IntrinsicScalarL1 := {f : IntrinsicRationalScalar C ⊥ ⊤ // IntrinsicScalarIntegrable μ e he0 he1 mass f}

/-- Difference of the ORIGINAL positive and negative distribution integrals. -/
def intrinsicScalarIntegral (f : IntrinsicRationalScalar C ⊥ ⊤) : ℝ :=
  (intrinsicScalarPositiveIntegral μ e he0 he1 mass f).toReal -
    (intrinsicScalarPositiveIntegral μ e he0 he1 mass (intrinsicScalarNeg μ e he0 he1 f)).toReal

def intrinsicScalarL1Integral (f : IntrinsicScalarL1 μ e he0 he1 mass) : ℝ :=
  intrinsicScalarIntegral μ e he0 he1 mass f.1

variable (hmass : ∀ a, mass a = MeasureAlgebra.mass μ (e a))

include hmass

theorem intrinsicScalarPositiveIntegral_eq (f : IntrinsicRationalScalar C ⊥ ⊤) :
    intrinsicScalarPositiveIntegral μ e he0 he1 mass f =
      ∫⁻ ω, ENNReal.ofReal (R f ω) ∂μ :=
  intrinsicPositiveIntegral_eq_lintegral μ e he0 he1 mass hmass f

theorem intrinsicScalarPositiveIntegral_abs_eq (f : IntrinsicRationalScalar C ⊥ ⊤) :
    intrinsicScalarPositiveIntegral μ e he0 he1 mass (intrinsicScalarAbs μ e he0 he1 f) =
      ∫⁻ ω, ENNReal.ofReal |R f ω| ∂μ := by
  rw [intrinsicScalarPositiveIntegral, intrinsicPositiveIntegral_eq_lintegral μ e he0 he1 mass hmass]
  apply lintegral_congr_ae
  have h : (R (intrinsicScalarAbs μ e he0 he1 f) : Ω → ℝ) =ᵐ[μ] fun ω => |R f ω| := by
    rw [intrinsicScalarAbs_rep]
    exact AEEqFun.coeFn_abs _
  exact h.mono fun _ hω => congrArg ENNReal.ofReal hω

theorem intrinsicScalarPositiveIntegral_neg_eq (f : IntrinsicRationalScalar C ⊥ ⊤) :
    intrinsicScalarPositiveIntegral μ e he0 he1 mass (intrinsicScalarNeg μ e he0 he1 f) =
      ∫⁻ ω, ENNReal.ofReal (-R f ω) ∂μ := by
  rw [intrinsicScalarPositiveIntegral, intrinsicPositiveIntegral_eq_lintegral μ e he0 he1 mass hmass]
  apply lintegral_congr_ae
  have h : (R (intrinsicScalarNeg μ e he0 he1 f) : Ω → ℝ) =ᵐ[μ] fun ω => -R f ω := by
    rw [intrinsicScalarNeg_rep]
    exact AEEqFun.coeFn_neg _
  exact h.mono fun _ hω => congrArg ENNReal.ofReal hω

/-- ALL original integrable scalars, with no finite measure or completeness assumption. -/
theorem intrinsicScalarIntegrable_iff (f : IntrinsicRationalScalar C ⊥ ⊤) :
    IntrinsicScalarIntegrable μ e he0 he1 mass f ↔ Integrable (R f : Ω → ℝ) μ := by
  rw [IntrinsicScalarIntegrable, intrinsicScalarPositiveIntegral_abs_eq μ e he0 he1 mass hmass]
  constructor
  · intro h
    exact ⟨(R f).aestronglyMeasurable,
      (hasFiniteIntegral_iff_norm (R f : Ω → ℝ)).mpr (by simpa only [Real.norm_eq_abs] using h)⟩
  · intro h
    simpa only [Real.norm_eq_abs] using (hasFiniteIntegral_iff_norm (R f : Ω → ℝ)).mp h.2

theorem intrinsicScalarIntegrable_parts_lt_top (f : IntrinsicRationalScalar C ⊥ ⊤)
    (hf : IntrinsicScalarIntegrable μ e he0 he1 mass f) :
    intrinsicScalarPositiveIntegral μ e he0 he1 mass f < ∞ ∧
      intrinsicScalarPositiveIntegral μ e he0 he1 mass (intrinsicScalarNeg μ e he0 he1 f) < ∞ := by
  have ha : (∫⁻ ω, ENNReal.ofReal |R f ω| ∂μ) < ∞ := by
    rwa [← intrinsicScalarPositiveIntegral_abs_eq μ e he0 he1 mass hmass]
  constructor
  · rw [intrinsicScalarPositiveIntegral_eq μ e he0 he1 mass hmass]
    exact (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (le_abs_self (R f ω))).trans_lt ha
  · rw [intrinsicScalarPositiveIntegral_neg_eq μ e he0 he1 mass hmass]
    exact (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (neg_le_abs (R f ω))).trans_lt ha

theorem intrinsicScalarIntegral_eq_integral (f : IntrinsicRationalScalar C ⊥ ⊤)
    (hf : IntrinsicScalarIntegrable μ e he0 he1 mass f) :
    intrinsicScalarIntegral μ e he0 he1 mass f = ∫ ω, R f ω ∂μ := by
  rw [intrinsicScalarIntegral,
    intrinsicScalarPositiveIntegral_eq μ e he0 he1 mass hmass f,
    intrinsicScalarPositiveIntegral_neg_eq μ e he0 he1 mass hmass]
  exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part
    ((intrinsicScalarIntegrable_iff μ e he0 he1 mass hmass f).mp hf)).symm

theorem intrinsicScalarL1Integral_eq_integral (f : IntrinsicScalarL1 μ e he0 he1 mass) :
    intrinsicScalarL1Integral μ e he0 he1 mass f = ∫ ω, R f.1 ω ∂μ :=
  intrinsicScalarIntegral_eq_integral μ e he0 he1 mass hmass f.1 f.2

/-- The ORIGINAL constant-one modular domain is EXACTLY the original L1 domain. -/
theorem intrinsicModular_one_lt_top_iff_scalarIntegrable (f : IntrinsicRationalScalar C ⊥ ⊤) :
    intrinsicNakanoModular μ e he0 he1 mass f (intrinsicScalarConst μ e he0 he1 1) < ∞ ↔
      IntrinsicScalarIntegrable μ e he0 he1 mass f := by
  rw [intrinsicScalarIntegrable_iff μ e he0 he1 mass hmass,
    intrinsicNakanoModular_lt_top_iff μ e he0 he1 mass hmass
      (intrinsicScalarConst μ e he0 he1 1) (constantNakanoExponent Ω 1 le_rfl)
      (intrinsicScalarConst_represents_constantExponent μ e he0 he1 1 le_rfl)]
  change (constantNakanoExponent Ω 1 le_rfl).MemFinite μ (R f) ↔ _
  rw [memFinite_constant_iff_memLp 1 le_rfl, ENNReal.ofReal_one, memLp_one_iff_integrable]

def intrinsicScalarL1ConstantNakanoEquiv :
    IntrinsicScalarL1 μ e he0 he1 mass ≃ intrinsicConstantNakanoSpace μ e he0 he1 mass 1 where
  toFun f := ⟨f.1, (intrinsicModular_one_lt_top_iff_scalarIntegrable μ e he0 he1 mass hmass f.1).mpr f.2⟩
  invFun f := ⟨f.1, (intrinsicModular_one_lt_top_iff_scalarIntegrable μ e he0 he1 mass hmass f.1).mp f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit hmass

variable {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) (d : C ≃o MeasureAlgebra ν)
  (hd0 : d ⊥ = MeasureAlgebra.ofSet ν ∅ MeasurableSet.empty)
  (hd1 : d ⊤ = MeasureAlgebra.ofSet ν univ MeasurableSet.univ)

theorem intrinsicScalarPositiveIntegral_independent (f : IntrinsicRationalScalar C ⊥ ⊤) :
    intrinsicScalarPositiveIntegral μ e he0 he1 mass f =
      intrinsicScalarPositiveIntegral ν d hd0 hd1 mass f :=
  congrArg (intrinsicPositiveIntegral mass)
    (intrinsicRealScalar_independent μ e he0 he1 ν d hd0 hd1 f)

variable (cSup : (ℕ → C) → C) (hcSup : ∀ c, IsLUB (range c) (cSup c))

include cSup hcSup in
theorem intrinsicScalarIntegrable_independent (f : IntrinsicRationalScalar C ⊥ ⊤) :
    IntrinsicScalarIntegrable μ e he0 he1 mass f ↔ IntrinsicScalarIntegrable ν d hd0 hd1 mass f := by
  have ha : intrinsicScalarAbs μ e he0 he1 f = intrinsicScalarAbs ν d hd0 hd1 f := by
    unfold intrinsicScalarAbs intrinsicScalarUnary
    exact intrinsicBorelApply_independent μ ν e d he0 he1 hd0 hd1 cSup hcSup _ _ _
  unfold IntrinsicScalarIntegrable
  rw [ha, intrinsicScalarPositiveIntegral_independent μ e he0 he1 mass ν d hd0 hd1]

include cSup hcSup in
theorem intrinsicScalarIntegral_independent (f : IntrinsicRationalScalar C ⊥ ⊤) :
    intrinsicScalarIntegral μ e he0 he1 mass f = intrinsicScalarIntegral ν d hd0 hd1 mass f := by
  have hn : intrinsicScalarNeg μ e he0 he1 f = intrinsicScalarNeg ν d hd0 hd1 f := by
    unfold intrinsicScalarNeg intrinsicScalarUnary
    exact intrinsicBorelApply_independent μ ν e d he0 he1 hd0 hd1 cSup hcSup _ _ _
  unfold intrinsicScalarIntegral
  rw [hn, intrinsicScalarPositiveIntegral_independent μ e he0 he1 mass ν d hd0 hd1 f,
    intrinsicScalarPositiveIntegral_independent μ e he0 he1 mass ν d hd0 hd1]

end

noncomputable section

variable {C : Type*} [BooleanAlgebra C]
  (cSup : (ℕ → C) → C) (hcSup : ∀ c, IsLUB (range c) (cSup c))
  (m : BooleanSigmaMeasureData C cSup)

local notation "μ" => booleanStoneMeasure cSup hcSup m
local notation "e" => booleanStoneEventOrderIso cSup hcSup m
local notation "he0" => booleanStoneEventOrderIso_bot cSup hcSup m
local notation "he1" => booleanStoneEventOrderIso_top cSup hcSup m

abbrev booleanStoneScalarPositiveIntegral (f : IntrinsicRationalScalar C ⊥ ⊤) :=
  intrinsicScalarPositiveIntegral μ e he0 he1 m.mass f

abbrev booleanStoneScalarIntegrable (f : IntrinsicRationalScalar C ⊥ ⊤) :=
  IntrinsicScalarIntegrable μ e he0 he1 m.mass f

abbrev booleanStoneScalarIntegral (f : IntrinsicRationalScalar C ⊥ ⊤) :=
  intrinsicScalarIntegral μ e he0 he1 m.mass f

abbrev booleanStoneScalarL1 := IntrinsicScalarL1 μ e he0 he1 m.mass

/-- The canonical application CONSTRUCTS the space, measure, representations
and mass compatibility from ORIGINAL Boolean sigma mass. -/
theorem booleanStoneScalarIntegral_eq_integral (f : IntrinsicRationalScalar C ⊥ ⊤)
    (hf : booleanStoneScalarIntegrable cSup hcSup m f) :
    booleanStoneScalarIntegral cSup hcSup m f =
      ∫ ω, booleanStoneScalarOrderIso cSup hcSup m f ω ∂μ :=
  intrinsicScalarIntegral_eq_integral μ e he0 he1 m.mass
    (fun a => (booleanStoneEventOrderIso_mass cSup hcSup m a).symm) f hf

end
end ConditionalKernelsNondividing
