import ConditionalKernelsNondividing.IntrinsicNakanoBanach
import ConditionalKernelsNondividing.ConstantExponentLp
import ConditionalKernelsNondividing.BooleanStoneScalarCalculus

/-! The ORIGINAL intrinsic constant-exponent finite cut-scalar carrier
is the usual classical Lp lattice. Native exponent and AE correspondence
are derived; the canonical application constructs the representation. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Set Nakano.Analysis
open scoped ENNReal

noncomputable section

variable {Ω C : Type*} [MeasurableSpace Ω] [BooleanAlgebra C]
  (μ : Measure Ω) (e : C ≃o MeasureAlgebra μ)
  (he0 : e ⊥ = MeasureAlgebra.ofSet μ ∅ MeasurableSet.empty)
  (he1 : e ⊤ = MeasureAlgebra.ofSet μ univ MeasurableSet.univ)
  (mass : C → ℝ≥0∞) (hmass : ∀ a, mass a = MeasureAlgebra.mass μ (e a))

theorem intrinsicScalarConst_represents_constantExponent (t : ℝ) (ht : 1 ≤ t) :
    (intrinsicScalarRepresentation μ e he0 he1 (intrinsicScalarConst μ e he0 he1 t) : Ω → ℝ)
      =ᵐ[μ] constantNakanoExponent Ω t ht := by
  rw [intrinsicScalarConst_rep]
  exact AEEqFun.coeFn_const (α := Ω) (μ := μ) t

abbrev intrinsicConstantNakanoSpace (t : ℝ) :=
  IntrinsicNakanoSpace μ e he0 he1 mass (intrinsicScalarConst μ e he0 he1 t)

include hmass

def intrinsicConstantNakanoEquiv (t : ℝ) (ht : 1 ≤ t) :
    intrinsicConstantNakanoSpace μ e he0 he1 mass t ≃ (constantNakanoExponent Ω t ht).Space μ :=
  intrinsicNakanoSpaceEquiv μ e he0 he1 mass hmass (intrinsicScalarConst μ e he0 he1 t)
    (constantNakanoExponent Ω t ht) (intrinsicScalarConst_represents_constantExponent μ e he0 he1 t ht)

local notation "S" => intrinsicConstantNakanoSpace μ e he0 he1 mass
local notation "E" => intrinsicConstantNakanoEquiv μ e he0 he1 mass hmass

def intrinsicConstantExponentLpEquiv (t : ℝ) (ht : 1 ≤ t) :
    letI : NormedAddCommGroup (S t) := (E t ht).normedAddCommGroup
    letI : NormedSpace ℝ (S t) := (E t ht).normedSpace ℝ
    letI : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal t) := ⟨by simpa using ENNReal.ofReal_le_ofReal ht⟩
    S t ≃ₗᵢ[ℝ] Lp ℝ (ENNReal.ofReal t) μ := by
  letI : NormedAddCommGroup (S t) := (E t ht).normedAddCommGroup
  letI : NormedSpace ℝ (S t) := (E t ht).normedSpace ℝ
  letI : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal t) := ⟨by simpa using ENNReal.ofReal_le_ofReal ht⟩
  let J : S t ≃ₗᵢ[ℝ] (constantNakanoExponent Ω t ht).Space μ :=
    { (E t ht).linearEquiv ℝ with norm_map' := fun _ => rfl }
  exact J.trans (constantExponentLpEquiv t ht)

def intrinsicConstantExponentLpOrderIso (t : ℝ) (ht : 1 ≤ t) :
    S t ≃o Lp ℝ (ENNReal.ofReal t) μ :=
  (intrinsicNakanoOrderIso μ e he0 he1 mass hmass (intrinsicScalarConst μ e he0 he1 t)
    (constantNakanoExponent Ω t ht) (intrinsicScalarConst_represents_constantExponent μ e he0 he1 t ht)).trans
      (constantExponentLpOrderIso t ht)

theorem intrinsicConstantExponentLpEquiv_val (t : ℝ) (ht : 1 ≤ t) (f : S t) :
    (intrinsicConstantExponentLpEquiv μ e he0 he1 mass hmass t ht f).1 =
      intrinsicScalarRepresentation μ e he0 he1 f.1 := rfl

theorem intrinsicConstantExponentLpOrderIso_apply (t : ℝ) (ht : 1 ≤ t) (f : S t) :
    intrinsicConstantExponentLpOrderIso μ e he0 he1 mass hmass t ht f =
      intrinsicConstantExponentLpEquiv μ e he0 he1 mass hmass t ht f := rfl

theorem intrinsicConstantExponentLp_norm_eq (t : ℝ) (ht : 1 ≤ t) (f : S t) :
    letI : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal t) := ⟨by simpa using ENNReal.ofReal_le_ofReal ht⟩
    ‖intrinsicConstantExponentLpEquiv μ e he0 he1 mass hmass t ht f‖ =
      intrinsicLuxemburgGauge μ e he0 he1 mass f.1 (intrinsicScalarConst μ e he0 he1 t) := by
  letI : NormedAddCommGroup (S t) := (E t ht).normedAddCommGroup
  letI : NormedSpace ℝ (S t) := (E t ht).normedSpace ℝ
  letI : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal t) := ⟨by simpa using ENNReal.ofReal_le_ofReal ht⟩
  rw [(intrinsicConstantExponentLpEquiv μ e he0 he1 mass hmass t ht).norm_map]
  exact intrinsicNakano_norm_eq μ e he0 he1 mass hmass (intrinsicScalarConst μ e he0 he1 t)
    (constantNakanoExponent Ω t ht) (intrinsicScalarConst_represents_constantExponent μ e he0 he1 t ht) f

end

noncomputable section

variable {C : Type*} [BooleanAlgebra C]
  (cSup : (ℕ → C) → C) (hcSup : ∀ a, IsLUB (range a) (cSup a))
  (m : BooleanSigmaMeasureData C cSup)

/-- The actual representation/exponent correspondence is CONSTRUCTED
from ORIGINAL Boolean mass, rather than supplied by the caller. -/
abbrev booleanStoneConstantExponentLpEquiv (t : ℝ) (ht : 1 ≤ t) :=
  intrinsicConstantExponentLpEquiv (booleanStoneMeasure cSup hcSup m)
    (booleanStoneEventOrderIso cSup hcSup m) (booleanStoneEventOrderIso_bot cSup hcSup m)
    (booleanStoneEventOrderIso_top cSup hcSup m) m.mass
    (fun a => (booleanStoneEventOrderIso_mass cSup hcSup m a).symm) t ht

abbrev booleanStoneConstantExponentLpOrderIso (t : ℝ) (ht : 1 ≤ t) :=
  intrinsicConstantExponentLpOrderIso (booleanStoneMeasure cSup hcSup m)
    (booleanStoneEventOrderIso cSup hcSup m) (booleanStoneEventOrderIso_bot cSup hcSup m)
    (booleanStoneEventOrderIso_top cSup hcSup m) m.mass
    (fun a => (booleanStoneEventOrderIso_mass cSup hcSup m a).symm) t ht

end
end ConditionalKernelsNondividing
