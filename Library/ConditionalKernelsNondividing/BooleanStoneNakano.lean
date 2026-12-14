import ConditionalKernelsNondividing.BooleanStoneNakanoExponent
import ConditionalKernelsNondividing.IntrinsicNakanoChangeRepresentation
import GurarijBanachLattice.Foundations.BanachLattice

/-! The PURE measure-algebra Nakano construction. Points, measure, event
representation, scalar representatives and bounded native exponent are ALL
constructed from intrinsic sigma-Boolean mass data. No representation,
finite measure, localizability or atomlessness assumption is supplied. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Set Nakano.Analysis Nakano.ContinuousLogic
open scoped ENNReal

noncomputable section

variable {C : Type*} [BooleanAlgebra C]
    (cSup : (ℕ → C) → C) (hcSup : ∀ c, IsLUB (range c) (cSup c))
    (m : BooleanSigmaMeasureData C cSup)

local notation "μ" => booleanStoneMeasure cSup hcSup m
local notation "e" => booleanStoneEventOrderIso cSup hcSup m
local notation "he0" => booleanStoneEventOrderIso_bot cSup hcSup m
local notation "he1" => booleanStoneEventOrderIso_top cSup hcSup m
local notation "hmass" => (fun a => Eq.symm (booleanStoneEventOrderIso_mass cSup hcSup m a))

/-- Intrinsic Borel variable power followed by the literal cut-distribution
integral. The representation used to construct it is INTERNAL. -/
def booleanStoneNakanoModular (f p : IntrinsicRationalScalar C ⊥ ⊤) : ℝ≥0∞ :=
  intrinsicNakanoModular μ e he0 he1 m.mass f p

/-- The source variable power as a PURE finite-variable Borel operation. -/
def booleanStoneVariablePower (f p : IntrinsicRationalScalar C ⊥ ⊤) :
    IntrinsicRationalScalar C ⊥ ⊤ :=
  booleanStoneBorelApply cSup hcSup m ![f, p] intrinsicVariablePowerGate
    continuous_intrinsicVariablePowerGate.measurable

/-- This is LITERALLY the source cut-distribution integral of that power. -/
theorem booleanStoneNakanoModular_eq_distribution (f p : IntrinsicRationalScalar C ⊥ ⊤) :
    booleanStoneNakanoModular cSup hcSup m f p =
      ∫⁻ t in Ioi (0 : ℝ), m.mass
        ((booleanStoneUnaryBorelEvaluation cSup hcSup m (booleanStoneVariablePower cSup hcSup m f p)).value
          (Ioi t) measurableSet_Ioi) := rfl

/-- The globally defined gate agrees with the ORIGINAL source power on
R times K, including zero vector values and the endpoint exponent one. -/
theorem intrinsicVariablePowerGate_eq_on_interval
    (K : WeightedDefect.ExponentInterval) (z : Fin 2 → ℝ) (hz : z 1 ∈ Icc K.lower K.upper) :
    intrinsicVariablePowerGate z = |z 0| ^ z 1 := by
  unfold intrinsicVariablePowerGate
  rw [max_eq_right (K.one_le_lower.trans hz.1)]

/-- Exactly the ORIGINAL intrinsic scalars of finite distribution modular. -/
abbrev BooleanStoneNakanoSpace (p : IntrinsicRationalScalar C ⊥ ⊤) :=
  IntrinsicNakanoSpace μ e he0 he1 m.mass p

/-- The literal positive-scale infimum, not a norm assumed from a model. -/
def booleanStoneNakanoLuxemburgGauge (f p : IntrinsicRationalScalar C ⊥ ⊤) : ℝ :=
  intrinsicLuxemburgGauge μ e he0 he1 m.mass f p

/-- Every OTHER event representation gives the SAME original modular,
including infinite values; the canonical construction required none. -/
theorem booleanStoneNakanoModular_independent
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) (d : C ≃o MeasureAlgebra ν)
    (hd0 : d ⊥ = MeasureAlgebra.ofSet ν ∅ MeasurableSet.empty)
    (hd1 : d ⊤ = MeasureAlgebra.ofSet ν univ MeasurableSet.univ)
    (f p : IntrinsicRationalScalar C ⊥ ⊤) :
    booleanStoneNakanoModular cSup hcSup m f p = intrinsicNakanoModular ν d hd0 hd1 m.mass f p :=
  intrinsicNakanoModular_independent μ ν e d he0 he1 hd0 hd1 m.mass cSup hcSup f p

theorem booleanStoneNakanoLuxemburgGauge_independent
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) (d : C ≃o MeasureAlgebra ν)
    (hd0 : d ⊥ = MeasureAlgebra.ofSet ν ∅ MeasurableSet.empty)
    (hd1 : d ⊤ = MeasureAlgebra.ofSet ν univ MeasurableSet.univ)
    (f p : IntrinsicRationalScalar C ⊥ ⊤) :
    booleanStoneNakanoLuxemburgGauge cSup hcSup m f p =
      intrinsicLuxemburgGauge ν d hd0 hd1 m.mass f p :=
  intrinsicLuxemburgGauge_independent μ ν e d he0 he1 hd0 hd1 m.mass cSup hcSup f p

variable (K : WeightedDefect.ExponentInterval) (p : IntrinsicRationalScalar C ⊥ ⊤)
    (hK : (booleanStoneUnaryBorelEvaluation cSup hcSup m p).value
      (Icc K.lower K.upper) measurableSet_Icc = ⊤)

local notation "P" => booleanStoneExponent cSup hcSup m K p
local notation "hP" => booleanStoneExponent_represents cSup hcSup m K p hK
local notation "S" => BooleanStoneNakanoSpace cSup hcSup m p

include hK

/-- Actual variable-power integral in the INTERNALLY constructed space,
for EVERY intrinsic scalar, including those with infinite modular. -/
theorem booleanStoneNakanoModular_eq_native (f : IntrinsicRationalScalar C ⊥ ⊤) :
    booleanStoneNakanoModular cSup hcSup m f p =
      (P).modular μ (booleanStoneScalarOrderIso cSup hcSup m f) :=
  intrinsicNakanoModular_eq μ e he0 he1 m.mass hmass p P hP f

/-- ONTO the actual native finite domain, using only intrinsic input
data and the intrinsic Boolean bound on p. No native exponent is supplied. -/
def booleanStoneNakanoSpaceEquiv : S ≃ (P).Space μ :=
  intrinsicNakanoSpaceEquiv μ e he0 he1 m.mass hmass p P hP

local notation "E" => booleanStoneNakanoSpaceEquiv cSup hcSup m K p hK

/-- The actual pure finite-domain lattice uses its ORIGINAL rational-cut
order and the actual intrinsic Borel sup/inf operations. -/
abbrev booleanStoneNakanoLattice : Lattice S :=
  intrinsicNakanoLattice μ e he0 he1 m.mass hmass p P hP

/-- Complete native realization of the PURE intrinsic Nakano space,
with the SAME finite vectors. All normed vector-space data is constructed. -/
def booleanStoneNakanoLinearIsometryEquiv :
    letI : NormedAddCommGroup S := (E).normedAddCommGroup
    letI : NormedSpace ℝ S := (E).normedSpace ℝ
    S ≃ₗᵢ[ℝ] (P).Space μ :=
  intrinsicNakanoLinearIsometryEquiv μ e he0 he1 m.mass hmass p P hP

/-- The constructed norm equals the ORIGINAL literal Luxemburg infimum. -/
theorem booleanStoneNakano_norm_eq (f : S) :
    letI : NormedAddCommGroup S := (E).normedAddCommGroup
    ‖f‖ = booleanStoneNakanoLuxemburgGauge cSup hcSup m f.1 p :=
  intrinsicNakano_norm_eq μ e he0 he1 m.mass hmass p P hP f

/-- Addition is the ORIGINAL intrinsic Borel addition on finite scalars. -/
theorem booleanStoneNakano_add_eq (f g : S) :
    letI : NormedAddCommGroup S := (E).normedAddCommGroup
    f + g = intrinsicNakanoAdd μ e he0 he1 m.mass hmass p P hP f g :=
  intrinsicNakano_add_eq μ e he0 he1 m.mass hmass p P hP f g

theorem booleanStoneNakano_smul_eq (a : ℝ) (f : S) :
    letI : NormedAddCommGroup S := (E).normedAddCommGroup
    letI : NormedSpace ℝ S := (E).normedSpace ℝ
    a • f = intrinsicNakanoSmul μ e he0 he1 m.mass hmass p P hP a f :=
  intrinsicNakano_smul_eq μ e he0 he1 m.mass hmass p P hP a f

/-- Banach completeness is DERIVED, with no representation or
completeness hypothesis on the original Boolean measure algebra. -/
theorem booleanStoneNakano_completeSpace :
    letI : NormedAddCommGroup S := (E).normedAddCommGroup
    CompleteSpace S :=
  intrinsicNakano_completeSpace μ e he0 he1 m.mass hmass p P hP

theorem booleanStoneNakano_isOrderedAddMonoid :
    letI : NormedAddCommGroup S := (E).normedAddCommGroup
    IsOrderedAddMonoid S :=
  intrinsicNakano_isOrderedAddMonoid μ e he0 he1 m.mass hmass p P hP

theorem booleanStoneNakano_isOrderedModule :
    letI : NormedAddCommGroup S := (E).normedAddCommGroup
    letI : NormedSpace ℝ S := (E).normedSpace ℝ
    IsOrderedModule ℝ S :=
  intrinsicNakano_isOrderedModule μ e he0 he1 m.mass hmass p P hP

/-- The pure construction is a real Banach lattice for the ORIGINAL
intrinsic order, with a solid literal Luxemburg norm. -/
theorem booleanStoneNakano_hasSolidNorm :
    letI : NormedAddCommGroup S := (E).normedAddCommGroup
    letI : Lattice S := booleanStoneNakanoLattice cSup hcSup m K p hK
    HasSolidNorm S :=
  intrinsicNakano_hasSolidNorm μ e he0 he1 m.mass hmass p P hP

/-- All real Banach-lattice structure data on the ORIGINAL finite-domain
carrier is constructed from pure intrinsic measure-algebra input. -/
abbrev booleanStoneNakanoRealBanachLattice :
    letI : NormedAddCommGroup S := (E).normedAddCommGroup
    letI : NormedSpace ℝ S := (E).normedSpace ℝ
    letI : Lattice S := booleanStoneNakanoLattice cSup hcSup m K p hK
    GurarijBanachLattice.RealBanachLattice S := by
  letI : NormedAddCommGroup S := (E).normedAddCommGroup
  letI : NormedSpace ℝ S := (E).normedSpace ℝ
  letI : Lattice S := booleanStoneNakanoLattice cSup hcSup m K p hK
  exact
    { toCompleteSpace := booleanStoneNakano_completeSpace cSup hcSup m K p hK
      toIsOrderedAddMonoid := booleanStoneNakano_isOrderedAddMonoid cSup hcSup m K p hK
      toIsOrderedModule := booleanStoneNakano_isOrderedModule cSup hcSup m K p hK
      toHasSolidNorm := booleanStoneNakano_hasSolidNorm cSup hcSup m K p hK }

theorem booleanStoneNakanoLinearIsometryEquiv_map_sup (f g : S) :
    letI : NormedAddCommGroup S := (E).normedAddCommGroup
    letI : NormedSpace ℝ S := (E).normedSpace ℝ
    letI : Lattice S := booleanStoneNakanoLattice cSup hcSup m K p hK
    booleanStoneNakanoLinearIsometryEquiv cSup hcSup m K p hK (f ⊔ g) =
      booleanStoneNakanoLinearIsometryEquiv cSup hcSup m K p hK f ⊔
        booleanStoneNakanoLinearIsometryEquiv cSup hcSup m K p hK g :=
  intrinsicNakanoLinearIsometryEquiv_map_sup μ e he0 he1 m.mass hmass p P hP f g

end

end ConditionalKernelsNondividing
