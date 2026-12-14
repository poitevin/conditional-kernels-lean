import ConditionalKernelsNondividing.IntrinsicNakanoBanach

/-! The intrinsic modular, LITERAL Luxemburg gauge and finite-vector
carrier are independent of DIFFERENT event representations. The carrier
identification fixes every original intrinsic scalar cut literally. -/

namespace ConditionalKernelsNondividing

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {Ω Y C : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [BooleanAlgebra C]
  (μ : Measure Ω) (ν : Measure Y)
  (e : C ≃o MeasureAlgebra μ) (d : C ≃o MeasureAlgebra ν)
  (he0 : e ⊥ = MeasureAlgebra.ofSet μ ∅ MeasurableSet.empty)
  (he1 : e ⊤ = MeasureAlgebra.ofSet μ univ MeasurableSet.univ)
  (hd0 : d ⊥ = MeasureAlgebra.ofSet ν ∅ MeasurableSet.empty)
  (hd1 : d ⊤ = MeasureAlgebra.ofSet ν univ MeasurableSet.univ)
  (mass : C → ℝ≥0∞) (omegaSup : (ℕ → C) → C)
  (hSup : ∀ c, IsLUB (range c) (omegaSup c))

include omegaSup hSup

/-- The actual Borel-variable-power, cut-distribution modular is
independent of the representation even BEFORE choosing native exponents. -/
theorem intrinsicNakanoModular_independent (f p : IntrinsicRationalScalar C ⊥ ⊤) :
    intrinsicNakanoModular μ e he0 he1 mass f p = intrinsicNakanoModular ν d hd0 hd1 mass f p := by
  have hB := intrinsicBorelApply_independent μ ν e d he0 he1 hd0 hd1 omegaSup hSup
    ![f, p] intrinsicVariablePowerGate continuous_intrinsicVariablePowerGate.measurable
  apply congrArg (intrinsicPositiveIntegral mass)
  exact (intrinsicRealScalar_independent μ e he0 he1 ν d hd0 hd1 _).trans
    (congrArg (intrinsicRealScalar ν d hd0 hd1) hB)

theorem intrinsicScalarSmul_independent (c : ℝ) (f : IntrinsicRationalScalar C ⊥ ⊤) :
    intrinsicScalarSmul μ e he0 he1 c f = intrinsicScalarSmul ν d hd0 hd1 c f := by
  unfold intrinsicScalarSmul intrinsicScalarUnary
  exact intrinsicBorelApply_independent μ ν e d he0 he1 hd0 hd1 omegaSup hSup _ _ _

/-- Equality of the literal intrinsic scale sets in DIFFERENT event
representations, without a supplied scalar/norm comparison map. -/
theorem intrinsicAdmissibleScales_independent (f p : IntrinsicRationalScalar C ⊥ ⊤) :
    intrinsicAdmissibleScales μ e he0 he1 mass f p =
      intrinsicAdmissibleScales ν d hd0 hd1 mass f p := by
  ext c
  have hmod := intrinsicNakanoModular_independent μ ν e d he0 he1 hd0 hd1 mass omegaSup hSup
    (intrinsicScalarSmul μ e he0 he1 c⁻¹ f) p
  rw [intrinsicScalarSmul_independent μ ν e d he0 he1 hd0 hd1 omegaSup hSup] at hmod
  change (0 < c ∧ _ ≤ 1) ↔ (0 < c ∧ _ ≤ 1)
  rw [intrinsicScalarSmul_independent μ ν e d he0 he1 hd0 hd1 omegaSup hSup]
  rw [hmod]

theorem intrinsicLuxemburgGauge_independent (f p : IntrinsicRationalScalar C ⊥ ⊤) :
    intrinsicLuxemburgGauge μ e he0 he1 mass f p =
      intrinsicLuxemburgGauge ν d hd0 hd1 mass f p :=
  congrArg sInf (intrinsicAdmissibleScales_independent μ ν e d he0 he1 hd0 hd1 mass omegaSup hSup f p)

/-- The finite-domain identification fixes the ORIGINAL intrinsic
scalar itself. It does not choose a new scalar realization or code. -/
def intrinsicNakanoChangeRepresentation (p : IntrinsicRationalScalar C ⊥ ⊤) :
    IntrinsicNakanoSpace μ e he0 he1 mass p ≃ IntrinsicNakanoSpace ν d hd0 hd1 mass p where
  toFun f := ⟨f.1, by
    rw [← intrinsicNakanoModular_independent μ ν e d he0 he1 hd0 hd1 mass omegaSup hSup]
    exact f.2⟩
  invFun f := ⟨f.1, by
    rw [intrinsicNakanoModular_independent μ ν e d he0 he1 hd0 hd1 mass omegaSup hSup]
    exact f.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

@[simp] theorem intrinsicNakanoChangeRepresentation_val
    (p : IntrinsicRationalScalar C ⊥ ⊤) (f : IntrinsicNakanoSpace μ e he0 he1 mass p) :
    (intrinsicNakanoChangeRepresentation μ ν e d he0 he1 hd0 hd1 mass omegaSup hSup p f).1 = f.1 := rfl

/-- Its order is the SAME original intrinsic rational-cut order. -/
def intrinsicNakanoChangeOrderIso (p : IntrinsicRationalScalar C ⊥ ⊤) :
    IntrinsicNakanoSpace μ e he0 he1 mass p ≃o IntrinsicNakanoSpace ν d hd0 hd1 mass p where
  toEquiv := intrinsicNakanoChangeRepresentation μ ν e d he0 he1 hd0 hd1 mass omegaSup hSup p
  map_rel_iff' := Iff.rfl

variable (hmass : ∀ c, mass c = MeasureAlgebra.mass μ (e c))
  (hdmass : ∀ c, mass c = MeasureAlgebra.mass ν (d c))
  (p : IntrinsicRationalScalar C ⊥ ⊤)
  (P : Nakano.Analysis.Exponent Ω) (Q : Nakano.Analysis.Exponent Y)
  (hP : (intrinsicScalarRepresentation μ e he0 he1 p : Ω → ℝ) =ᵐ[μ] P)
  (hQ : (intrinsicScalarRepresentation ν d hd0 hd1 p : Y → ℝ) =ᵐ[ν] Q)

local notation "S" => IntrinsicNakanoSpace μ e he0 he1 mass p
local notation "T" => IntrinsicNakanoSpace ν d hd0 hd1 mass p
local notation "E" => intrinsicNakanoSpaceEquiv μ e he0 he1 mass hmass p P hP
local notation "D" => intrinsicNakanoSpaceEquiv ν d hd0 hd1 mass hdmass p Q hQ

/-- The SAME intrinsic vectors form a canonical LINEAR ISOMETRY
between the source structures arising from DIFFERENT representations. -/
def intrinsicNakanoChangeLinearIsometryEquiv :
    letI : NormedAddCommGroup S := (E).normedAddCommGroup
    letI : NormedSpace ℝ S := (E).normedSpace ℝ
    letI : NormedAddCommGroup T := (D).normedAddCommGroup
    letI : NormedSpace ℝ T := (D).normedSpace ℝ
    S ≃ₗᵢ[ℝ] T := by
  letI : NormedAddCommGroup S := (E).normedAddCommGroup
  letI : NormedSpace ℝ S := (E).normedSpace ℝ
  letI : NormedAddCommGroup T := (D).normedAddCommGroup
  letI : NormedSpace ℝ T := (D).normedSpace ℝ
  refine
    { toEquiv := intrinsicNakanoChangeRepresentation μ ν e d he0 he1 hd0 hd1 mass omegaSup hSup p
      map_add' := ?_
      map_smul' := ?_
      norm_map' := ?_ }
  · intro f g
    rw [intrinsicNakano_add_eq μ e he0 he1 mass hmass p P hP,
      intrinsicNakano_add_eq ν d hd0 hd1 mass hdmass p Q hQ]
    apply Subtype.ext
    change intrinsicScalarAdd μ e he0 he1 f.1 g.1 = intrinsicScalarAdd ν d hd0 hd1 f.1 g.1
    unfold intrinsicScalarAdd intrinsicScalarBinary
    exact intrinsicBorelApply_independent μ ν e d he0 he1 hd0 hd1 omegaSup hSup _ _ _
  · intro c f
    simp only [RingHom.id_apply]
    rw [intrinsicNakano_smul_eq μ e he0 he1 mass hmass p P hP,
      intrinsicNakano_smul_eq ν d hd0 hd1 mass hdmass p Q hQ]
    apply Subtype.ext
    exact intrinsicScalarSmul_independent μ ν e d he0 he1 hd0 hd1 omegaSup hSup c f.1
  · intro f
    rw [intrinsicNakano_norm_eq ν d hd0 hd1 mass hdmass p Q hQ,
      intrinsicNakano_norm_eq μ e he0 he1 mass hmass p P hP]
    exact (intrinsicLuxemburgGauge_independent μ ν e d he0 he1 hd0 hd1 mass omegaSup hSup f.1 p).symm

/-- Native Nakano realizations of the SAME intrinsic measure algebra
and exponent are canonically linearly isometric, on arbitrary measures. -/
def nativeNakanoRepresentationLinearIsometryEquiv : P.Space μ ≃ₗᵢ[ℝ] Q.Space ν := by
  letI : NormedAddCommGroup S := (E).normedAddCommGroup
  letI : NormedSpace ℝ S := (E).normedSpace ℝ
  letI : NormedAddCommGroup T := (D).normedAddCommGroup
  letI : NormedSpace ℝ T := (D).normedSpace ℝ
  exact (intrinsicNakanoLinearIsometryEquiv μ e he0 he1 mass hmass p P hP).symm.trans
    ((intrinsicNakanoChangeLinearIsometryEquiv μ ν e d he0 he1 hd0 hd1 mass omegaSup hSup
      hmass hdmass p P Q hP hQ).trans
        (intrinsicNakanoLinearIsometryEquiv ν d hd0 hd1 mass hdmass p Q hQ))

/-- The SAME canonical identification is an order isomorphism, so the
representation independence concerns the full linear LATTICE isometry. -/
def nativeNakanoRepresentationOrderIso : P.Space μ ≃o Q.Space ν :=
  (intrinsicNakanoOrderIso μ e he0 he1 mass hmass p P hP).symm.trans
    ((intrinsicNakanoChangeOrderIso μ ν e d he0 he1 hd0 hd1 mass omegaSup hSup p).trans
      (intrinsicNakanoOrderIso ν d hd0 hd1 mass hdmass p Q hQ))

theorem nativeNakanoRepresentation_map_sup (F G : P.Space μ) :
    nativeNakanoRepresentationLinearIsometryEquiv μ ν e d he0 he1 hd0 hd1 mass omegaSup hSup
        hmass hdmass p P Q hP hQ (F ⊔ G) =
      nativeNakanoRepresentationLinearIsometryEquiv μ ν e d he0 he1 hd0 hd1 mass omegaSup hSup
          hmass hdmass p P Q hP hQ F ⊔
        nativeNakanoRepresentationLinearIsometryEquiv μ ν e d he0 he1 hd0 hd1 mass omegaSup hSup
          hmass hdmass p P Q hP hQ G :=
  map_sup (nativeNakanoRepresentationOrderIso μ ν e d he0 he1 hd0 hd1 mass omegaSup hSup
    hmass hdmass p P Q hP hQ) F G

theorem nativeNakanoRepresentation_map_inf (F G : P.Space μ) :
    nativeNakanoRepresentationLinearIsometryEquiv μ ν e d he0 he1 hd0 hd1 mass omegaSup hSup
        hmass hdmass p P Q hP hQ (F ⊓ G) =
      nativeNakanoRepresentationLinearIsometryEquiv μ ν e d he0 he1 hd0 hd1 mass omegaSup hSup
          hmass hdmass p P Q hP hQ F ⊓
        nativeNakanoRepresentationLinearIsometryEquiv μ ν e d he0 he1 hd0 hd1 mass omegaSup hSup
          hmass hdmass p P Q hP hQ G :=
  map_inf (nativeNakanoRepresentationOrderIso μ ν e d he0 he1 hd0 hd1 mass omegaSup hSup
    hmass hdmass p P Q hP hQ) F G

end
end ConditionalKernelsNondividing
