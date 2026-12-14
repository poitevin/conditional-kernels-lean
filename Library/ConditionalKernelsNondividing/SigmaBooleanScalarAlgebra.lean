import ConditionalKernelsNondividing.SigmaBooleanScalarMeasure
import ConditionalKernelsNondividing.IntrinsicScalarFAlgebra
import Mathlib.Algebra.Order.Module.Defs

/-! Actual ordered real f-algebras on the ORIGINAL rational and full-real
cut carriers of ANY Boolean sigma algebra. Only countable Boolean LUBs
are inputs; the auxiliary mass and representation are constructed. -/

namespace ConditionalKernelsNondividing

open MeasureTheory

noncomputable section

variable {C : Type*} [BooleanAlgebra C]
  (cSup : (ℕ → C) → C) (hcSup : ∀ f, IsLUB (Set.range f) (cSup f))

local notation "S" => IntrinsicRationalScalar C ⊥ ⊤
local notation "T" => IntrinsicRealScalar C ⊥ ⊤
local notation "μ" => sigmaBooleanScalarMeasure cSup hcSup
local notation "e" => sigmaBooleanScalarEventOrderIso cSup hcSup
local notation "h0" => booleanStoneEventOrderIso_bot cSup hcSup
  (sigmaBooleanAuxiliaryMeasureData cSup hcSup)
local notation "h1" => booleanStoneEventOrderIso_top cSup hcSup
  (sigmaBooleanAuxiliaryMeasureData cSup hcSup)
local notation "R" => sigmaBooleanScalarOrderIso cSup hcSup
local notation "E" => sigmaBooleanRealCutOrderIso cSup hcSup

abbrev sigmaBooleanScalarCommRing : CommRing S :=
  intrinsicScalarCommRing μ e h0 h1

abbrev sigmaBooleanScalarRealAlgebra :
    letI := sigmaBooleanScalarCommRing cSup hcSup
    Algebra ℝ S :=
  intrinsicScalarRealAlgebra μ e h0 h1

/-- Its order is the ORIGINAL inclusion order on rational cuts. -/
abbrev sigmaBooleanScalarLattice : Lattice S :=
  intrinsicScalarLattice μ e h0 h1

theorem sigmaBooleanScalar_isOrderedRing :
    letI := sigmaBooleanScalarCommRing cSup hcSup
    IsOrderedRing S :=
  intrinsicScalar_isOrderedRing μ e h0 h1

/-- The actual ring operations satisfy the f-algebra disjointness law. -/
theorem sigmaBooleanScalar_fAlgebra :
    letI := sigmaBooleanScalarCommRing cSup hcSup
    letI := sigmaBooleanScalarLattice cSup hcSup
    ∀ f g h : S, 0 ≤ f → 0 ≤ g → 0 ≤ h →
      f ⊓ g = 0 → (h * f) ⊓ g = 0 := by
  letI := sigmaBooleanScalarCommRing cSup hcSup
  letI := sigmaBooleanScalarLattice cSup hcSup
  intro f g h hf hg hh hfg
  let J := (R).toEquiv.ringEquiv
  have hz : R (0 : S) = 0 := J.map_zero
  have hfg' : R f ⊓ R g = 0 := by rw [← (R).map_inf, hfg, hz]
  have hm : R (h * f) = R h * R f := J.map_mul h f
  apply (R).injective
  rw [(R).map_inf, hm, hz]
  apply scalarAEEqFun_fAlgebra μ (R f) (R g) (R h) _ _ _ hfg'
  · simpa only [hz] using (R).monotone hf
  · simpa only [hz] using (R).monotone hg
  · simpa only [hz] using (R).monotone hh

/-- Original algebra operations agree with the original Borel calculus. -/
theorem sigmaBooleanScalar_mul (f g : S) :
    letI := sigmaBooleanScalarCommRing cSup hcSup
    f * g = intrinsicScalarMul μ e h0 h1 f g :=
  intrinsicScalar_ring_mul μ e h0 h1 f g

theorem sigmaBooleanScalar_add (f g : S) :
    letI := sigmaBooleanScalarCommRing cSup hcSup
    f + g = intrinsicScalarAdd μ e h0 h1 f g :=
  intrinsicScalar_ring_add μ e h0 h1 f g

theorem sigmaBooleanScalar_algebraMap (c : ℝ) :
    letI := sigmaBooleanScalarCommRing cSup hcSup
    letI := sigmaBooleanScalarRealAlgebra cSup hcSup
    algebraMap ℝ S c = intrinsicScalarConst μ e h0 h1 c :=
  intrinsicScalar_algebraMap μ e h0 h1 c

theorem sigmaBooleanScalar_smul (c : ℝ) (f : S) :
    letI := sigmaBooleanScalarCommRing cSup hcSup
    letI := sigmaBooleanScalarRealAlgebra cSup hcSup
    c • f = intrinsicScalarSmul μ e h0 h1 c f :=
  intrinsicScalar_algebra_smul μ e h0 h1 c f

/-- The full-real-cut carrier itself receives actual real algebra data. -/
abbrev sigmaBooleanRealCommRing : CommRing T := by
  letI := sigmaBooleanScalarCommRing cSup hcSup
  exact (E).toEquiv.commRing

abbrev sigmaBooleanRealAlgebra :
    letI := sigmaBooleanRealCommRing cSup hcSup
    Algebra ℝ T := by
  letI := sigmaBooleanScalarCommRing cSup hcSup
  letI := sigmaBooleanScalarRealAlgebra cSup hcSup
  exact (E).toEquiv.algebra ℝ

/-- Lattice transfer retains the already defined ORIGINAL real-cut order. -/
abbrev sigmaBooleanRealLattice : Lattice T := by
  letI := sigmaBooleanScalarLattice cSup hcSup
  letI : Max T := ⟨fun f g => (E).symm (E f ⊔ E g)⟩
  letI : Min T := ⟨fun f g => (E).symm (E f ⊓ E g)⟩
  exact Function.Injective.lattice (E) (E).injective
    (fun {_ _} => (E).le_iff_le) (fun {_ _} => (E).lt_iff_lt)
    (fun _ _ => (E).apply_symm_apply _) (fun _ _ => (E).apply_symm_apply _)

theorem sigmaBooleanReal_isOrderedRing :
    letI := sigmaBooleanRealCommRing cSup hcSup
    IsOrderedRing T := by
  letI := sigmaBooleanScalarCommRing cSup hcSup
  letI := sigmaBooleanScalar_isOrderedRing cSup hcSup
  letI := sigmaBooleanRealCommRing cSup hcSup
  exact Function.Injective.isOrderedRing (E)
    (map_zero (E).toEquiv.ringEquiv) (map_one (E).toEquiv.ringEquiv)
    (map_add (E).toEquiv.ringEquiv) (map_mul (E).toEquiv.ringEquiv)
    (fun {_ _} => (E).le_iff_le)

theorem sigmaBooleanReal_fAlgebra :
    letI := sigmaBooleanRealCommRing cSup hcSup
    letI := sigmaBooleanRealLattice cSup hcSup
    ∀ f g h : T, 0 ≤ f → 0 ≤ g → 0 ≤ h →
      f ⊓ g = 0 → (h * f) ⊓ g = 0 := by
  letI := sigmaBooleanScalarCommRing cSup hcSup
  letI := sigmaBooleanScalarLattice cSup hcSup
  letI := sigmaBooleanRealCommRing cSup hcSup
  letI := sigmaBooleanRealLattice cSup hcSup
  intro f g h hf hg hh hfg
  let J := (E).toEquiv.ringEquiv
  have hz : E (0 : T) = 0 := J.map_zero
  have hfg' : E f ⊓ E g = 0 := by rw [← (E).map_inf, hfg, hz]
  have hm : E (h * f) = E h * E f := J.map_mul h f
  apply (E).injective
  rw [(E).map_inf, hm, hz]
  apply sigmaBooleanScalar_fAlgebra cSup hcSup (E f) (E g) (E h) _ _ _ hfg'
  · simpa only [hz] using (E).monotone hf
  · simpa only [hz] using (E).monotone hg
  · simpa only [hz] using (E).monotone hh

/-- Rational restriction is an ACTUAL real-algebra equivalence, with the
same underlying map as the order isomorphism. -/
def sigmaBooleanRealRationalAlgEquiv :
    letI := sigmaBooleanScalarCommRing cSup hcSup
    letI := sigmaBooleanScalarRealAlgebra cSup hcSup
    letI := sigmaBooleanRealCommRing cSup hcSup
    letI := sigmaBooleanRealAlgebra cSup hcSup
    T ≃ₐ[ℝ] S := by
  letI := sigmaBooleanScalarCommRing cSup hcSup
  letI := sigmaBooleanScalarRealAlgebra cSup hcSup
  exact (E).toEquiv.algEquiv ℝ

theorem sigmaBooleanScalar_smul_nonneg :
    letI := sigmaBooleanScalarCommRing cSup hcSup
    letI := sigmaBooleanScalarRealAlgebra cSup hcSup
    ∀ (c : ℝ) (f : S), 0 ≤ c → 0 ≤ f → 0 ≤ c • f := by
  letI := sigmaBooleanScalarCommRing cSup hcSup
  letI := sigmaBooleanScalarRealAlgebra cSup hcSup
  intro c f hc hf
  have hz : R (0 : S) = 0 := (R).toEquiv.ringEquiv.map_zero
  let A : S ≃ₐ[ℝ] (BooleanStonePoint C →ₘ[μ] ℝ) := (R).toEquiv.algEquiv ℝ
  have hs : R (c • f) = c • R f := map_smul A c f
  have hf' : 0 ≤ R f := by simpa only [hz] using (R).monotone hf
  have hzero : ∀ᵐ ω ∂μ, (0 : BooleanStonePoint C →ₘ[μ] ℝ) ω = (0 : ℝ) :=
    AEEqFun.coeFn_zero
  apply (R).le_iff_le.mp
  rw [hz, hs]
  apply AEEqFun.coeFn_le.mp
  filter_upwards [hzero,
    AEEqFun.coeFn_smul c (R f), AEEqFun.coeFn_le.mpr hf'] with ω hzero hsmul hnonneg
  rw [hzero] at hnonneg
  rw [hzero, hsmul]
  exact smul_nonneg hc hnonneg

theorem sigmaBooleanScalar_isOrderedModule :
    letI := sigmaBooleanScalarCommRing cSup hcSup
    letI := sigmaBooleanScalarRealAlgebra cSup hcSup
    IsOrderedModule ℝ S := by
  letI := sigmaBooleanScalarCommRing cSup hcSup
  letI := sigmaBooleanScalarRealAlgebra cSup hcSup
  letI := sigmaBooleanScalar_isOrderedRing cSup hcSup
  exact IsOrderedModule.of_smul_nonneg fun c hc f hf =>
    sigmaBooleanScalar_smul_nonneg cSup hcSup c f hc hf

theorem sigmaBooleanReal_smul_nonneg :
    letI := sigmaBooleanRealCommRing cSup hcSup
    letI := sigmaBooleanRealAlgebra cSup hcSup
    ∀ (c : ℝ) (f : T), 0 ≤ c → 0 ≤ f → 0 ≤ c • f := by
  letI := sigmaBooleanScalarCommRing cSup hcSup
  letI := sigmaBooleanScalarRealAlgebra cSup hcSup
  letI := sigmaBooleanRealCommRing cSup hcSup
  letI := sigmaBooleanRealAlgebra cSup hcSup
  intro c f hc hf
  have hz : E (0 : T) = 0 := (E).toEquiv.ringEquiv.map_zero
  have hs : E (c • f) = c • E f :=
    map_smul (sigmaBooleanRealRationalAlgEquiv cSup hcSup) c f
  apply (E).le_iff_le.mp
  rw [hz, hs]
  apply sigmaBooleanScalar_smul_nonneg cSup hcSup c (E f) hc
  simpa only [hz] using (E).monotone hf

theorem sigmaBooleanReal_isOrderedModule :
    letI := sigmaBooleanRealCommRing cSup hcSup
    letI := sigmaBooleanRealAlgebra cSup hcSup
    IsOrderedModule ℝ T := by
  letI := sigmaBooleanRealCommRing cSup hcSup
  letI := sigmaBooleanRealAlgebra cSup hcSup
  letI := sigmaBooleanReal_isOrderedRing cSup hcSup
  exact IsOrderedModule.of_smul_nonneg fun c hc f hf =>
    sigmaBooleanReal_smul_nonneg cSup hcSup c f hc hf

/-- Full-real operations are exactly the original Borel operations,
extended to ALL real cuts by the original rounding rule. -/
theorem sigmaBooleanReal_mul (f g : T) :
    letI := sigmaBooleanRealCommRing cSup hcSup
    f * g = sigmaBooleanRealCutEquiv cSup hcSup
      (intrinsicScalarMul μ e h0 h1 f.toRational g.toRational) := by
  letI := sigmaBooleanScalarCommRing cSup hcSup
  letI := sigmaBooleanRealCommRing cSup hcSup
  apply (E).injective
  have hm : E (f * g) = E f * E g := (E).toEquiv.ringEquiv.map_mul f g
  rw [hm]
  exact (sigmaBooleanScalar_mul cSup hcSup (E f) (E g)).trans
    ((E).apply_symm_apply _).symm

theorem sigmaBooleanReal_add (f g : T) :
    letI := sigmaBooleanRealCommRing cSup hcSup
    f + g = sigmaBooleanRealCutEquiv cSup hcSup
      (intrinsicScalarAdd μ e h0 h1 f.toRational g.toRational) := by
  letI := sigmaBooleanScalarCommRing cSup hcSup
  letI := sigmaBooleanRealCommRing cSup hcSup
  apply (E).injective
  have ha : E (f + g) = E f + E g := (E).toEquiv.ringEquiv.map_add f g
  rw [ha]
  exact (sigmaBooleanScalar_add cSup hcSup (E f) (E g)).trans
    ((E).apply_symm_apply _).symm

theorem sigmaBooleanReal_inf (f g : T) :
    letI := sigmaBooleanRealLattice cSup hcSup
    f ⊓ g = sigmaBooleanRealCutEquiv cSup hcSup
      (intrinsicScalarInf μ e h0 h1 f.toRational g.toRational) := rfl

theorem sigmaBooleanReal_sup (f g : T) :
    letI := sigmaBooleanRealLattice cSup hcSup
    f ⊔ g = sigmaBooleanRealCutEquiv cSup hcSup
      (intrinsicScalarSup μ e h0 h1 f.toRational g.toRational) := rfl

theorem sigmaBooleanReal_algebraMap (c : ℝ) :
    letI := sigmaBooleanRealCommRing cSup hcSup
    letI := sigmaBooleanRealAlgebra cSup hcSup
    algebraMap ℝ T c = sigmaBooleanRealCutEquiv cSup hcSup
      (intrinsicScalarConst μ e h0 h1 c) := by
  letI := sigmaBooleanScalarCommRing cSup hcSup
  letI := sigmaBooleanScalarRealAlgebra cSup hcSup
  letI := sigmaBooleanRealCommRing cSup hcSup
  letI := sigmaBooleanRealAlgebra cSup hcSup
  apply (E).injective
  have hc : E (algebraMap ℝ T c) = algebraMap ℝ S c :=
    (sigmaBooleanRealRationalAlgEquiv cSup hcSup).commutes c
  rw [hc]
  exact (sigmaBooleanScalar_algebraMap cSup hcSup c).trans
    ((E).apply_symm_apply _).symm

theorem sigmaBooleanReal_smul (c : ℝ) (f : T) :
    letI := sigmaBooleanRealCommRing cSup hcSup
    letI := sigmaBooleanRealAlgebra cSup hcSup
    c • f = sigmaBooleanRealCutEquiv cSup hcSup
      (intrinsicScalarSmul μ e h0 h1 c f.toRational) := by
  letI := sigmaBooleanScalarCommRing cSup hcSup
  letI := sigmaBooleanScalarRealAlgebra cSup hcSup
  letI := sigmaBooleanRealCommRing cSup hcSup
  letI := sigmaBooleanRealAlgebra cSup hcSup
  apply (E).injective
  have hs : E (c • f) = c • E f :=
    map_smul (sigmaBooleanRealRationalAlgEquiv cSup hcSup) c f
  rw [hs]
  exact (sigmaBooleanScalar_smul cSup hcSup c (E f)).trans
    ((E).apply_symm_apply _).symm

end
end ConditionalKernelsNondividing
