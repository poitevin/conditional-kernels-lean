import ConditionalKernelsNondividing.BooleanStoneScalarCalculus

/-! EVERY Boolean sigma algebra admits an auxiliary extended sigma mass:
zero at bottom and infinity elsewhere. It is used ONLY to construct
measure-free L0 calculus, never to replace a given mass in integrals/Nakano spaces. -/

namespace ConditionalKernelsNondividing

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {C : Type*} [BooleanAlgebra C]
  (cSup : (ℕ → C) → C) (hcSup : ∀ f, IsLUB (range f) (cSup f))

def sigmaBooleanAuxiliaryMass (a : C) : ℝ≥0∞ := by
  classical
  exact if a = ⊥ then 0 else ∞

theorem sigmaBooleanAuxiliaryMass_eq_zero_iff (a : C) :
    sigmaBooleanAuxiliaryMass a = 0 ↔ a = ⊥ := by
  classical
  by_cases h : a = ⊥ <;> simp [sigmaBooleanAuxiliaryMass, h]

/-- Strict positivity and countable additivity are DERIVED solely from
the original Boolean countable LUBs. No original measure/mass is supplied. -/
def sigmaBooleanAuxiliaryMeasureData : BooleanSigmaMeasureData C cSup where
  mass := sigmaBooleanAuxiliaryMass
  mass_eq_zero_iff := sigmaBooleanAuxiliaryMass_eq_zero_iff
  mass_disjointSup f _ := by
    classical
    by_cases hall : ∀ n, f n = ⊥
    · have hsup : cSup f = ⊥ := le_antisymm
        ((hcSup f).2 (by rintro _ ⟨n, rfl⟩; rw [hall n])) bot_le
      simp only [sigmaBooleanAuxiliaryMass, hsup, hall, if_true, tsum_zero]
    · obtain ⟨n, hn⟩ := not_forall.mp hall
      have hsup : cSup f ≠ ⊥ := by
        intro h
        have hle := (hcSup f).1 (mem_range_self n)
        rw [h] at hle
        exact hn (le_bot_iff.mp hle)
      have hsum : (∑' i, sigmaBooleanAuxiliaryMass (f i)) = ∞ :=
        ENNReal.tsum_eq_top_of_eq_top ⟨n, by simp only [sigmaBooleanAuxiliaryMass, if_neg hn]⟩
      rw [hsum]
      simp only [sigmaBooleanAuxiliaryMass, if_neg hsup]

abbrev sigmaBooleanScalarMeasure :=
  booleanStoneMeasure cSup hcSup (sigmaBooleanAuxiliaryMeasureData cSup hcSup)

abbrev sigmaBooleanScalarEventOrderIso :=
  booleanStoneEventOrderIso cSup hcSup (sigmaBooleanAuxiliaryMeasureData cSup hcSup)

/-- ALL actual original scalars are represented, with no mass hypothesis. -/
abbrev sigmaBooleanScalarOrderIso :=
  booleanStoneScalarOrderIso cSup hcSup (sigmaBooleanAuxiliaryMeasureData cSup hcSup)

/-- The original full-real and rational presentations are ACTUALLY equivalent. -/
abbrev sigmaBooleanRealCutEquiv :=
  intrinsicRealCutEquiv (sigmaBooleanScalarMeasure cSup hcSup)
    (sigmaBooleanScalarEventOrderIso cSup hcSup)
    (booleanStoneEventOrderIso_bot cSup hcSup (sigmaBooleanAuxiliaryMeasureData cSup hcSup))
    (booleanStoneEventOrderIso_top cSup hcSup (sigmaBooleanAuxiliaryMeasureData cSup hcSup))

end

section

variable {C : Type*} [PartialOrder C] {zero one : C}

/-- The ORIGINAL full-real-cut order is inclusion of ALL rational cuts. -/
instance intrinsicRealScalarPartialOrder : PartialOrder (IntrinsicRealScalar C zero one) :=
  PartialOrder.lift IntrinsicRealScalar.toRational IntrinsicRealScalar.toRational_injective

theorem intrinsicRealScalar_le_iff (f g : IntrinsicRealScalar C zero one) :
    f ≤ g ↔ ∀ q : ℚ, f.cut (q : ℝ) ≤ g.cut (q : ℝ) := Iff.rfl

end

noncomputable section

variable {C : Type*} [BooleanAlgebra C]
  (cSup : (ℕ → C) → C) (hcSup : ∀ f, IsLUB (range f) (cSup f))

/-- This is the SAME original rational restriction map, now an ORDER ISO. -/
def sigmaBooleanRealCutOrderIso :
    IntrinsicRealScalar C ⊥ ⊤ ≃o IntrinsicRationalScalar C ⊥ ⊤ where
  toEquiv := (sigmaBooleanRealCutEquiv cSup hcSup).symm
  map_rel_iff' := Iff.rfl

end
end ConditionalKernelsNondividing
