import ConditionalKernelsNondividing.ModularTests

/-! A.e. equality of exponents gives the unchanged-representative linear
isometric equivalence of their actual Nakano spaces. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Nakano.Analysis
open scoped ENNReal

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {p q : Exponent Ω} {μ : Measure Ω}

theorem modular_eq_of_exponent_ae_eq (hpq : (p : Ω → ℝ) =ᵐ[μ] (q : Ω → ℝ))
    (f : Ω →ₘ[μ] ℝ) : p.modular μ f = q.modular μ f :=
  Nakano.Analysis.modular_congr_ae hpq (ae_eq_refl _)

theorem memFinite_iff_of_exponent_ae_eq (hpq : (p : Ω → ℝ) =ᵐ[μ] (q : Ω → ℝ))
    (f : Ω →ₘ[μ] ℝ) : p.MemFinite μ f ↔ q.MemFinite μ f := by
  change p.modular μ f < ∞ ↔ q.modular μ f < ∞
  rw [modular_eq_of_exponent_ae_eq hpq]

/-- Equal exponents almost everywhere give a linear isometric equivalence
that keeps the exact original real a.e. quotient unchanged. -/
def exponentAEEqEquiv (hpq : (p : Ω → ℝ) =ᵐ[μ] (q : Ω → ℝ)) :
    p.Space μ ≃ₗᵢ[ℝ] q.Space μ where
  toFun f := ⟨f.1, (memFinite_iff_of_exponent_ae_eq hpq f.1).mp f.property⟩
  invFun g := ⟨g.1, (memFinite_iff_of_exponent_ae_eq hpq g.1).mpr g.property⟩
  left_inv f := Subtype.ext rfl
  right_inv g := Subtype.ext rfl
  map_add' f g := Subtype.ext rfl
  map_smul' c f := Subtype.ext rfl
  norm_map' f := by
    apply norm_eq_of_pos_smul_modular_eq
    intro c _hc
    exact modular_eq_of_exponent_ae_eq hpq.symm (c • f.1)

@[simp]
theorem exponentAEEqEquiv_val (hpq : (p : Ω → ℝ) =ᵐ[μ] (q : Ω → ℝ)) (f : p.Space μ) :
    (exponentAEEqEquiv hpq f).1 = f.1 := rfl

@[simp]
theorem exponentAEEqEquiv_le_iff (hpq : (p : Ω → ℝ) =ᵐ[μ] (q : Ω → ℝ))
    (f g : p.Space μ) : exponentAEEqEquiv hpq f ≤ exponentAEEqEquiv hpq g ↔ f ≤ g := Iff.rfl

end
end ConditionalKernelsNondividing
