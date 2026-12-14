import NakanoFoundations.Mass
import Mathlib.Order.Hom.Set

/-! Relative Boolean operations, countable joins and mass below a fixed event. -/

namespace NakanoLattices

open Set

noncomputable section

variable {C : Type*} [BooleanAlgebra C]

/-- Relative complement is a inf x-complement even without global completeness. -/
abbrev principalIdealBooleanAlgebra (a : C) : BooleanAlgebra (Iic a) where
  __ := (inferInstance : Lattice (Iic a))
  __ := (inferInstance : BoundedOrder (Iic a))
  le_sup_inf x y z := by
    change (x.1 ⊔ y.1) ⊓ (x.1 ⊔ z.1) ≤ x.1 ⊔ y.1 ⊓ z.1
    exact le_sup_inf
  compl x := ⟨a ⊓ x.1ᶜ, inf_le_left⟩
  inf_compl_le_bot x := by
    change x.1 ⊓ (a ⊓ x.1ᶜ) ≤ ⊥
    exact (inf_le_inf_left _ inf_le_right).trans inf_compl_eq_bot.le
  top_le_sup_compl x := by
    change a ≤ x.1 ⊔ (a ⊓ x.1ᶜ)
    rw [sup_inf_left, sup_eq_right.mpr x.2, sup_compl_eq_top, inf_top_eq]

theorem principalIdealBoolean_top (a : C) :
    letI := principalIdealBooleanAlgebra a
    ((⊤ : Iic a) : C) = a := rfl

theorem principalIdealBoolean_compl (a : C) (x : Iic a) :
    letI := principalIdealBooleanAlgebra a
    ((xᶜ : Iic a) : C) = a ⊓ (x : C)ᶜ := rfl

def principalIdealCountableSup (cSup : (ℕ → C) → C)
    (hcSup : ∀ f, IsLUB (range f) (cSup f)) (a : C) (f : ℕ → Iic a) : Iic a :=
  ⟨cSup (fun n => (f n).1), (hcSup _).2 (by rintro _ ⟨n, rfl⟩; exact (f n).2)⟩

theorem principalIdealCountableSup_isLUB (cSup : (ℕ → C) → C)
    (hcSup : ∀ f, IsLUB (range f) (cSup f)) (a : C) (f : ℕ → Iic a) :
    IsLUB (range f) (principalIdealCountableSup cSup hcSup a f) := by
  constructor
  · rintro _ ⟨n, rfl⟩
    exact (hcSup _).1 (mem_range_self n)
  · intro b hb
    exact (hcSup _).2 (by rintro _ ⟨n, rfl⟩; exact hb (mem_range_self n))

/-- The ORIGINAL principal event algebra is a sigma measure algebra with
relative top/complement and unchanged event mass, without a complete ambient lattice. -/
def principalIdealSigmaMeasureData (cSup : (ℕ → C) → C)
    (hcSup : ∀ f, IsLUB (range f) (cSup f)) (m : BooleanSigmaMeasureData C cSup) (a : C) :
    letI := principalIdealBooleanAlgebra a
    BooleanSigmaMeasureData (Iic a) (principalIdealCountableSup cSup hcSup a) := by
  letI := principalIdealBooleanAlgebra a
  exact {
    mass := fun b => m.mass b.1
    mass_eq_zero_iff := fun b => by
      rw [m.mass_eq_zero_iff]
      constructor
      · exact fun h => Subtype.ext h
      · exact fun h => congrArg Subtype.val h
    mass_disjointSup := fun f hf => by
      apply m.mass_disjointSup (fun n => (f n).1)
      intro i j hij
      exact disjoint_iff.mpr (congrArg Subtype.val (disjoint_iff.mp (hf hij))) }

end
end NakanoLattices
