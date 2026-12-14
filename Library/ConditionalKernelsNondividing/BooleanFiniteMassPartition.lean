import ConditionalKernelsNondividing.BooleanStoneMeasure
import Mathlib.Data.Set.Pairwise.Chain
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.Zorn

/-! Intrinsic semifiniteness supplies an ACTUAL arbitrary finite-mass
partition of a complete Boolean measure algebra. Neither a representation
nor chosen finite pieces, countable index or finite total mass is assumed. -/

namespace ConditionalKernelsNondividing

open Set
open scoped ENNReal

noncomputable section

variable {C : Type*} [CompleteBooleanAlgebra C]
  {cSup : (ℕ → C) → C} (m : BooleanSigmaMeasureData C cSup)

theorem exists_booleanFiniteMassPartition (hsemi : m.IsSemifinite) :
    ∃ F : Set C, F.Pairwise Disjoint ∧
      (∀ a ∈ F, a ≠ ⊥ ∧ m.mass a < ∞) ∧ sSup F = ⊤ := by
  let admissible : Set (Set C) :=
    {F | F.Pairwise Disjoint ∧ ∀ a ∈ F, a ≠ ⊥ ∧ m.mass a < ∞}
  obtain ⟨F, hmax⟩ := zorn_subset admissible (by
    intro chain hchain hlinear
    refine ⟨⋃₀ chain, ?_, fun s hs => subset_sUnion_of_mem hs⟩
    refine ⟨hlinear.pairwise_sUnion.mpr (fun s hs => (hchain hs).1), ?_⟩
    intro a ha
    obtain ⟨s, hs, has⟩ := mem_sUnion.mp ha
    exact (hchain hs).2 a has)
  have hF := hmax.1
  refine ⟨F, hF.1, hF.2, ?_⟩
  by_contra htop
  have hcomp : (sSup F)ᶜ ≠ ⊥ := by
    intro h
    apply htop
    simpa only [compl_compl, compl_bot] using congrArg Compl.compl h
  obtain ⟨a, ha, hane, hmass⟩ := hsemi _ hcomp
  have hdis (b : C) (hb : b ∈ F) : Disjoint a b :=
    (disjoint_compl_left.mono_left ha).mono_right (le_sSup hb)
  have hnot : a ∉ F := by
    intro haF
    exact hane (disjoint_self.mp (hdis a haF))
  have hinsert : insert a F ∈ admissible := by
    refine ⟨hF.1.insert (fun b hb _ => ⟨hdis b hb, (hdis b hb).symm⟩), ?_⟩
    intro b hb
    rcases mem_insert_iff.mp hb with rfl | hb
    · exact ⟨hane, hmass⟩
    · exact hF.2 b hb
  have heq : F = insert a F := hmax.eq_of_le hinsert (subset_insert _ _)
  exact hnot (by rw [heq]; exact mem_insert_iff.mpr (Or.inl rfl))

/-- Chosen finite pieces are constructed from the ORIGINAL mass data. -/
def booleanFiniteMassPieces (hsemi : m.IsSemifinite) : Set C :=
  (exists_booleanFiniteMassPartition m hsemi).choose

theorem booleanFiniteMassPieces_pairwise (hsemi : m.IsSemifinite) :
    (booleanFiniteMassPieces m hsemi).Pairwise Disjoint :=
  (exists_booleanFiniteMassPartition m hsemi).choose_spec.1

theorem booleanFiniteMassPieces_nonzero_finite (hsemi : m.IsSemifinite)
    (a : booleanFiniteMassPieces m hsemi) : a.1 ≠ ⊥ ∧ m.mass a.1 < ∞ :=
  (exists_booleanFiniteMassPartition m hsemi).choose_spec.2.1 a.1 a.2

theorem booleanFiniteMassPieces_sSup (hsemi : m.IsSemifinite) :
    sSup (booleanFiniteMassPieces m hsemi) = ⊤ :=
  (exists_booleanFiniteMassPartition m hsemi).choose_spec.2.2

theorem booleanFiniteMassPieces_mass_pos (hsemi : m.IsSemifinite)
    (a : booleanFiniteMassPieces m hsemi) : 0 < m.mass a.1 :=
  bot_lt_iff_ne_bot.mpr (fun h =>
    (booleanFiniteMassPieces_nonzero_finite m hsemi a).1 ((m.mass_eq_zero_iff _).mp h))

end
end ConditionalKernelsNondividing
