import ConditionalKernelsNondividing.NondividingTransfer
import Mathlib.Order.Fin.Tuple

/-! In a finite separated sort, an infinite indiscernible sequence of
parameter families is constant at every name of that sort. -/

namespace ContinuousLogic

open Set

noncomputable section

universe u v w x z z'

variable {L : Signature.{u, v, w}} {M : Prestructure.{u, v, w, x} L}
  {Base : L.SortType → Type z} {Names : L.SortType → Type z'}
  {base : ∀ s, Base s → M.Carrier s}
  {copies : ℕ → ∀ s, Names s → M.Carrier s}

theorem IsIndiscernibleOver.normalizedDistance_pair_eq
    (hind : IsIndiscernibleOver base copies) (s : L.SortType) (name : Names s)
    {i j k l : ℕ} (hij : i < j) (hkl : k < l) :
    normalizedDistance M s (copies i s name) (copies j s name) =
      normalizedDistance M s (copies k s name) (copies l s name) := by
  have hfirst : StrictMono (![i, j] : Fin 2 → ℕ) := by simpa using hij
  have hsecond : StrictMono (![k, l] : Fin 2 → ℕ) := by simpa using hkl
  have h := hind 2 ![i, j] ![k, l] hfirst hsecond
    (Formula.distance (.variable (.ofIndex 0)) (.variable (.ofIndex 1)) :
      Formula L (fun _ : Fin 2 => s))
    (fun t => Sum.inr (t, name))
  exact h

theorem IsIndiscernibleOver.constant_at_of_finite
    {U : Structure.{u, v, w, x} L}
    {base : ∀ s, Base s → U.Carrier s}
    {copies : ℕ → ∀ s, Names s → U.Carrier s}
    (hind : IsIndiscernibleOver base copies) (s : L.SortType) [Finite (U.Carrier s)]
    (name : Names s) (n : ℕ) : copies n s name = copies 0 s name := by
  letI := Fintype.ofFinite (U.Carrier s)
  let f : Fin (Fintype.card (U.Carrier s) + 1) → U.Carrier s := fun i => copies i.val s name
  have hnot : ¬ Function.Injective f := Fintype.not_injective_of_card_lt f (by simp)
  obtain ⟨i, j, heq, hne⟩ := Function.not_injective_iff.mp hnot
  have hcollision : ∃ i j : ℕ, i < j ∧ copies i s name = copies j s name := by
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact ⟨i.val, j.val, hij, heq⟩
    · exact ⟨j.val, i.val, hji, heq.symm⟩
  obtain ⟨i, j, hij, heq⟩ := hcollision
  by_cases hn : n = 0
  · subst n
    rfl
  have hd := hind.normalizedDistance_pair_eq s name (Nat.pos_of_ne_zero hn) hij
  have hdist := (normalizedDistance_eq_iff_nndist_eq U.toPrestructure U.toPrestructure
    s (copies 0 s name) (copies n s name) (copies i s name) (copies j s name)).mp hd
  rw [heq, nndist_self] at hdist
  exact (U.eq_of_nndist_eq_zero hdist).symm

end
end ContinuousLogic
