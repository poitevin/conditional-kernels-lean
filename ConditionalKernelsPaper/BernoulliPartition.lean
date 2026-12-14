import NakanoLattices.Conditioning.ConditionalExponentHalving
import NakanoLattices.MeasureAlgebras.BooleanAtomlessSplitting

/-! The two cells in the constant-exponent example of §6. All events here
are relative to the support of the anchor, with its finite measure. -/
namespace NakanoLattices.BernoulliPartition
open Set
open scoped ENNReal
noncomputable section
set_option autoImplicit false

variable {C : Type*} [CompleteBooleanAlgebra C]
local notation "j" => fun f : ℕ → C => ⨆ n, f n
local notation "lub" => fun _ => isLUB_iSup

/-- The events which do not split the cell E. -/
def wholeCell (E : C) : BooleanSubalgebra C where
  carrier := {z | E ≤ z ∨ z ≤ Eᶜ}
  supClosed' := by
    rintro x (hx|hx) y (hy|hy)
    · exact Or.inl (hx.trans le_sup_left)
    · exact Or.inl (hx.trans le_sup_left)
    · exact Or.inl (hy.trans le_sup_right)
    · exact Or.inr (sup_le hx hy)
  infClosed' := by
    rintro x (hx|hx) y (hy|hy)
    · exact Or.inl (le_inf hx hy)
    · exact Or.inr (inf_le_right.trans hy)
    · exact Or.inr (inf_le_left.trans hx)
    · exact Or.inr (inf_le_left.trans hx)
  compl_mem' := by
    rintro z (hz|hz)
    · exact Or.inr (compl_le_compl hz)
    · exact Or.inl (le_compl_comm.mp hz)
  bot_mem' := Or.inr bot_le

theorem wholeCell_closed (E : C) : IsCountableSupClosed j (wholeCell E) := by
  intro f hf
  by_cases h : ∃ i, E ≤ f i
  · obtain ⟨i,hi⟩ := h
    exact Or.inl (hi.trans (le_iSup f i))
  · exact Or.inr (iSup_le fun i => (show E ≤ f i ∨ f i ≤ Eᶜ from hf i).resolve_left
      (fun hi => h ⟨i,hi⟩))

/-- A conditioning event consists of whole cells. -/
theorem four_events {E z : C} (hx : z ∈ wholeCell E) (hy : z ∈ wholeCell Eᶜ) :
    z = ⊥ ∨ z = E ∨ z = Eᶜ ∨ z = ⊤ := by
  change E ≤ z ∨ z ≤ Eᶜ at hx
  change Eᶜ ≤ z ∨ z ≤ Eᶜᶜ at hy
  rw [compl_compl] at hy
  rcases hx with h₁|h₁ <;> rcases hy with h₂|h₂
  · exact Or.inr (Or.inr (Or.inr (top_unique (by simpa using sup_le h₁ h₂))))
  · exact Or.inr (Or.inl (le_antisymm h₂ h₁))
  · exact Or.inr (Or.inr (Or.inl (le_antisymm h₁ h₂)))
  · exact Or.inl (bot_unique (by simpa using le_inf h₂ h₁))

theorem atoms {H : BooleanSubalgebra C} {E : C} (hE : E ∈ H) (h₀ : E ≠ ⊥) (h₁ : Eᶜ ≠ ⊥)
    (he : H ≤ wholeCell E) (he' : H ≤ wholeCell Eᶜ) (z : H) :
    IsAtom z ↔ z.1 = E ∨ z.1 = Eᶜ := by
  have atom {b : C} (hb : b ≠ ⊥) (h : H ≤ wholeCell b) (hz : z.1 = b) : IsAtom z := by
    refine ⟨fun h => hb (hz.symm.trans (congrArg Subtype.val h)), fun w hw => ?_⟩
    have hle : w.1 < b := (show w.1 < z.1 from hw).trans_eq hz
    have hdis := (show b ≤ w.1 ∨ w.1 ≤ bᶜ from h w.2).resolve_left hle.not_ge
    exact Subtype.ext (bot_unique (by simpa using le_inf hle.le hdis))
  constructor
  · intro h
    rcases four_events (he z.2) (he' z.2) with hz|hz|hz|hz
    · exact (h.1 (Subtype.ext hz)).elim
    · exact Or.inl hz
    · exact Or.inr hz
    · have hlt : E < z.1 := by
        rw [hz]
        exact lt_top_iff_ne_top.mpr (fun ht => h₁ (by rw [ht,compl_top]))
      exact (h₀ (congrArg Subtype.val (h.2 ⟨E,hE⟩ hlt))).elim
  · exact fun h => h.elim (atom h₀ he) (atom h₁ he')

variable (ν : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)) (hν : ν.mass ⊤ ≠ ∞)

private theorem half (x : ℝ≥0∞) : (1 / 2) * x = x / 2 := by
  rw [← ENNReal.mul_div_right_comm, one_mul]

private theorem quarter (x : ℝ≥0∞) : x / 2 / 2 = x / 4 := by
  rw [show (4:ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.div_eq_inv_mul (a := x) (b := 2 * 2),
    ENNReal.mul_inv (by left; norm_num) (by right; norm_num), mul_assoc]
  simp only [ENNReal.div_eq_inv_mul]

include hν in
theorem complement_half {E : C} (hE : ν.mass E = ν.mass ⊤ / 2) :
    ν.mass Eᶜ = ν.mass ⊤ / 2 := by
  apply (ENNReal.add_left_inj (booleanMass_ne_top ν hν E)).mp
  rw [← booleanMeasureMass_sup_of_disjoint j lub ν disjoint_compl_left,
    sup_comm, sup_compl_eq_top, hE, ENNReal.add_halves]

theorem mass_of_quarters {E F : C} (h₁ : ν.mass (F ⊓ E) = ν.mass ⊤ / 4)
    (h₂ : ν.mass (F ⊓ Eᶜ) = ν.mass ⊤ / 4) : ν.mass F = ν.mass ⊤ / 2 := by
  have h := booleanMeasureMass_sup_of_disjoint j lub ν
    (show Disjoint (F ⊓ E) (F ⊓ Eᶜ) from disjoint_compl_right.mono inf_le_right inf_le_right)
  rw [← inf_sup_left, sup_compl_eq_top, inf_top_eq, h₁, h₂, ← quarter, ENNReal.add_halves] at h
  exact h

/-- The two quarter tests are necessary and sufficient for a fair conditional law. -/
theorem half_iff_quarters {E : C} (hE : ν.mass E = ν.mass ⊤ / 2)
    (H : BooleanSubalgebra C) (hH : IsCountableSupClosed j H)
    (hm : E ∈ H) (he : H ≤ wholeCell E) (he' : H ≤ wholeCell Eᶜ) (F : C) :
    booleanEventProbability ν hν H hH F = booleanScalarConst j lub (1/2) ↔
      ν.mass (F ⊓ E) = ν.mass ⊤ / 4 ∧ ν.mass (F ⊓ Eᶜ) = ν.mass ⊤ / 4 := by
  rw [booleanEventProbability_eq_half_iff]
  have hc := complement_half ν hν hE
  simp only [half]
  constructor
  · intro h
    exact ⟨by rw [inf_comm, h E hm, hE, quarter], by rw [inf_comm, h Eᶜ (H.compl_mem hm), hc, quarter]⟩
  · rintro ⟨h₁,h₂⟩ z hz
    rcases four_events (he hz) (he' hz) with rfl|rfl|rfl|rfl
    · simp [(ν.mass_eq_zero_iff ⊥).mpr rfl]
    · rw [inf_comm, h₁, hE, quarter]
    · rw [inf_comm, h₂, hc, quarter]
    · rw [top_inf_eq, mass_of_quarters ν h₁ h₂]

include hν in
theorem exists_quarters (hsplit : ∀ z : C, z ≠ ⊥ → ∃ y, ⊥ < y ∧ y < z)
    {E : C} (hE : ν.mass E = ν.mass ⊤ / 2) :
    ∃ F, ν.mass (F ⊓ E) = ν.mass ⊤ / 4 ∧ ν.mass (F ⊓ Eᶜ) = ν.mass ⊤ / 4 := by
  have split (z : C) := exists_subevent_mass_eq j lub ν hsplit
    (booleanMass_ne_top ν hν z).lt_top (ENNReal.half_le_self (a := ν.mass z))
  obtain ⟨x,hx,hxm⟩ := split E
  obtain ⟨y,hy,hym⟩ := split Eᶜ
  refine ⟨x ⊔ y, ?_, ?_⟩
  · rw [inf_comm, inf_sup_left, inf_eq_right.mpr hx, (disjoint_compl_right.mono_right hy).eq_bot,
      sup_bot_eq, hxm, hE, quarter]
  · rw [inf_comm, inf_sup_left, (disjoint_compl_left.mono_right hx).eq_bot,
      inf_eq_right.mpr hy, bot_sup_eq, hym, complement_half ν hν hE, quarter]

end
end NakanoLattices.BernoulliPartition
