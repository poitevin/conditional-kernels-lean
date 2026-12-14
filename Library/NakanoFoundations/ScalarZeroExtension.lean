import NakanoFoundations.CutOperations
import NakanoFoundations.PrincipalIdeal

/-! Restriction and extension by zero on a principal ideal. The complement
belongs to a strict upper cut of zero exactly at negative thresholds. -/

namespace NakanoLattices

open Set

noncomputable section

variable {C : Type*} [BooleanAlgebra C] (a : C)

private def restrictEvent : BoundedLatticeHom C (Iic a) where
  toFun b := ⟨b ⊓ a, inf_le_right⟩
  map_sup' b d := Subtype.ext (inf_sup_right b d a)
  map_inf' b d := Subtype.ext (inf_inf_distrib_right b d a)
  map_top' := Subtype.ext (top_inf_eq a)
  map_bot' := Subtype.ext (bot_inf_eq a)

/-- Restrict each cut by intersecting it with the event. -/
def intrinsicScalarRestrict (f : IntrinsicRationalScalar C ⊥ ⊤) :
    IntrinsicRationalScalar (Iic a) ⊥ ⊤ := by
  letI := principalIdealBooleanAlgebra a
  have h : GaloisConnection (restrictEvent a) (fun b : Iic a => b.1 ⊔ aᶜ) :=
    fun _ _ => (isCompl_compl : IsCompl a aᶜ).le_sup_right_iff_inf_left_le.symm
  exact intrinsicScalarMap (restrictEvent a) h.leftOrdContinuous f

@[simp] theorem intrinsicScalarRestrict_cut (f : IntrinsicRationalScalar C ⊥ ⊤) (r : ℚ) :
    (intrinsicScalarRestrict a f).cut r = ⟨f.cut r ⊓ a, inf_le_right⟩ := rfl

private theorem isLUB_principal_coe {ι : Type*} (f : ι → Iic a) (b : Iic a)
    (h : IsLUB (range f) b) : IsLUB (range fun i => (f i).1) b.1 := by
  have gc : GaloisConnection (fun b : Iic a => b.1) (restrictEvent a) :=
    fun b _ => ⟨fun hb => le_inf hb b.2, fun hb => le_trans hb inf_le_left⟩
  simpa only [← range_comp, Function.comp_def] using gc.leftOrdContinuous h

/-- The cut contains the outside event precisely below zero. -/
def intrinsicScalarZeroExtendCut (f : IntrinsicRationalScalar (Iic a) ⊥ ⊤) (r : ℚ) : C :=
  (f.cut r).1 ⊔ if r < 0 then aᶜ else ⊥

private theorem intrinsicScalarZeroExtendCut_antitone
    (f : IntrinsicRationalScalar (Iic a) ⊥ ⊤) : Antitone (intrinsicScalarZeroExtendCut a f) := by
  intro r s hrs
  change (f.cut s).1 ⊔ (if s < 0 then aᶜ else ⊥) ≤
    (f.cut r).1 ⊔ (if r < 0 then aᶜ else ⊥)
  apply sup_le_sup (show (f.cut s).1 ≤ (f.cut r).1 from f.antitone_cut hrs)
  by_cases hs : s < 0
  · rw [if_pos hs, if_pos (hrs.trans_lt hs)]
  · by_cases hr : r < 0 <;> simp only [if_neg hs, hr, ite_true, ite_false, bot_le]

/-- Extend a relative scalar by zero on the complementary event. -/
def intrinsicScalarZeroExtend (f : IntrinsicRationalScalar (Iic a) ⊥ ⊤) :
    IntrinsicRationalScalar C ⊥ ⊤ where
  cut := intrinsicScalarZeroExtendCut a f
  antitone_cut := intrinsicScalarZeroExtendCut_antitone a f
  rounded r := by
    have h := isLUB_principal_coe a _ _ (f.rounded r)
    constructor
    · rintro _ ⟨s, rfl⟩
      exact intrinsicScalarZeroExtendCut_antitone a f s.2.le
    · intro b hb
      apply sup_le
      · exact h.2 (by
          rintro _ ⟨s, rfl⟩
          exact le_sup_left.trans (hb (mem_range_self s)))
      · split_ifs with hr
        · obtain ⟨s, hrs, hs⟩ := exists_between hr
          have hb' := hb (mem_range_self (⟨s, hrs⟩ : {s : ℚ // r < s}))
          exact (show aᶜ ≤ intrinsicScalarZeroExtendCut a f s by
            simp only [intrinsicScalarZeroExtendCut, if_pos hs, le_sup_right]).trans hb'
        · exact bot_le
  exhaustive := by
    have h := isLUB_principal_coe a _ _ f.exhaustive
    constructor
    · intro _ _
      exact le_top
    · intro b hb
      have ha : a ≤ b := h.2 (by
        rintro _ ⟨r, rfl⟩
        exact le_sup_left.trans (hb (mem_range_self r)))
      have hc : aᶜ ≤ b :=
        (show aᶜ ≤ intrinsicScalarZeroExtendCut a f (-1) by
          simp only [intrinsicScalarZeroExtendCut, neg_lt_zero, zero_lt_one, ite_true, le_sup_right]).trans
          (hb (mem_range_self (-1)))
      exact (sup_compl_eq_top : a ⊔ aᶜ = ⊤).symm.le.trans (sup_le ha hc)
  finite := by
    constructor
    · intro _ _
      exact bot_le
    · intro b hb
      have hb0 : b ≤ (f.cut 0).1 := by
        simpa only [intrinsicScalarZeroExtendCut, lt_self_iff_false, ite_false, sup_bot_eq]
          using hb (mem_range_self 0)
      have hba : b ≤ a := hb0.trans (f.cut 0).2
      have hbf : (⟨b, hba⟩ : Iic a) ≤ ⊥ := by
        apply f.finite.2
        rintro _ ⟨r, rfl⟩
        have hnonneg : ¬ max r 0 < 0 := not_lt_of_ge (le_max_right r 0)
        have hbr : b ≤ (f.cut (max r 0)).1 := by
          simpa only [intrinsicScalarZeroExtendCut, if_neg hnonneg, sup_bot_eq]
            using hb (mem_range_self (max r 0))
        exact hbr.trans (f.antitone_cut (le_max_left r 0))
      exact hbf

@[simp] theorem intrinsicScalarZeroExtend_cut
    (f : IntrinsicRationalScalar (Iic a) ⊥ ⊤) (r : ℚ) :
    (intrinsicScalarZeroExtend a f).cut r = (f.cut r).1 ⊔ if r < 0 then aᶜ else ⊥ := rfl

/-- Intersecting with the event recovers each relative cut. -/
theorem intrinsicScalarZeroExtend_cut_inf
    (f : IntrinsicRationalScalar (Iic a) ⊥ ⊤) (r : ℚ) :
    (intrinsicScalarZeroExtend a f).cut r ⊓ a = (f.cut r).1 := by
  rw [intrinsicScalarZeroExtend_cut, inf_sup_right, inf_eq_left.mpr (f.cut r).2]
  split_ifs <;> simp only [compl_inf_self, bot_inf_eq, sup_bot_eq]

/-- The extended scalar vanishes on the complement. -/
theorem intrinsicScalarZeroExtend_cut_inf_compl
    (f : IntrinsicRationalScalar (Iic a) ⊥ ⊤) (r : ℚ) :
    (intrinsicScalarZeroExtend a f).cut r ⊓ aᶜ = if r < 0 then aᶜ else ⊥ := by
  have hz : (f.cut r).1 ⊓ aᶜ = ⊥ := le_antisymm
    ((inf_le_inf_right aᶜ (f.cut r).2).trans inf_compl_eq_bot.le) bot_le
  rw [intrinsicScalarZeroExtend_cut, inf_sup_right, hz]
  split_ifs <;> simp only [inf_idem, bot_inf_eq, bot_sup_eq]

/-- Restriction is a left inverse of extension by zero. -/
theorem intrinsicScalarRestrict_zeroExtend (f : IntrinsicRationalScalar (Iic a) ⊥ ⊤) :
    intrinsicScalarRestrict a (intrinsicScalarZeroExtend a f) = f := by
  apply IntrinsicRationalScalar.ext
  intro r
  apply Subtype.ext
  exact intrinsicScalarZeroExtend_cut_inf a f r

theorem intrinsicScalarZeroExtend_restrict_cut
    (f : IntrinsicRationalScalar C ⊥ ⊤) (r : ℚ) :
    (intrinsicScalarZeroExtend a (intrinsicScalarRestrict a f)).cut r =
      (f.cut r ⊓ a) ⊔ if r < 0 then aᶜ else ⊥ := rfl

/-- Extension after restriction fixes exactly the scalars vanishing off the event. -/
theorem intrinsicScalarZeroExtend_restrict_eq_iff (f : IntrinsicRationalScalar C ⊥ ⊤) :
    intrinsicScalarZeroExtend a (intrinsicScalarRestrict a f) = f ↔
      ∀ r : ℚ, f.cut r ⊓ aᶜ = if r < 0 then aᶜ else ⊥ := by
  constructor
  · intro hf r
    rw [← hf]
    exact intrinsicScalarZeroExtend_cut_inf_compl a _ r
  · intro hf
    apply IntrinsicRationalScalar.ext
    intro r
    rw [intrinsicScalarZeroExtend_restrict_cut, ← hf r,
      ← inf_sup_left, sup_compl_eq_top, inf_top_eq]

end
end NakanoLattices
