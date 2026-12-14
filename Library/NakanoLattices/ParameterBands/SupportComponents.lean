import NakanoLattices.Conditioning.ConditionalScaleSupport
import NakanoLattices.ParameterBands.Support

/-! The components of a positive vector on its original weighted support. -/

namespace NakanoLattices.BooleanNakanoSpace

open GurarijBanachLattice Set
open scoped symmDiff

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joins" => fun u : ℕ → _ => ⨆ n, u n
local notation "joinLUB" => fun _ => isLUB_iSup

variable {μ : BooleanSigmaMeasureData C (fun u : ℕ → C => ⨆ n, u n)}
  {p : BooleanNakanoExponent (fun u : ℕ → C => ⨆ n, u n) (fun _ => isLUB_iSup)}

local notation "X" => BooleanNakanoSpace μ p
local notation "σ" => fun x : X => booleanScalarSupport joins joinLUB x.scalar
local instance supportComponentsRelative (e : C) : CompleteBooleanAlgebra (Iic e) :=
  principalIdealCompleteBooleanAlgebra e

/-- The components of an anchor, with the order inherited from the lattice. -/
abbrev SupportComponents (a : X) := {x : X // 0 ≤ x ∧ x ≤ a ∧ x ⊓ (a - x) = 0}

private theorem eventProjection_nonneg_of_nonneg (e : C) {a : X} (ha : 0 ≤ a) :
    0 ≤ eventProjection e a := by
  have h := congrArg (eventProjection e) (inf_eq_left.mpr ha)
  rwa [eventProjection_inf, eventProjection_zero, inf_eq_left] at h

private theorem eventProjection_sub_anchor (a : X) (e : C) :
    a - eventProjection e a = eventProjection eᶜ a :=
  (sub_eq_iff_eq_add).mpr (by rw [add_comm, eventProjection_add_compl])

private theorem negative_cut_of_nonneg {a : X} (ha : 0 ≤ a) {q : ℚ} (hq : q < 0) :
    a.scalar.cut q = ⊤ := by
  apply top_unique
  have hcut := (scalar_le_iff.mpr ha) q
  simpa only [scalar_zero, booleanScalarConst_cut, Rat.cast_lt_zero, hq, if_true] using hcut

theorem eventProjection_inf_events {a : X} (ha : 0 ≤ a) (e f : C) :
    eventProjection (e ⊓ f) a = eventProjection e a ⊓ eventProjection f a := by
  apply ext
  apply IntrinsicRationalScalar.ext
  intro q
  simp only [scalar_inf, booleanScalarInf_cut, scalar_eventProjection, booleanScalarOnEvent_cut]
  by_cases hq : q < 0
  · simp only [hq, if_true, negative_cut_of_nonneg ha hq, inf_top_eq, sup_compl_eq_top]
  · simp only [hq, if_false, sup_bot_eq]
    rw [← inf_inf_distrib_right]

theorem eventProjection_sup_events {a : X} (ha : 0 ≤ a) (e f : C) :
    eventProjection (e ⊔ f) a = eventProjection e a ⊔ eventProjection f a := by
  apply ext
  apply IntrinsicRationalScalar.ext
  intro q
  simp only [scalar_sup_cut, scalar_eventProjection, booleanScalarOnEvent_cut]
  by_cases hq : q < 0
  · simp only [hq, if_true, negative_cut_of_nonneg ha hq, inf_top_eq,
      sup_compl_eq_top, top_sup_eq]
  · simp only [hq, if_false, sup_bot_eq, inf_sup_right]

/-- A support event gives a component by multiplication by its indicator. -/
def supportComponent (a : X) (ha : 0 ≤ a) (b : Iic (σ a)) : SupportComponents a := by
  have hy := eventProjection_nonneg_of_nonneg b.1 ha
  have hz := eventProjection_nonneg_of_nonneg b.1ᶜ ha
  refine ⟨eventProjection b.1 a, hy, ?_, ?_⟩
  · exact (le_add_of_nonneg_right hz).trans_eq (eventProjection_add_compl b.1 a)
  · rw [eventProjection_sub_anchor]
    have hd : LatticeDisjoint (eventProjection b.1 a) (eventProjection b.1ᶜ a) := by
      apply (disjoint_iff_support _ _).mpr
      change σ (eventProjection b.1 a) ⊓ σ (eventProjection b.1ᶜ a) = ⊥
      simp only [support_eventProjection]
      exact le_bot_iff.mp ((inf_le_inf inf_le_left inf_le_left).trans_eq inf_compl_eq_bot)
    simpa only [LatticeDisjoint, abs_of_nonneg hy, abs_of_nonneg hz] using hd

/-- A component is supported below the anchor. -/
theorem component_support_le {a : X} (ha : 0 ≤ a) (x : SupportComponents a) :
    σ x.1 ≤ σ a :=
  support_le_of_abs_le (by simpa only [abs_of_nonneg ha, abs_of_nonneg x.2.1] using x.2.2.1)

/-- Every component is the projection of the anchor on its own support. -/
theorem projection_component_support {a : X} (x : SupportComponents a) :
    eventProjection (σ x.1) a = x.1 := by
  have hnonneg : 0 ≤ a - x.1 := sub_nonneg.mpr x.2.2.1
  have hd : LatticeDisjoint x.1 (a - x.1) := by
    simpa only [LatticeDisjoint, abs_of_nonneg x.2.1, abs_of_nonneg hnonneg] using x.2.2.2
  have hz : eventProjection (σ x.1) (a - x.1) = 0 :=
    eventProjection_eq_zero_iff.mpr ((disjoint_iff_support _ _).mp hd)
  rw [eventProjection_sub, (eventProjection_eq_self_iff _ _).mpr le_rfl] at hz
  exact sub_eq_zero.mp hz

/-- Support events and components are in order-preserving bijection. -/
def supportComponentOrderIso (a : X) (ha : 0 ≤ a) : Iic (σ a) ≃o SupportComponents a where
  toFun := supportComponent a ha
  invFun := fun x => ⟨σ x.1, component_support_le ha x⟩
  left_inv b := by
    apply Subtype.ext
    change σ (eventProjection b.1 a) = b.1
    simp only [support_eventProjection, inf_eq_left.mpr b.2]
  right_inv x := Subtype.ext (projection_component_support x)
  map_rel_iff' := by
    intro b c
    change eventProjection b.1 a ≤ eventProjection c.1 a ↔ b.1 ≤ c.1
    constructor
    · intro h
      have habs : |eventProjection b.1 a| ≤ |eventProjection c.1 a| := by
        simpa only [abs_of_nonneg (eventProjection_nonneg_of_nonneg b.1 ha),
          abs_of_nonneg (eventProjection_nonneg_of_nonneg c.1 ha)] using h
      have hs := support_le_of_abs_le habs
      simpa only [support_eventProjection, inf_eq_left.mpr b.2, inf_eq_left.mpr c.2] using hs
    · intro h
      apply scalar_le_iff.mp
      intro q
      rw [scalar_eventProjection, scalar_eventProjection,
        booleanScalarOnEvent_cut, booleanScalarOnEvent_cut]
      by_cases hq : q < 0
      · simp [negative_cut_of_nonneg ha hq, hq]
      · simpa only [hq, if_false, sup_bot_eq] using inf_le_inf_right (a.scalar.cut q) h

/-- The modular of a component is the weight of its support event. -/
theorem cutModular_supportComponent (a : X) (b : Iic (σ a)) :
    cutModular (eventProjection b.1 a) = (conditionalScaleSupportMeasure a).mass b :=
  modular_eventProjection a b.1

theorem eventProjection_comp_nonneg {a : X} (ha : 0 ≤ a) (e f : C) :
    eventProjection e (eventProjection f a) = eventProjection (e ⊓ f) a := by
  apply ext
  apply IntrinsicRationalScalar.ext
  intro q
  by_cases hq : q < 0
  · rw [negative_cut_of_nonneg (eventProjection_nonneg_of_nonneg e
      (eventProjection_nonneg_of_nonneg f ha)) hq,
      negative_cut_of_nonneg (eventProjection_nonneg_of_nonneg (e ⊓ f) ha) hq]
  · simp only [scalar_eventProjection, booleanScalarOnEvent_cut, hq, if_false,
      sup_bot_eq, inf_assoc]

private theorem eventProjection_sub_eventProjection {a : X} (ha : 0 ≤ a) {e f : C}
    (hef : e ≤ f) : eventProjection f a - eventProjection e a = eventProjection (f \ e) a := by
  have h := eventProjection_sub_anchor (eventProjection f a) e
  rw [eventProjection_comp_nonneg ha, eventProjection_comp_nonneg ha, inf_eq_left.mpr hef] at h
  simpa only [sdiff_eq, inf_comm f eᶜ] using h

/-- The difference of two components has modular equal to the weighted
mass of the symmetric difference of their events. -/
theorem cutModular_sub_supportComponents (a : X) (ha : 0 ≤ a) (b c : Iic (σ a)) :
    cutModular (eventProjection b.1 a - eventProjection c.1 a) =
      (conditionalScaleSupportMeasure a).mass (b ∆ c) := by
  have h := sup_sub_inf_eq_abs_sub (eventProjection b.1 a) (eventProjection c.1 a)
  rw [← eventProjection_sup_events ha, ← eventProjection_inf_events ha,
    eventProjection_sub_eventProjection ha (inf_le_left.trans le_sup_left),
    ← symmDiff_eq_sup_sdiff_inf, abs_sub_comm] at h
  calc
    _ = cutModular |eventProjection b.1 a - eventProjection c.1 a| := by
      rw [cutModular, cutModular, scalar_abs, booleanNakanoModular_abs]
    _ = _ := by
      rw [← h]
      have he : (↑(b ∆ c) : C) = b.1 ∆ c.1 := by
        simp only [symmDiff_eq_sup_sdiff_inf, sdiff_eq]
        change (b.1 ⊔ c.1) ⊓ (σ a ⊓ (b.1 ⊓ c.1)ᶜ) = (b.1 ⊔ c.1) ⊓ (b.1 ⊓ c.1)ᶜ
        rw [← inf_assoc, inf_eq_left.mpr (sup_le b.2 c.2)]
      rw [← he]
      exact cutModular_supportComponent a (b ∆ c)

end
end NakanoLattices.BooleanNakanoSpace
