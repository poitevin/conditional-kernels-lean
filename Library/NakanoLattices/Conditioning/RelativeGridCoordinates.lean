import NakanoLattices.Conditioning.RelativeGridSigmaMeasure

/-! The two coordinate copies of original events in the relative completion. -/

namespace NakanoLattices.RelativeGridCompletion

open Set
open scoped Classical ENNReal

noncomputable section

variable {C : Type*} [CompleteBooleanAlgebra C]

/-- The partition determined by an event and its complement, with zero parts erased. -/
def eventPartition (a : C) : Finpartition (⊤ : C) :=
  Finpartition.ofErase {a, aᶜ} (by
    apply Finset.supIndep_iff_pairwiseDisjoint.mpr
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact disjoint_compl_right
    · exact disjoint_compl_left
    · exact (hxy rfl).elim) (by simp)

theorem eventPartition_part {a x : C} (hx : x ∈ (eventPartition a).parts) :
    x = a ∨ x = aᶜ := by
  simpa [eventPartition] using (Finset.mem_erase.mp hx).2

theorem eventPartition_filter_sup (a : C) :
    ((eventPartition a).parts.filter (· ≤ a)).sup id = a := by
  apply le_antisymm (Finset.sup_le fun x hx => (Finset.mem_filter.mp hx).2)
  by_cases ha : a = ⊥
  · exact ha ▸ bot_le
  · exact Finset.le_sup (f := id)
      (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ha, by simp⟩, le_rfl⟩)

theorem le_eventPartition_parent_iff {a : C} {L : Finpartition (⊤ : C)}
    (h : L ≤ eventPartition a) (x : L.parts) :
    (relativeGridParent h x : C) ≤ a ↔ (x : C) ≤ a := by
  refine ⟨(le_relativeGridParent h x).trans, fun hx => ?_⟩
  rcases eventPartition_part (relativeGridParent h x).property with he | he
  · exact he.le
  · exfalso
    exact L.ne_bot x.property (le_bot_iff.mp
      ((le_inf hx (he ▸ le_relativeGridParent h x)).trans (by simp)))

variable (μ : BooleanSigmaMeasureData C (fun a : ℕ → C => ⨆ n, a n)) (hμ : μ.mass ⊤ ≠ ∞)
  (H : BooleanSubalgebra C) (hH : IsCountableSupClosed (fun a : ℕ → C => ⨆ n, a n) H)

local notation "P" => RelativeGridCompletion μ hμ H hH
local notation "put" => ofGrid μ hμ H hH
local notation "m" => mass μ hμ H hH

/-- Realize an original event on the rows of the grid. -/
def leftEvent (a : C) : P := put ⟨eventPartition a, ⊤, {x | (x.1 : C) ≤ a}⟩

/-- Realize an original event on the columns of the grid. -/
def rightEvent (a : C) : P := put ⟨⊤, eventPartition a, {x | (x.2 : C) ≤ a}⟩

theorem leftEvent_on_grid (a : C) (L R : Finpartition (⊤ : C)) (h : L ≤ eventPartition a) :
    leftEvent μ hμ H hH a = put ⟨L, R, {x | (x.1 : C) ≤ a}⟩ := by
  unfold leftEvent
  refine (ofGrid_refine μ hμ H hH _ (Q₀ := R) h le_top).trans ?_
  apply congrArg (fun E : RelativeGridEvent L R => put ⟨L, R, E⟩)
  ext x
  exact le_eventPartition_parent_iff h x.1

theorem rightEvent_on_grid (a : C) (L R : Finpartition (⊤ : C)) (h : R ≤ eventPartition a) :
    rightEvent μ hμ H hH a = put ⟨L, R, {x | (x.2 : C) ≤ a}⟩ := by
  unfold rightEvent
  refine (ofGrid_refine μ hμ H hH _ (P₀ := L) le_top h).trans ?_
  apply congrArg (fun E : RelativeGridEvent L R => put ⟨L, R, E⟩)
  ext x
  exact le_eventPartition_parent_iff h x.2

theorem mass_leftEvent_inf_rightEvent (a b : C) :
    m (leftEvent μ hμ H hH a ⊓ rightEvent μ hμ H hH b) =
      booleanRelativeRectangleMass μ hμ H hH a b := by
  rw [leftEvent_on_grid μ hμ H hH a (eventPartition a) (eventPartition b) le_rfl,
    rightEvent_on_grid μ hμ H hH b (eventPartition a) (eventPartition b) le_rfl]
  change m (intersection μ hμ H hH _ _) = _
  rw [intersection_sameGrid, mass_sameGrid]
  exact (booleanRelativeGridMass_rectangle μ hμ H hH (eventPartition a) (eventPartition b)
    (Iic a) (Iic b)).trans (by simp only [mem_Iic, eventPartition_filter_sup])

theorem full_of_partition (L R : Finpartition (⊤ : C)) :
    (⊤ : P) = put ⟨L, R, univ⟩ := by
  change complement μ hμ H hH (empty μ hμ H hH) = _
  rw [empty_of_partition μ hμ H hH L R, complement_ofGrid]
  simp only [RelativeGridPresentation.complement, compl_empty]

@[simp] theorem leftEvent_top : leftEvent μ hμ H hH (⊤ : C) = (⊤ : P) := by
  rw [leftEvent, full_of_partition μ hμ H hH (eventPartition ⊤) ⊤]
  apply congrArg (fun E : RelativeGridEvent (eventPartition ⊤) ⊤ => put ⟨_, _, E⟩)
  ext x
  simp

@[simp] theorem rightEvent_top : rightEvent μ hμ H hH (⊤ : C) = (⊤ : P) := by
  rw [rightEvent, full_of_partition μ hμ H hH ⊤ (eventPartition ⊤)]
  apply congrArg (fun E : RelativeGridEvent ⊤ (eventPartition ⊤) => put ⟨_, _, E⟩)
  ext x
  simp

@[simp] theorem mass_leftEvent (a : C) : m (leftEvent μ hμ H hH a) = (μ.mass a).toReal := by
  simpa only [rightEvent_top, inf_top_eq, booleanRelativeRectangleMass_top_right] using
    mass_leftEvent_inf_rightEvent μ hμ H hH a ⊤

@[simp] theorem mass_rightEvent (a : C) : m (rightEvent μ hμ H hH a) = (μ.mass a).toReal := by
  simpa only [leftEvent_top, top_inf_eq, booleanRelativeRectangleMass_top_left] using
    mass_leftEvent_inf_rightEvent μ hμ H hH ⊤ a

/-- Refining the two-part partition decides membership in the event on
every nonzero grid part. -/
theorem not_le_iff_le_event_compl {a : C} {L : Finpartition (⊤ : C)}
    (h : L ≤ eventPartition a) (x : L.parts) : ¬ (x : C) ≤ a ↔ (x : C) ≤ aᶜ := by
  constructor
  · intro hn
    rcases eventPartition_part (relativeGridParent h x).property with he | he
    · exact (hn (he ▸ le_relativeGridParent h x)).elim
    · exact he ▸ le_relativeGridParent h x
  · intro h₁ h₂
    exact L.ne_bot x.property (le_bot_iff.mp ((le_inf h₂ h₁).trans (by simp)))

@[simp] theorem leftEvent_inf (a b : C) :
    leftEvent μ hμ H hH (a ⊓ b) = leftEvent μ hμ H hH a ⊓ leftEvent μ hμ H hH b := by
  let L := (eventPartition a ⊓ eventPartition b) ⊓ eventPartition (a ⊓ b)
  rw [leftEvent_on_grid μ hμ H hH (a ⊓ b) L ⊤ inf_le_right,
    leftEvent_on_grid μ hμ H hH a L ⊤ (inf_le_left.trans inf_le_left),
    leftEvent_on_grid μ hμ H hH b L ⊤ (inf_le_left.trans inf_le_right)]
  change _ = intersection μ hμ H hH _ _
  rw [intersection_sameGrid]
  apply congrArg (fun E : RelativeGridEvent L ⊤ => put ⟨_, _, E⟩)
  exact Set.ext (fun _ => le_inf_iff)

@[simp] theorem rightEvent_inf (a b : C) :
    rightEvent μ hμ H hH (a ⊓ b) = rightEvent μ hμ H hH a ⊓ rightEvent μ hμ H hH b := by
  let R := (eventPartition a ⊓ eventPartition b) ⊓ eventPartition (a ⊓ b)
  rw [rightEvent_on_grid μ hμ H hH (a ⊓ b) ⊤ R inf_le_right,
    rightEvent_on_grid μ hμ H hH a ⊤ R (inf_le_left.trans inf_le_left),
    rightEvent_on_grid μ hμ H hH b ⊤ R (inf_le_left.trans inf_le_right)]
  change _ = intersection μ hμ H hH _ _
  rw [intersection_sameGrid]
  apply congrArg (fun E : RelativeGridEvent ⊤ R => put ⟨_, _, E⟩)
  exact Set.ext (fun _ => le_inf_iff)

@[simp] theorem leftEvent_compl (a : C) :
    leftEvent μ hμ H hH (aᶜ) = (leftEvent μ hμ H hH a)ᶜ := by
  let L := eventPartition a ⊓ eventPartition aᶜ
  rw [leftEvent_on_grid μ hμ H hH (aᶜ) L ⊤ inf_le_right,
    leftEvent_on_grid μ hμ H hH a L ⊤ inf_le_left]
  change _ = complement μ hμ H hH _
  rw [complement_ofGrid]
  apply congrArg (fun E : RelativeGridEvent L ⊤ => put ⟨_, _, E⟩)
  exact Set.ext (fun x => (not_le_iff_le_event_compl inf_le_left x.1).symm)

@[simp] theorem rightEvent_compl (a : C) :
    rightEvent μ hμ H hH (aᶜ) = (rightEvent μ hμ H hH a)ᶜ := by
  let R := eventPartition a ⊓ eventPartition aᶜ
  rw [rightEvent_on_grid μ hμ H hH (aᶜ) ⊤ R inf_le_right,
    rightEvent_on_grid μ hμ H hH a ⊤ R inf_le_left]
  change _ = complement μ hμ H hH _
  rw [complement_ofGrid]
  apply congrArg (fun E : RelativeGridEvent ⊤ R => put ⟨_, _, E⟩)
  exact Set.ext (fun x => (not_le_iff_le_event_compl inf_le_left x.2).symm)

theorem leftEvent_eq_rightEvent_of_mem {a : C} (ha : a ∈ H) :
    leftEvent μ hμ H hH a = rightEvent μ hμ H hH a := by
  have hi := mass_leftEvent_inf_rightEvent μ hμ H hH a a
  rw [booleanRelativeRectangleMass_eq_inf_of_mem_right μ hμ H hH a a ha, inf_idem] at hi
  have hm {x y : P} (h : x ≤ y) (e : m x = m y) : x = y := by
    by_contra hn
    exact (ne_of_lt (mass_strictMono μ hμ H hH (lt_of_le_of_ne h hn))) e
  have hl := hm inf_le_left (hi.trans (mass_leftEvent μ hμ H hH a).symm)
  have hr := hm inf_le_right (hi.trans (mass_rightEvent μ hμ H hH a).symm)
  exact hl.symm.trans hr

@[simp] theorem sigmaMeasure_mass_leftEvent (a : C) :
    (sigmaMeasure μ hμ H hH).mass (leftEvent μ hμ H hH a) = μ.mass a := by
  change ENNReal.ofReal (m (leftEvent μ hμ H hH a)) = _
  rw [mass_leftEvent, ENNReal.ofReal_toReal (booleanMass_ne_top μ hμ a)]

@[simp] theorem sigmaMeasure_mass_rightEvent (a : C) :
    (sigmaMeasure μ hμ H hH).mass (rightEvent μ hμ H hH a) = μ.mass a := by
  change ENNReal.ofReal (m (rightEvent μ hμ H hH a)) = _
  rw [mass_rightEvent, ENNReal.ofReal_toReal (booleanMass_ne_top μ hμ a)]

end

end NakanoLattices.RelativeGridCompletion
