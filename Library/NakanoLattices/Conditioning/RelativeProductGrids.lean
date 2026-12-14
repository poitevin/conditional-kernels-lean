import NakanoLattices.Conditioning.RelativeRectangleMass
import Mathlib.Order.Partition.Finpartition
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Finite grids of original events and the invariance of their
relative masses under refinement. -/

namespace NakanoLattices

open Set
open scoped ENNReal BigOperators Classical

noncomputable section

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "Partition" => Finpartition (⊤ : C)

/-- The unique part of the coarse partition containing a fine part. -/
def relativeGridParent {P Q : Partition} (h : P ≤ Q) (x : P.parts) : Q.parts :=
  ⟨Classical.choose (h x.2), (Classical.choose_spec (h x.2)).1⟩

theorem le_relativeGridParent {P Q : Partition} (h : P ≤ Q) (x : P.parts) :
    (x : C) ≤ (relativeGridParent h x : C) :=
  (Classical.choose_spec (h x.2)).2

theorem relativeGridParent_eq_iff {P Q : Partition} (h : P ≤ Q) (x : P.parts) (y : Q.parts) :
    relativeGridParent h x = y ↔ (x : C) ≤ (y : C) := by
  constructor
  · intro e
    exact e ▸ le_relativeGridParent h x
  · intro hxy
    apply Subtype.ext
    by_contra hn
    have hdis := Q.disjoint (relativeGridParent h x).2 y.2 hn
    exact P.ne_bot x.2 (by
      have hd := (hdis.mono (le_relativeGridParent h x) hxy).eq_bot
      simpa only [inf_idem] using hd)

theorem relativeGridParent_comp {P Q R : Partition} (h : P ≤ Q) (h' : Q ≤ R) (x : P.parts) :
    relativeGridParent (h.trans h') x = relativeGridParent h' (relativeGridParent h x) :=
  (relativeGridParent_eq_iff _ _ _).2 ((le_relativeGridParent h x).trans (le_relativeGridParent h' _))

private theorem sup_parts_below {P Q : Partition} (h : P ≤ Q) (y : Q.parts) :
    (P.parts.filter fun a => a ≤ (y : C)).sup id = (y : C) := by
  classical
  let T := P.parts.filter fun a => a ≤ (y : C)
  change T.sup id = (y : C)
  refine le_antisymm (Finset.sup_le (fun x hx => (Finset.mem_filter.mp hx).2)) ?_
  calc
    (y : C) = (y : C) ⊓ P.parts.sup id := by rw [P.sup_parts, inf_top_eq]
    _ = P.parts.sup (fun x => (y : C) ⊓ x) := Finset.sup_inf_distrib_left _ _ _
    _ ≤ T.sup id := by
      apply Finset.sup_le
      intro x hx
      obtain ⟨z, hz, hxz⟩ := h hx
      by_cases hzy : z = (y : C)
      · have hxy : x ≤ (y : C) := hzy ▸ hxz
        rw [inf_eq_right.mpr hxy]
        exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hx, hxy⟩)
      · have he : Disjoint (y : C) x := (Q.disjoint y.2 hz (Ne.symm hzy)).mono_right hxz
        rw [he.eq_bot]
        exact bot_le

variable (μ : BooleanSigmaMeasureData C (fun a : ℕ → C => ⨆ n, a n)) (hμ : μ.mass ⊤ ≠ ∞)
  (H : BooleanSubalgebra C) (hH : IsCountableSupClosed (fun a : ℕ → C => ⨆ n, a n) H)

local notation "massR" => booleanRelativeRectangleMass μ hμ H hH

private theorem massR_finset_sup_left (s : Finset C)
    (hs : (s : Set C).PairwiseDisjoint id) (b : C) :
    massR (s.sup id) b = ∑ a ∈ s, massR a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have ht : (t : Set C).PairwiseDisjoint id := hs.subset (Finset.subset_insert a t)
    have hd : Disjoint a (t.sup id) := Finset.disjoint_sup_right.mpr fun x hx =>
      hs (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hx) (fun e => ha (e.symm ▸ hx))
    rw [Finset.sup_insert, Finset.sum_insert ha, id_eq, booleanRelativeRectangleMass_sup_left μ hμ H hH hd, ih ht]

private theorem massR_sum_refining (P Q : Partition) (h : P ≤ Q) (y : Q.parts) (b : C) :
    ∑ x ∈ P.parts.filter (fun a => a ≤ (y : C)), massR x b = massR (y : C) b := by
  classical
  let T := P.parts.filter fun x => x ≤ (y : C)
  have hd : (T : Set C).PairwiseDisjoint id := P.disjoint.subset (Finset.filter_subset _ _)
  change ∑ x ∈ T, massR x b = _
  rw [← massR_finset_sup_left μ hμ H hH T hd, sup_parts_below h y]

/-- A grid event is a selection of cells of two finite partitions of the
unit. All cell labels are events of the original algebra. -/
abbrev RelativeGridEvent (P Q : Partition) := Set (↥P.parts × ↥Q.parts)

/-- Pull a coarse grid event back to a finer grid along the two parent maps. -/
def relativeGridRefine {P Q R S : Partition} (hP : R ≤ P) (hQ : S ≤ Q) (A : RelativeGridEvent P Q) :
    RelativeGridEvent R S :=
  (fun x => (relativeGridParent hP x.1, relativeGridParent hQ x.2)) ⁻¹' A

@[simp] theorem relativeGridRefine_id {P Q : Partition} (A : RelativeGridEvent P Q) :
    relativeGridRefine le_rfl le_rfl A = A := by
  ext x
  change (relativeGridParent le_rfl x.1, relativeGridParent le_rfl x.2) ∈ A ↔ x ∈ A
  rw [(relativeGridParent_eq_iff _ _ _).mpr le_rfl, (relativeGridParent_eq_iff _ _ _).mpr le_rfl]

theorem relativeGridRefine_comp {P Q R S T U : Partition} (hP : R ≤ P) (hQ : S ≤ Q)
    (hR : T ≤ R) (hS : U ≤ S) (A : RelativeGridEvent P Q) :
    relativeGridRefine hR hS (relativeGridRefine hP hQ A) =
      relativeGridRefine (hR.trans hP) (hS.trans hQ) A := by
  ext x
  simp only [relativeGridRefine, mem_preimage]
  rw [← relativeGridParent_comp hR hP x.1, ← relativeGridParent_comp hS hQ x.2]

include μ hμ H hH in
/-- The mass of a grid event is the sum of its selected rectangle masses. -/
def booleanRelativeGridMass (P Q : Partition) (A : RelativeGridEvent P Q) : ℝ := by
  classical
  exact ∑ x : P.parts, ∑ y : Q.parts, if (x, y) ∈ A then massR (x : C) (y : C) else 0

local notation "massG" => booleanRelativeGridMass μ hμ H hH

theorem booleanRelativeGridMass_nonneg {P Q : Partition} (A : RelativeGridEvent P Q) :
    0 ≤ massG P Q A := by
  classical
  unfold booleanRelativeGridMass
  exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    ite_nonneg (booleanRelativeRectangleMass_nonneg μ hμ H hH _ _) le_rfl

@[simp] theorem booleanRelativeGridMass_empty (P Q : Partition) : massG P Q ∅ = 0 := by
  simp [booleanRelativeGridMass]

theorem booleanRelativeGridMass_mono {P Q : Partition} {A B : RelativeGridEvent P Q} (h : A ⊆ B) :
    massG P Q A ≤ massG P Q B := by
  classical
  unfold booleanRelativeGridMass
  apply Finset.sum_le_sum
  intro x _
  apply Finset.sum_le_sum
  intro y _
  by_cases ha : (x, y) ∈ A
  · simp [ha, h ha]
  · simp only [if_neg ha]
    exact ite_nonneg (booleanRelativeRectangleMass_nonneg μ hμ H hH _ _) le_rfl

theorem booleanRelativeGridMass_union_le {P Q : Partition} (A B : RelativeGridEvent P Q) :
    massG P Q (A ∪ B) ≤ massG P Q A + massG P Q B := by
  classical
  unfold booleanRelativeGridMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro y _
  have hxy := booleanRelativeRectangleMass_nonneg μ hμ H hH (x : C) (y : C)
  by_cases ha : (x, y) ∈ A <;> by_cases hb : (x, y) ∈ B <;> simp [ha, hb, hxy]

theorem booleanRelativeGridMass_union {P Q : Partition} {A B : RelativeGridEvent P Q} (h : Disjoint A B) :
    massG P Q (A ∪ B) = massG P Q A + massG P Q B := by
  classical
  unfold booleanRelativeGridMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  by_cases ha : (x, y) ∈ A
  · have hb := Set.disjoint_left.mp h ha
    simp [ha, hb]
  · simp [ha]

/-- Selecting a set of rows and a set of columns gives the mass of the
rectangle formed by their left and right joins. -/
theorem booleanRelativeGridMass_rectangle (P Q : Partition) (S T : Set C) :
    massG P Q {x | (x.1 : C) ∈ S ∧ (x.2 : C) ∈ T} =
      massR ((P.parts.filter (· ∈ S)).sup id) ((Q.parts.filter (· ∈ T)).sup id) := by
  classical
  let U := P.parts.filter (· ∈ S)
  let V := Q.parts.filter (· ∈ T)
  have hU : (U : Set C).PairwiseDisjoint id := P.disjoint.subset (Finset.filter_subset _ _)
  have hV : (V : Set C).PairwiseDisjoint id := Q.disjoint.subset (Finset.filter_subset _ _)
  have hrow (a : C) : (∑ y : Q.parts, if (y : C) ∈ T then massR a y else 0) =
      massR a (V.sup id) := by
    rw [← Finset.sum_subtype Q.parts (fun _ => Iff.rfl)
        (fun y : C => if y ∈ T then massR a y else 0), ← Finset.sum_filter,
      show Q.parts.filter (· ∈ T) = V from rfl]
    simp only [booleanRelativeRectangleMass_comm μ hμ H hH a]
    exact (massR_finset_sup_left μ hμ H hH V hV a).symm
  calc
    _ = ∑ x : P.parts, if (x : C) ∈ S then massR x (V.sup id) else 0 := by
      unfold booleanRelativeGridMass
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : (x : C) ∈ S
      · simp only [mem_setOf_eq, hx, true_and, if_true]
        exact hrow x
      · simp only [mem_setOf_eq, hx, false_and, if_false, Finset.sum_const_zero]
    _ = _ := by
      rw [← Finset.sum_subtype P.parts (fun _ => Iff.rfl)
        (fun x : C => if x ∈ S then massR x (V.sup id) else 0), ← Finset.sum_filter,
        show P.parts.filter (· ∈ S) = U from rfl]
      exact (massR_finset_sup_left μ hμ H hH U hU (V.sup id)).symm

private theorem massR_sum_parts (P : Partition) (b : C) :
    ∑ x : P.parts, massR (x : C) b = massR ⊤ b := by
  rw [← Finset.sum_subtype P.parts (fun _ => Iff.rfl) (fun x : C => massR x b),
    ← massR_finset_sup_left μ hμ H hH P.parts P.disjoint, P.sup_parts]

@[simp] theorem booleanRelativeGridMass_univ (P Q : Partition) :
    massG P Q univ = (μ.mass ⊤).toReal := by
  classical
  simp only [booleanRelativeGridMass, mem_univ, if_true]
  calc
    _ = ∑ x : P.parts, massR (x : C) ⊤ := by
      apply Finset.sum_congr rfl
      intro x _
      conv_lhs =>
        enter [2, y]
        rw [booleanRelativeRectangleMass_comm μ hμ H hH (x : C) (y : C)]
      rw [massR_sum_parts, booleanRelativeRectangleMass_comm μ hμ H hH ⊤ (x : C)]
    _ = _ := by rw [massR_sum_parts, booleanRelativeRectangleMass_top_right]

theorem booleanRelativeGridMass_add_compl {P Q : Partition} (A : RelativeGridEvent P Q) :
    massG P Q A + massG P Q Aᶜ = (μ.mass ⊤).toReal := by
  rw [← booleanRelativeGridMass_union μ hμ H hH disjoint_compl_right, union_compl_self,
    booleanRelativeGridMass_univ]

private theorem massR_sum_parent_fiber {P Q : Partition} (h : P ≤ Q) (y : Q.parts) (b : C) :
    ∑ x : P.parts with relativeGridParent h x = y, massR (x : C) b = massR (y : C) b := by
  classical
  rw [Finset.sum_filter]
  have hsum : ∑ x : P.parts, (if ((x : C) ≤ (y : C)) then massR (x : C) b else 0) =
      ∑ x ∈ P.parts, (if x ≤ (y : C) then massR x b else 0) :=
    (Finset.sum_subtype P.parts (fun _ => Iff.rfl) (fun x : C =>
      if x ≤ (y : C) then massR x b else 0)).symm
  simp_rw [relativeGridParent_eq_iff]
  rw [hsum, ← Finset.sum_filter]
  exact massR_sum_refining μ hμ H hH P Q h y b

private theorem weighted_sum_parent {P Q : Partition} (h : P ≤ Q) (b : C) (A : Set Q.parts) :
    ∑ x : P.parts, (if relativeGridParent h x ∈ A then massR (x : C) b else 0) =
      ∑ y : Q.parts, (if y ∈ A then massR (y : C) b else 0) := by
  classical
  calc
    _ = ∑ y : Q.parts, ∑ x : P.parts with relativeGridParent h x = y,
        (if relativeGridParent h x ∈ A then massR (x : C) b else 0) :=
      (Finset.sum_fiberwise Finset.univ (relativeGridParent h) _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y _
      have he : ∑ x : P.parts with relativeGridParent h x = y,
          (if relativeGridParent h x ∈ A then massR (x : C) b else 0) =
          ∑ x : P.parts with relativeGridParent h x = y,
          (if y ∈ A then massR (x : C) b else 0) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [(Finset.mem_filter.mp hx).2]
      rw [he]
      by_cases hy : y ∈ A
      · simp only [hy, if_true, massR_sum_parent_fiber μ hμ H hH h y b]
      · simp only [hy, if_false, Finset.sum_const_zero]

private theorem massG_refine_left {P Q R : Partition} (h : R ≤ P) (A : RelativeGridEvent P Q) :
    massG R Q ((fun x => (relativeGridParent h x.1, x.2)) ⁻¹' A) = massG P Q A := by
  classical
  unfold booleanRelativeGridMass
  simp only [mem_preimage]
  calc
    _ = ∑ y : Q.parts, ∑ x : R.parts,
        (if (relativeGridParent h x, y) ∈ A then massR (x : C) (y : C) else 0) :=
      Finset.sum_comm
    _ = ∑ y : Q.parts, ∑ x : P.parts,
        (if (x, y) ∈ A then massR (x : C) (y : C) else 0) := by
      apply Finset.sum_congr rfl
      intro y _
      exact weighted_sum_parent μ hμ H hH h (y : C) {x | (x, y) ∈ A}
    _ = _ := Finset.sum_comm

private theorem massG_swap {P Q : Partition} (A : RelativeGridEvent P Q) :
    massG Q P (Prod.swap ⁻¹' A) = massG P Q A := by
  classical
  unfold booleanRelativeGridMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  simp only [mem_preimage, Prod.swap_prod_mk, booleanRelativeRectangleMass_comm μ hμ H hH (y : C) (x : C)]

private theorem massG_refine_right {P Q S : Partition} (h : S ≤ Q) (A : RelativeGridEvent P Q) :
    massG P S ((fun x => (x.1, relativeGridParent h x.2)) ⁻¹' A) = massG P Q A := by
  rw [← massG_swap μ hμ H hH A, ← massG_refine_left μ hμ H hH h]
  exact (massG_swap μ hμ H hH ((fun x => (x.1, relativeGridParent h x.2)) ⁻¹' A)).symm

/-- Refining either partition preserves the mass of every event on the grid. -/
theorem booleanRelativeGridMass_refine {P Q R S : Partition} (hP : R ≤ P) (hQ : S ≤ Q)
    (A : RelativeGridEvent P Q) :
    massG R S (relativeGridRefine hP hQ A) = massG P Q A := by
  calc
    _ = massG R Q ((fun x => (relativeGridParent hP x.1, x.2)) ⁻¹' A) :=
      massG_refine_right μ hμ H hH hQ _
    _ = _ := massG_refine_left μ hμ H hH hP A

end
end NakanoLattices
