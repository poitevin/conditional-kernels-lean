import ContinuousLogic.Elementary.HomogeneousChain
import Mathlib.CategoryTheory.SmallObject.WellOrderInductionData

/-!
# Coherent transfinite zigzags

This file constructs the inverse-system representation used to assemble the
successor and limit constructions already proved for CL-16.  A prefix stores
all selected stages and forward maps through one index.  At every earlier
successor it stores the *existence* of a backward map satisfying both
triangles, rather than making a noncanonical choice part of the restriction
data.  Restriction makes prefixes an inverse system suitable for Mathlib's
`WellOrderInductionData`.

Both lifting obligations now compile.  Successors use the bounded saturated-
chain zigzag theorem.  At limits, regularity keeps the selected-stage suprema
inside the chain; an attained left supremum reuses an existing forward map,
while a non-attained supremum is a genuine limit and the compatible cofinal
legs descend through `ElementaryDirectedSystem.limitDesc`.  The resulting
induction data produces a global section from any bottom node.  Its diagonal
nodes and chosen adjacent witnesses canonically form an
`ElementaryDirectedSystem.BackAndForth`; backward naturality follows by
cancelling the injective later forward map against the triangle identities.
-/

namespace ContinuousLogic

noncomputable section

open Cardinal CategoryTheory
open CategoryTheory.Functor

universe u v w x k

namespace RegularSaturatedChain

variable {L : Signature.{u, v, w}} {J : Type k}
  [LinearOrder J] [SuccOrder J]
  (C : ElementaryDirectedSystem.{u, v, w, max x k, k} L J)

/-- Two selected stages and the forward elementary embedding between them. -/
structure ZigzagNode where
  left : J
  right : J
  forward : ElementaryEmbedding
    (C.model left).toPrestructure (C.model right).toPrestructure

/-- One backward leg and its two adjacent triangle identities. -/
def IsZigzagStep (current next : ZigzagNode C)
    (hleft : current.left ≤ next.left)
    (hright : current.right ≤ next.right) : Prop :=
  ∃ backward : ElementaryEmbedding
      (C.model current.right).toPrestructure
        (C.model next.left).toPrestructure,
    backward.comp current.forward = C.map hleft ∧
      next.forward.comp backward = C.map hright

/-- A coherent back-and-forth prefix through `top`. -/
structure ZigzagPrefix (top : J) where
  node : Set.Iic top → ZigzagNode C
  le_left : ∀ i, i.1 ≤ (node i).left
  le_right : ∀ i, i.1 ≤ (node i).right
  left_monotone : Monotone (fun i ↦ (node i).left)
  right_monotone : Monotone (fun i ↦ (node i).right)
  forward_naturality : ∀ {i j : Set.Iic top} (hij : i ≤ j),
    ∀ sort value,
      C.map (right_monotone hij) sort ((node i).forward sort value) =
        (node j).forward sort (C.map (left_monotone hij) sort value)
  step : ∀ i : Set.Iio top,
    IsZigzagStep C (node ⟨i.1, i.2.le⟩)
      (node ⟨Order.succ i.1, Order.succ_le_of_lt i.2⟩)
      (left_monotone (Order.le_succ i.1))
      (right_monotone (Order.le_succ i.1))

namespace ZigzagPrefix

variable {C} {i j : J}

/-- Restrict a coherent prefix to an earlier top index. -/
def restrict (P : ZigzagPrefix C j) (hij : i ≤ j) : ZigzagPrefix C i where
  node a := P.node ⟨a.1, a.2.trans hij⟩
  le_left a := P.le_left ⟨a.1, a.2.trans hij⟩
  le_right a := P.le_right ⟨a.1, a.2.trans hij⟩
  left_monotone {_ _} h := P.left_monotone h
  right_monotone {_ _} h := P.right_monotone h
  forward_naturality {_ _} h := P.forward_naturality h
  step a := P.step ⟨a.1, a.2.trans_le hij⟩

@[ext]
theorem ext {P Q : ZigzagPrefix C j}
    (hnode : P.node = Q.node) : P = Q := by
  cases P
  cases Q
  cases hnode
  rfl

@[simp]
theorem restrict_refl (P : ZigzagPrefix C j) : P.restrict le_rfl = P := by
  apply ZigzagPrefix.ext
  rfl

@[simp]
theorem restrict_restrict (P : ZigzagPrefix C j) {h : i ≤ j} {l : J}
    (hl : l ≤ i) : (P.restrict h).restrict hl = P.restrict (hl.trans h) := by
  apply ZigzagPrefix.ext
  rfl

/-- Coherent prefixes form the inverse system consumed by
`WellOrderInductionData`. -/
def functor : Jᵒᵖ ⥤ Type (max k u x) where
  obj j := ZigzagPrefix C j.unop
  map f P := P.restrict (leOfHom f.unop)
  map_id j := by
    funext P
    exact P.restrict_refl
  map_comp f g := by
    funext P
    change P.restrict (leOfHom (f ≫ g).unop) =
      (P.restrict (leOfHom f.unop)).restrict (leOfHom g.unop)
    symm
    exact P.restrict_restrict _

section Bottom

variable [OrderBot J]

/-- A single node is a coherent prefix at the bottom index. -/
def singleton (seed : ZigzagNode C) : ZigzagPrefix C ⊥ where
  node _ := seed
  le_left i := by
    have hi : i.1 = ⊥ := le_antisymm i.2 bot_le
    rw [hi]
    exact bot_le
  le_right i := by
    have hi : i.1 = ⊥ := le_antisymm i.2 bot_le
    rw [hi]
    exact bot_le
  left_monotone := fun _ _ _ ↦ le_rfl
  right_monotone := fun _ _ _ ↦ le_rfl
  forward_naturality := by
    intro i j hij sort value
    rw [C.map_self, C.map_self]
  step i := (not_lt_of_ge bot_le i.2).elim

end Bottom

section Successor

variable (P : ZigzagPrefix C j) (hj : ¬ IsMax j)

/-- Append a new top node to a prefix's dependent node family. -/
def appendNode (_hj : ¬ IsMax j) (next : ZigzagNode C) :
    Set.Iic (Order.succ j) → ZigzagNode C := fun i ↦
  if hi : i.1 ≤ j then
    P.node ⟨i.1, hi⟩
  else
    next

@[simp]
theorem appendNode_top (next : ZigzagNode C) :
    P.appendNode hj next ⟨Order.succ j, le_rfl⟩ = next := by
  have hnot : ¬ Order.succ j ≤ j := fun h ↦ hj (IsMax.of_succ_le h)
  simp [appendNode, hnot]

theorem appendNode_lt (next : ZigzagNode C)
    {i : J} (hi : i < Order.succ j) :
    P.appendNode hj next ⟨i, hi.le⟩ =
      P.node ⟨i, (Order.lt_succ_iff_of_not_isMax hj).mp hi⟩ := by
  simp [appendNode, (Order.lt_succ_iff_of_not_isMax hj).mp hi]

theorem appendNode_of_le (next : ZigzagNode C)
    {i : J} (hi : i ≤ j) :
    P.appendNode hj next ⟨i, hi.trans (Order.le_succ j)⟩ =
      P.node ⟨i, hi⟩ := by
  simp [appendNode, hi]

/-- The two successor triangles imply naturality of the adjacent forward
maps. -/
theorem forward_naturality_of_triangles
    (next : ZigzagNode C)
    (hleft : (P.node ⟨j, le_rfl⟩).left ≤ next.left)
    (hright : (P.node ⟨j, le_rfl⟩).right ≤ next.right)
    (backward : ElementaryEmbedding
      (C.model (P.node ⟨j, le_rfl⟩).right).toPrestructure
      (C.model next.left).toPrestructure)
    (hforwardBackward : backward.comp (P.node ⟨j, le_rfl⟩).forward =
      C.map hleft)
    (hbackwardForward : next.forward.comp backward = C.map hright) :
    ∀ sort value,
      C.map hright sort ((P.node ⟨j, le_rfl⟩).forward sort value) =
        next.forward sort (C.map hleft sort value) := by
  intro sort value
  have hback := congrArg
    (fun f : ElementaryEmbedding
        (C.model (P.node ⟨j, le_rfl⟩).right).toPrestructure
        (C.model next.right).toPrestructure ↦
      f sort ((P.node ⟨j, le_rfl⟩).forward sort value))
    hbackwardForward
  have hforw := congrArg
    (fun f : ElementaryEmbedding
        (C.model (P.node ⟨j, le_rfl⟩).left).toPrestructure
        (C.model next.left).toPrestructure ↦ f sort value)
    hforwardBackward
  exact hback.symm.trans (congrArg (next.forward sort) hforw)

theorem appendNode_left_monotone
    (next : ZigzagNode C)
    (hleft : (P.node ⟨j, le_rfl⟩).left ≤ next.left) :
    Monotone (fun i ↦ (P.appendNode hj next i).left) := by
  intro a b hab
  rcases a with ⟨a, haBound⟩
  rcases b with ⟨b, hbBound⟩
  have hab' : a ≤ b := hab
  by_cases hb : b ≤ j
  · have ha : a ≤ j := hab'.trans hb
    change (P.appendNode hj next ⟨a, haBound⟩).left ≤
      (P.appendNode hj next ⟨b, hbBound⟩).left
    rw [P.appendNode_of_le hj next ha, P.appendNode_of_le hj next hb]
    exact P.left_monotone
      (show (⟨a, ha⟩ : Set.Iic j) ≤ ⟨b, hb⟩ from hab)
  · have hbtop : b = Order.succ j :=
      (Order.le_succ_iff_eq_or_le.mp hbBound).resolve_right hb
    subst b
    by_cases ha : a ≤ j
    · change (P.appendNode hj next ⟨a, haBound⟩).left ≤
        (P.appendNode hj next ⟨Order.succ j, hbBound⟩).left
      rw [P.appendNode_of_le hj next ha, P.appendNode_top hj next]
      exact (P.left_monotone
        (show (⟨a, ha⟩ : Set.Iic j) ≤ ⟨j, le_rfl⟩ from ha)).trans hleft
    · have hatop : a = Order.succ j :=
        (Order.le_succ_iff_eq_or_le.mp haBound).resolve_right ha
      subst a
      rfl

theorem appendNode_right_monotone
    (next : ZigzagNode C)
    (hright : (P.node ⟨j, le_rfl⟩).right ≤ next.right) :
    Monotone (fun i ↦ (P.appendNode hj next i).right) := by
  intro a b hab
  rcases a with ⟨a, haBound⟩
  rcases b with ⟨b, hbBound⟩
  have hab' : a ≤ b := hab
  by_cases hb : b ≤ j
  · have ha : a ≤ j := hab'.trans hb
    change (P.appendNode hj next ⟨a, haBound⟩).right ≤
      (P.appendNode hj next ⟨b, hbBound⟩).right
    rw [P.appendNode_of_le hj next ha, P.appendNode_of_le hj next hb]
    exact P.right_monotone
      (show (⟨a, ha⟩ : Set.Iic j) ≤ ⟨b, hb⟩ from hab)
  · have hbtop : b = Order.succ j :=
      (Order.le_succ_iff_eq_or_le.mp hbBound).resolve_right hb
    subst b
    by_cases ha : a ≤ j
    · change (P.appendNode hj next ⟨a, haBound⟩).right ≤
        (P.appendNode hj next ⟨Order.succ j, hbBound⟩).right
      rw [P.appendNode_of_le hj next ha, P.appendNode_top hj next]
      exact (P.right_monotone
        (show (⟨a, ha⟩ : Set.Iic j) ≤ ⟨j, le_rfl⟩ from ha)).trans hright
    · have hatop : a = Order.succ j :=
        (Order.le_succ_iff_eq_or_le.mp haBound).resolve_right ha
      subst a
      rfl

theorem appendNode_le_left
    (next : ZigzagNode C) (hbound : Order.succ j ≤ next.left) :
    ∀ i : Set.Iic (Order.succ j), i.1 ≤ (P.appendNode hj next i).left := by
  intro i
  rcases i with ⟨i, hiBound⟩
  by_cases hi : i ≤ j
  · rw [P.appendNode_of_le hj next hi]
    exact P.le_left ⟨i, hi⟩
  · have hitop : i = Order.succ j :=
      (Order.le_succ_iff_eq_or_le.mp hiBound).resolve_right hi
    subst i
    rw [P.appendNode_top hj next]
    exact hbound

theorem appendNode_le_right
    (next : ZigzagNode C) (hbound : Order.succ j ≤ next.right) :
    ∀ i : Set.Iic (Order.succ j), i.1 ≤ (P.appendNode hj next i).right := by
  intro i
  rcases i with ⟨i, hiBound⟩
  by_cases hi : i ≤ j
  · rw [P.appendNode_of_le hj next hi]
    exact P.le_right ⟨i, hi⟩
  · have hitop : i = Order.succ j :=
      (Order.le_succ_iff_eq_or_le.mp hiBound).resolve_right hi
    subst i
    rw [P.appendNode_top hj next]
    exact hbound

omit [SuccOrder J] in
/-- Transport a pointwise forward-naturality square along equalities of its
endpoint nodes.  Keeping this transport abstract avoids dependent elimination
on the concrete piecewise node family. -/
theorem forward_naturality_congr
    {a b a' b' : ZigzagNode C}
    (ha : a = a') (hb : b = b')
    (hleft : a.left ≤ b.left) (hright : a.right ≤ b.right)
    (hleft' : a'.left ≤ b'.left) (hright' : a'.right ≤ b'.right)
    (h : ∀ sort value,
      C.map hright' sort (a'.forward sort value) =
        b'.forward sort (C.map hleft' sort value)) :
    ∀ sort value,
      C.map hright sort (a.forward sort value) =
        b.forward sort (C.map hleft sort value) := by
  subst a'
  subst b'
  simpa only using h

omit [SuccOrder J] in
/-- Transport a zigzag step along equalities of its endpoint nodes. -/
theorem isZigzagStep_congr
    {a b a' b' : ZigzagNode C}
    (ha : a = a') (hb : b = b')
    (hleft : a.left ≤ b.left) (hright : a.right ≤ b.right)
    (hleft' : a'.left ≤ b'.left) (hright' : a'.right ≤ b'.right)
    (h : IsZigzagStep C a' b' hleft' hright') :
    IsZigzagStep C a b hleft hright := by
  subst a'
  subst b'
  simpa only using h

theorem appendNode_forward_naturality
    (next : ZigzagNode C)
    (hleft : (P.node ⟨j, le_rfl⟩).left ≤ next.left)
    (hright : (P.node ⟨j, le_rfl⟩).right ≤ next.right)
    (backward : ElementaryEmbedding
      (C.model (P.node ⟨j, le_rfl⟩).right).toPrestructure
      (C.model next.left).toPrestructure)
    (hforwardBackward : backward.comp (P.node ⟨j, le_rfl⟩).forward =
      C.map hleft)
    (hbackwardForward : next.forward.comp backward = C.map hright) :
    ∀ {a b : Set.Iic (Order.succ j)} (hab : a ≤ b),
      ∀ sort value,
        C.map (P.appendNode_right_monotone hj next hright hab) sort
            ((P.appendNode hj next a).forward sort value) =
          (P.appendNode hj next b).forward sort
            (C.map (P.appendNode_left_monotone hj next hleft hab) sort value) := by
  intro a b hab
  rcases a with ⟨a, haBound⟩
  rcases b with ⟨b, hbBound⟩
  have hab' : a ≤ b := hab
  by_cases hb : b ≤ j
  · have ha : a ≤ j := hab'.trans hb
    have hnodeA := P.appendNode_of_le hj next ha
    have hnodeB := P.appendNode_of_le hj next hb
    let habOld : (⟨a, ha⟩ : Set.Iic j) ≤ ⟨b, hb⟩ := hab
    exact forward_naturality_congr (C := C) hnodeA hnodeB
      (P.appendNode_left_monotone hj next hleft hab)
      (P.appendNode_right_monotone hj next hright hab)
      (P.left_monotone habOld) (P.right_monotone habOld)
      (P.forward_naturality habOld)
  · have hbtop : b = Order.succ j :=
      (Order.le_succ_iff_eq_or_le.mp hbBound).resolve_right hb
    subst b
    by_cases ha : a ≤ j
    · have hnodeA := P.appendNode_of_le hj next ha
      have hnodeB : P.appendNode hj next ⟨Order.succ j, hbBound⟩ = next := by
        exact P.appendNode_top hj next
      let hleftOld : (P.node ⟨a, ha⟩).left ≤
          (P.node ⟨j, le_rfl⟩).left := P.left_monotone ha
      let hrightOld : (P.node ⟨a, ha⟩).right ≤
          (P.node ⟨j, le_rfl⟩).right := P.right_monotone ha
      have hold := P.forward_naturality
        (show (⟨a, ha⟩ : Set.Iic j) ≤ ⟨j, le_rfl⟩ from ha)
      have hstep := P.forward_naturality_of_triangles next hleft hright
        backward hforwardBackward hbackwardForward
      have hnat : ∀ sort value,
          C.map (hrightOld.trans hright) sort
              ((P.node ⟨a, ha⟩).forward sort value) =
            next.forward sort (C.map (hleftOld.trans hleft) sort value) := by
        intro sort value
        calc
          _ = C.map hright sort
              (C.map hrightOld sort
                ((P.node ⟨a, ha⟩).forward sort value)) := by
                rw [C.map_map hrightOld hright]
          _ = C.map hright sort
              ((P.node ⟨j, le_rfl⟩).forward sort
                (C.map hleftOld sort value)) :=
                  congrArg (C.map hright sort) (hold sort value)
          _ = next.forward sort
              (C.map hleft sort (C.map hleftOld sort value)) :=
                hstep sort (C.map hleftOld sort value)
          _ = next.forward sort
              (C.map (hleftOld.trans hleft) sort value) := by
                rw [C.map_map hleftOld hleft]
      exact forward_naturality_congr (C := C) hnodeA hnodeB
        (P.appendNode_left_monotone hj next hleft hab)
        (P.appendNode_right_monotone hj next hright hab)
        (hleftOld.trans hleft) (hrightOld.trans hright) hnat
    · have hatop : a = Order.succ j :=
        (Order.le_succ_iff_eq_or_le.mp haBound).resolve_right ha
      subst a
      have hnot : ¬ Order.succ j ≤ j := fun h ↦ hj (IsMax.of_succ_le h)
      have hnodeA : P.appendNode hj next ⟨Order.succ j, haBound⟩ = next := by
        simp [appendNode, hnot]
      have hnodeB : P.appendNode hj next ⟨Order.succ j, hbBound⟩ = next := by
        simp [appendNode, hnot]
      have hnat : ∀ sort value,
          C.map (show next.right ≤ next.right from le_rfl) sort
              (next.forward sort value) =
            next.forward sort
              (C.map (show next.left ≤ next.left from le_rfl) sort value) := by
        intro sort value
        rw [C.map_self, C.map_self]
      exact forward_naturality_congr (C := C) hnodeA hnodeB
        (P.appendNode_left_monotone hj next hleft hab)
        (P.appendNode_right_monotone hj next hright hab)
        le_rfl le_rfl hnat

theorem appendNode_step
    (next : ZigzagNode C)
    (hleft : (P.node ⟨j, le_rfl⟩).left ≤ next.left)
    (hright : (P.node ⟨j, le_rfl⟩).right ≤ next.right)
    (backward : ElementaryEmbedding
      (C.model (P.node ⟨j, le_rfl⟩).right).toPrestructure
      (C.model next.left).toPrestructure)
    (hforwardBackward : backward.comp (P.node ⟨j, le_rfl⟩).forward =
      C.map hleft)
    (hbackwardForward : next.forward.comp backward = C.map hright) :
    ∀ i : Set.Iio (Order.succ j),
      IsZigzagStep C
        (P.appendNode hj next ⟨i.1, i.2.le⟩)
        (P.appendNode hj next
          ⟨Order.succ i.1, Order.succ_le_of_lt i.2⟩)
        (P.appendNode_left_monotone hj next hleft (Order.le_succ i.1))
        (P.appendNode_right_monotone hj next hright (Order.le_succ i.1)) := by
  intro i
  rcases i with ⟨i, hiBound⟩
  by_cases hi : i < j
  · have hnodeI := P.appendNode_of_le hj next hi.le
    have hnodeSucc := P.appendNode_of_le hj next (Order.succ_le_of_lt hi)
    let hleftOld := P.left_monotone
      (show (⟨i, hi.le⟩ : Set.Iic j) ≤
        ⟨Order.succ i, Order.succ_le_of_lt hi⟩ from Order.le_succ i)
    let hrightOld := P.right_monotone
      (show (⟨i, hi.le⟩ : Set.Iic j) ≤
        ⟨Order.succ i, Order.succ_le_of_lt hi⟩ from Order.le_succ i)
    exact isZigzagStep_congr (C := C) hnodeI hnodeSucc
      (P.appendNode_left_monotone hj next hleft (Order.le_succ i))
      (P.appendNode_right_monotone hj next hright (Order.le_succ i))
      hleftOld hrightOld (P.step ⟨i, hi⟩)
  · have hieq : i = j := by
      exact le_antisymm
        ((Order.lt_succ_iff_of_not_isMax hj).mp hiBound)
        (not_lt.mp hi)
    subst i
    have hnodeJ := P.appendNode_of_le hj next (show j ≤ j from le_rfl)
    have hnodeNext :
        P.appendNode hj next
          ⟨Order.succ j, Order.succ_le_of_lt hiBound⟩ = next := by
      simpa only [Subsingleton.elim (Order.succ_le_of_lt hiBound) le_rfl] using
        P.appendNode_top hj next
    have hstep : IsZigzagStep C (P.node ⟨j, le_rfl⟩) next hleft hright :=
      ⟨backward, hforwardBackward, hbackwardForward⟩
    exact isZigzagStep_congr (C := C) hnodeJ hnodeNext
      (P.appendNode_left_monotone hj next hleft (Order.le_succ j))
      (P.appendNode_right_monotone hj next hright (Order.le_succ j))
      hleft hright hstep

/-- Extend a coherent prefix across one successor from bounded adjacent
zigzag data. -/
def succ
    (next : ZigzagNode C)
    (hboundLeft : Order.succ j ≤ next.left)
    (hboundRight : Order.succ j ≤ next.right)
    (hleft : (P.node ⟨j, le_rfl⟩).left ≤ next.left)
    (hright : (P.node ⟨j, le_rfl⟩).right ≤ next.right)
    (backward : ElementaryEmbedding
      (C.model (P.node ⟨j, le_rfl⟩).right).toPrestructure
      (C.model next.left).toPrestructure)
    (hforwardBackward : backward.comp (P.node ⟨j, le_rfl⟩).forward =
      C.map hleft)
    (hbackwardForward : next.forward.comp backward = C.map hright) :
    ZigzagPrefix C (Order.succ j) where
  node := P.appendNode hj next
  le_left := P.appendNode_le_left hj next hboundLeft
  le_right := P.appendNode_le_right hj next hboundRight
  left_monotone := P.appendNode_left_monotone hj next hleft
  right_monotone := P.appendNode_right_monotone hj next hright
  forward_naturality := P.appendNode_forward_naturality hj next hleft hright
    backward hforwardBackward hbackwardForward
  step := P.appendNode_step hj next hleft hright backward
    hforwardBackward hbackwardForward

@[simp]
theorem succ_restrict
    (next : ZigzagNode C)
    (hboundLeft : Order.succ j ≤ next.left)
    (hboundRight : Order.succ j ≤ next.right)
    (hleft : (P.node ⟨j, le_rfl⟩).left ≤ next.left)
    (hright : (P.node ⟨j, le_rfl⟩).right ≤ next.right)
    (backward : ElementaryEmbedding
      (C.model (P.node ⟨j, le_rfl⟩).right).toPrestructure
      (C.model next.left).toPrestructure)
    (hforwardBackward : backward.comp (P.node ⟨j, le_rfl⟩).forward =
      C.map hleft)
    (hbackwardForward : next.forward.comp backward = C.map hright) :
    (P.succ hj next hboundLeft hboundRight hleft hright backward
      hforwardBackward hbackwardForward).restrict (Order.le_succ j) = P := by
  apply ZigzagPrefix.ext
  funext i
  exact P.appendNode_of_le hj next i.2

end Successor

section RegularSuccessor

variable {cardinal : Cardinal.{max u v w x}}
  (C : RegularSaturatedChain.{u, v, w, x} L cardinal)
  [Nonempty cardinal.ord.ToType]

/-- The bounded saturated-chain successor theorem extends every coherent
prefix by one index. -/
theorem exists_succ_prefix
    {j : cardinal.ord.ToType} (P : ZigzagPrefix C.system j)
    (hj : ¬ IsMax j) :
    ∃ Q : ZigzagPrefix C.system (Order.succ j),
      Q.restrict (Order.le_succ j) = P := by
  obtain ⟨nextLeft, nextRight, hleft, hright,
      hboundLeft, hboundRight, backward, nextForward,
      hforwardBackward, hbackwardForward⟩ :=
    C.exists_zigzag_successor_above (Order.succ j)
      (P.node ⟨j, by simp⟩).forward
  let next : ZigzagNode C.system := {
    left := nextLeft
    right := nextRight
    forward := nextForward
  }
  refine ⟨P.succ hj next hboundLeft hboundRight hleft hright backward
    hforwardBackward hbackwardForward, ?_⟩
  exact P.succ_restrict hj next hboundLeft hboundRight hleft hright backward
    hforwardBackward hbackwardForward

/-- The successor restriction map of the prefix inverse system is
surjective.  This is exactly the successor field required by
`WellOrderInductionData.ofExists`. -/
theorem functor_map_succ_surjective
    (j : cardinal.ord.ToType) (hj : ¬ IsMax j) :
    Function.Surjective
      ((ZigzagPrefix.functor (C := C.system)).map
        (homOfLE (Order.le_succ j)).op) := by
  intro P
  obtain ⟨Q, hQ⟩ := exists_succ_prefix C P hj
  exact ⟨Q, by simpa only [ZigzagPrefix.functor] using hQ⟩

end RegularSuccessor

section RegularLimit

variable {cardinal : Cardinal.{max u v w x}}
  (C : RegularSaturatedChain.{u, v, w, x} L cardinal)

/-- Compatible families of coherent prefixes below a limit index. -/
abbrev LimitSections (j : cardinal.ord.ToType) :=
  ((OrderHom.Subtype.val (· ∈ Set.Iio j)).monotone.functor.op ⋙
    ZigzagPrefix.functor (C := C.system)).sections

/-- The prefix supplied by a compatible family at an index below the
limit. -/
def sectionPrefix {j : cardinal.ord.ToType} (x : LimitSections C j)
    (i : Set.Iio j) : ZigzagPrefix C.system i.1 :=
  x.val (Opposite.op i)

/-- The diagonal node of a compatible family of prefixes. -/
def sectionNode {j : cardinal.ord.ToType} (x : LimitSections C j)
    (i : Set.Iio j) : ZigzagNode C.system :=
  (sectionPrefix C x i).node ⟨i.1, by simp⟩

/-- Section compatibility says that every later prefix restricts to every
earlier one. -/
theorem sectionPrefix_restrict {j : cardinal.ord.ToType}
    (x : LimitSections C j) {i i' : Set.Iio j} (hii' : i ≤ i') :
    (sectionPrefix C x i').restrict hii' = sectionPrefix C x i := by
  simpa only [sectionPrefix, LimitSections, ZigzagPrefix.functor,
    Functor.comp_obj, Functor.comp_map] using
    (x.property ((homOfLE hii').op))

/-- A diagonal node may equally be read from any later prefix in the
compatible family. -/
theorem sectionNode_eq_node {j : cardinal.ord.ToType}
    (x : LimitSections C j) {i i' : Set.Iio j} (hii' : i ≤ i') :
    sectionNode C x i =
      (sectionPrefix C x i').node ⟨i.1, hii'⟩ := by
  have h := congrArg ZigzagPrefix.node (sectionPrefix_restrict C x hii')
  have hi := congrFun h ⟨i.1, by simp⟩
  exact hi.symm

theorem sectionNode_le_left {j : cardinal.ord.ToType}
    (x : LimitSections C j) (i : Set.Iio j) :
    i.1 ≤ (sectionNode C x i).left :=
  (sectionPrefix C x i).le_left ⟨i.1, by simp⟩

theorem sectionNode_le_right {j : cardinal.ord.ToType}
    (x : LimitSections C j) (i : Set.Iio j) :
    i.1 ≤ (sectionNode C x i).right :=
  (sectionPrefix C x i).le_right ⟨i.1, by simp⟩

theorem sectionNode_left_monotone {j : cardinal.ord.ToType}
    (x : LimitSections C j) :
    Monotone (fun i ↦ (sectionNode C x i).left) := by
  intro i i' hii'
  change (sectionNode C x i).left ≤ (sectionNode C x i').left
  rw [sectionNode_eq_node C x hii']
  exact (sectionPrefix C x i').left_monotone hii'

theorem sectionNode_right_monotone {j : cardinal.ord.ToType}
    (x : LimitSections C j) :
    Monotone (fun i ↦ (sectionNode C x i).right) := by
  intro i i' hii'
  change (sectionNode C x i).right ≤ (sectionNode C x i').right
  rw [sectionNode_eq_node C x hii']
  exact (sectionPrefix C x i').right_monotone hii'

theorem sectionNode_forward_naturality {j : cardinal.ord.ToType}
    (x : LimitSections C j) {i i' : Set.Iio j} (hii' : i ≤ i') :
    ∀ sort value,
      C.system.map (sectionNode_right_monotone C x hii') sort
          ((sectionNode C x i).forward sort value) =
        (sectionNode C x i').forward sort
          (C.system.map (sectionNode_left_monotone C x hii') sort value) := by
  exact forward_naturality_congr (C := C.system)
    (sectionNode_eq_node C x hii')
    (sectionNode_eq_node C x (i := i') (i' := i') le_rfl)
    (sectionNode_left_monotone C x hii')
    (sectionNode_right_monotone C x hii')
    ((sectionPrefix C x i').left_monotone hii')
    ((sectionPrefix C x i').right_monotone hii')
    ((sectionPrefix C x i').forward_naturality hii')

theorem sectionNode_step {j : cardinal.ord.ToType}
    (hj : Order.IsSuccLimit j) (x : LimitSections C j) (i : Set.Iio j) :
    IsZigzagStep C.system (sectionNode C x i)
      (sectionNode C x
        ⟨Order.succ i.1, (hj.succ_lt_iff).mpr i.2⟩)
      (sectionNode_left_monotone C x (Order.le_succ i.1))
      (sectionNode_right_monotone C x (Order.le_succ i.1)) := by
  have hnot : ¬ IsMax i.1 := not_isMax_iff.mpr ⟨j, i.2⟩
  have hisucc : i.1 < Order.succ i.1 :=
    Order.lt_succ_of_not_isMax hnot
  let s : Set.Iio j := ⟨Order.succ i.1, (hj.succ_lt_iff).mpr i.2⟩
  let oldI : Set.Iio s.1 := ⟨i.1, hisucc⟩
  exact isZigzagStep_congr (C := C.system)
    (sectionNode_eq_node C x (show i ≤ s from Order.le_succ i.1))
    (sectionNode_eq_node C x (i := s) (i' := s) le_rfl)
    (sectionNode_left_monotone C x (Order.le_succ i.1))
    (sectionNode_right_monotone C x (Order.le_succ i.1))
    ((sectionPrefix C x s).left_monotone (Order.le_succ i.1))
    ((sectionPrefix C x s).right_monotone (Order.le_succ i.1))
    ((sectionPrefix C x s).step oldI)

/-- The least upper stage of a family indexed below one chain ordinal.  The
regularity of the chain cardinal keeps the ordinal supremum inside the
index type. -/
noncomputable def supremumStage {j : cardinal.ord.ToType}
    (stage : Set.Iio j → cardinal.ord.ToType) : cardinal.ord.ToType :=
  Ordinal.ToType.mk ⟨iSup (fun i ↦ (stage i : Ordinal)),
    iSup_lt_ord_of_isRegular C.regular
      (Cardinal.mk_Iio_toType_ord_lt j)
      (fun i ↦ Ordinal.typein_lt_self (stage i))⟩

theorem le_supremumStage {j : cardinal.ord.ToType}
    (stage : Set.Iio j → cardinal.ord.ToType) (i : Set.Iio j) :
    stage i ≤ supremumStage C stage := by
  rw [← (Ordinal.ToType.mk).apply_symm_apply (stage i)]
  apply (Ordinal.ToType.mk).monotone
  exact Ordinal.le_iSup (fun i ↦ (stage i : Ordinal)) i

theorem supremumStage_isLUB {j : cardinal.ord.ToType}
    (stage : Set.Iio j → cardinal.ord.ToType) :
    IsLUB (Set.range stage) (supremumStage C stage) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact le_supremumStage C stage i
  · intro bound hbound
    rw [← (Ordinal.ToType.mk).apply_symm_apply bound]
    apply (Ordinal.ToType.mk).monotone
    change iSup (fun i ↦ (stage i : Ordinal)) ≤ (bound : Ordinal)
    apply Ordinal.iSup_le
    intro i
    exact (Ordinal.ToType.mk).symm.monotone (hbound ⟨i, rfl⟩)

theorem le_supremumStage_of_inflationary {j : cardinal.ord.ToType}
    (hj : Order.IsSuccLimit j)
    (stage : Set.Iio j → cardinal.ord.ToType)
    (hstage : ∀ i, i.1 ≤ stage i) :
    j ≤ supremumStage C stage := by
  apply hj.le_iff_forall_le.mpr
  intro i hi
  exact (hstage ⟨i, hi⟩).trans (le_supremumStage C stage ⟨i, hi⟩)

theorem forwardToBound_eq_of_le {j : cardinal.ord.ToType}
    (x : LimitSections C j) {bound k : cardinal.ord.ToType}
    (hbound : ∀ i, (sectionNode C x i).right ≤ bound)
    {i i' : Set.Iio j}
    (hii' : i ≤ i')
    (hi : k ≤ (sectionNode C x i).left)
    (hi' : k ≤ (sectionNode C x i').left) :
    ∀ sort value,
      C.system.map (hbound i) sort
          ((sectionNode C x i).forward sort
            (C.system.map hi sort value)) =
        C.system.map (hbound i') sort
          ((sectionNode C x i').forward sort
            (C.system.map hi' sort value)) := by
  intro sort value
  calc
      C.system.map (hbound i) sort
          ((sectionNode C x i).forward sort
            (C.system.map hi sort value)) =
        C.system.map (hbound i') sort
          (C.system.map (sectionNode_right_monotone C x hii') sort
            ((sectionNode C x i).forward sort
              (C.system.map hi sort value))) := by
                simpa only using (C.system.map_map
                  (sectionNode_right_monotone C x hii') (hbound i') sort
                  ((sectionNode C x i).forward sort
                    (C.system.map hi sort value))).symm
      _ = C.system.map (hbound i') sort
          ((sectionNode C x i').forward sort
            (C.system.map (sectionNode_left_monotone C x hii') sort
              (C.system.map hi sort value))) := by
                rw [sectionNode_forward_naturality C x hii']
      _ = C.system.map (hbound i') sort
          ((sectionNode C x i').forward sort
            (C.system.map hi' sort value)) := by
                congr 2
                simpa only using C.system.map_map hi
                  (sectionNode_left_monotone C x hii') sort value

/-- Two compatible forward maps give the same map from any common earlier
stage into a common right-hand bound. -/
theorem forwardToBound_eq {j : cardinal.ord.ToType}
    (x : LimitSections C j) {bound k : cardinal.ord.ToType}
    (hbound : ∀ i, (sectionNode C x i).right ≤ bound)
    {i i' : Set.Iio j}
    (hi : k ≤ (sectionNode C x i).left)
    (hi' : k ≤ (sectionNode C x i').left) :
    ∀ sort value,
      C.system.map (hbound i) sort
          ((sectionNode C x i).forward sort
            (C.system.map hi sort value)) =
        C.system.map (hbound i') sort
          ((sectionNode C x i').forward sort
            (C.system.map hi' sort value)) := by
  intro sort value
  rcases le_total i i' with hii' | hi'i
  · exact forwardToBound_eq_of_le C x hbound hii' hi hi' sort value
  · symm
    exact forwardToBound_eq_of_le C x hbound hi'i hi' hi sort value

/-- Choose one selected left stage above an arbitrary stage below the
selected-stage supremum. -/
noncomputable def cofinalIndex {j : cardinal.ord.ToType}
    (x : LimitSections C j) {leftSup : cardinal.ord.ToType}
    (hleftSup : IsLUB
      (Set.range fun i ↦ (sectionNode C x i).left) leftSup)
    (k : Set.Iio leftSup) : Set.Iio j :=
  Classical.choose <| by
    obtain ⟨stage, ⟨i, rfl⟩, hk, _⟩ :=
      hleftSup.exists_between k.2
    exact ⟨i, hk⟩

theorem lt_cofinalIndex_left {j : cardinal.ord.ToType}
    (x : LimitSections C j) {leftSup : cardinal.ord.ToType}
    (hleftSup : IsLUB
      (Set.range fun i ↦ (sectionNode C x i).left) leftSup)
    (k : Set.Iio leftSup) :
    k.1 < (sectionNode C x (cofinalIndex C x hleftSup k)).left :=
  Classical.choose_spec <| by
    obtain ⟨stage, ⟨i, rfl⟩, hk, _⟩ :=
      hleftSup.exists_between k.2
    exact ⟨i, hk⟩

/-- A map from an arbitrary stage below the left supremum into a common
right bound, obtained through a cofinal selected node. -/
noncomputable def cofinalLeg {j : cardinal.ord.ToType}
    (x : LimitSections C j) {leftSup rightBound : cardinal.ord.ToType}
    (hleftSup : IsLUB
      (Set.range fun i ↦ (sectionNode C x i).left) leftSup)
    (hrightBound : ∀ i, (sectionNode C x i).right ≤ rightBound)
    (k : Set.Iio leftSup) : ElementaryEmbedding
      (C.system.model k.1).toPrestructure
      (C.system.model rightBound).toPrestructure :=
  let i := cofinalIndex C x hleftSup k
  (C.system.map (hrightBound i)).comp
    ((sectionNode C x i).forward.comp
      (C.system.map (lt_cofinalIndex_left C x hleftSup k).le))

theorem cofinalLeg_eq {j : cardinal.ord.ToType}
    (x : LimitSections C j) {leftSup rightBound : cardinal.ord.ToType}
    (hleftSup : IsLUB
      (Set.range fun i ↦ (sectionNode C x i).left) leftSup)
    (hrightBound : ∀ i, (sectionNode C x i).right ≤ rightBound)
    (k : Set.Iio leftSup) (i : Set.Iio j)
    (hki : k.1 ≤ (sectionNode C x i).left) :
    cofinalLeg C x hleftSup hrightBound k =
      (C.system.map (hrightBound i)).comp
        ((sectionNode C x i).forward.comp (C.system.map hki)) := by
  apply ElementaryEmbedding.ext
  intro sort value
  exact forwardToBound_eq C x hrightBound
    (lt_cofinalIndex_left C x hleftSup k).le hki sort value

theorem cofinalLeg_naturality {j : cardinal.ord.ToType}
    (x : LimitSections C j) {leftSup rightBound : cardinal.ord.ToType}
    (hleftSup : IsLUB
      (Set.range fun i ↦ (sectionNode C x i).left) leftSup)
    (hrightBound : ∀ i, (sectionNode C x i).right ≤ rightBound)
    {k k' : Set.Iio leftSup} (hkk' : k ≤ k') :
    (cofinalLeg C x hleftSup hrightBound k').comp
        (C.system.map hkk') =
      cofinalLeg C x hleftSup hrightBound k := by
  let i := cofinalIndex C x hleftSup k'
  have hki' : k'.1 ≤ (sectionNode C x i).left :=
    (lt_cofinalIndex_left C x hleftSup k').le
  have hkk'' : k.1 ≤ k'.1 := hkk'
  have hki : k.1 ≤ (sectionNode C x i).left := hkk''.trans hki'
  rw [cofinalLeg_eq C x hleftSup hrightBound k' i hki']
  rw [cofinalLeg_eq C x hleftSup hrightBound k i hki]
  apply ElementaryEmbedding.ext
  intro sort value
  change C.system.map (hrightBound i) sort
      ((sectionNode C x i).forward sort
        (C.system.map hki' sort (C.system.map hkk' sort value))) =
    C.system.map (hrightBound i) sort
      ((sectionNode C x i).forward sort (C.system.map hki sort value))
  congr 2
  simpa only using C.system.map_map hkk' hki' sort value

/-- A compatible family of forward maps extends from the least upper left
stage into any common right bound.  If the left supremum is attained this is
one existing forward map; otherwise it is the categorical limit descent of
the cofinal legs. -/
theorem exists_forwardAtSupremum
    [C.system.toFunctor.IsWellOrderContinuous]
    {j : cardinal.ord.ToType}
    (hj : Order.IsSuccLimit j) (x : LimitSections C j)
    {leftSup rightBound : cardinal.ord.ToType}
    (hleftSup : IsLUB
      (Set.range fun i ↦ (sectionNode C x i).left) leftSup)
    (hrightBound : ∀ i, (sectionNode C x i).right ≤ rightBound) :
    ∃ forward : ElementaryEmbedding
        (C.system.model leftSup).toPrestructure
        (C.system.model rightBound).toPrestructure,
      ∀ i sort value,
        C.system.map (hrightBound i) sort
            ((sectionNode C x i).forward sort value) =
          forward sort (C.system.map (hleftSup.1 ⟨i, rfl⟩) sort value) := by
  classical
  by_cases hattained : leftSup ∈
      Set.range (fun i ↦ (sectionNode C x i).left)
  · obtain ⟨i₀, hi₀⟩ := hattained
    subst leftSup
    let forward := (C.system.map (hrightBound i₀)).comp
      (sectionNode C x i₀).forward
    refine ⟨forward, ?_⟩
    intro i sort value
    have hcommon : (sectionNode C x i).left ≤
        (sectionNode C x i₀).left := hleftSup.1 ⟨i, rfl⟩
    simpa only [forward, C.system.map_self] using
      forwardToBound_eq C x hrightBound (i := i) (i' := i₀)
        (k := (sectionNode C x i).left) le_rfl hcommon sort value
  · have hrange : (Set.range fun i ↦
        (sectionNode C x i).left).Nonempty := by
      obtain ⟨i, hi⟩ := hj.nonempty_Iio
      exact ⟨(sectionNode C x ⟨i, hi⟩).left, ⟨⟨i, hi⟩, rfl⟩⟩
    have hlimit : Order.IsSuccLimit leftSup :=
      hleftSup.isSuccLimit_of_notMem hrange hattained
    let forward := C.system.limitDesc hlimit
      (C.system.model rightBound)
      (cofinalLeg C x hleftSup hrightBound)
      (fun {_ _} h ↦ cofinalLeg_naturality C x hleftSup hrightBound h)
    refine ⟨forward, ?_⟩
    intro i sort value
    have hle : (sectionNode C x i).left ≤ leftSup :=
      hleftSup.1 ⟨i, rfl⟩
    have hlt : (sectionNode C x i).left < leftSup :=
      lt_of_le_of_ne hle (fun h ↦ hattained ⟨i, h⟩)
    let k : Set.Iio leftSup := ⟨(sectionNode C x i).left, hlt⟩
    have hleg := cofinalLeg_eq C x hleftSup hrightBound k i le_rfl
    have hdesc := C.system.limitDesc_comp hlimit
      (C.system.model rightBound)
      (cofinalLeg C x hleftSup hrightBound)
      (fun {_ _} h ↦ cofinalLeg_naturality C x hleftSup hrightBound h) k
    have hlegValue := congrArg
      (fun f : ElementaryEmbedding
          (C.system.model k.1).toPrestructure
          (C.system.model rightBound).toPrestructure ↦ f sort value) hleg
    have hdescValue := congrArg
      (fun f : ElementaryEmbedding
          (C.system.model k.1).toPrestructure
          (C.system.model rightBound).toPrestructure ↦ f sort value) hdesc
    have hfirst : C.system.map (hrightBound i) sort
          ((sectionNode C x i).forward sort value) =
        cofinalLeg C x hleftSup hrightBound k sort value := by
      calc
        C.system.map (hrightBound i) sort
            ((sectionNode C x i).forward sort value) =
          C.system.map (hrightBound i) sort
            ((sectionNode C x i).forward sort
              (C.system.map le_rfl sort value)) := by
                rw [C.system.map_self]
        _ = cofinalLeg C x hleftSup hrightBound k sort value := by
          simpa only [k] using hlegValue.symm
    have hsecond : cofinalLeg C x hleftSup hrightBound k sort value =
        forward sort (C.system.map hle sort value) := by
      simpa only [forward, k] using hdescValue.symm
    exact hfirst.trans hsecond

/-- Add a limit node above the diagonal nodes of a compatible family. -/
def appendLimitNode {j : cardinal.ord.ToType}
    (x : LimitSections C j) (next : ZigzagNode C.system) :
    Set.Iic j → ZigzagNode C.system := fun i ↦
  if hi : i.1 < j then sectionNode C x ⟨i.1, hi⟩ else next

@[simp]
theorem appendLimitNode_of_lt {j : cardinal.ord.ToType}
    (x : LimitSections C j) (next : ZigzagNode C.system)
    {i : cardinal.ord.ToType} (hi : i < j) :
    appendLimitNode C x next ⟨i, hi.le⟩ = sectionNode C x ⟨i, hi⟩ := by
  simp [appendLimitNode, hi]

@[simp]
theorem appendLimitNode_top {j : cardinal.ord.ToType}
    (x : LimitSections C j) (next : ZigzagNode C.system) :
    appendLimitNode C x next ⟨j, by simp⟩ = next := by
  simp [appendLimitNode]

theorem appendLimitNode_left_monotone {j : cardinal.ord.ToType}
    (x : LimitSections C j) (next : ZigzagNode C.system)
    (hleft : ∀ i, (sectionNode C x i).left ≤ next.left) :
    Monotone (fun i ↦ (appendLimitNode C x next i).left) := by
  rintro ⟨a, haBound⟩ ⟨b, hbBound⟩ hab
  have hab' : a ≤ b := hab
  change (appendLimitNode C x next ⟨a, haBound⟩).left ≤
    (appendLimitNode C x next ⟨b, hbBound⟩).left
  by_cases hb : b < j
  · have ha : a < j := lt_of_le_of_lt hab' hb
    rw [appendLimitNode_of_lt C x next ha,
      appendLimitNode_of_lt C x next hb]
    exact sectionNode_left_monotone C x hab
  · have hbtop : b = j := le_antisymm hbBound (not_lt.mp hb)
    subst b
    by_cases ha : a < j
    · rw [appendLimitNode_of_lt C x next ha, appendLimitNode_top C x next]
      exact hleft ⟨a, ha⟩
    · have hatop : a = j := le_antisymm haBound (not_lt.mp ha)
      subst a
      rfl

theorem appendLimitNode_right_monotone {j : cardinal.ord.ToType}
    (x : LimitSections C j) (next : ZigzagNode C.system)
    (hright : ∀ i, (sectionNode C x i).right ≤ next.right) :
    Monotone (fun i ↦ (appendLimitNode C x next i).right) := by
  rintro ⟨a, haBound⟩ ⟨b, hbBound⟩ hab
  have hab' : a ≤ b := hab
  change (appendLimitNode C x next ⟨a, haBound⟩).right ≤
    (appendLimitNode C x next ⟨b, hbBound⟩).right
  by_cases hb : b < j
  · have ha : a < j := lt_of_le_of_lt hab' hb
    rw [appendLimitNode_of_lt C x next ha,
      appendLimitNode_of_lt C x next hb]
    exact sectionNode_right_monotone C x hab
  · have hbtop : b = j := le_antisymm hbBound (not_lt.mp hb)
    subst b
    by_cases ha : a < j
    · rw [appendLimitNode_of_lt C x next ha, appendLimitNode_top C x next]
      exact hright ⟨a, ha⟩
    · have hatop : a = j := le_antisymm haBound (not_lt.mp ha)
      subst a
      rfl

theorem appendLimitNode_le_left {j : cardinal.ord.ToType}
    (x : LimitSections C j) (next : ZigzagNode C.system)
    (hjnext : j ≤ next.left) :
    ∀ i : Set.Iic j, i.1 ≤ (appendLimitNode C x next i).left := by
  rintro ⟨i, hiBound⟩
  by_cases hi : i < j
  · rw [appendLimitNode_of_lt C x next hi]
    exact sectionNode_le_left C x ⟨i, hi⟩
  · have hitop : i = j := le_antisymm hiBound (not_lt.mp hi)
    subst i
    rw [appendLimitNode_top C x next]
    exact hjnext

theorem appendLimitNode_le_right {j : cardinal.ord.ToType}
    (x : LimitSections C j) (next : ZigzagNode C.system)
    (hjnext : j ≤ next.right) :
    ∀ i : Set.Iic j, i.1 ≤ (appendLimitNode C x next i).right := by
  rintro ⟨i, hiBound⟩
  by_cases hi : i < j
  · rw [appendLimitNode_of_lt C x next hi]
    exact sectionNode_le_right C x ⟨i, hi⟩
  · have hitop : i = j := le_antisymm hiBound (not_lt.mp hi)
    subst i
    rw [appendLimitNode_top C x next]
    exact hjnext

theorem appendLimitNode_forward_naturality {j : cardinal.ord.ToType}
    (x : LimitSections C j) (next : ZigzagNode C.system)
    (hleft : ∀ i, (sectionNode C x i).left ≤ next.left)
    (hright : ∀ i, (sectionNode C x i).right ≤ next.right)
    (hnat : ∀ i sort value,
      C.system.map (hright i) sort
          ((sectionNode C x i).forward sort value) =
        next.forward sort (C.system.map (hleft i) sort value)) :
    ∀ {a b : Set.Iic j} (hab : a ≤ b), ∀ sort value,
      C.system.map
          (appendLimitNode_right_monotone C x next hright hab) sort
          ((appendLimitNode C x next a).forward sort value) =
        (appendLimitNode C x next b).forward sort
          (C.system.map
            (appendLimitNode_left_monotone C x next hleft hab) sort value) := by
  rintro ⟨a, haBound⟩ ⟨b, hbBound⟩ hab
  have hab' : a ≤ b := hab
  by_cases hb : b < j
  · have ha : a < j := lt_of_le_of_lt hab' hb
    have hnodeA := appendLimitNode_of_lt C x next ha
    have hnodeB := appendLimitNode_of_lt C x next hb
    let habOld : (⟨a, ha⟩ : Set.Iio j) ≤ ⟨b, hb⟩ := hab
    exact forward_naturality_congr (C := C.system) hnodeA hnodeB
      (appendLimitNode_left_monotone C x next hleft hab)
      (appendLimitNode_right_monotone C x next hright hab)
      (sectionNode_left_monotone C x habOld)
      (sectionNode_right_monotone C x habOld)
      (sectionNode_forward_naturality C x habOld)
  · have hbtop : b = j := le_antisymm hbBound (not_lt.mp hb)
    subst b
    by_cases ha : a < j
    · have hnodeA := appendLimitNode_of_lt C x next ha
      have hnodeB : appendLimitNode C x next ⟨j, hbBound⟩ = next := by
        exact appendLimitNode_top C x next
      exact forward_naturality_congr (C := C.system) hnodeA hnodeB
        (appendLimitNode_left_monotone C x next hleft hab)
        (appendLimitNode_right_monotone C x next hright hab)
        (hleft ⟨a, ha⟩) (hright ⟨a, ha⟩) (hnat ⟨a, ha⟩)
    · have hatop : a = j := le_antisymm haBound (not_lt.mp ha)
      subst a
      have hnodeA : appendLimitNode C x next ⟨j, haBound⟩ = next := by
        exact appendLimitNode_top C x next
      have hnodeB : appendLimitNode C x next ⟨j, hbBound⟩ = next := by
        exact appendLimitNode_top C x next
      have hidentity : ∀ sort value,
          C.system.map (show next.right ≤ next.right from le_rfl) sort
              (next.forward sort value) =
            next.forward sort
              (C.system.map (show next.left ≤ next.left from le_rfl) sort value) := by
        intro sort value
        rw [C.system.map_self, C.system.map_self]
      exact forward_naturality_congr (C := C.system) hnodeA hnodeB
        (appendLimitNode_left_monotone C x next hleft hab)
        (appendLimitNode_right_monotone C x next hright hab)
        le_rfl le_rfl hidentity

theorem appendLimitNode_step {j : cardinal.ord.ToType}
    (hj : Order.IsSuccLimit j) (x : LimitSections C j)
    (next : ZigzagNode C.system)
    (hleft : ∀ i, (sectionNode C x i).left ≤ next.left)
    (hright : ∀ i, (sectionNode C x i).right ≤ next.right) :
    ∀ i : Set.Iio j,
      IsZigzagStep C.system
        (appendLimitNode C x next ⟨i.1, by simpa using i.2.le⟩)
        (appendLimitNode C x next
          ⟨Order.succ i.1, by simpa using (hj.succ_lt_iff.mpr i.2).le⟩)
        (appendLimitNode_left_monotone C x next hleft
          (Order.le_succ i.1))
        (appendLimitNode_right_monotone C x next hright
          (Order.le_succ i.1)) := by
  intro i
  have hnodeI := appendLimitNode_of_lt C x next i.2
  have hsucc : Order.succ i.1 < j := (hj.succ_lt_iff).mpr i.2
  have hnodeSucc := appendLimitNode_of_lt C x next hsucc
  exact isZigzagStep_congr (C := C.system) hnodeI hnodeSucc
    (appendLimitNode_left_monotone C x next hleft (Order.le_succ i.1))
    (appendLimitNode_right_monotone C x next hright (Order.le_succ i.1))
    (sectionNode_left_monotone C x (Order.le_succ i.1))
    (sectionNode_right_monotone C x (Order.le_succ i.1))
    (sectionNode_step C hj x i)

/-- Assemble a coherent prefix at a limit index from a compatible family and
a verified top node. -/
def limit {j : cardinal.ord.ToType}
    (hj : Order.IsSuccLimit j) (x : LimitSections C j)
    (next : ZigzagNode C.system)
    (hjleft : j ≤ next.left) (hjright : j ≤ next.right)
    (hleft : ∀ i, (sectionNode C x i).left ≤ next.left)
    (hright : ∀ i, (sectionNode C x i).right ≤ next.right)
    (hnat : ∀ i sort value,
      C.system.map (hright i) sort
          ((sectionNode C x i).forward sort value) =
        next.forward sort (C.system.map (hleft i) sort value)) :
    ZigzagPrefix C.system j where
  node := appendLimitNode C x next
  le_left := appendLimitNode_le_left C x next hjleft
  le_right := appendLimitNode_le_right C x next hjright
  left_monotone := appendLimitNode_left_monotone C x next hleft
  right_monotone := appendLimitNode_right_monotone C x next hright
  forward_naturality := appendLimitNode_forward_naturality C x next
    hleft hright hnat
  step := appendLimitNode_step C hj x next hleft hright

@[simp]
theorem limit_restrict {j : cardinal.ord.ToType}
    (hj : Order.IsSuccLimit j) (x : LimitSections C j)
    (next : ZigzagNode C.system)
    (hjleft : j ≤ next.left) (hjright : j ≤ next.right)
    (hleft : ∀ i, (sectionNode C x i).left ≤ next.left)
    (hright : ∀ i, (sectionNode C x i).right ≤ next.right)
    (hnat : ∀ i sort value,
      C.system.map (hright i) sort
          ((sectionNode C x i).forward sort value) =
        next.forward sort (C.system.map (hleft i) sort value))
    (i : Set.Iio j) :
    (limit C hj x next hjleft hjright hleft hright hnat).restrict i.2.le =
      sectionPrefix C x i := by
  apply ZigzagPrefix.ext
  funext a
  have ha : a.1 < j := lt_of_le_of_lt a.2 i.2
  have hnode := appendLimitNode_of_lt C x next ha
  have hdiag := sectionNode_eq_node C x
    (i := (⟨a.1, ha⟩ : Set.Iio j)) (i' := i) a.2
  exact hnode.trans hdiag

/-- Every compatible family of prefixes below a limit index has a coherent
limit prefix. -/
theorem exists_limit_prefix
    [C.system.toFunctor.IsWellOrderContinuous]
    (j : cardinal.ord.ToType)
    (hj : Order.IsSuccLimit j) (x : LimitSections C j) :
    ∃ Q : ZigzagPrefix C.system j,
      ∀ (i : cardinal.ord.ToType) (hi : i < j),
        Q.restrict hi.le = x.val (Opposite.op (⟨i, hi⟩ : Set.Iio j)) := by
  let leftStage := supremumStage C
    (fun i ↦ (sectionNode C x i).left)
  let rightStage := supremumStage C
    (fun i ↦ (sectionNode C x i).right)
  have hleftLUB : IsLUB
      (Set.range fun i ↦ (sectionNode C x i).left) leftStage :=
    supremumStage_isLUB C _
  have hrightLUB : IsLUB
      (Set.range fun i ↦ (sectionNode C x i).right) rightStage :=
    supremumStage_isLUB C _
  let hleft : ∀ i, (sectionNode C x i).left ≤ leftStage :=
    fun i ↦ hleftLUB.1 ⟨i, rfl⟩
  let hright : ∀ i, (sectionNode C x i).right ≤ rightStage :=
    fun i ↦ hrightLUB.1 ⟨i, rfl⟩
  obtain ⟨forward, hnat⟩ :=
    exists_forwardAtSupremum C hj x hleftLUB hright
  let next : ZigzagNode C.system := {
    left := leftStage
    right := rightStage
    forward := forward
  }
  have hjleft : j ≤ next.left :=
    le_supremumStage_of_inflationary C hj _ (sectionNode_le_left C x)
  have hjright : j ≤ next.right :=
    le_supremumStage_of_inflationary C hj _ (sectionNode_le_right C x)
  refine ⟨limit C hj x next hjleft hjright hleft hright hnat, ?_⟩
  intro i hi
  exact limit_restrict C hj x next hjleft hjright hleft hright hnat
    ⟨i, hi⟩

/-- The limit lifting condition required by
`WellOrderInductionData.ofExists`. -/
theorem functor_map_limit_surjective
    [C.system.toFunctor.IsWellOrderContinuous]
    (j : cardinal.ord.ToType) (hj : Order.IsSuccLimit j)
    (x : LimitSections C j) :
    ∃ y : (ZigzagPrefix.functor (C := C.system)).obj (Opposite.op j),
      ∀ (i : cardinal.ord.ToType) (hi : i < j),
        (ZigzagPrefix.functor (C := C.system)).map
            (homOfLE hi.le).op y =
          x.val (Opposite.op (⟨i, hi⟩ : Set.Iio j)) := by
  obtain ⟨Q, hQ⟩ := exists_limit_prefix C j hj x
  exact ⟨Q, fun i hi ↦ by
    simpa only [ZigzagPrefix.functor] using hQ i hi⟩

/-- The prefix inverse system has both successor and nonzero-limit lifting
data, so Mathlib's transfinite section constructor applies. -/
noncomputable def inductionData
    [Nonempty cardinal.ord.ToType]
    [C.system.toFunctor.IsWellOrderContinuous] :
    (ZigzagPrefix.functor (C := C.system)).WellOrderInductionData :=
  Functor.WellOrderInductionData.ofExists
    (fun j hj ↦ functor_map_succ_surjective C j hj)
    (fun j hj x ↦ functor_map_limit_surjective C j hj x)

section GlobalSection

variable [Nonempty cardinal.ord.ToType]
  [C.system.toFunctor.IsWellOrderContinuous]
  [OrderBot cardinal.ord.ToType]

/-- The global compatible family of prefixes generated from one bottom
node. -/
noncomputable def fullSection (seed : ZigzagNode C.system) :
    (ZigzagPrefix.functor (C := C.system)).sections :=
  (inductionData C).sectionsMk (singleton (C := C.system) seed)

@[simp]
theorem fullSection_at_bot (seed : ZigzagNode C.system) :
    (fullSection C seed).val (Opposite.op (⊥ : cardinal.ord.ToType)) =
      singleton (C := C.system) seed :=
  (inductionData C).sectionsMk_val_op_bot _

end GlobalSection

section BackAndForth

/-- The diagonal node selected by a global compatible family of prefixes. -/
def fullNode
    (s : (ZigzagPrefix.functor (C := C.system)).sections)
    (i : cardinal.ord.ToType) : ZigzagNode C.system :=
  (s.val (Opposite.op i)).node ⟨i, by simp⟩

/-- Global section compatibility identifies a later prefix with the
restriction to every earlier index. -/
theorem fullPrefix_restrict
    (s : (ZigzagPrefix.functor (C := C.system)).sections)
    {i j : cardinal.ord.ToType} (hij : i ≤ j) :
    (s.val (Opposite.op j)).restrict hij = s.val (Opposite.op i) := by
  simpa only [ZigzagPrefix.functor] using
    (s.property ((homOfLE hij).op))

/-- A global diagonal node may be read from any later prefix. -/
theorem fullNode_eq_node
    (s : (ZigzagPrefix.functor (C := C.system)).sections)
    {i j : cardinal.ord.ToType} (hij : i ≤ j) :
    fullNode C s i = (s.val (Opposite.op j)).node ⟨i, hij⟩ := by
  have h := congrArg ZigzagPrefix.node (fullPrefix_restrict C s hij)
  have hi := congrFun h ⟨i, by simp⟩
  exact hi.symm

theorem fullNode_le_left
    (s : (ZigzagPrefix.functor (C := C.system)).sections)
    (i : cardinal.ord.ToType) :
    i ≤ (fullNode C s i).left :=
  by
    simpa only [fullNode] using
      (s.val (Opposite.op i)).le_left ⟨i, by simp⟩

theorem fullNode_le_right
    (s : (ZigzagPrefix.functor (C := C.system)).sections)
    (i : cardinal.ord.ToType) :
    i ≤ (fullNode C s i).right :=
  by
    simpa only [fullNode] using
      (s.val (Opposite.op i)).le_right ⟨i, by simp⟩

theorem fullNode_left_monotone
    (s : (ZigzagPrefix.functor (C := C.system)).sections) :
    Monotone (fun i ↦ (fullNode C s i).left) := by
  intro i j hij
  change (fullNode C s i).left ≤ (fullNode C s j).left
  rw [fullNode_eq_node C s hij]
  exact (s.val (Opposite.op j)).left_monotone hij

theorem fullNode_right_monotone
    (s : (ZigzagPrefix.functor (C := C.system)).sections) :
    Monotone (fun i ↦ (fullNode C s i).right) := by
  intro i j hij
  change (fullNode C s i).right ≤ (fullNode C s j).right
  rw [fullNode_eq_node C s hij]
  exact (s.val (Opposite.op j)).right_monotone hij

theorem fullNode_forward_naturality
    (s : (ZigzagPrefix.functor (C := C.system)).sections)
    {i j : cardinal.ord.ToType} (hij : i ≤ j) :
    ∀ sort value,
      C.system.map (fullNode_right_monotone C s hij) sort
          ((fullNode C s i).forward sort value) =
        (fullNode C s j).forward sort
          (C.system.map (fullNode_left_monotone C s hij) sort value) := by
  exact forward_naturality_congr (C := C.system)
    (fullNode_eq_node C s hij)
    (fullNode_eq_node C s (i := j) (j := j) le_rfl)
    (fullNode_left_monotone C s hij)
    (fullNode_right_monotone C s hij)
    ((s.val (Opposite.op j)).left_monotone hij)
    ((s.val (Opposite.op j)).right_monotone hij)
    ((s.val (Opposite.op j)).forward_naturality hij)

variable [NoMaxOrder cardinal.ord.ToType]

/-- Every adjacent pair of global diagonal nodes carries a zigzag witness. -/
theorem fullNode_step
    (s : (ZigzagPrefix.functor (C := C.system)).sections)
    (i : cardinal.ord.ToType) :
    IsZigzagStep C.system (fullNode C s i)
      (fullNode C s (Order.succ i))
      (fullNode_left_monotone C s (Order.le_succ i))
      (fullNode_right_monotone C s (Order.le_succ i)) := by
  have hi : i < Order.succ i :=
    Order.lt_succ_of_not_isMax (not_isMax i)
  exact isZigzagStep_congr (C := C.system)
    (fullNode_eq_node C s (Order.le_succ i))
    (fullNode_eq_node C s (i := Order.succ i)
      (j := Order.succ i) le_rfl)
    (fullNode_left_monotone C s (Order.le_succ i))
    (fullNode_right_monotone C s (Order.le_succ i))
    ((s.val (Opposite.op (Order.succ i))).left_monotone
      (Order.le_succ i))
    ((s.val (Opposite.op (Order.succ i))).right_monotone
      (Order.le_succ i))
    ((s.val (Opposite.op (Order.succ i))).step ⟨i, hi⟩)

/-- Choose the backward map from each adjacent zigzag witness. -/
noncomputable def fullBackward
    (s : (ZigzagPrefix.functor (C := C.system)).sections)
    (i : cardinal.ord.ToType) : ElementaryEmbedding
      (C.system.model (fullNode C s i).right).toPrestructure
      (C.system.model (fullNode C s (Order.succ i)).left).toPrestructure :=
  Classical.choose (fullNode_step C s i)

theorem fullBackward_comp_forward
    (s : (ZigzagPrefix.functor (C := C.system)).sections)
    (i : cardinal.ord.ToType) :
    (fullBackward C s i).comp (fullNode C s i).forward =
      C.system.map (fullNode_left_monotone C s (Order.le_succ i)) :=
  (Classical.choose_spec (fullNode_step C s i)).1

theorem forward_comp_fullBackward
    (s : (ZigzagPrefix.functor (C := C.system)).sections)
    (i : cardinal.ord.ToType) :
    (fullNode C s (Order.succ i)).forward.comp (fullBackward C s i) =
      C.system.map (fullNode_right_monotone C s (Order.le_succ i)) :=
  (Classical.choose_spec (fullNode_step C s i)).2

/-- The chosen adjacent backward maps are automatically natural.  The proof
cancels the injective forward map at the later successor and uses the two
forward naturality squares and the right-hand triangle identities. -/
theorem fullBackward_naturality
    (s : (ZigzagPrefix.functor (C := C.system)).sections)
    {i j : cardinal.ord.ToType} (hij : i ≤ j) :
    (C.system.map
        (fullNode_left_monotone C s (Order.succ_le_succ hij))).comp
        (fullBackward C s i) =
      (fullBackward C s j).comp
        (C.system.map (fullNode_right_monotone C s hij)) := by
  apply ElementaryEmbedding.ext
  intro sort value
  apply (fullNode C s (Order.succ j)).forward.toEmbedding.injective sort
  have hforward := fullNode_forward_naturality C s
    (Order.succ_le_succ hij) sort (fullBackward C s i sort value)
  have htriangleI := congrArg
    (fun f : ElementaryEmbedding
        (C.system.model (fullNode C s i).right).toPrestructure
        (C.system.model (fullNode C s (Order.succ i)).right).toPrestructure ↦
      f sort value)
    (forward_comp_fullBackward C s i)
  have htriangleJ := congrArg
    (fun f : ElementaryEmbedding
        (C.system.model (fullNode C s j).right).toPrestructure
        (C.system.model (fullNode C s (Order.succ j)).right).toPrestructure ↦
      f sort (C.system.map (fullNode_right_monotone C s hij) sort value))
    (forward_comp_fullBackward C s j)
  have htriangleIValue :
      (fullNode C s (Order.succ i)).forward sort
          (fullBackward C s i sort value) =
        C.system.map
          (fullNode_right_monotone C s (Order.le_succ i)) sort value := by
    simpa only [ElementaryEmbedding.comp] using htriangleI
  have htriangleJValue :
      (fullNode C s (Order.succ j)).forward sort
          (fullBackward C s j sort
            (C.system.map (fullNode_right_monotone C s hij) sort value)) =
        C.system.map
          (fullNode_right_monotone C s (Order.le_succ j)) sort
          (C.system.map (fullNode_right_monotone C s hij) sort value) := by
    simpa only [ElementaryEmbedding.comp] using htriangleJ
  calc
    (fullNode C s (Order.succ j)).forward sort
        (C.system.map
          (fullNode_left_monotone C s (Order.succ_le_succ hij)) sort
          (fullBackward C s i sort value)) =
      C.system.map
          (fullNode_right_monotone C s (Order.succ_le_succ hij)) sort
          ((fullNode C s (Order.succ i)).forward sort
            (fullBackward C s i sort value)) := hforward.symm
    _ = C.system.map
          (fullNode_right_monotone C s (Order.succ_le_succ hij)) sort
          (C.system.map
            (fullNode_right_monotone C s (Order.le_succ i)) sort value) := by
      rw [htriangleIValue]
    _ = C.system.map
          ((fullNode_right_monotone C s (Order.le_succ i)).trans
            (fullNode_right_monotone C s (Order.succ_le_succ hij))) sort
          value := by
      rw [C.system.map_map]
    _ = C.system.map
          ((fullNode_right_monotone C s hij).trans
            (fullNode_right_monotone C s (Order.le_succ j))) sort
          value := by
      congr 1
    _ = C.system.map
          (fullNode_right_monotone C s (Order.le_succ j)) sort
          (C.system.map (fullNode_right_monotone C s hij) sort value) := by
      rw [C.system.map_map]
    _ = (fullNode C s (Order.succ j)).forward sort
          (fullBackward C s j sort
            (C.system.map (fullNode_right_monotone C s hij) sort value)) :=
      htriangleJValue.symm

/-- A global compatible section of coherent prefixes canonically yields the
`BackAndForth` datum used by the union automorphism theorem. -/
noncomputable def backAndForthOfFullSection
    (s : (ZigzagPrefix.functor (C := C.system)).sections) :
    C.system.BackAndForth where
  left i := (fullNode C s i).left
  right i := (fullNode C s i).right
  le_left := fullNode_le_left C s
  le_right := fullNode_le_right C s
  left_monotone := fullNode_left_monotone C s
  right_monotone := fullNode_right_monotone C s
  forward i := (fullNode C s i).forward
  backward := fullBackward C s
  forward_naturality := by
    intro i j hij
    apply ElementaryEmbedding.ext
    exact fullNode_forward_naturality C s hij
  backward_naturality := fullBackward_naturality C s
  forward_backward := fullBackward_comp_forward C s
  backward_forward := forward_comp_fullBackward C s

variable [Nonempty cardinal.ord.ToType]
  [C.system.toFunctor.IsWellOrderContinuous]
  [OrderBot cardinal.ord.ToType]

/-- The transfinite section generated by a seed produces a coherent
back-and-forth on the entire regular chain. -/
noncomputable def backAndForth (seed : ZigzagNode C.system) :
    C.system.BackAndForth :=
  backAndForthOfFullSection C (fullSection C seed)

omit [NoMaxOrder cardinal.ord.ToType] in
@[simp]
theorem fullNode_fullSection_bot (seed : ZigzagNode C.system) :
    fullNode C (fullSection C seed) ⊥ = seed := by
  simp [fullNode, fullSection_at_bot, singleton]

omit [Nonempty cardinal.ord.ToType]
    [C.system.toFunctor.IsWellOrderContinuous]
    [OrderBot cardinal.ord.ToType] in
/-- A mapping prescribed at any diagonal node survives at the diagonal index
equal to that node's left stage.  This is the bridge from a local
saturated-extension map to the automorphism of the whole union. -/
theorem backAndForthOfFullSection_forward_maps_node
    (s : (ZigzagPrefix.functor (C := C.system)).sections)
    (i : cardinal.ord.ToType)
    (hnode : (fullNode C s i).left ≤ (fullNode C s i).right)
    (sort : L.SortType)
    (source target :
      (C.system.model (fullNode C s i).left).Carrier sort)
    (hmap : (fullNode C s i).forward sort source =
      C.system.map hnode sort target) :
    let B := backAndForthOfFullSection C s
    B.forward (fullNode C s i).left sort
        (C.system.map (B.le_left (fullNode C s i).left) sort source) =
      C.system.map (B.le_right (fullNode C s i).left) sort target := by
  let B := backAndForthOfFullSection C s
  let node := fullNode C s i
  let hi : i ≤ node.left := fullNode_le_left C s i
  have hnat := fullNode_forward_naturality C s hi sort source
  change (fullNode C s node.left).forward sort
      (C.system.map (fullNode_le_left C s node.left) sort source) =
    C.system.map (fullNode_le_right C s node.left) sort target
  calc
    (fullNode C s node.left).forward sort
        (C.system.map (fullNode_le_left C s node.left) sort source) =
      (fullNode C s node.left).forward sort
        (C.system.map
          (fullNode_left_monotone C s hi) sort
          source) := by
      congr 2
    _ = C.system.map
          (fullNode_right_monotone C s hi) sort
          (node.forward sort source) := hnat.symm
    _ = C.system.map
          (fullNode_right_monotone C s hi) sort
          (C.system.map hnode sort target) := by rw [hmap]
    _ = C.system.map
          (hnode.trans (fullNode_right_monotone C s hi)) sort
          target := by
      rw [C.system.map_map]
    _ = C.system.map (fullNode_le_right C s node.left) sort target := by
      congr 1

omit [Nonempty cardinal.ord.ToType]
    [C.system.toFunctor.IsWellOrderContinuous]
    [OrderBot cardinal.ord.ToType] in
/-- Version of `backAndForthOfFullSection_forward_maps_node` expressed through
an identified diagonal node, avoiding any casts in downstream seed data. -/
theorem backAndForthOfFullSection_forward_maps_eq_node
    (s : (ZigzagPrefix.functor (C := C.system)).sections)
    (i : cardinal.ord.ToType) (seed : ZigzagNode C.system)
    (hseedNode : fullNode C s i = seed)
    (hseed : seed.left ≤ seed.right)
    (sort : L.SortType)
    (source target : (C.system.model seed.left).Carrier sort)
    (hmap : seed.forward sort source = C.system.map hseed sort target) :
    let B := backAndForthOfFullSection C s
    B.forward seed.left sort
        (C.system.map (B.le_left seed.left) sort source) =
      C.system.map (B.le_right seed.left) sort target := by
  subst seed
  exact backAndForthOfFullSection_forward_maps_node C s i hseed sort
    source target hmap

/-- The raw union of a well-order-continuous regular saturated chain is
strongly homogeneous at the chain cardinal. -/
theorem unionStructure_isStronglyHomogeneous :
    IsStronglyHomogeneous C.unionStructure cardinal := by
  intro Parameters hcard source target hsame
  obtain ⟨stage, later, hlater, stageSource, stageTarget, embedding,
      hsource, htarget, hembedding⟩ :=
    C.exists_later_embedding_mapping source target hcard hsame
  let seed : ZigzagNode C.system := {
    left := stage
    right := later
    forward := embedding
  }
  let B := backAndForth C seed
  refine ⟨B.unionIsomorphism, ?_⟩
  intro sort name
  rw [← hsource sort name, ← htarget sort name]
  apply B.unionIsomorphism_apply_stage_eq
  let s := fullSection C seed
  have hseedNode : fullNode C s ⊥ = seed := by
    simpa only [s] using fullNode_fullSection_bot C seed
  have hresult := backAndForthOfFullSection_forward_maps_eq_node C s ⊥
    seed hseedNode hlater sort (stageSource sort name)
      (stageTarget sort name) (hembedding sort name)
  simpa only [B, backAndForth, s] using hresult

end BackAndForth

end RegularLimit

end ZigzagPrefix

end RegularSaturatedChain

namespace HomogeneousChainConstruction

variable {L : Signature.{u, v, w}}

/-- The canonical regular saturated-successor chain has a strongly
homogeneous union. -/
theorem regularChain_unionStructure_isStronglyHomogeneous
    (M : Structure.{u, v, w, x} L)
    (cardinal : Cardinal.{max u v w x})
    (regular : cardinal.IsRegular) :
    IsStronglyHomogeneous
      (regularChain M cardinal regular).unionStructure cardinal := by
  letI : Nonempty cardinal.ord.ToType :=
    Ordinal.nonempty_toType_iff.mpr regular.ord_pos.ne'
  letI : OrderBot cardinal.ord.ToType :=
    Ordinal.toTypeOrderBot regular.ord_pos.ne'
  letI : NoMaxOrder cardinal.ord.ToType :=
    Cardinal.noMaxOrder regular.aleph0_le
  let C := regularChain M cardinal regular
  letI : C.system.toFunctor.IsWellOrderContinuous := by
    simpa only [C] using
      regularChain_system_isWellOrderContinuous M cardinal regular
  exact RegularSaturatedChain.ZigzagPrefix.unionStructure_isStronglyHomogeneous C

/-- The chain stored in the canonical extension is the canonical regular
saturated-successor chain itself. -/
theorem regularChainExtension_chain
    (M : Structure.{u, v, w, x} L)
    (cardinal : Cardinal.{max u v w x})
    (regular : cardinal.IsRegular) :
    (regularChainExtension M cardinal regular).chain =
      regularChain M cardinal regular := by
  rfl

/-- Every model embeds elementarily into an explicit saturated, strongly
homogeneous model of the same theory, built as the regular union of canonical
saturated successors. -/
noncomputable def regularChainUniversalDomain
    (M : Structure.{u, v, w, x} L) (theory : Theory L)
    (hmodels : Theory.Models theory M.toPrestructure)
    (cardinal : Cardinal.{max u v w x})
    (regular : cardinal.IsRegular) :
    UniversalDomain.{u, v, w, max u v w x} L theory cardinal := by
  let E := regularChainExtension M cardinal regular
  refine {
    model := E.chain.unionStructure
    models := ?_
    saturated := E.isSaturated
    stronglyHomogeneous := ?_
  }
  · exact (E.embedding.models_iff theory).mp hmodels
  · rw [show E.chain = regularChain M cardinal regular from
      regularChainExtension_chain M cardinal regular]
    exact regularChain_unionStructure_isStronglyHomogeneous
      M cardinal regular

/-- Every model of a theory has a saturated, strongly homogeneous universal
domain at each requested infinite cardinal.  The construction runs the
regular chain at the successor cardinal and restricts both properties back to
the requested cardinal. -/
noncomputable def universalDomain
    (M : Structure.{u, v, w, x} L) (theory : Theory L)
    (hmodels : Theory.Models theory M.toPrestructure)
    (cardinal : Cardinal.{max u v w x}) (hinfinite : ℵ₀ ≤ cardinal) :
    UniversalDomain.{u, v, w, max u v w x} L theory cardinal := by
  let larger := Order.succ cardinal
  let regular : larger.IsRegular := Cardinal.isRegular_succ hinfinite
  let U := regularChainUniversalDomain M theory hmodels larger regular
  exact {
    model := U.model
    models := U.models
    saturated := U.saturated.mono (Order.le_succ cardinal)
    stronglyHomogeneous :=
      U.stronglyHomogeneous.mono (Order.le_succ cardinal)
  }

/-- The source model's canonical elementary embedding into its general
universal domain. -/
noncomputable def universalDomainEmbedding
    (M : Structure.{u, v, w, x} L) (theory : Theory L)
    (hmodels : Theory.Models theory M.toPrestructure)
    (cardinal : Cardinal.{max u v w x}) (hinfinite : ℵ₀ ≤ cardinal) :
    ElementaryEmbedding M.toPrestructure
      (universalDomain M theory hmodels cardinal hinfinite).model.toPrestructure :=
  (regularChainExtension M (Order.succ cardinal)
    (Cardinal.isRegular_succ hinfinite)).embedding

end HomogeneousChainConstruction

end

end ContinuousLogic
