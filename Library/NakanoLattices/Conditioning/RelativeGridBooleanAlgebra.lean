import NakanoLattices.Conditioning.RelativeGridCompletion

/-! Boolean operations on the metric completion of relative grids. -/

namespace NakanoLattices.RelativeGridCompletion

open UniformSpace Set
open scoped Classical ENNReal

noncomputable section

variable {C : Type*} [CompleteBooleanAlgebra C]
  (μ : BooleanSigmaMeasureData C (fun a : ℕ → C => ⨆ n, a n)) (hμ : μ.mass ⊤ ≠ ∞)
  (H : BooleanSubalgebra C) (hH : IsCountableSupClosed (fun a : ℕ → C => ⨆ n, a n) H)

local notation "Grid" => RelativeGridPresentation C
local notation "P" => RelativeGridCompletion μ hμ H hH
local notation "put" => ofGrid μ hμ H hH
local notation "cap" => intersection μ hμ H hH
local notation "neg" => complement μ hμ H hH

/-- The empty event in the completion. -/
def empty : P := put ⟨⊤, ⊤, ∅⟩

local notation "zero" => empty μ hμ H hH

/-- Union is expressed using intersection and complement. -/
def union (a b : P) : P := neg (cap (neg a) (neg b))

local notation "cup" => union μ hμ H hH

theorem empty_of_partition (L R : Finpartition (⊤ : C)) :
    zero = put ⟨L, R, ∅⟩ :=
  ofGrid_refine μ hμ H hH ⟨⊤, ⊤, ∅⟩ le_top le_top

theorem intersection_sameGrid (L R : Finpartition (⊤ : C))
    (A B : RelativeGridEvent L R) :
    cap (put ⟨L, R, A⟩) (put ⟨L, R, B⟩) = put ⟨L, R, A ∩ B⟩ := by
  let a : Grid := ⟨L, R, A⟩
  let b : Grid := ⟨L, R, B⟩
  rw [show put ⟨L, R, A⟩ = put a from rfl, show put ⟨L, R, B⟩ = put b from rfl,
    intersection_ofGrid]
  have ha : L ≤ a.left := le_rfl
  have har : R ≤ a.right := le_rfl
  have hb : L ≤ b.left := le_rfl
  have hbr : R ≤ b.right := le_rfl
  refine (ofGrid_refine μ hμ H hH _ (le_inf ha hb) (le_inf har hbr)).trans ?_
  apply congrArg (fun E : RelativeGridEvent L R => put ⟨L, R, E⟩)
  simpa only [a, b, relativeGridRefine_id] using
    RelativeGridPresentation.refine_intersection a b ha har hb hbr

theorem continuous_intersection : Continuous (fun x : P × P => cap x.1 x.2) :=
  Completion.continuous_map₂ continuous_fst continuous_snd

theorem continuous_union : Continuous (fun x : P × P => cup x.1 x.2) :=
  (continuous_complement μ hμ H hH).comp ((continuous_intersection μ hμ H hH).comp
    (((continuous_complement μ hμ H hH).comp continuous_fst).prodMk
      ((continuous_complement μ hμ H hH).comp continuous_snd)))

/-- Boolean identities involve only finitely many inputs. Normalize those inputs on
one grid, check the identity cell by cell, and pass it through the completion. -/
private inductive Formula (ι : Type*)
  | var (i : ι)
  | empty
  | compl (f : Formula ι)
  | inter (f g : Formula ι)

private def Formula.eval {ι X : Type*} (emptyValue : X) (negation : X → X) (meet : X → X → X)
    (x : ι → X) : Formula ι → X
  | .var i => x i
  | .empty => emptyValue
  | .compl f => negation (f.eval emptyValue negation meet x)
  | .inter f g => meet (f.eval emptyValue negation meet x) (g.eval emptyValue negation meet x)

private def Formula.union {ι : Type*} (f g : Formula ι) : Formula ι :=
  .compl (.inter (.compl f) (.compl g))

private theorem eval_continuous {ι : Type*} (f : Formula ι) :
    Continuous (fun x : ι → P => f.eval zero neg cap x) := by
  induction f with
  | var i => exact continuous_apply i
  | empty => exact continuous_const
  | compl f ih => exact (continuous_complement μ hμ H hH).comp ih
  | inter f g ihf ihg => exact (continuous_intersection μ hμ H hH).comp (ihf.prodMk ihg)

private theorem eval_on_grid {ι : Type*} (f : Formula ι) (x : ι → Grid)
    (L R : Finpartition (⊤ : C)) (hL : ∀ i, L ≤ (x i).left) (hR : ∀ i, R ≤ (x i).right) :
    f.eval zero neg cap (fun i => put (x i)) =
      put ⟨L, R, f.eval ∅ Compl.compl (· ∩ ·)
        (fun i => relativeGridRefine (hL i) (hR i) (x i).event)⟩ := by
  induction f with
  | var i => exact ofGrid_refine μ hμ H hH _ (hL i) (hR i)
  | empty => exact empty_of_partition μ hμ H hH L R
  | compl f ih => simp only [Formula.eval, ih, complement_ofGrid]; rfl
  | inter f g ihf ihg => simp only [Formula.eval, ihf, ihg, intersection_sameGrid]

private theorem mem_eval {ι X : Type*} (f : Formula ι) (x : ι → Set X) (p : X) :
    p ∈ f.eval ∅ Compl.compl (· ∩ ·) x ↔
      f.eval False Not And (fun i => p ∈ x i) := by
  induction f with
  | var i => rfl
  | empty => rfl
  | compl f ih => exact not_congr ih
  | inter f g ihf ihg => exact and_congr ihf ihg

private theorem equation {ι : Type*} [Fintype ι] (f g : Formula ι)
    (h : ∀ x : ι → Prop, f.eval False Not And x = g.eval False Not And x)
    (x : ι → P) : f.eval zero neg cap x = g.eval zero neg cap x := by
  have hd : DenseRange (fun y : ι → MetricRelativeGrid μ hμ H hH => fun i => put (y i)) :=
    DenseRange.piMap (fun _ => denseRange_ofGrid μ hμ H hH)
  refine hd.induction_on x
    (isClosed_eq (eval_continuous μ hμ H hH f) (eval_continuous μ hμ H hH g)) ?_
  intro y
  let L := Finset.univ.inf (fun i => (y i : Grid).left)
  let R := Finset.univ.inf (fun i => (y i : Grid).right)
  have hL (i : ι) : L ≤ (y i : Grid).left := Finset.inf_le (Finset.mem_univ i)
  have hR (i : ι) : R ≤ (y i : Grid).right := Finset.inf_le (Finset.mem_univ i)
  rw [eval_on_grid μ hμ H hH f y L R hL hR, eval_on_grid μ hμ H hH g y L R hL hR]
  apply congrArg (fun E : RelativeGridEvent L R => put ⟨L, R, E⟩)
  ext p
  rw [mem_eval, mem_eval, h]

theorem intersection_self (a : P) : cap a a = a :=
  equation μ hμ H hH (.inter (.var ()) (.var ())) (.var ())
    (fun x => and_self (x ())) (fun _ => a)

theorem intersection_comm (a b : P) : cap a b = cap b a :=
  equation μ hμ H hH (.inter (.var (0 : Fin 2)) (.var 1)) (.inter (.var 1) (.var 0))
    (fun _ => propext and_comm) ![a, b]

theorem intersection_assoc (a b c : P) : cap (cap a b) c = cap a (cap b c) :=
  equation μ hμ H hH (.inter (.inter (.var (0 : Fin 3)) (.var 1)) (.var 2))
    (.inter (.var 0) (.inter (.var 1) (.var 2))) (fun _ => propext and_assoc) ![a, b, c]

theorem intersection_empty (a : P) : cap a zero = zero :=
  equation μ hμ H hH (.inter (.var ()) .empty) .empty
    (fun x => and_false (x ())) (fun _ => a)

theorem intersection_full (a : P) : cap a (neg zero) = a :=
  equation μ hμ H hH (.inter (.var ()) (.compl .empty)) (.var ())
    (fun _ => propext (and_iff_left not_false)) (fun _ => a)

theorem complement_complement (a : P) : neg (neg a) = a :=
  equation μ hμ H hH (.compl (.compl (.var ()))) (.var ())
    (fun _ => propext not_not) (fun _ => a)

theorem intersection_complement (a : P) : cap a (neg a) = zero :=
  equation μ hμ H hH (.inter (.var ()) (.compl (.var ()))) .empty
    (fun x => propext (and_not_self_iff (x ()))) (fun _ => a)

theorem intersection_union_absorb (a b : P) : cap a (cup a b) = a :=
  equation μ hμ H hH (.inter (.var (0 : Fin 2)) (.union (.var 0) (.var 1))) (.var 0)
    (fun _ => propext (by simp only [Formula.eval, Formula.union]; tauto)) ![a, b]

theorem union_comm (a b : P) : cup a b = cup b a := by
  unfold union
  rw [intersection_comm μ hμ H hH (neg a)]

theorem union_self (a : P) : cup a a = a := by
  unfold union
  rw [intersection_self, complement_complement]

theorem union_complement (a : P) : cup a (neg a) = neg zero := by
  unfold union
  rw [complement_complement, intersection_comm, intersection_complement]

theorem intersection_union_distrib (a b c : P) :
    cap (cup a b) c = cup (cap a c) (cap b c) :=
  equation μ hμ H hH (.inter (.union (.var (0 : Fin 3)) (.var 1)) (.var 2))
    (.union (.inter (.var 0) (.var 2)) (.inter (.var 1) (.var 2)))
    (fun _ => propext (by simp only [Formula.eval, Formula.union]; tauto)) ![a, b, c]

theorem union_intersection_distrib (a b c : P) :
    cup a (cap b c) = cap (cup a b) (cup a c) :=
  equation μ hμ H hH (.union (.var (0 : Fin 3)) (.inter (.var 1) (.var 2)))
    (.inter (.union (.var 0) (.var 1)) (.union (.var 0) (.var 2)))
    (fun _ => propext (by simp only [Formula.eval, Formula.union]; tauto)) ![a, b, c]

/-- The completion inherits the Boolean order from intersection. -/
instance instBooleanAlgebra : BooleanAlgebra P where
  le a b := cap a b = a
  le_refl := intersection_self μ hμ H hH
  le_trans a b c hab hbc := by
    change cap a b = a at hab
    change cap b c = b at hbc
    rw [← hab, intersection_assoc, hbc]
  le_antisymm a b hab hba := by
    change cap a b = a at hab
    change cap b a = b at hba
    rw [← hab, intersection_comm, hba]
  inf := cap
  sup := cup
  compl := neg
  bot := zero
  top := neg zero
  inf_le_left a b := by
    rw [intersection_comm _ _ _ _ (cap a b), ← intersection_assoc, intersection_self]
  inf_le_right a b := by
    rw [intersection_assoc, intersection_self]
  le_inf a b c hab hac := by
    change cap a b = a at hab
    change cap a c = a at hac
    rw [← intersection_assoc, hab, hac]
  le_sup_left := intersection_union_absorb μ hμ H hH
  le_sup_right a b := by
    rw [union_comm, intersection_union_absorb]
  sup_le a b c hac hbc := by
    change cap a c = a at hac
    change cap b c = b at hbc
    rw [intersection_union_distrib, hac, hbc]
  le_sup_inf a b c := by
    change cap (cap (cup a b) (cup a c)) (cup a (cap b c)) = cap (cup a b) (cup a c)
    rw [union_intersection_distrib, intersection_self]
  inf_compl_le_bot a := by
    change cap (cap a (neg a)) zero = cap a (neg a)
    rw [intersection_complement, intersection_self]
  top_le_sup_compl a := by
    change cap (neg zero) (cup a (neg a)) = neg zero
    rw [union_complement, intersection_self]
  le_top := intersection_full μ hμ H hH
  bot_le a := by
    rw [intersection_comm, intersection_empty]
  sdiff_eq _ _ := rfl
  himp_eq _ _ := rfl

theorem union_sameGrid (L R : Finpartition (⊤ : C)) (A B : RelativeGridEvent L R) :
    put ⟨L, R, A⟩ ⊔ put ⟨L, R, B⟩ = put ⟨L, R, A ∪ B⟩ := by
  change cup (put ⟨L, R, A⟩) (put ⟨L, R, B⟩) = _
  unfold union
  simp only [complement_ofGrid, RelativeGridPresentation.complement, intersection_sameGrid,
    compl_inter, compl_compl]

/-- A closed condition on two events can be checked on a single finite grid. -/
theorem induction_on_common_grid {r : P → P → Prop} (a b : P)
    (hc : IsClosed {x : P × P | r x.1 x.2})
    (hg : ∀ (L R : Finpartition (⊤ : C)) (A B : RelativeGridEvent L R),
      r (put ⟨L, R, A⟩) (put ⟨L, R, B⟩)) : r a b := by
  refine (denseRange_ofGrid μ hμ H hH).induction_on₂ hc ?_ a b
  intro x y
  rw [ofGrid_refine μ hμ H hH x (P₀ := x.left ⊓ y.left) (Q₀ := x.right ⊓ y.right)
      inf_le_left inf_le_left,
    ofGrid_refine μ hμ H hH y (P₀ := x.left ⊓ y.left) (Q₀ := x.right ⊓ y.right)
      inf_le_right inf_le_right]
  exact hg _ _ _ _

end

end NakanoLattices.RelativeGridCompletion
