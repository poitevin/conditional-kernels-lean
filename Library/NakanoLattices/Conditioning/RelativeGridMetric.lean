import NakanoLattices.Conditioning.RelativeProductGrids
import Mathlib.Topology.MetricSpace.Lipschitz

/-! The symmetric-difference pseudometric on finite-grid presentations
of relative-product events. -/

namespace NakanoLattices

open Set
open scoped ENNReal symmDiff Classical

noncomputable section

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "Partition" => Finpartition (⊤ : C)

/-- A grid with a specified set of selected cells. Different grids can
present the same event. -/
structure RelativeGridPresentation (C : Type*) [CompleteBooleanAlgebra C] where
  left : Finpartition (⊤ : C)
  right : Finpartition (⊤ : C)
  event : RelativeGridEvent left right

namespace RelativeGridPresentation

local notation "Grid" => RelativeGridPresentation C

/-- Present the complement on the same grid. -/
def complement (a : Grid) : Grid := ⟨a.left, a.right, a.eventᶜ⟩

private theorem refine_symmDiff {P Q R S : Partition} (hR : R ≤ P) (hS : S ≤ Q)
    (A B : RelativeGridEvent P Q) :
    relativeGridRefine hR hS (A ∆ B) =
      relativeGridRefine hR hS A ∆ relativeGridRefine hR hS B := rfl

variable (μ : BooleanSigmaMeasureData C (fun a : ℕ → C => ⨆ n, a n)) (hμ : μ.mass ⊤ ≠ ∞)
  (H : BooleanSubalgebra C) (hH : IsCountableSupClosed (fun a : ℕ → C => ⨆ n, a n) H)

local notation "massG" => booleanRelativeGridMass μ hμ H hH

include μ hμ H hH in
/-- The mass of the selected cells in a grid presentation. -/
def mass (a : Grid) : ℝ :=
  massG a.left a.right a.event

include μ hμ H hH in
/-- Take the symmetric difference after passing to the common refinement
in each coordinate. -/
def distance (a b : Grid) : ℝ :=
  massG (a.left ⊓ b.left) (a.right ⊓ b.right)
    (relativeGridRefine inf_le_left inf_le_left a.event ∆
      relativeGridRefine inf_le_right inf_le_right b.event)

local notation "d" => distance μ hμ H hH
local notation "m" => mass μ hμ H hH

theorem distance_eq_refinement (a b : Grid) (P Q : Partition)
    (ha : P ≤ a.left) (ha' : Q ≤ a.right) (hb : P ≤ b.left) (hb' : Q ≤ b.right) :
    d a b = massG P Q (relativeGridRefine ha ha' a.event ∆ relativeGridRefine hb hb' b.event) := by
  unfold distance
  rw [← booleanRelativeGridMass_refine μ hμ H hH (le_inf ha hb) (le_inf ha' hb'),
    refine_symmDiff, relativeGridRefine_comp, relativeGridRefine_comp]

theorem distance_nonneg (a b : Grid) : 0 ≤ d a b := by
  unfold distance
  exact booleanRelativeGridMass_nonneg μ hμ H hH _

theorem distance_self (a : Grid) : d a a = 0 := by
  rw [distance_eq_refinement μ hμ H hH a a a.left a.right le_rfl le_rfl le_rfl le_rfl,
    symmDiff_self]
  exact booleanRelativeGridMass_empty μ hμ H hH _ _

theorem distance_comm (a b : Grid) : d a b = d b a := by
  rw [distance_eq_refinement μ hμ H hH b a (a.left ⊓ b.left) (a.right ⊓ b.right)
    inf_le_right inf_le_right inf_le_left inf_le_left]
  unfold distance
  rw [symmDiff_comm]

theorem distance_triangle (a b c : Grid) : d a c ≤ d a b + d b c := by
  let P := a.left ⊓ b.left ⊓ c.left
  let Q := a.right ⊓ b.right ⊓ c.right
  have ha : P ≤ a.left := inf_le_left.trans inf_le_left
  have ha' : Q ≤ a.right := inf_le_left.trans inf_le_left
  have hb : P ≤ b.left := inf_le_left.trans inf_le_right
  have hb' : Q ≤ b.right := inf_le_left.trans inf_le_right
  have hc : P ≤ c.left := inf_le_right
  have hc' : Q ≤ c.right := inf_le_right
  rw [distance_eq_refinement μ hμ H hH a c P Q ha ha' hc hc',
    distance_eq_refinement μ hμ H hH a b P Q ha ha' hb hb',
    distance_eq_refinement μ hμ H hH b c P Q hb hb' hc hc']
  exact (booleanRelativeGridMass_mono μ hμ H hH
    (symmDiff_triangle (relativeGridRefine ha ha' a.event) (relativeGridRefine hb hb' b.event)
      (relativeGridRefine hc hc' c.event))).trans
    (booleanRelativeGridMass_union_le μ hμ H hH _ _)

/-- Grid presentations carry the relative measure pseudometric. Its
separation quotient identifies exactly the null symmetric differences. -/
@[implicit_reducible] def pseudoMetric : PseudoMetricSpace Grid where
  dist := d
  dist_self := distance_self μ hμ H hH
  dist_comm := distance_comm μ hμ H hH
  dist_triangle := distance_triangle μ hμ H hH

theorem mass_le_add_distance (a b : Grid) : m a ≤ m b + d a b := by
  let P := a.left ⊓ b.left
  let Q := a.right ⊓ b.right
  let A := relativeGridRefine (R := P) (S := Q) inf_le_left inf_le_left a.event
  let B := relativeGridRefine (R := P) (S := Q) inf_le_right inf_le_right b.event
  have ha : massG P Q A = m a := booleanRelativeGridMass_refine μ hμ H hH _ _ _
  have hb : massG P Q B = m b := booleanRelativeGridMass_refine μ hμ H hH _ _ _
  have hle : A ⊆ B ∪ (A ∆ B) := by
    intro x hx
    by_cases h : x ∈ B
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨hx, h⟩)
  change m a ≤ m b + massG P Q (A ∆ B)
  rw [← ha, ← hb]
  exact (booleanRelativeGridMass_mono μ hμ H hH hle).trans
    (booleanRelativeGridMass_union_le μ hμ H hH _ _)

/-- Mass is Lipschitz for the relative pseudometric and thus extends
to its completion. -/
theorem lipschitz_mass :
    letI := pseudoMetric μ hμ H hH
    LipschitzWith 1 m := by
  letI := pseudoMetric μ hμ H hH
  apply LipschitzWith.of_dist_le_mul
  intro a b
  change |m a - m b| ≤ 1 * d a b
  rw [one_mul, abs_le]
  have h₁ := mass_le_add_distance μ hμ H hH a b
  have h₂ := mass_le_add_distance μ hμ H hH b a
  rw [distance_comm μ hμ H hH b a] at h₂
  exact ⟨by linarith, by linarith⟩

theorem distance_complement (a b : Grid) : d a.complement b.complement = d a b := by
  unfold distance
  change massG _ _ ((relativeGridRefine inf_le_left inf_le_left a.event)ᶜ ∆
    (relativeGridRefine inf_le_right inf_le_right b.event)ᶜ) = _
  rw [compl_symmDiff_compl]

/-- Present an intersection on the two common refinements. -/
def intersection (a b : Grid) : Grid :=
  ⟨a.left ⊓ b.left, a.right ⊓ b.right,
    relativeGridRefine inf_le_left inf_le_left a.event ∩
      relativeGridRefine inf_le_right inf_le_right b.event⟩

theorem refine_intersection (a b : Grid) {P Q : Partition}
    (ha : P ≤ a.left) (ha' : Q ≤ a.right) (hb : P ≤ b.left) (hb' : Q ≤ b.right) :
    relativeGridRefine (le_inf ha hb) (le_inf ha' hb') (intersection a b).event =
      relativeGridRefine ha ha' a.event ∩ relativeGridRefine hb hb' b.event := by
  change relativeGridRefine (le_inf ha hb) (le_inf ha' hb')
      (relativeGridRefine inf_le_left inf_le_left a.event) ∩
    relativeGridRefine (le_inf ha hb) (le_inf ha' hb')
      (relativeGridRefine inf_le_right inf_le_right b.event) = _
  rw [relativeGridRefine_comp, relativeGridRefine_comp]

theorem distance_intersection_le (a b a' b' : Grid) :
    d (intersection a b) (intersection a' b') ≤ d a a' + d b b' := by
  let P := (a.left ⊓ b.left) ⊓ (a'.left ⊓ b'.left)
  let Q := (a.right ⊓ b.right) ⊓ (a'.right ⊓ b'.right)
  have ha : P ≤ a.left := inf_le_left.trans inf_le_left
  have haq : Q ≤ a.right := inf_le_left.trans inf_le_left
  have hb : P ≤ b.left := inf_le_left.trans inf_le_right
  have hbq : Q ≤ b.right := inf_le_left.trans inf_le_right
  have ha' : P ≤ a'.left := inf_le_right.trans inf_le_left
  have ha'q : Q ≤ a'.right := inf_le_right.trans inf_le_left
  have hb' : P ≤ b'.left := inf_le_right.trans inf_le_right
  have hb'q : Q ≤ b'.right := inf_le_right.trans inf_le_right
  rw [distance_eq_refinement μ hμ H hH (intersection a b) (intersection a' b') P Q
      (le_inf ha hb) (le_inf haq hbq) (le_inf ha' hb') (le_inf ha'q hb'q),
    distance_eq_refinement μ hμ H hH a a' P Q ha haq ha' ha'q,
    distance_eq_refinement μ hμ H hH b b' P Q hb hbq hb' hb'q]
  let A := relativeGridRefine ha haq a.event
  let B := relativeGridRefine hb hbq b.event
  let A' := relativeGridRefine ha' ha'q a'.event
  let B' := relativeGridRefine hb' hb'q b'.event
  have h : (A ⊓ B) ∆ (A' ⊓ B') ≤ (A ∆ A') ⊔ (B ∆ B') := by
    refine (symmDiff_triangle (A ⊓ B) (A' ⊓ B) (A' ⊓ B')).trans (sup_le_sup ?_ ?_)
    · rw [← inf_symmDiff_distrib_right]
      exact inf_le_left
    · rw [← inf_symmDiff_distrib_left]
      exact inf_le_right
  have he := congrArg (massG P Q) (congrArg₂ (· ∆ ·)
    (refine_intersection a b ha haq hb hbq) (refine_intersection a' b' ha' ha'q hb' hb'q))
  exact he.le.trans ((booleanRelativeGridMass_mono μ hμ H hH h).trans
    (booleanRelativeGridMass_union_le μ hμ H hH _ _))

theorem uniformContinuous_intersection :
    letI := pseudoMetric μ hμ H hH
    UniformContinuous₂ (intersection : Grid → Grid → Grid) := by
  letI := pseudoMetric μ hμ H hH
  have h : LipschitzWith 2 (fun p : Grid × Grid => intersection p.1 p.2) := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    rw [Prod.dist_eq]
    change d (intersection p.1 p.2) (intersection q.1 q.2) ≤ 2 * max (d p.1 q.1) (d p.2 q.2)
    exact (distance_intersection_le μ hμ H hH _ _ _ _).trans (by
      linarith [le_max_left (d p.1 q.1) (d p.2 q.2), le_max_right (d p.1 q.1) (d p.2 q.2)])
  exact h.uniformContinuous

theorem uniformContinuous_complement :
    letI := pseudoMetric μ hμ H hH
    UniformContinuous (complement : Grid → Grid) := by
  letI := pseudoMetric μ hμ H hH
  exact (Isometry.of_dist_eq (distance_complement μ hμ H hH)).uniformContinuous

end RelativeGridPresentation
end
end NakanoLattices
