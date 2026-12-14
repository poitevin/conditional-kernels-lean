import ConditionalKernelsNondividing.CompactKernelOscillation
import ConditionalKernelsNondividing.CompactKernelDoubleLimit

/-! Compact separately continuous kernels have uniformly small row patches.

The recursive obstruction uses shrinking open rectangles. Each new triple
has positive row oscillation; all later triples satisfy the continuity
constraints imposed by earlier triples. Compact double limits rule this out.
-/

namespace ContinuousLogic.CompactKernel

open Set
open scoped Topology

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [PseudoMetricSpace Z]

private structure OscillationStep (f : X → Y → Z) (F : Set (X × Y)) (δ : ℝ) where
  x : X
  y : Y
  z : Y
  rows : Set X
  columns : Set Y
  rows_open : IsOpen rows
  columns_open : IsOpen columns
  point_mem : (x, z) ∈ F
  x_mem : x ∈ rows
  z_mem : z ∈ columns
  gap : δ ≤ dist (f x y) (f x z)
  column_control : ∀ u ∈ rows, dist (f u y) (f x y) < δ / 3
  row_control : ∀ v ∈ columns, dist (f x v) (f x z) < δ / 3

/-- Uniform local row oscillation on a nonempty relation contradicts separate
continuity and compactness. No closedness of the relation is needed here. -/
theorem not_locally_oscillating_relation
    [CompactSpace X] [CompactSpace Y]
    (f : X → Y → Z) (hleft : ∀ y, Continuous (fun x => f x y))
    (hright : ∀ x, Continuous (f x))
    (F : Set (X × Y)) (hne : F.Nonempty) {δ : ℝ} (hδ : 0 < δ)
    (hloc : ∀ V W, IsOpen V → IsOpen W → (F ∩ V ×ˢ W).Nonempty →
      ∃ x ∈ V, ∃ y ∈ W, ∃ z ∈ W,
        (x, z) ∈ F ∧ δ ≤ dist (f x y) (f x z)) : False := by
  classical
  have hchoose : ∀ V W, IsOpen V → IsOpen W → (F ∩ V ×ˢ W).Nonempty →
      ∃ s : OscillationStep f F δ, s.rows ⊆ V ∧ s.columns ⊆ W ∧ s.y ∈ W := by
    intro V W hV hW hmeet
    obtain ⟨x, hx, y, hy, z, hz, hxz, hgap⟩ := hloc V W hV hW hmeet
    have hthird : (0 : ℝ) < δ / 3 := by linarith
    refine ⟨{
      x := x, y := y, z := z
      rows := V ∩ {u | dist (f u y) (f x y) < δ / 3}
      columns := W ∩ {v | dist (f x v) (f x z) < δ / 3}
      rows_open := hV.inter (isOpen_lt ((hleft y).dist continuous_const) continuous_const)
      columns_open := hW.inter (isOpen_lt ((hright x).dist continuous_const) continuous_const)
      point_mem := hxz
      x_mem := ⟨hx, by simpa using hthird⟩
      z_mem := ⟨hz, by simpa using hthird⟩
      gap := hgap
      column_control := fun _ hu => hu.2
      row_control := fun _ hv => hv.2
    }, (fun _ hu => hu.1), (fun _ hv => hv.1), hy⟩
  obtain ⟨p, hp⟩ := hne
  obtain ⟨s₀, _⟩ := hchoose univ univ isOpen_univ isOpen_univ
    ⟨p, hp, mem_univ _, mem_univ _⟩
  have hnext (s : OscillationStep f F δ) :
      ∃ t : OscillationStep f F δ,
        t.rows ⊆ s.rows ∧ t.columns ⊆ s.columns ∧ t.y ∈ s.columns :=
    hchoose s.rows s.columns s.rows_open s.columns_open
      ⟨(s.x, s.z), s.point_mem, s.x_mem, s.z_mem⟩
  let next : OscillationStep f F δ → OscillationStep f F δ := fun s => (hnext s).choose
  let seq : ℕ → OscillationStep f F δ := fun n => Nat.rec s₀ (fun _ s => next s) n
  have hseq (n : ℕ) :
      (seq (n + 1)).rows ⊆ (seq n).rows ∧
      (seq (n + 1)).columns ⊆ (seq n).columns ∧
      (seq (n + 1)).y ∈ (seq n).columns := (hnext (seq n)).choose_spec
  have hrows : Antitone (fun n => (seq n).rows) :=
    antitone_nat_of_succ_le (fun n => (hseq n).1)
  have hcolumns : Antitone (fun n => (seq n).columns) :=
    antitone_nat_of_succ_le (fun n => (hseq n).2.1)
  apply not_separated_triangles_of_separatelyContinuous f hleft hright
    (fun n => (seq n).x) (fun n => (seq n).y) (show 0 < δ / 3 by linarith)
  intro i j hij
  have hxj : (seq j).x ∈ (seq i).rows := hrows (Nat.le_of_lt hij) (seq j).x_mem
  have hyj : (seq j).y ∈ (seq i).columns := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    exact hcolumns (by omega : i ≤ k) (hseq k).2.2
  have h₁ := (seq i).column_control _ hxj
  have h₂ := (seq i).row_control _ hyj
  have hgap := (seq i).gap
  have ht₁ := dist_triangle (f (seq i).x (seq i).y)
    (f (seq j).x (seq i).y) (f (seq i).x (seq i).z)
  have ht₂ := dist_triangle (f (seq j).x (seq i).y)
    (f (seq i).x (seq j).y) (f (seq i).x (seq i).z)
  rw [dist_comm (f (seq i).x (seq i).y) (f (seq j).x (seq i).y)] at ht₁
  linarith

/-- Every nonempty open set contains a point whose entire fiber admits
small open rectangles. This is the compact-space oscillation conclusion. -/
theorem exists_good_fiber_of_nonempty_open
    [CompactSpace X] [CompactSpace Y] [T2Space X]
    (f : X → Y → Z) (hleft : ∀ y, Continuous (fun x => f x y))
    (hright : ∀ x, Continuous (f x))
    {ε : ℝ} (hε : 0 < ε) (U : Set X) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ x ∈ U, ∀ y, (x, y) ∈ goodPoints f ε := by
  classical
  by_contra hnone
  have hcover : U ⊆ Prod.fst '' badPoints f ε := by
    intro x hx
    have hnotall : ¬ ∀ y, (x, y) ∈ goodPoints f ε :=
      fun hall => hnone ⟨x, hx, hall⟩
    obtain ⟨y, hy⟩ := not_forall.mp hnotall
    exact ⟨(x, y), hy, rfl⟩
  obtain ⟨F, hFbad, hFclosed, hFcover, hFminimal⟩ :=
    exists_minimal_closed_projection_cover Prod.fst continuous_fst
      (badPoints f ε) (isClosed_badPoints f ε) U hcover
  have hFne : F.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨p, hp, _⟩ := hFcover hx
    exact ⟨p, hp⟩
  exact not_locally_oscillating_relation f hleft hright F hFne
    (show 0 < ε / 8 by linarith)
    (fun V W hV hW hmeet => exists_row_oscillation_of_minimal_bad_cover
      f hleft hε U hU F hFclosed hFbad hFcover hFminimal V W hV hW hmeet)

/-- A separately continuous compact kernel has arbitrarily small uniform
row diameter on a nonempty open subset of each nonempty open set. -/
theorem exists_uniform_small_row_patch
    [CompactSpace X] [CompactSpace Y] [T2Space X]
    (f : X → Y → Z) (hleft : ∀ y, Continuous (fun x => f x y))
    (hright : ∀ x, Continuous (f x))
    {ε : ℝ} (hε : 0 < ε) (U : Set X) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧
      ∀ x ∈ V, ∀ x' ∈ V, ∀ y, dist (f x y) (f x' y) < ε := by
  classical
  obtain ⟨a, ha, hagood⟩ := exists_good_fiber_of_nonempty_open f hleft hright
    (show 0 < ε / 2 by linarith) U hU hne
  choose V W hV hW hmem hsmall using hagood
  obtain ⟨t, hcover⟩ := (isCompact_univ : IsCompact (univ : Set Y)).elim_finite_subcover
    W hW (fun y _ => mem_iUnion.mpr ⟨y, (hmem y).2⟩)
  let N : Set X := U ∩ ⋂ y ∈ t, V y
  have hNopen : IsOpen N := hU.inter (isOpen_biInter_finset (fun y _ => hV y))
  have haN : a ∈ N := ⟨ha, mem_iInter₂.mpr (fun y _ => (hmem y).1)⟩
  refine ⟨N, hNopen, ⟨a, haN⟩, (fun _ hx => hx.1), ?_⟩
  intro x hx x' hx' y
  obtain ⟨c, hc, hy⟩ := mem_iUnion₂.mp (hcover (mem_univ y))
  have hdist := hsmall c x (mem_iInter₂.mp hx.2 c hc) y hy
    x' (mem_iInter₂.mp hx'.2 c hc) y hy
  exact lt_of_le_of_lt hdist (by linarith)

end ContinuousLogic.CompactKernel
