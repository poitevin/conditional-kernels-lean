import ConditionalKernelsNondividing.MinimalCompactProjection
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith

/-! Local oscillation of a minimal closed relation of bad kernel points.

A point is good at scale `ε` if it lies in an open rectangle on which the
kernel has diameter at most `ε`. On a minimal closed projection cover made
of bad points, every open rectangle meeting the cover contains a row with
oscillation at least `ε / 8`, with one endpoint still in the cover.
-/

namespace ContinuousLogic.CompactKernel

open Set
open scoped Topology

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [PseudoMetricSpace Z]

/-- A bound on all kernel distances inside a rectangle. -/
def SmallRectangle (f : X → Y → Z) (ε : ℝ) (V : Set X) (W : Set Y) : Prop :=
  ∀ x ∈ V, ∀ y ∈ W, ∀ x' ∈ V, ∀ y' ∈ W, dist (f x y) (f x' y') ≤ ε

/-- Points admitting an open rectangle of small kernel diameter. -/
def goodPoints (f : X → Y → Z) (ε : ℝ) : Set (X × Y) :=
  {p | ∃ V W, IsOpen V ∧ IsOpen W ∧ p ∈ V ×ˢ W ∧ SmallRectangle f ε V W}

/-- The obstruction to a small rectangle is closed. -/
def badPoints (f : X → Y → Z) (ε : ℝ) : Set (X × Y) :=
  (goodPoints f ε)ᶜ

theorem isOpen_goodPoints (f : X → Y → Z) (ε : ℝ) : IsOpen (goodPoints f ε) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨V, W, hV, hW, hp, hsmall⟩
  exact Filter.mem_of_superset ((hV.prod hW).mem_nhds hp)
    (fun q hq => ⟨V, W, hV, hW, hq, hsmall⟩)

theorem isClosed_badPoints (f : X → Y → Z) (ε : ℝ) : IsClosed (badPoints f ε) :=
  (isOpen_goodPoints f ε).isClosed_compl

theorem not_smallRectangle_of_badPoint
    {f : X → Y → Z} {ε : ℝ} {p : X × Y} (hp : p ∈ badPoints f ε)
    {V : Set X} {W : Set Y} (hV : IsOpen V) (hW : IsOpen W)
    (hpVW : p ∈ V ×ˢ W) : ¬ SmallRectangle f ε V W := by
  intro hsmall
  exact hp ⟨V, W, hV, hW, hpVW, hsmall⟩

/-- Minimality localizes the bad relation; continuity of a single column
then converts the absence of row oscillation into a forbidden small rectangle.
Only continuity in the first argument is needed for this step. -/
theorem exists_row_oscillation_of_minimal_bad_cover
    [CompactSpace X] [CompactSpace Y] [T2Space X]
    (f : X → Y → Z) (hleft : ∀ y, Continuous (fun x => f x y))
    {ε : ℝ} (hε : 0 < ε) (U : Set X) (hU : IsOpen U)
    (F : Set (X × Y)) (hF : IsClosed F) (hbad : F ⊆ badPoints f ε)
    (hcover : U ⊆ Prod.fst '' F)
    (hminimal : ∀ H : Set (X × Y), H ⊆ F → IsClosed H →
      U ⊆ Prod.fst '' H → H = F)
    (V : Set X) (W : Set Y) (hV : IsOpen V) (hW : IsOpen W)
    (hmeet : (F ∩ V ×ˢ W).Nonempty) :
    ∃ x ∈ V, ∃ y ∈ W, ∃ z ∈ W,
      (x, z) ∈ F ∧ ε / 8 ≤ dist (f x y) (f x z) := by
  classical
  by_contra hnone
  have hnogap : ∀ x ∈ V, ∀ y ∈ W, ∀ z ∈ W, (x, z) ∈ F →
      dist (f x y) (f x z) < ε / 8 := by
    intro x hx y hy z hz hxz
    exact lt_of_not_ge (fun hgap => hnone ⟨x, hx, y, hy, z, hz, hxz, hgap⟩)
  obtain ⟨N, hNopen, ⟨a, ha⟩, _, hNcover, hNfiber⟩ :=
    exists_open_localization_of_minimal_closed_projection_cover
      Prod.fst continuous_fst U hU F hF hcover hminimal
      (V ×ˢ W) (hV.prod hW) hmeet
  have hNV : N ⊆ V := by
    intro x hx
    obtain ⟨p, hpF, hpx⟩ := hNcover x hx
    have hpVW := hNfiber p hpF (by simpa only [hpx] using hx)
    exact hpx ▸ hpVW.1
  obtain ⟨p₀, _, hp₀⟩ := hmeet
  let w : Y := p₀.2
  have hw : w ∈ W := hp₀.2
  let N' : Set X := N ∩ {x | dist (f x w) (f a w) < ε / 8}
  have hN'open : IsOpen N' :=
    hNopen.inter (isOpen_lt ((hleft w).dist continuous_const) continuous_const)
  have ha' : a ∈ N' := ⟨ha, by simpa using (show (0 : ℝ) < ε / 8 by linarith)⟩
  have hnear : ∀ x ∈ N', ∀ y ∈ W, dist (f x y) (f a w) < 3 * (ε / 8) := by
    intro x hx y hy
    obtain ⟨p, hpF, hpx⟩ := hNcover x hx.1
    have hpVW := hNfiber p hpF (by simpa only [hpx] using hx.1)
    have hxz : (x, p.2) ∈ F := by simpa only [← hpx] using hpF
    have h₁ := hnogap x (hNV hx.1) y hy p.2 hpVW.2 hxz
    have h₂ := hnogap x (hNV hx.1) w hw p.2 hpVW.2 hxz
    have h₃ : dist (f x w) (f a w) < ε / 8 := hx.2
    have ht₁ := dist_triangle (f x y) (f x p.2) (f a w)
    have ht₂ := dist_triangle (f x p.2) (f x w) (f a w)
    rw [dist_comm (f x p.2) (f x w)] at ht₂
    linarith
  have hsmall : SmallRectangle f ε N' W := by
    intro x hx y hy x' hx' y' hy'
    have h₁ := hnear x hx y hy
    have h₂ := hnear x' hx' y' hy'
    have ht := dist_triangle (f x y) (f a w) (f x' y')
    rw [dist_comm (f a w) (f x' y')] at ht
    linarith
  obtain ⟨p, hpF, hpa⟩ := hNcover a ha
  have hpVW := hNfiber p hpF (by simpa only [hpa] using ha)
  have hpN'W : p ∈ N' ×ˢ W := ⟨by simpa only [hpa] using ha', hpVW.2⟩
  exact not_smallRectangle_of_badPoint (hbad hpF) hN'open hW hpN'W hsmall

end ContinuousLogic.CompactKernel
