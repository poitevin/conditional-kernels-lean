import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.OrderClosed

/-! A double-limit obstruction for separately continuous compact kernels.

The common limit is taken along an ultrafilter on the pairs of sequence
entries. This avoids any sequential compactness assumption on the spaces.
The obstruction is one ingredient of the compact case of Namioka's argument.
-/

namespace ContinuousLogic

open Filter
open scoped Topology

/-- A separately continuous kernel on two compact spaces cannot have a
uniform positive separation between its two triangular evaluations. -/
theorem not_separated_triangles_of_separatelyContinuous
    {X Y Z : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [PseudoMetricSpace Z]
    (f : X → Y → Z)
    (hleft : ∀ y, Continuous (fun x => f x y))
    (hright : ∀ x, Continuous (f x))
    (x : ℕ → X) (y : ℕ → Y) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ i j, i < j → δ ≤ dist (f (x j) (y i)) (f (x i) (y j))) :
    False := by
  classical
  let u : Ultrafilter ℕ := Ultrafilter.of atTop
  let v : Ultrafilter (X × Y) := u.map (fun n => (x n, y n))
  let p : X × Y := v.lim
  have htend : Tendsto (fun n => (x n, y n)) (u : Filter ℕ) (𝓝 p) := by
    exact v.le_nhds_lim
  have hbound (i : ℕ) : δ ≤ dist (f p.1 (y i)) (f (x i) p.2) := by
    have hc : Continuous (fun q : X × Y => dist (f q.1 (y i)) (f (x i) q.2)) :=
      ((hleft (y i)).comp continuous_fst).dist ((hright (x i)).comp continuous_snd)
    apply ge_of_tendsto (hc.continuousAt.tendsto.comp htend)
    exact (eventually_gt_atTop i).filter_mono (Ultrafilter.of_le atTop) |>.mono
      (fun j hj => hgap i j hj)
  have hc : Continuous (fun q : X × Y => dist (f p.1 q.2) (f q.1 p.2)) :=
    ((hright p.1).comp continuous_snd).dist ((hleft p.2).comp continuous_fst)
  have hzero : δ ≤ dist (f p.1 p.2) (f p.1 p.2) :=
    ge_of_tendsto (hc.continuousAt.tendsto.comp htend) (Eventually.of_forall hbound)
  exact (not_le_of_gt hδ) (by simpa using hzero)

end ContinuousLogic
