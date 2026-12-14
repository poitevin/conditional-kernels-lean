import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic

/-! Compactness prevents nonconstant ordered block configurations.

This supplies the compactness step for extending indiscernibility across
algebraic parameters: uniformly continuous evaluations on a compact parameter
set form a precompact family, and ordered disjoint blocks cannot stay separated.
-/

namespace ContinuousLogic

open Set Metric
open scoped BoundedContinuousFunction

noncomputable section

universe u v w

/-- A precompact sequence with the same distance on every increasing pair
has distance zero. Completeness and separation are not required. -/
theorem ordered_distance_eq_zero_of_totallyBounded
    {X : Type u} [PseudoMetricSpace X] (f : ℕ → X)
    (htotal : TotallyBounded (range f)) (d : ℝ)
    (hpair : ∀ i j, i < j → dist (f i) (f j) = d) : d = 0 := by
  classical
  have hd : 0 ≤ d := by
    rw [← hpair 0 1 Nat.zero_lt_one]
    exact dist_nonneg
  by_contra hne
  have hpos : 0 < d := lt_of_le_of_ne hd (Ne.symm hne)
  obtain ⟨centers, hfinite, hcover⟩ := Metric.totallyBounded_iff.mp htotal (d / 2) (half_pos hpos)
  choose center hmem hdist using fun n => Set.mem_iUnion₂.mp (hcover (mem_range_self n))
  letI : Fintype centers := hfinite.fintype
  let tag : ℕ → centers := fun n => ⟨center n, hmem n⟩
  obtain ⟨i, j, hij, htag⟩ := Finite.exists_ne_map_eq_of_infinite tag
  have hcenter : center i = center j := congrArg Subtype.val htag
  have hclose : dist (f i) (f j) < d := by
    calc
      dist (f i) (f j) ≤ dist (f i) (center i) + dist (f j) (center i) := dist_triangle_right _ _ _
      _ < d / 2 + d / 2 := add_lt_add (hdist i) (by rw [hcenter]; exact hdist j)
      _ = d := add_halves d
  have heq : dist (f i) (f j) = d := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hpair i j hlt
    · rw [dist_comm]
      exact hpair j i hgt
  exact (lt_irrefl d) (heq ▸ hclose)

/-- If the distance between any two ordered disjoint blocks is fixed, a
precompact block family is constant on all increasing selections, even those
that overlap. A later common block compares arbitrary selections. -/
theorem eq_on_strictMono_of_totallyBounded_block_distance
    {X : Type u} [MetricSpace X] {k : ℕ} (F : (Fin k → ℕ) → X)
    (htotal : TotallyBounded (range F)) (d : ℝ)
    (hblock : ∀ first second, StrictMono first → StrictMono second →
      (∀ i j, first i < second j) → dist (F first) (F second) = d)
    (first second : Fin k → ℕ) (hfirst : StrictMono first) (hsecond : StrictMono second) :
    F first = F second := by
  classical
  let block (m : ℕ) (i : Fin k) := (k + 1) * m + i.val
  have hmono (m : ℕ) : StrictMono (block m) := by
    intro i j hij
    exact Nat.add_lt_add_left (show i.val < j.val from hij) _
  have hseparated {m n : ℕ} (hmn : m < n) : ∀ i j, block m i < block n j := by
    intro i j
    have hmul := Nat.mul_le_mul_left (k + 1) (Nat.succ_le_iff.mpr hmn)
    simp only [Nat.mul_succ] at hmul
    have hi := i.isLt
    dsimp only [block]
    omega
  have htotalBlocks : TotallyBounded (range (fun m => F (block m))) :=
    htotal.subset (by rintro _ ⟨m, rfl⟩; exact mem_range_self _)
  have hd := ordered_distance_eq_zero_of_totallyBounded (fun m => F (block m)) htotalBlocks d
    (fun m n hmn => hblock (block m) (block n) (hmono m) (hmono n) (hseparated hmn))
  let bound := max (Finset.univ.sup first) (Finset.univ.sup second) + 1
  let later (i : Fin k) := bound + i.val
  have hlater : StrictMono later := by
    intro i j hij
    exact Nat.add_lt_add_left (show i.val < j.val from hij) _
  have hfirstLater : ∀ i j, first i < later j := by
    intro i j
    have hi := Finset.le_sup (f := first) (Finset.mem_univ i)
    have hmax := le_max_left (Finset.univ.sup first) (Finset.univ.sup second)
    dsimp only [later, bound]
    omega
  have hsecondLater : ∀ i j, second i < later j := by
    intro i j
    have hi := Finset.le_sup (f := second) (Finset.mem_univ i)
    have hmax := le_max_right (Finset.univ.sup first) (Finset.univ.sup second)
    dsimp only [later, bound]
    omega
  have hleft := hblock first later hfirst hlater hfirstLater
  have hright := hblock second later hsecond hlater hsecondLater
  apply dist_eq_zero.mp
  apply le_antisymm _ dist_nonneg
  calc
    dist (F first) (F second) ≤ dist (F first) (F later) + dist (F later) (F second) := dist_triangle _ _ _
    _ = 0 := by rw [hleft, dist_comm (F later) (F second), hright, hd]; norm_num

/-- Equicontinuous evaluations on a compact parameter set, with compact
values, form a precompact family for the uniform metric. -/
theorem totallyBounded_range_of_compact_equicontinuous
    {K : Type u} [TopologicalSpace K] [CompactSpace K]
    {Y : Type v} [MetricSpace Y] [CompactSpace Y] {J : Type w}
    (F : J → K →ᵇ Y) (hequi : Equicontinuous (fun j x => F j x)) :
    TotallyBounded (range F) := by
  have hrange : Equicontinuous ((↑) : range F → K → Y) := by
    have h := hequi.comp (fun f : range F => Classical.choose f.property)
    have heq : (fun f : range F => fun x => F (Classical.choose f.property) x) =
        ((↑) : range F → K → Y) := by
      funext f x
      exact congrArg (fun g : K →ᵇ Y => g x) (Classical.choose_spec f.property)
    change Equicontinuous (fun f : range F => fun x => F (Classical.choose f.property) x) at h
    rwa [heq] at h
  have hcompact := BoundedContinuousFunction.arzela_ascoli (univ : Set Y) isCompact_univ
    (range F) (fun _ _ _ => mem_univ _) hrange
  exact hcompact.totallyBounded.subset subset_closure

end

end ContinuousLogic
