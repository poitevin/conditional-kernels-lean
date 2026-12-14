import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Nth
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.UniformSpace.HeineCantor

/-! The infinite absolute-gap order patterns of §5.1. -/

namespace ContinuousLogic

open Set

/-- The two cross-values differ by at least the gap for every ordered pair
of distinct indices. -/
def OrderPatternWithGap {A B : Type*} (f : A → B → ℝ) (ε : ℝ)
    (a : ℕ → A) (b : ℕ → B) : Prop :=
  ∀ i j, i < j → ε ≤ |f (a i) (b j) - f (a j) (b i)|

/-- Absence of an infinite order pattern with any positive gap. -/
def NoInfiniteOrderPatterns {A B : Type*} (f : A → B → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ¬ ∃ (a : ℕ → A) (b : ℕ → B), OrderPatternWithGap f ε a b

/-- §5.1's approximation lemma, with the original sequences and the stated
quarter-gap tolerance. -/
theorem OrderPatternWithGap.of_uniformApproximation {A B : Type*} {f g : A → B → ℝ}
    {ε : ℝ} {a : ℕ → A} {b : ℕ → B} (hgap : OrderPatternWithGap f ε a b)
    (hclose : ∀ x y, |f x y - g x y| < ε / 4) :
    OrderPatternWithGap g (ε / 2) a b := by
  intro i j hij
  have h₁ := abs_sub_le (f (a i) (b j)) (g (a i) (b j)) (f (a j) (b i))
  have h₂ := abs_sub_le (g (a i) (b j)) (g (a j) (b i)) (f (a j) (b i))
  rw [abs_sub_comm (g (a j) (b i)) (f (a j) (b i))] at h₂
  linarith only [hgap i j hij, h₁, h₂, hclose (a i) (b j), hclose (a j) (b i)]

private theorem exists_infinite_color_tail {ι : Type*} [Finite ι] (color : ℕ → ℕ → ι)
    {s : Set ℕ} (hs : s.Infinite) (a : ℕ) :
    ∃ c, (s ∩ (Ioi a ∩ {b | color a b = c})).Infinite := by
  have htail : (s ∩ Ioi a).Infinite := by
    simpa only [diff_eq, compl_Iic] using hs.diff (finite_Iic a)
  letI := htail.to_subtype
  obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber (fun b : ↥(s ∩ Ioi a) => color a b)
  refine ⟨c, ((infinite_coe_iff.mp hc).image Subtype.val_injective.injOn).mono ?_⟩
  rintro _ ⟨b, hb, rfl⟩
  exact ⟨b.property.1, b.property.2, hb⟩

/-- Infinite pair Ramsey on the natural numbers. Choose successive vertices
with an infinite tail of one color, then thin the sequence by its row colors. -/
theorem exists_infinite_monochromatic_strictMono {ι : Type*} [Finite ι] (color : ℕ → ℕ → ι) :
    ∃ (c : ι) (subseq : ℕ → ℕ), StrictMono subseq ∧
      ∀ i j, i < j → color (subseq i) (subseq j) = c := by
  classical
  let pick (s : {s : Set ℕ // s.Infinite}) := s.property.nonempty.choose
  let shade (s : {s : Set ℕ // s.Infinite}) :=
    (exists_infinite_color_tail color s.property (pick s)).choose
  let step (s : {s : Set ℕ // s.Infinite}) : {s : Set ℕ // s.Infinite} :=
    ⟨s.val ∩ (Ioi (pick s) ∩ {b | color (pick s) b = shade s}),
      (exists_infinite_color_tail color s.property (pick s)).choose_spec⟩
  let tail : ℕ → {s : Set ℕ // s.Infinite} :=
    Nat.rec ⟨univ, infinite_univ⟩ (fun _ s => step s)
  let vertex (n : ℕ) := pick (tail n)
  let rowColor (n : ℕ) := shade (tail n)
  have htail : Antitone (fun n => (tail n).val) :=
    antitone_nat_of_succ_le fun _ => inter_subset_left
  have hrow (i j : ℕ) (hij : i < j) :
      vertex i < vertex j ∧ color (vertex i) (vertex j) = rowColor i := by
    have hj : vertex j ∈ (tail j).val := (tail j).property.nonempty.choose_spec
    exact (htail (Nat.succ_le_of_lt hij) hj).2
  have hv : StrictMono vertex := fun _ _ hij => (hrow _ _ hij).1
  obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber rowColor
  let select := Nat.nth (fun n => rowColor n = c)
  have hc' : {n | rowColor n = c}.Infinite := infinite_coe_iff.mp hc
  have hs : StrictMono select := Nat.nth_strictMono hc'
  refine ⟨c, vertex ∘ select, hv.comp hs, ?_⟩
  intro i j hij
  exact (hrow _ _ (hs hij)).2.trans (Nat.nth_mem_of_infinite hc' i)

/-- §5.1's connective lemma for compact intervals of real values. Each
coordinate relation can have its own object and parameter tuple spaces. -/
theorem noInfiniteOrderPatterns_continuousOn_pi
    {ι A B : Type*} [Fintype ι] {X Y : ι → Type*}
    (f : ∀ k, X k → Y k → ℝ) (hf : ∀ k, NoInfiniteOrderPatterns (f k))
    (left : ∀ k, A → X k) (right : ∀ k, B → Y k)
    (lower upper : ι → ℝ)
    (hrange : ∀ k a b, f k (left k a) (right k b) ∈ Icc (lower k) (upper k))
    (H : (ι → ℝ) → ℝ) (hH : ContinuousOn H (pi univ fun k => Icc (lower k) (upper k))) :
    NoInfiniteOrderPatterns (fun a b => H (fun k => f k (left k a) (right k b))) := by
  classical
  intro ε hε
  rintro ⟨a, b, hgap⟩
  let D := pi univ (fun k => Icc (lower k) (upper k))
  have hD : IsCompact D := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨δ, hδ, hclose⟩ :=
    Metric.uniformContinuousOn_iff.mp (hD.uniformContinuousOn_of_continuous hH) ε hε
  let v (i j : ℕ) (k : ι) := f k (left k (a i)) (right k (b j))
  have hv (i j : ℕ) : v i j ∈ D := mem_pi.mpr fun k _ => hrange k (a i) (b j)
  have witness (i j : ℕ) (hij : i < j) : ∃ k, δ ≤ |v i j k - v j i k| := by
    by_contra! hsmall
    have hdist : dist (v i j) (v j i) < δ := (dist_pi_lt_iff hδ).mpr fun k => by
      simpa only [Real.dist_eq] using hsmall k
    exact (not_lt_of_ge (hgap i j hij))
      (by simpa only [Real.dist_eq] using hclose (v i j) (hv i j) (v j i) (hv j i) hdist)
  let color (i j : ℕ) := if hij : i < j then (witness i j hij).choose
    else (witness 0 1 Nat.zero_lt_one).choose
  obtain ⟨k, subseq, hsubseq, hcolor⟩ := exists_infinite_monochromatic_strictMono color
  apply hf k δ hδ
  refine ⟨fun i => left k (a (subseq i)), fun i => right k (b (subseq i)), ?_⟩
  intro i j hij
  have hk : (witness (subseq i) (subseq j) (hsubseq hij)).choose = k := by
    simpa only [color, dif_pos (hsubseq hij)] using hcolor i j hij
  simpa only [hk] using (witness (subseq i) (subseq j) (hsubseq hij)).choose_spec

end ContinuousLogic
