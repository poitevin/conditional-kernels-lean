import NakanoFoundations.StableRelation
import NakanoLattices.Stability.OrderPatterns
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Sequences

/-! Transfer the continuous connective lemma of §5.1 to the finite
separated triangles used by the model-theoretic stability condition. -/

open ContinuousLogic Filter Set Topology

variable {X Y : Type*}

/-- A positive absolute gap gives separated strict triangles on a subsequence.
Interleaving its rows and columns fills the diagonal required by stability. -/
theorem ContinuousLogic.IsStableRelation.noInfiniteOrderPatterns
    {f : X → Y → TruthValue} (hf : IsStableRelation f) :
    NoInfiniteOrderPatterns (fun x y => (f x y : ℝ)) := by
  classical
  intro ε hε
  rintro ⟨a, b, hgap⟩
  obtain ⟨T, _, hT, hcover⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).totallyBounded (ε / 4) (by positivity)
  letI := hT.to_subtype
  have near (t : TruthValue) : ∃ c : T, |(t : ℝ) - c| < ε / 4 := by
    obtain ⟨c, hc, ht⟩ := mem_iUnion₂.mp (hcover t.property)
    exact ⟨⟨c, hc⟩, by simpa only [Metric.mem_ball, Real.dist_eq] using ht⟩
  choose q hq using near
  obtain ⟨⟨u, v⟩, s, hs, hc⟩ := exists_infinite_monochromatic_strictMono
    (fun i j => (q (f (a i) (b j)), q (f (a j) (b i))))
  let p (i j : ℕ) := (f (a (s i)) (b (s j)) : ℝ)
  have upper (i j : ℕ) (h : i < j) : |p i j - u| < ε / 4 := by
    have he : q (f (a (s i)) (b (s j))) = u := congrArg Prod.fst (hc i j h)
    rw [← he]
    exact hq _
  have lower (i j : ℕ) (h : i < j) : |p j i - v| < ε / 4 := by
    have he : q (f (a (s j)) (b (s i))) = v := congrArg Prod.snd (hc i j h)
    rw [← he]
    exact hq _
  have sep : (u : ℝ) + ε / 4 < v - ε / 4 ∨ (v : ℝ) + ε / 4 < u - ε / 4 := by
    have h : ε ≤ |p 0 1 - p 1 0| := hgap _ _ (hs Nat.zero_lt_one)
    have hu := abs_lt.mp (upper 0 1 Nat.zero_lt_one)
    have hv := abs_lt.mp (lower 0 1 Nat.zero_lt_one)
    rcases le_abs.mp h with h | h
    · right; linarith
    · left; linarith
  rcases sep with h | h
  · obtain ⟨n, hn⟩ := hf _ _ h
    apply hn
    refine ⟨fun i => a (s (2 * i.val)), fun j => b (s (2 * j.val + 1)), ?_, ?_⟩
    · intro i j hij
      have h' := upper (2 * i.val) (2 * j.val + 1) (by omega)
      exact (sub_lt_iff_lt_add'.mp (abs_sub_lt_iff.mp h').1).le
    · intro i j hij
      have h' := lower (2 * j.val + 1) (2 * i.val) (by omega)
      exact (sub_lt_comm.mp (abs_sub_lt_iff.mp h').2).le
  · obtain ⟨n, hn⟩ := hf _ _ h
    apply hn
    let r (i : Fin n) := 2 * (n - i.val)
    refine ⟨fun i => a (s (r i + 1)), fun j => b (s (r j)), ?_, ?_⟩
    · intro i j hij
      have h' := lower (r j) (r i + 1) (by unfold r; omega)
      exact (sub_lt_iff_lt_add'.mp (abs_sub_lt_iff.mp h').1).le
    · intro i j hij
      have h' := upper (r i + 1) (r j) (by unfold r; omega)
      exact (sub_lt_comm.mp (abs_sub_lt_iff.mp h').2).le

namespace NakanoLattices

/-- The same finite bound works for every pullback of a fixed coordinate.
Pass it to the limit by moving the two thresholds slightly inward. -/
private theorem stable_limit_matrix {f : X → Y → TruthValue} (hf : IsStableRelation f)
    (a : ℕ → ℕ → X) (b : ℕ → ℕ → Y) {g : ℕ → ℕ → TruthValue}
    (hlim : ∀ i j, Tendsto (fun k => f (a k i) (b k j)) atTop (𝓝 (g i j))) :
    IsStableRelation g := by
  intro l r hlr
  obtain ⟨l', hll', hl'r⟩ := exists_between hlr
  obtain ⟨r', hl'r', hr'r⟩ := exists_between hl'r
  obtain ⟨n, hn⟩ := hf l' r' hl'r'
  refine ⟨n, ?_⟩
  rintro ⟨u, v, hu, hv⟩
  have hall : ∀ᶠ k in atTop, ∀ i j : Fin n,
      (i ≤ j → (f (a k (u i)) (b k (v j)) : ℝ) < l') ∧
      (j < i → r' < (f (a k (u i)) (b k (v j)) : ℝ)) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have ht := (continuous_subtype_val.tendsto _).comp (hlim (u i) (v j))
    rcases le_or_gt i j with h | h
    · filter_upwards [ht.eventually_lt_const ((hu i j h).trans_lt hll')] with k hk
      exact ⟨fun _ => hk, fun h' => (h.not_gt h').elim⟩
    · filter_upwards [ht.eventually_const_lt (hr'r.trans_le (hv i j h))] with k hk
      exact ⟨fun h' => (h.not_ge h').elim, fun _ => hk⟩
  obtain ⟨k, hk⟩ := hall.exists
  exact hn ⟨a k ∘ u, b k ∘ v, fun i j h => ((hk i j).1 h).le,
    fun i j h => ((hk i j).2 h).le⟩

/-- Apply §5.1 to a limit of the finite matrices. The coordinate relations
on the limit matrix have no infinite positive gap, whereas the putative
separation of the outputs would give just such a gap. -/
theorem isStableRelation_finiteConnective {ι : Type*} [Fintype ι]
    (f : ι → X → Y → TruthValue) (hf : ∀ i, IsStableRelation (f i))
    (F : (ι → TruthValue) → TruthValue) (hF : Continuous F) :
    IsStableRelation (fun x y => F (fun i => f i x y)) := by
  classical
  intro l r hlr
  by_contra! hbad
  choose a b hu hv using hbad
  -- Pad each finite matrix outside its initial square.
  let A (n i : ℕ) := if h : i < n then a n ⟨i, h⟩ else a 1 0
  let B (n j : ℕ) := if h : j < n then b n ⟨j, h⟩ else b 1 0
  let M (n i j : ℕ) (k : ι) := f k (A n i) (B n j)
  obtain ⟨g, s, hs, hlim⟩ := CompactSpace.tendsto_subseq M
  have entry (i j : ℕ) : Tendsto (fun n => M (s n) i j) atTop (𝓝 (g i j)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim i) j
  have coord (k : ι) : NoInfiniteOrderPatterns (fun i j => (g i j k : ℝ)) :=
    (stable_limit_matrix (hf k) (A ∘ s) (B ∘ s) (g := fun i j => g i j k)
      (fun i j => tendsto_pi_nhds.mp (entry i j) k)).noInfiniteOrderPatterns
  let H (z : ι → ℝ) := (F (fun k => projIcc 0 1 zero_le_one (z k)) : ℝ)
  have hH : Continuous H := continuous_subtype_val.comp
    (hF.comp (continuous_pi fun k => continuous_projIcc.comp (continuous_apply k)))
  have hstable : NoInfiniteOrderPatterns (fun i j => (F (g i j) : ℝ)) := by
    have h := noInfiniteOrderPatterns_continuousOn_pi
      (X := fun _ : ι => ℕ) (Y := fun _ => ℕ)
      (fun k i j => (g i j k : ℝ)) coord (fun _ => id) (fun _ => id)
      (fun _ => 0) (fun _ => 1) (fun k i j => (g i j k).property) H hH.continuousOn
    have hproj (z : TruthValue) : projIcc 0 1 zero_le_one (z : ℝ) = z :=
      projIcc_of_mem zero_le_one z.property
    simpa only [H, id_eq, hproj] using h
  apply hstable (r - l) (sub_pos.mpr hlr)
  refine ⟨id, id, ?_⟩
  intro i j hij
  have hFij (i j : ℕ) : Tendsto (fun n => (F (M (s n) i j) : ℝ)) atTop
      (𝓝 (F (g i j) : ℝ)) := ((continuous_subtype_val.comp hF).tendsto _).comp (entry i j)
  apply ge_of_tendsto ((hFij i j).sub (hFij j i)).abs
  filter_upwards [hs.tendsto_atTop.eventually (eventually_gt_atTop j)] with n hn
  have hi := hij.trans hn
  simp only [M, A, B, dif_pos hi, dif_pos hn]
  rw [abs_sub_comm]
  exact (sub_le_sub (hv (s n) ⟨j, hn⟩ ⟨i, hi⟩ hij)
    (hu (s n) ⟨i, hi⟩ ⟨j, hn⟩ hij.le)).trans (le_abs_self _)

end NakanoLattices
