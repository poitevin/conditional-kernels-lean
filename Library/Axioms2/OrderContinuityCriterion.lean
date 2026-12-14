import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Order.SupClosed
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Order.MonotoneConvergence

/-! The disjoint-sequence criterion of Fremlin 354Y(b),(d). -/

namespace Axioms2

open Filter Finset
open scoped Topology

/-- The disjoint-sequence condition of Fremlin 354Y(b). -/
def DisjointSequencesAreNormNull (E : Type*) [Norm E] [Zero E] [Lattice E] : Prop :=
  ∀ (x : ℕ → E) (u : E), (∀ j, 0 ≤ x j) → (∀ j, x j ≤ u) →
    (Pairwise fun i j => x i ⊓ x j = 0) → Tendsto (fun j => ‖x j‖) atTop (𝓝 0)

section Criterion

variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [HasSolidNorm E] [CompleteSpace E]

omit [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E] [CompleteSpace E] in
private theorem norm_tendsto_zero_iff {x : ℕ → E} :
    Tendsto (fun n => ‖x n‖) atTop (𝓝 0) ↔
      ∀ ε > 0, ∀ᶠ n in atTop, ‖x n‖ < ε := by
  simp [Metric.tendsto_nhds]

-- Thin a sequence with vanishing pairwise overlaps, then subtract a
-- norm-summable family of overlaps to obtain genuinely disjoint terms.
private theorem norm_null_of_small_pairwise_inf (h : DisjointSequencesAreNormNull E)
    {x : ℕ → E} {u : E} (hx : ∀ i, 0 ≤ x i) (hu : ∀ i, x i ≤ u)
    (hoverlap : ∀ i, Tendsto (fun j => ‖x i ⊓ x j‖) atTop (𝓝 0)) :
    Tendsto (fun i => ‖x i‖) atTop (𝓝 0) := by
  classical
  by_contra hn
  rw [norm_tendsto_zero_iff] at hn
  push Not at hn
  obtain ⟨ε, hε, hlarge⟩ := hn
  let b (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n
  have hbpos (n : ℕ) : 0 < b n := by dsimp [b]; positivity
  have hble (n : ℕ) : b n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hnext (n m : ℕ) : ∃ k > m, ε ≤ ‖x k‖ ∧
      ∀ i ≤ m, ‖x i ⊓ x k‖ ≤ (ε / 8) * b (n + 1) * b i := by
    have hevent : ∀ᶠ k in atTop, ∀ i ∈ range (m + 1),
        ‖x i ⊓ x k‖ < (ε / 8) * b (n + 1) * b i := by
      rw [eventually_all_finset]
      intro i _
      exact norm_tendsto_zero_iff.mp (hoverlap i) _ (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_gt_atTop m).and hevent)
    have hex : ∃ k ≥ N, ε ≤ ‖x k‖ := by
      by_contra! he
      exact hlarge (eventually_atTop.mpr ⟨N, fun k hk => (he k hk).not_ge⟩)
    obtain ⟨k, hk, hkε⟩ := hex
    exact ⟨k, (hN k hk).1, hkε, fun i hi =>
      ((hN k hk).2 i (mem_range.mpr (Nat.lt_succ_of_le hi))).le⟩
  have hfirst : ∃ k, ε ≤ ‖x k‖ := by
    obtain ⟨k, _, hk, _⟩ := hnext 0 0
    exact ⟨k, hk⟩
  let f : ℕ → ℕ := Nat.rec hfirst.choose (fun n m => (hnext n m).choose)
  have hfstep (n : ℕ) := (hnext n (f n)).choose_spec
  have hf : StrictMono f := strictMono_nat_of_lt_succ fun n => (hfstep n).1
  have hfε (n : ℕ) : ε ≤ ‖x (f n)‖ := by
    cases n with
    | zero => exact hfirst.choose_spec
    | succ n => exact (hfstep n).2.1
  let overlap (i j : ℕ) : E := if i = j then 0 else x (f i) ⊓ x (f j)
  have hone (i j : ℕ) (hij : i < j) :
      ‖x (f i) ⊓ x (f j)‖ ≤ (ε / 8) * b i * b j := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hi : i ≤ j := Nat.le_of_lt_succ hij
    have hbound := (hfstep j).2.2 (f i) (hf.monotone hi)
    calc
      ‖x (f i) ⊓ x (f (j + 1))‖ ≤ (ε / 8) * b (j + 1) * b (f i) := hbound
      _ ≤ (ε / 8) * b (j + 1) * b i := by
        gcongr
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (hf.id_le i)
      _ = (ε / 8) * b i * b (j + 1) := by ring
  have hnonneg (i j : ℕ) : 0 ≤ overlap i j := by
    dsimp [overlap]
    split <;> simp_all [le_inf_iff]
  have hbound (i j : ℕ) : ‖overlap i j‖ ≤ (ε / 8) * b j := by
    have hh : ‖overlap i j‖ ≤ (ε / 8) * b i * b j := by
      rcases lt_trichotomy i j with hij | rfl | hji
      · simpa [overlap, hij.ne] using hone i j hij
      · simp [overlap]; positivity
      · simpa [overlap, hji.ne', inf_comm, mul_right_comm (ε / 8)] using hone j i hji
    calc
      ‖overlap i j‖ ≤ (ε / 8) * b i * b j := hh
      _ ≤ (ε / 8) * 1 * b j := by gcongr; exact hble i
      _ = (ε / 8) * b j := by rw [mul_one]
  have hbSum : HasSum (fun j => (ε / 8) * b j) (ε / 4) := by
    have hg := (hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (ε / 8)
    convert hg using 1; norm_num [b]; ring
  have hnormsum (i : ℕ) : Summable fun j => ‖overlap i j‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hbound i) hbSum.summable
  have hsum (i : ℕ) := (hnormsum i).of_norm
  let correction (i : ℕ) : E := ∑' j, overlap i j
  have hcorrection (i j : ℕ) : overlap i j ≤ correction i :=
    (hsum i).le_tsum j (fun k _ => hnonneg i k)
  have hc (i : ℕ) : 0 ≤ correction i := (hnonneg i i).trans (hcorrection i i)
  have hcnorm (i : ℕ) : ‖correction i‖ ≤ ε / 4 := by
    exact (norm_tsum_le_tsum_norm (hnormsum i)).trans
      (((hnormsum i).tsum_le_tsum (hbound i) hbSum.summable).trans_eq hbSum.tsum_eq)
  let y (i : ℕ) : E := (x (f i) - correction i)⁺
  have hy (i : ℕ) : 0 ≤ y i := posPart_nonneg _
  have hyupper (i : ℕ) : y i ≤ u := by
    exact ((posPart_mono (sub_le_self _ (hc i))).trans_eq
      (posPart_eq_self.mpr (hx (f i)))).trans (hu (f i))
  have hdisj : Pairwise fun i j => y i ⊓ y j = 0 := by
    intro i j hij
    have hclip (i j : ℕ) (hij : i ≠ j) : y i ≤ (x (f i) - x (f j))⁺ := by
      have hle := hcorrection i j
      rw [show overlap i j = x (f i) ⊓ x (f j) by simp [overlap, hij]] at hle
      apply (posPart_mono (sub_le_sub_left hle _)).trans_eq
      rw [sub_inf, sub_self, sup_comm, ← posPart_def]
      exact posPart_eq_self.mpr (posPart_nonneg _)
    apply le_antisymm _ (le_inf (hy i) (hy j))
    refine (inf_le_inf (hclip i j hij) (hclip j i hij.symm)).trans_eq ?_
    rw [← neg_sub (x (f i)) (x (f j)), posPart_neg, posPart_inf_negPart_eq_zero]
  obtain ⟨i, hi⟩ := (norm_tendsto_zero_iff.mp (h y u hy hyupper hdisj)
    (ε / 2) (by positivity)).exists
  have hclose : ‖x (f i) - y i‖ ≤ ε / 4 := by
    have hlip := lipschitzWith_posPart.dist_le_mul (x (f i)) (x (f i) - correction i)
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul,
      posPart_eq_self.mpr (hx (f i)), sub_sub_cancel] at hlip
    exact hlip.trans (hcnorm i)
  have htri := norm_add_le (x (f i) - y i) (y i)
  rw [sub_add_cancel] at htri
  linarith [hfε i]

private theorem norm_null_of_finite_overlap (h : DisjointSequencesAreNormNull E)
    (k : ℕ) {x : ℕ → E} {u : E} (hx : ∀ i, 0 ≤ x i) (hu : ∀ i, x i ≤ u)
    (hfinite : ∀ s : Finset ℕ, s.card = k → ∀ z : E, 0 ≤ z →
      (∀ i ∈ s, z ≤ x i) → z = 0) : Tendsto (fun i => ‖x i‖) atTop (𝓝 0) := by
  induction k generalizing x with
  | zero =>
    have hz (i : ℕ) : x i = 0 := hfinite ∅ rfl (x i) (hx i) (by simp)
    simp [hz]
  | succ k ih =>
    by_cases hk : k = 0
    · have hz (i : ℕ) : x i = 0 := hfinite {i} (by simp [hk]) (x i) (hx i) (by simp)
      simp [hz]
    apply norm_null_of_small_pairwise_inf h hx hu
    intro i
    let tail (n : ℕ) := x i ⊓ x (n + (i + 1))
    have htail : Tendsto (fun n => ‖tail n‖) atTop (𝓝 0) := by
      apply ih (fun n => le_inf (hx i) (hx (n + (i + 1))))
        (fun _ => inf_le_left.trans (hu i))
      intro s hcard z hz hzs
      let shift : ℕ ↪ ℕ := ⟨fun n => n + (i + 1), fun a b hab => by simpa using hab⟩
      have hi : i ∉ s.map shift := by
        intro hmem
        obtain ⟨n, _, hn⟩ := mem_map.mp hmem
        change n + (i + 1) = i at hn
        omega
      apply hfinite (insert i (s.map shift)) (by rw [card_insert_of_notMem hi, card_map, hcard]) z hz
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · obtain ⟨n, hn⟩ := card_pos.mp (hcard.symm ▸ Nat.pos_of_ne_zero hk)
        exact (hzs n hn).trans inf_le_left
      · obtain ⟨n, hn, rfl⟩ := mem_map.mp hj
        exact (hzs n hn).trans inf_le_right
    exact (tendsto_add_atTop_iff_nat (i + 1)).mp htail

variable [NormedSpace ℝ E] [IsOrderedModule ℝ E]

-- An increasing sequence in [0,u] has increments whose finite subsums
-- are bounded by u. Cutting each increment at u/k gives k-wise zero infima.
private theorem norm_increments_tendsto_zero (h : DisjointSequencesAreNormNull E)
    {x : ℕ → E} {u : E} (hx : Monotone x) (hx0 : 0 ≤ x 0) (hu : ∀ n, x n ≤ u) :
    Tendsto (fun n => ‖x (n + 1) - x n‖) atTop (𝓝 0) := by
  letI : DistribLattice E := AddCommGroup.toDistribLattice E
  let d (n : ℕ) := x (n + 1) - x n
  have hd (n : ℕ) : 0 ≤ d n := sub_nonneg.mpr (hx (Nat.le_succ n))
  have hsum (s : Finset ℕ) : (∑ i ∈ s, d i) ≤ u := by
    have hsub : s ⊆ range (s.sup id + 1) := fun i hi =>
      mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hi))
    calc
      ∑ i ∈ s, d i ≤ ∑ i ∈ range (s.sup id + 1), d i :=
        sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hd i)
      _ = x (s.sup id + 1) - x 0 := sum_range_sub _ _
      _ ≤ u := (sub_le_self _ hx0).trans (hu _)
  refine norm_tendsto_zero_iff.mpr fun ε hε => ?_
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * ‖u‖ / ε)
  have hkpos : 0 < k := by
    exact_mod_cast (show 0 < (k : ℝ) from (by positivity : 0 ≤ 2 * ‖u‖ / ε).trans_lt hk)
  have hkreal : 0 < (k : ℝ) := by exact_mod_cast hkpos
  let v := (k : ℝ)⁻¹ • u
  have hv : 0 ≤ v := smul_nonneg (inv_nonneg.mpr hkreal.le) (hx0.trans (hu 0))
  have hvsmall : ‖v‖ < ε / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hkreal.le),
      inv_mul_eq_div, div_lt_iff₀ hkreal]
    have hk' := (div_lt_iff₀ hε).mp hk
    linarith
  let y (n : ℕ) := (d n - v)⁺
  have hy (n : ℕ) : 0 ≤ y n := posPart_nonneg _
  have hy_le (n : ℕ) : y n ≤ d n :=
    (posPart_mono (sub_le_self _ hv)).trans_eq (posPart_eq_self.mpr (hd n))
  have hy_null : Tendsto (fun n => ‖y n‖) atTop (𝓝 0) := by
    apply norm_null_of_finite_overlap h k hy (fun n =>
      (hy_le n).trans ((sub_le_self _ (hx0.trans (hx (Nat.zero_le n)))).trans (hu _)))
    intro s hs z hz hzy
    have hne : s.Nonempty := card_pos.mp (hs.symm ▸ hkpos)
    let a := s.inf' hne (fun i => d i - v)
    have ha (i : ℕ) (hi : i ∈ s) : a + v ≤ d i :=
      le_sub_iff_add_le.mp (inf'_le _ hi)
    have hscaled : (k : ℝ) • (a + v) ≤ u := by
      have hle := (sum_le_sum fun i hi => ha i hi).trans (hsum s)
      rwa [sum_const, hs, ← Nat.cast_smul_eq_nsmul ℝ] at hle
    have hku : (k : ℝ) • v = u := by
      dsimp [v]
      rw [smul_smul, mul_inv_cancel₀ hkreal.ne', one_smul]
    have hale : a ≤ 0 := by
      have hle := le_of_smul_le_smul_left
        (hscaled.trans_eq hku.symm) hkreal
      exact add_le_iff_nonpos_left.mp hle
    have hza : z ≤ a⁺ := by
      change z ≤ a ⊔ 0
      dsimp [a]
      rw [inf'_sup_distrib_right]
      exact le_inf' hne _ hzy
    exact le_antisymm (hza.trans_eq (posPart_eq_zero.mpr hale)) hz
  filter_upwards [norm_tendsto_zero_iff.mp hy_null (ε / 2) (by positivity)] with n hn
  have hdy : d n ≤ y n + v := sub_le_iff_le_add.mp (le_posPart _)
  have habs : |d n| ≤ |y n + v| := by
    simpa only [abs_of_nonneg (hd n), abs_of_nonneg (add_nonneg (hy n) hv)] using hdy
  have hnorm := (HasSolidNorm.solid habs).trans (norm_add_le (y n) v)
  exact hnorm.trans_lt (by linarith)

/-- Every increasing net bounded above converges in norm under the
disjoint-sequence condition. -/
theorem tendsto_of_monotone_bddAbove (h : DisjointSequencesAreNormNull E)
    {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] {x : ι → E}
    (hx : Monotone x) (hu : ∃ u, ∀ i, x i ≤ u) : ∃ a, Tendsto x atTop (𝓝 a) := by
  classical
  obtain ⟨u, hu⟩ := hu
  have htail (ε : ℝ) (hε : 0 < ε) : ∃ i, ∀ j ≥ i, ‖x j - x i‖ < ε := by
    by_contra! hbad
    let f : ℕ → ι := Nat.rec (Classical.choice ‹Nonempty ι›) (fun _ i => (hbad i).choose)
    have hstep (n : ℕ) : f n ≤ f (n + 1) ∧ ε ≤ ‖x (f (n + 1)) - x (f n)‖ :=
      (hbad (f n)).choose_spec
    let y (n : ℕ) := x (f n) - x (f 0)
    have hy : Monotone y :=
      monotone_nat_of_le_succ (fun n => sub_le_sub_right (hx (hstep n).1) _)
    have hy0 : 0 ≤ y 0 := by simp [y]
    have hyupper (n : ℕ) : y n ≤ u - x (f 0) := sub_le_sub_right (hu _) _
    obtain ⟨n, hn⟩ := (norm_tendsto_zero_iff.mp
      (norm_increments_tendsto_zero h hy hy0 hyupper) ε hε).exists
    have hcontra : ‖y (n + 1) - y n‖ < ε := hn
    rw [show y (n + 1) - y n = x (f (n + 1)) - x (f n) by dsimp [y]; abel] at hcontra
    exact hcontra.not_ge (hstep n).2
  apply CompleteSpace.complete
  refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩
  obtain ⟨i, hi⟩ := htail (ε / 2) (by positivity)
  refine ⟨x '' Set.Ici i, Filter.mem_map.mpr
    ((eventually_ge_atTop i).mono fun j hj => ⟨j, hj, rfl⟩), ?_⟩
  rintro _ ⟨j, hj, rfl⟩ _ ⟨k, hk, rfl⟩
  have htri := dist_triangle_right (x j) (x k) (x i)
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at htri
  rw [dist_eq_norm]
  linarith [hi j hj, hi k hk]

/-- The disjoint-sequence condition implies norm convergence for every
decreasing net with greatest lower bound zero. -/
theorem tendsto_zero_of_antitone_of_disjointSequences (h : DisjointSequencesAreNormNull E)
    {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] {x : ι → E}
    (hx : Antitone x) (hglb : IsGLB (Set.range x) 0) : Tendsto x atTop (𝓝 0) := by
  obtain ⟨a, ha⟩ := tendsto_of_monotone_bddAbove h (fun _ _ hij =>
    neg_le_neg (hx hij)) ⟨0, fun i => neg_nonpos.mpr (hglb.1 ⟨i, rfl⟩)⟩
  have hlim : Tendsto x atTop (𝓝 (-a)) := by simpa using ha.neg
  rwa [(isGLB_of_tendsto_atTop hx hlim).unique hglb] at hlim

/-- The same disjoint-sequence condition gives Dedekind completeness. -/
theorem exists_isLUB_of_disjointSequences (h : DisjointSequencesAreNormNull E)
    {s : Set E} (hs : s.Nonempty) (hb : BddAbove s) : ∃ a, IsLUB s a := by
  let t := supClosure s
  letI : Nonempty t := (hs.mono subset_supClosure).to_subtype
  letI : IsDirectedOrder t := supClosed_supClosure.directedOn.isDirectedOrder
  obtain ⟨u, hu⟩ := hb
  have hub : u ∈ upperBounds t := by rwa [upperBounds_supClosure]
  obtain ⟨a, ha⟩ := tendsto_of_monotone_bddAbove h
    (fun (i j : t) hij => show i.val ≤ j.val from hij) ⟨u, fun i => hub i.property⟩
  have hrange : Set.range (fun x : t => x.val) = t := Subtype.range_coe
  refine ⟨a, isLUB_supClosure.mp ?_⟩
  simpa only [hrange] using
    isLUB_of_tendsto_atTop (fun (i j : t) hij => show i.val ≤ j.val from hij) ha

/-- Install the Dedekind-complete lattice operations on the existing lattice. -/
@[implicit_reducible]
noncomputable def conditionallyCompleteLatticeOfDisjointSequences
    (h : DisjointSequencesAreNormNull E) : ConditionallyCompleteLattice E := by
  classical
  letI : SupSet E := ⟨fun s =>
    if hs : s.Nonempty ∧ BddAbove s then (exists_isLUB_of_disjointSequences h hs.1 hs.2).choose
    else 0⟩
  exact conditionallyCompleteLatticeOfLatticeOfsSup E fun s hb hs => by
    change IsLUB s (if hsb : s.Nonempty ∧ BddAbove s then
      (exists_isLUB_of_disjointSequences h hsb.1 hsb.2).choose else 0)
    rw [dif_pos ⟨hs, hb⟩]
    exact (exists_isLUB_of_disjointSequences h hs hb).choose_spec

end Criterion
end Axioms2
