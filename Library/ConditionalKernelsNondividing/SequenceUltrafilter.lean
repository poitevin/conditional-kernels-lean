import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Finset.Lattice.Fold

/-! An ultrafilter on sequences with the same marginal on each increasing
selection of a given finite length. -/

namespace ConditionalKernelsNondividing

open Filter Set

private theorem map_bind {α β γ : Type*} (D : Ultrafilter α)
    (f : α → Ultrafilter β) (g : β → γ) :
    (D.bind f).map g = D.bind (fun a => (f a).map g) := by
  apply Ultrafilter.coe_injective
  ext s
  simp only [Ultrafilter.coe_map, Filter.mem_map, Ultrafilter.bind, Ultrafilter.ofComplNotMemIff,
    Filter.mem_bind']

private theorem bind_const {α β : Type*} (D : Ultrafilter α) (E : Ultrafilter β) :
    D.bind (fun _ => E) = E := by
  apply Ultrafilter.coe_injective
  ext s
  change (∀ᶠ _ in (D : Filter α), s ∈ (E : Filter β)) ↔ s ∈ (E : Filter β)
  exact eventually_const

/-- The Fubini product which chooses the coordinates in increasing index
order, using the same ultrafilter at each coordinate. -/
def sequenceMarginal (D : Ultrafilter ℕ) : (k : ℕ) → Ultrafilter (Fin k → ℕ)
  | 0 => pure (fun i => Fin.elim0 i)
  | k + 1 => D.bind fun a => (sequenceMarginal D k).map (Fin.cons a)

private theorem sequenceMarginal_succ (D : Ultrafilter ℕ) (k : ℕ) :
    sequenceMarginal D (k + 1) = D.bind (fun a => (sequenceMarginal D k).map (Fin.cons a)) :=
  rfl

/-- Selecting increasing coordinates commutes with these finite Fubini
products. -/
theorem map_sequenceMarginal (D : Ultrafilter ℕ) :
    ∀ {m k : ℕ} (select : Fin k → Fin m), StrictMono select →
      (sequenceMarginal D m).map (fun f i => f (select i)) = sequenceMarginal D k := by
  intro m
  induction m with
  | zero =>
    intro k select hselect
    have hk : k = 0 := by
      have hcard := Fintype.card_le_of_injective select hselect.injective
      simpa using hcard
    subst k
    have heq : (fun (f : Fin 0 → ℕ) i => f (select i)) = id := by
      funext f i
      exact Fin.elim0 i
    rw [heq, Ultrafilter.map_id]
  | succ m ih =>
    intro k select hselect
    cases k with
    | zero =>
      have heq : (fun (f : Fin (m + 1) → ℕ) i => f (select i)) =
          (fun _ => fun i => Fin.elim0 i) := by
        funext f i
        exact Fin.elim0 i
      rw [heq, sequenceMarginal]
      apply Ultrafilter.coe_injective
      simp only [Ultrafilter.coe_map, Ultrafilter.coe_pure, Filter.map_const]
    | succ k =>
      by_cases hzero : select 0 = 0
      · have hnz (i : Fin k) : select i.succ ≠ 0 := by
          have hi := hselect (Fin.succ_pos i)
          rw [hzero] at hi
          exact ne_of_gt hi
        let tail (i : Fin k) := (select i.succ).pred (hnz i)
        have htail (i : Fin k) : (tail i).succ = select i.succ := Fin.succ_pred _ _
        have hmono : StrictMono tail := by
          intro i j hij
          rw [← Fin.succ_lt_succ_iff, htail, htail]
          exact hselect (Fin.succ_lt_succ_iff.mpr hij)
        rw [sequenceMarginal, map_bind, sequenceMarginal]
        congr 1
        funext a
        have hcons (f : Fin m → ℕ) :
            (fun i => Fin.cons (α := fun _ : Fin (m + 1) => ℕ) a f (select i)) =
              Fin.cons (α := fun _ : Fin (k + 1) => ℕ) a (fun i => f (tail i)) := by
          funext i
          cases i using Fin.cases with
          | zero => rw [hzero]; rfl
          | succ i => rw [← htail i]; rfl
        have hfun :
            (fun (f : Fin (m + 1) → ℕ) i => f (select i)) ∘ Fin.cons a =
              Fin.cons a ∘ (fun (f : Fin m → ℕ) i => f (tail i)) := funext hcons
        rw [Ultrafilter.map_map, hfun, ← Ultrafilter.map_map, ih tail hmono]
      · have hnz (i : Fin (k + 1)) : select i ≠ 0 := by
          exact ne_of_gt ((Fin.pos_iff_ne_zero.mpr hzero).trans_le (hselect.monotone (Fin.zero_le i)))
        let tail (i : Fin (k + 1)) := (select i).pred (hnz i)
        have htail (i : Fin (k + 1)) : (tail i).succ = select i := Fin.succ_pred _ _
        have hmono : StrictMono tail := by
          intro i j hij
          rw [← Fin.succ_lt_succ_iff, htail, htail]
          exact hselect hij
        have hconst (a : ℕ) :
            ((sequenceMarginal D m).map (Fin.cons (α := fun _ : Fin (m + 1) => ℕ) a)).map
              (fun f i => f (select i)) =
              sequenceMarginal D (k + 1) := by
          rw [Ultrafilter.map_map, ← ih tail hmono]
          congr 1
          funext f i
          change Fin.cons (α := fun _ : Fin (m + 1) => ℕ) a f (select i) = f (tail i)
          rw [← htail i]
          rfl
        rw [sequenceMarginal_succ D m, map_bind]
        simp only [hconst, bind_const]

private theorem eventually_sequenceMarginal_gt {D : Ultrafilter ℕ} (hD : (D : Filter ℕ) ≤ atTop)
    (a : ℕ) : ∀ k, ∀ᶠ f in (sequenceMarginal D k : Filter (Fin k → ℕ)), ∀ i, a < f i
  | 0 => Eventually.of_forall fun _ i => Fin.elim0 i
  | k + 1 => by
    simp only [sequenceMarginal, Ultrafilter.bind, Ultrafilter.ofComplNotMemIff, Filter.eventually_bind,
      Ultrafilter.coe_map, Filter.eventually_map]
    filter_upwards [(eventually_gt_atTop a).filter_mono hD] with b hb
    filter_upwards [eventually_sequenceMarginal_gt hD a k] with f hf i
    cases i using Fin.cases with
    | zero => exact hb
    | succ i => exact hf i

/-- A nonprincipal index ultrafilter gives increasing tuples almost
everywhere in each Fubini marginal. -/
theorem eventually_sequenceMarginal_strictMono {D : Ultrafilter ℕ} (hD : (D : Filter ℕ) ≤ atTop) :
    ∀ k, ∀ᶠ f in (sequenceMarginal D k : Filter (Fin k → ℕ)), StrictMono f
  | 0 => Eventually.of_forall fun _ i => Fin.elim0 i
  | k + 1 => by
    simp only [sequenceMarginal, Ultrafilter.bind, Ultrafilter.ofComplNotMemIff, Filter.eventually_bind,
      Ultrafilter.coe_map, Filter.eventually_map]
    apply Eventually.of_forall
    intro a
    filter_upwards [eventually_sequenceMarginal_strictMono hD k, eventually_sequenceMarginal_gt hD a k] with f hf hgt i j hij
    cases j using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ hij).elim
    | succ j =>
      cases i using Fin.cases with
      | zero => exact hgt j
      | succ i => exact hf (Fin.succ_lt_succ_iff.mp hij)

/-- There is an ultrafilter on sequences whose pushforward along each
increasing finite selection is the corresponding Fubini product. -/
theorem exists_sequenceUltrafilter (D : Ultrafilter ℕ) :
    ∃ U : Ultrafilter (ℕ → ℕ), ∀ (k : ℕ) (indices : Fin k → ℕ), StrictMono indices →
      U.map (fun s i => s (indices i)) = sequenceMarginal D k := by
  let take (k : ℕ) (s : ℕ → ℕ) (i : Fin k) := s i
  let constraints (k : ℕ) := Filter.comap (take k) (sequenceMarginal D k : Filter (Fin k → ℕ))
  have hanti : Antitone constraints := by
    intro k m hkm
    let select : Fin k → Fin m := Fin.castLE hkm
    have hselect : StrictMono select := fun _ _ h => h
    have htake : take k = (fun f i => f (select i)) ∘ take m := rfl
    change Filter.comap (take m) _ ≤ Filter.comap (take k) _
    rw [htake, ← Filter.comap_comap]
    apply Filter.comap_mono
    apply Filter.map_le_iff_le_comap.mp
    rw [← Ultrafilter.coe_map, map_sequenceMarginal D select hselect]
  have hne (k : ℕ) : NeBot (constraints k) := by
    apply (sequenceMarginal D k).neBot'.comap_of_surj
    intro f
    exact ⟨fun i => if h : i < k then f ⟨i, h⟩ else 0, funext fun i => dif_pos i.isLt⟩
  letI : NeBot (⨅ k, constraints k) := iInf_neBot_of_directed'
    (fun i j => ⟨max i j, hanti (le_max_left _ _), hanti (le_max_right _ _)⟩) hne
  let U := Ultrafilter.of (⨅ k, constraints k)
  have hprefix (k : ℕ) : U.map (take k) = sequenceMarginal D k := by
    apply Ultrafilter.eq_of_le
    apply Filter.map_le_iff_le_comap.mpr
    exact (Ultrafilter.of_le (⨅ k, constraints k)).trans (iInf_le constraints k)
  refine ⟨U, fun k indices hindices => ?_⟩
  let m := Finset.univ.sup indices + 1
  let select (i : Fin k) : Fin m :=
    ⟨indices i, Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))⟩
  have hselect : StrictMono select := fun i j hij => hindices hij
  change U.map ((fun f i => f (select i)) ∘ take m) = _
  rw [← Ultrafilter.map_map, hprefix, map_sequenceMarginal D select hselect]

end ConditionalKernelsNondividing
