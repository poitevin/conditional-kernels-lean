import NakanoFoundations.CutData

/-! Countable joint Borel values by the decreasing-sequence argument of Chapter 1. -/

namespace NakanoLattices

open MeasureTheory Set

noncomputable section

variable {C : Type*} [BooleanAlgebra C]
local notation "S" => IntrinsicRationalScalar C ⊥ ⊤

private theorem exists_next (join : (ℕ → C) → C)
    (hjoin : ∀ a, IsLUB (range a) (join a)) (a : ℕ → C) {d : C} (hd : d ≠ ⊥) :
    ∃ e, e ≠ ⊥ ∧ e ≤ d ∧ (e ≤ (join a)ᶜ ∨ ∃ n, e ≤ a n) := by
  by_cases h : d ⊓ join a = ⊥
  · refine ⟨d, hd, le_rfl, Or.inl (disjoint_compl_right_iff.mp ?_)⟩
    simpa only [compl_compl] using (disjoint_iff.mpr h : Disjoint d (join a))
  · have hn : ∃ n, d ⊓ a n ≠ ⊥ := by
      by_contra hall
      push Not at hall
      apply h
      apply le_antisymm _ bot_le
      rw [inf_comm]
      apply (isCompl_compl : IsCompl d dᶜ).le_sup_right_iff_inf_left_le.mp
      apply (hjoin a).2
      rintro _ ⟨n, rfl⟩
      apply (isCompl_compl : IsCompl d dᶜ).le_sup_right_iff_inf_left_le.mpr
      rw [inf_comm, hall n]
    obtain ⟨n, hn⟩ := hn
    exact ⟨d ⊓ a n, hn, inf_le_left, Or.inr ⟨n, inf_le_right⟩⟩

/-- A countable list of joins can be decided below any nonzero event. -/
private theorem exists_truth (join : (ℕ → C) → C)
    (hjoin : ∀ a, IsLUB (range a) (join a)) (R : Set (ℕ → C)) (hR : R.Countable)
    {d : C} (hd : d ≠ ⊥) :
    ∃ P : C → Prop, P d ∧ ¬ P ⊥ ∧ Monotone P ∧
      (∀ b, P b → ¬ P bᶜ) ∧
      ∀ a ∈ R, (P (join a) ↔ ∃ n, P (a n)) ∧ (P (join a) ∨ P (join a)ᶜ) := by
  let z : ℕ → C := fun _ => ⊤
  obtain ⟨r, hr⟩ := (hR.insert z).exists_eq_range ⟨z, mem_insert z R⟩
  let step (n : ℕ) (b : {b : C // b ≠ ⊥}) : {b : C // b ≠ ⊥} :=
    ⟨(exists_next join hjoin (r n) b.2).choose, (exists_next join hjoin (r n) b.2).choose_spec.1⟩
  let t : ℕ → {b : C // b ≠ ⊥} := Nat.rec ⟨d, hd⟩ step
  let P (b : C) := ∃ n, (t n).1 ≤ b
  have ht : Antitone (fun n => (t n).1) :=
    antitone_nat_of_succ_le fun n => (exists_next join hjoin (r n) (t n).2).choose_spec.2.1
  have hmono : Monotone P := fun _ _ h ⟨n, hn⟩ => ⟨n, hn.trans h⟩
  have hbot : ¬ P ⊥ := fun ⟨n, hn⟩ => (t n).2 (le_antisymm hn bot_le)
  have hdis : ∀ b, P b → ¬ P bᶜ := by
    rintro b ⟨i, hi⟩ ⟨j, hj⟩
    apply hbot
    refine ⟨max i j, ?_⟩
    simpa only [inf_compl_eq_bot] using
      le_inf ((ht (le_max_left i j)).trans hi) ((ht (le_max_right i j)).trans hj)
  refine ⟨P, ⟨0, le_rfl⟩, hbot, hmono, hdis, ?_⟩
  intro a ha
  obtain ⟨n, hn⟩ : a ∈ range r := hr ▸ mem_insert_of_mem z ha
  subst a
  have hstep : (t (n + 1)).1 ≤ (join (r n))ᶜ ∨ ∃ i, (t (n + 1)).1 ≤ r n i :=
    (exists_next join hjoin (r n) (t n).2).choose_spec.2.2
  have hfwd : P (join (r n)) → ∃ i, P (r n i) := by
    intro hp
    rcases hstep with hc | ⟨i, hi⟩
    · exact (hdis _ hp ⟨n + 1, hc⟩).elim
    · exact ⟨i, n + 1, hi⟩
  have hback : (∃ i, P (r n i)) → P (join (r n)) :=
    fun ⟨i, hi⟩ => hmono ((hjoin (r n)).1 (mem_range_self i)) hi
  exact ⟨⟨hfwd, hback⟩, hstep.elim (fun hc => Or.inr ⟨n + 1, hc⟩)
    (fun ⟨i, hi⟩ => Or.inl (hback ⟨i, n + 1, hi⟩))⟩

private def sequenceOf {α : Type*} [Countable α] [Nonempty α] (f : α → C) : ℕ → C :=
  (countable_range f).exists_eq_range (range_nonempty f) |>.choose

omit [BooleanAlgebra C] in
private theorem range_sequenceOf {α : Type*} [Countable α] [Nonempty α] (f : α → C) :
    range (sequenceOf f) = range f :=
  ((countable_range f).exists_eq_range (range_nonempty f)).choose_spec.symm

private theorem join_sequenceOf {α : Type*} [Countable α] [Nonempty α]
    (join : (ℕ → C) → C) (hjoin : ∀ a, IsLUB (range a) (join a))
    (f : α → C) {b : C} (hb : IsLUB (range f) b) : join (sequenceOf f) = b := by
  apply (hjoin (sequenceOf f)).unique
  simpa only [range_sequenceOf] using hb

omit [BooleanAlgebra C] in
private theorem truth_sequenceOf {α : Type*} [Countable α] [Nonempty α]
    (f : α → C) (P : C → Prop) :
    (∃ n, P (sequenceOf f n)) ↔ ∃ i, P (f i) := by
  constructor
  · rintro ⟨n, hn⟩
    have hn' : sequenceOf f n ∈ range f := range_sequenceOf f ▸ mem_range_self n
    obtain ⟨i, hi⟩ := hn'
    exact ⟨i, hi.symm ▸ hn⟩
  · rintro ⟨i, hi⟩
    have hi' : f i ∈ range (sequenceOf f) := (range_sequenceOf f).symm ▸ mem_range_self i
    obtain ⟨n, hn⟩ := hi'
    exact ⟨n, hn.symm ▸ hi⟩

private def exhaust (f : S) : ℕ → C := sequenceOf f.cut
private def bound (f : S) : ℕ → C := sequenceOf (fun q => (f.cut q)ᶜ)
private def round (f : S) (q : ℚ) : ℕ → C :=
  letI : Nonempty {r : ℚ // q < r} := ⟨⟨q + 1, lt_add_one q⟩⟩
  sequenceOf (fun r : {r : ℚ // q < r} => f.cut r.1)

private theorem join_bound (join : (ℕ → C) → C)
    (hjoin : ∀ a, IsLUB (range a) (join a)) (f : S) : join (bound f) = ⊤ := by
  apply join_sequenceOf join hjoin
  constructor
  · rintro _ ⟨q, rfl⟩
    exact le_top
  · intro b hb
    have h : bᶜ ≤ (⊥ : C) := f.finite.2 fun _ ⟨q, hq⟩ => hq ▸
      (by simpa only [compl_compl] using compl_le_compl (hb (mem_range_self q)))
    simpa only [compl_bot, compl_compl] using compl_le_compl h

private theorem realizes_scalar (join : (ℕ → C) → C)
    (hjoin : ∀ a, IsLUB (range a) (join a)) (f : S) (P : C → Prop)
    (htop : P ⊤) (hmono : Monotone P) (hdis : ∀ b, P b → ¬ P bᶜ)
    (hex : P (join (exhaust f)) → ∃ n, P (exhaust f n))
    (hbd : P (join (bound f)) → ∃ n, P (bound f n))
    (hr : ∀ q, P (join (round f q)) → ∃ n, P (round f q n)) :
    ∃ x : ℝ, ∀ q : ℚ, P (f.cut q) ↔ (q : ℝ) < x := by
  apply RationalUpperCutSystem.exists_real
  refine ⟨?_, ?_, fun r s hrs hs => hmono (f.antitone_cut hrs.le) hs, ?_⟩
  · exact (truth_sequenceOf f.cut P).mp
      (hex ((join_sequenceOf join hjoin f.cut f.exhaustive).symm ▸ htop))
  · obtain ⟨q, hq⟩ := (truth_sequenceOf (fun q => (f.cut q)ᶜ) P).mp
      (hbd ((join_bound join hjoin f).symm ▸ htop))
    exact ⟨q, fun hp => hdis _ hp hq⟩
  · intro q hq
    letI : Nonempty {r : ℚ // q < r} := ⟨⟨q + 1, lt_add_one q⟩⟩
    let a (r : {r : ℚ // q < r}) := f.cut r.1
    have hj : join (round f q) = f.cut q := join_sequenceOf join hjoin a (f.rounded q)
    obtain ⟨r, h⟩ := (truth_sequenceOf a P).mp (hr q (hj.symm ▸ hq))
    exact ⟨r.1, r.2, h⟩

/-- Well-founded Borel expressions over rational coordinate half-spaces. -/
private inductive BorelExpr (ι : Type*)
  | empty
  | upper (i : ι) (q : ℚ)
  | compl (u : BorelExpr ι)
  | union (u : ℕ → BorelExpr ι)

private def upperHalf {ι : Type*} (i : ι) (q : ℚ) : Set (ι → ℝ) :=
  (Function.eval i) ⁻¹' Ioi (q : ℝ)

namespace BorelExpr

variable {ι : Type*}

private def set : BorelExpr ι → Set (ι → ℝ)
  | .empty => ∅
  | .upper i q => upperHalf i q
  | .compl u => u.setᶜ
  | .union u => ⋃ n, (u n).set

private def eval (join : (ℕ → C) → C) (f : ι → S) : BorelExpr ι → C
  | .empty => ⊥
  | .upper i q => (f i).cut q
  | .compl u => (u.eval join f)ᶜ
  | .union u => join fun n => (u n).eval join f

private theorem measurableSet (u : BorelExpr ι) : MeasurableSet u.set := by
  induction u with
  | empty => exact MeasurableSet.empty
  | upper i q => exact measurable_pi_apply i measurableSet_Ioi
  | compl _ ih => exact ih.compl
  | union _ ih => exact MeasurableSet.iUnion ih

private theorem generateFrom_upperHalf :
    (inferInstance : MeasurableSpace (ι → ℝ)) =
      MeasurableSpace.generateFrom (range fun p : ι × ℚ => upperHalf p.1 p.2) := by
  apply le_antisymm
  · rw [MeasurableSpace.pi_eq_generateFrom_projections]
    apply MeasurableSpace.generateFrom_le
    rintro _ ⟨i, A, hA, rfl⟩
    suffices hp : @Measurable (ι → ℝ) ℝ (MeasurableSpace.generateFrom
        (range fun p : ι × ℚ => upperHalf p.1 p.2)) _ (Function.eval i) from hp hA
    change @Measurable (ι → ℝ) ℝ
      (MeasurableSpace.generateFrom (range fun p : ι × ℚ => upperHalf p.1 p.2))
      (borel ℝ) (Function.eval i)
    rw [Real.borel_eq_generateFrom_Ioi_rat]
    apply @measurable_generateFrom (ι → ℝ) ℝ
      (MeasurableSpace.generateFrom (range fun p : ι × ℚ => upperHalf p.1 p.2))
    intro A hA
    obtain ⟨q, hq⟩ := mem_iUnion.mp hA
    obtain rfl := mem_singleton_iff.mp hq
    exact MeasurableSpace.measurableSet_generateFrom ⟨(i, q), rfl⟩
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨⟨i, q⟩, rfl⟩
    exact measurable_pi_apply i measurableSet_Ioi

private theorem exists_expr {A : Set (ι → ℝ)} (hA : MeasurableSet A) :
    ∃ u : BorelExpr ι, u.set = A := by
  change MeasurableSet[(inferInstance : MeasurableSpace (ι → ℝ))] A at hA
  rw [generateFrom_upperHalf] at hA
  induction hA with
  | basic A h => obtain ⟨⟨i, q⟩, rfl⟩ := h; exact ⟨.upper i q, rfl⟩
  | empty => exact ⟨.empty, rfl⟩
  | compl A h ih => obtain ⟨u, hu⟩ := ih; exact ⟨.compl u, congrArg Compl.compl hu⟩
  | iUnion A h ih =>
    choose u hu using ih
    exact ⟨.union u, congrArg (fun a : ℕ → Set (ι → ℝ) => ⋃ n, a n) (funext hu)⟩

private def require (join : (ℕ → C) → C) (f : ι → S) : BorelExpr ι → Set (ℕ → C)
  | .empty => {(fun _ => ⊥)}
  | .upper i q => {(fun _ => (f i).cut q)}
  | .compl v => insert (fun _ => (v.eval join f)ᶜ) (v.require join f)
  | .union v => insert (fun _ => join (fun n => (v n).eval join f))
      (insert (fun n => (v n).eval join f) (⋃ n, (v n).require join f))

private theorem const_mem_require (join : (ℕ → C) → C) (f : ι → S) (u : BorelExpr ι) :
    (fun _ => u.eval join f) ∈ u.require join f := by
  cases u <;> simp [eval, require]

private theorem countable_require (join : (ℕ → C) → C) (f : ι → S) (u : BorelExpr ι) :
    (u.require join f).Countable := by
  induction u with
  | empty => exact countable_singleton _
  | upper _ _ => exact countable_singleton _
  | compl _ ih => exact ih.insert _
  | union _ ih => exact (countable_iUnion ih).insert _ |>.insert _

private theorem mem_iff_truth (join : (ℕ → C) → C) (hjoin : ∀ a, IsLUB (range a) (join a))
    (f : ι → S) (u : BorelExpr ι) (x : ι → ℝ) (P : C → Prop)
    (hbot : ¬ P ⊥) (hdis : ∀ b, P b → ¬ P bᶜ)
    (hcuts : ∀ i q, P ((f i).cut q) ↔ (q : ℝ) < x i)
    (hreq : ∀ a ∈ u.require join f,
      (P (join a) ↔ ∃ n, P (a n)) ∧ (P (join a) ∨ P (join a)ᶜ)) :
    x ∈ u.set ↔ P (u.eval join f) := by
  induction u with
  | empty => simpa only [set, eval, mem_empty_iff_false, false_iff] using hbot
  | upper i q => exact (hcuts i q).symm
  | compl u ih =>
    have hs a (ha : a ∈ u.require join f) := hreq a (mem_insert_of_mem _ ha)
    have hc := (hs _ (u.const_mem_require join f)).2
    have hj : join (fun _ => u.eval join f) = u.eval join f :=
      (hjoin _).unique (by simp only [range_const, isLUB_singleton])
    rw [hj] at hc
    change x ∉ u.set ↔ P (u.eval join f)ᶜ
    rw [ih hs]
    exact ⟨fun h => hc.resolve_left h, fun h hn => hdis _ hn h⟩
  | union u ih =>
    have hs j a (ha : a ∈ (u j).require join f) :=
      hreq a (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_iUnion.mpr ⟨j, ha⟩)))
    have hu := (hreq _ (mem_insert_of_mem _ (mem_insert _ _))).1
    change x ∈ ⋃ n, (u n).set ↔ P (join fun n => (u n).eval join f)
    simp only [mem_iUnion, hu, fun j => ih j (hs j)]

private theorem eval_empty [Countable ι] (join : (ℕ → C) → C)
    (hjoin : ∀ a, IsLUB (range a) (join a))
    (f : ι → S) (u : BorelExpr ι) (hu : u.set = ∅) : u.eval join f = ⊥ := by
  classical
  by_contra h
  let R := u.require join f ∪ range (fun i => exhaust (f i)) ∪
    range (fun i => bound (f i)) ∪ range (fun p : ι × ℚ => round (f p.1) p.2)
  have hR : R.Countable := (((u.countable_require join f).union (countable_range _)).union
    (countable_range _)).union (countable_range _)
  obtain ⟨P, hup, hbot, hmono, hdis, hreq⟩ := exists_truth join hjoin R hR h
  have hx (i : ι) : ∃ x : ℝ, ∀ q : ℚ, P ((f i).cut q) ↔ (q : ℝ) < x :=
    realizes_scalar join hjoin (f i) P (hmono le_top hup) hmono hdis
      (hreq _ (Or.inl (Or.inl (Or.inr (mem_range_self i))))).1.mp
      (hreq _ (Or.inl (Or.inr (mem_range_self i)))).1.mp
      (fun q => (hreq _ (Or.inr (mem_range_self (i, q)))).1.mp)
  choose x hx using hx
  have hmem := (u.mem_iff_truth join hjoin f x P hbot hdis hx
    (fun a ha => hreq a (Or.inl (Or.inl (Or.inl ha))))).mpr hup
  rw [hu] at hmem
  exact hmem

private theorem eval_le [Countable ι] (join : (ℕ → C) → C)
    (hjoin : ∀ a, IsLUB (range a) (join a)) (f : ι → S) (u v : BorelExpr ι)
    (hsub : u.set ⊆ v.set) : u.eval join f ≤ v.eval join f := by
  classical
  let w := BorelExpr.compl (.union fun n => if n = 0 then .compl u else v)
  have hset : w.set = u.set \ v.set := by
    ext x
    simp only [w, set, mem_compl_iff, mem_iUnion, mem_diff]
    constructor
    · intro h
      exact ⟨by simpa [set] using not_exists.mp h 0, by simpa using not_exists.mp h 1⟩
    · rintro ⟨hu, hv⟩ ⟨n, hn⟩
      by_cases h0 : n = 0 <;> simp [h0, set, hu, hv] at hn
  have hj : join (fun n => (if n = 0 then BorelExpr.compl u else v).eval join f) =
      (u.eval join f)ᶜ ⊔ v.eval join f := by
    apply (hjoin _).unique
    constructor
    · rintro _ ⟨n, rfl⟩
      by_cases h0 : n = 0 <;> simp [h0, eval, le_sup_left, le_sup_right]
    · intro b hb
      apply sup_le
      · simpa [eval] using hb (mem_range_self 0)
      · simpa using hb (mem_range_self 1)
  have hw := w.eval_empty join hjoin f (hset.trans (diff_eq_empty.mpr hsub))
  change (join (fun n => (if n = 0 then BorelExpr.compl u else v).eval join f))ᶜ = ⊥ at hw
  rw [hj, compl_sup, compl_compl] at hw
  exact (disjoint_compl_right_iff).mp (disjoint_iff.mpr hw)

end BorelExpr

variable {ι : Type*} [Countable ι]

/-- Joint Borel evaluation built directly in the given countably complete Boolean algebra. -/
def intrinsicJointBorel (join : (ℕ → C) → C)
    (hjoin : ∀ a, IsLUB (range a) (join a)) (f : ι → S) :
    SigmaBooleanEvaluation (ι → ℝ) C join where
  value A hA := (BorelExpr.exists_expr (A := A) hA).choose.eval join f
  map_empty := by
    have h := BorelExpr.exists_expr (MeasurableSet.empty : MeasurableSet (∅ : Set (ι → ℝ)))
    exact BorelExpr.eval_empty join hjoin f h.choose h.choose_spec
  map_compl A hA := by
    let u := (BorelExpr.exists_expr hA).choose
    let v := (BorelExpr.exists_expr hA.compl).choose
    change v.eval join f = (BorelExpr.compl u).eval join f
    have heq : v.set = (BorelExpr.compl u).set :=
      (BorelExpr.exists_expr hA.compl).choose_spec.trans
        (congrArg Compl.compl (BorelExpr.exists_expr hA).choose_spec).symm
    exact le_antisymm (BorelExpr.eval_le join hjoin f v _ heq.le)
      (BorelExpr.eval_le join hjoin f _ v heq.ge)
  map_iUnion A hA := by
    let u n := (BorelExpr.exists_expr (hA n)).choose
    let v := (BorelExpr.exists_expr (MeasurableSet.iUnion hA)).choose
    change v.eval join f = (BorelExpr.union u).eval join f
    have heq : v.set = (BorelExpr.union u).set :=
      (BorelExpr.exists_expr (MeasurableSet.iUnion hA)).choose_spec.trans
        (congrArg (fun a : ℕ → Set (ι → ℝ) => ⋃ n, a n)
          (funext fun n => (BorelExpr.exists_expr (hA n)).choose_spec)).symm
    exact le_antisymm (BorelExpr.eval_le join hjoin f v _ heq.le)
      (BorelExpr.eval_le join hjoin f _ v heq.ge)

theorem intrinsicJointBorel_coordinateCut (join : (ℕ → C) → C)
    (hjoin : ∀ a, IsLUB (range a) (join a)) (f : ι → S) (i : ι) (q : ℚ) :
    (intrinsicJointBorel join hjoin f).value ((Function.eval i) ⁻¹' Ioi (q : ℝ))
      (measurable_pi_apply i measurableSet_Ioi) = (f i).cut q := by
  have h := BorelExpr.exists_expr (measurable_pi_apply i measurableSet_Ioi :
    MeasurableSet ((Function.eval i) ⁻¹' Ioi (q : ℝ)))
  change h.choose.eval join f = (BorelExpr.upper i q).eval join f
  have heq : h.choose.set = (BorelExpr.upper i q).set := h.choose_spec
  exact le_antisymm (BorelExpr.eval_le join hjoin f h.choose _ heq.le)
    (BorelExpr.eval_le join hjoin f _ h.choose heq.ge)

theorem intrinsicJointBorel_unique (join : (ℕ → C) → C)
    (hjoin : ∀ a, IsLUB (range a) (join a)) (f : ι → S)
    (β : SigmaBooleanEvaluation (ι → ℝ) C join)
    (hcut : ∀ (i : ι) (q : ℚ), β.value ((Function.eval i) ⁻¹' Ioi (q : ℝ))
      (measurable_pi_apply i measurableSet_Ioi) = (f i).cut q)
    {A : Set (ι → ℝ)} (hA : MeasurableSet A) :
    β.value A hA = (intrinsicJointBorel join hjoin f).value A hA := by
  apply β.value_eq_of_generators _ _ BorelExpr.generateFrom_upperHalf _ hA
  rintro _ ⟨⟨i, q⟩, rfl⟩ _
  exact (hcut i q).trans (intrinsicJointBorel_coordinateCut join hjoin f i q).symm

end
end NakanoLattices
