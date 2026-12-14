import ConditionalKernelsNondividing.NondividingTransfer
import ConditionalKernelsNondividing.SequenceUltrafilter

/-! Lifting a sequence through a map of named families using an ultrapower. -/

namespace ContinuousLogic

open ConditionalKernelsNondividing Filter

universe u v w x z z' z''

variable {L : Signature.{u, v, w}} {M : Prestructure.{u, v, w, x} L}
  {Base : L.SortType → Type z} {Small : L.SortType → Type z'} {Large : L.SortType → Type z''}

private theorem formula_realize_sequenceUltrapower
    (U : Ultrafilter (ℕ → ℕ))
    {Names : L.SortType → Type*}
    (values : ∀ r, Names r → (ℕ → ℕ) → M.Carrier r)
    {k : ℕ} {Δ : Context L k} (φ : Formula L Δ) (names : Assignment Names Δ) :
    φ.realize (ReducedProduct.completedReducedProduct U (fun _ => M)).toPrestructure
      (fun i => (ReducedProduct.rawPrestructure U (fun _ => M)).completionEmbedding
        (Δ i) (values (Δ i) (names i))) =
      TruthValue.ultralimit U (fun s => φ.realize M (fun i => values (Δ i) (names i) s)) :=
  ReducedProduct.formula_realize_completed U (fun _ => M) φ (fun i => values (Δ i) (names i))

/-- A sequence of larger enumerations can be made indiscernible in an
elementary extension while preserving the entire type, over the base,
of its given indiscernible subenumerations. If the larger enumerations
share a type over the base, the lifted first enumeration has that type. -/
theorem IsIndiscernibleOver.exists_indiscernible_lift
    (base : ∀ r, Base r → M.Carrier r) (small : ℕ → ∀ r, Small r → M.Carrier r)
    (large : ℕ → ∀ r, Large r → M.Carrier r) (inc : ∀ r, Small r → Large r)
    (hinc : ∀ i r a, small i r a = large i r (inc r a))
    (hind : IsIndiscernibleOver base small) :
    ∃ (N : Structure.{u, v, w, x} L) (e : ElementaryEmbedding M N.toPrestructure)
      (lifted : ℕ → ∀ r, Large r → N.Carrier r),
      IsIndiscernibleOver (fun r a => e r (base r a)) lifted ∧
      ParameterInterpretationsHaveSameType
        (Parameters := fun r => Base r ⊕ (ℕ × Small r)) M N.toPrestructure
        (fun r => Sum.elim (base r) (fun j => small j.1 r j.2))
        (fun r => Sum.elim (fun a => e r (base r a)) (fun j => lifted j.1 r (inc r j.2))) ∧
      ∀ initial : ∀ r, Large r → M.Carrier r,
        (∀ j, ParameterInterpretationsHaveSameType (Parameters := fun r => Base r ⊕ Large r) M M
          (fun r => Sum.elim (base r) (initial r)) (fun r => Sum.elim (base r) (large j r))) →
        ParameterInterpretationsHaveSameType (Parameters := fun r => Base r ⊕ Large r) M N.toPrestructure
          (fun r => Sum.elim (base r) (initial r))
          (fun r => Sum.elim (fun a => e r (base r a)) (lifted 0 r)) := by
  classical
  let D := Ultrafilter.of (atTop : Filter ℕ)
  have hD : (D : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  obtain ⟨U, hU⟩ := exists_sequenceUltrafilter D
  let N := ReducedProduct.completedReducedProduct U (fun _ => M)
  let e := ReducedProduct.diagonalCompletedElementaryEmbedding U M
  let raw := ReducedProduct.rawPrestructure U (fun _ => M)
  let lifted (j : ℕ) (r : L.SortType) (a : Large r) : N.Carrier r :=
    raw.completionEmbedding r (fun s => large (s j) r a)
  refine ⟨N, e, lifted, ?_, ?_, ?_⟩
  · intro k first second hfirst hsecond m Δ φ names
    let eval (indices : Fin k → ℕ) :=
      φ.realize M (fun i => Sum.elim (base (Δ i))
        (fun j => large (indices j.1) (Δ i) j.2) (names i))
    have hvalue (indices : Fin k → ℕ) (hmono : StrictMono indices) :
        φ.realize N.toPrestructure (fun i => Sum.elim (fun a => e (Δ i) (base (Δ i) a))
          (fun j => lifted (indices j.1) (Δ i) j.2) (names i)) =
        TruthValue.ultralimit (sequenceMarginal D k) eval := by
      let values (r : L.SortType) (b : Base r ⊕ (Fin k × Large r)) (s : ℕ → ℕ) :=
        Sum.elim (base r) (fun j => large (s (indices j.1)) r j.2) b
      have hval (r : L.SortType) (b : Base r ⊕ (Fin k × Large r)) :
          Sum.elim (fun a => e r (base r a)) (fun j => lifted (indices j.1) r j.2) b =
            raw.completionEmbedding r (values r b) := by
        cases b <;> rfl
      simp only [hval]
      rw [formula_realize_sequenceUltrapower U values φ names]
      have hmap := Ultralimit.reindex U (fun s i => s (indices i)) eval
      rw [hU k indices hmono] at hmap
      exact hmap.symm
    exact (hvalue first hfirst).trans (hvalue second hsecond).symm
  · intro m Δ φ names
    let index (i : Fin m) := Sum.elim (fun _ => 0) Prod.fst (names i)
    let k := Finset.univ.sup index + 1
    let selected (i : Fin m) : Base (Δ i) ⊕ (Fin k × Small (Δ i)) :=
      match h : names i with
      | .inl a => .inl a
      | .inr j => .inr (⟨j.1, Nat.lt_succ_of_le
          (by simpa only [index, h, Sum.elim_inr] using Finset.le_sup (f := index) (Finset.mem_univ i))⟩, j.2)
    have hselected (indices : ℕ → ℕ) (i : Fin m) :
        Sum.elim (base (Δ i)) (fun j : Fin k × Small (Δ i) => small (indices j.1) (Δ i) j.2)
          (selected i) =
        Sum.elim (base (Δ i)) (fun j : ℕ × Small (Δ i) => small (indices j.1) (Δ i) j.2) (names i) := by
      unfold selected
      split <;> simp_all only [Sum.elim_inl, Sum.elim_inr]
    have hselectedId (i : Fin m) :
        Sum.elim (base (Δ i)) (fun j : Fin k × Small (Δ i) => small j.1 (Δ i) j.2) (selected i) =
        Sum.elim (base (Δ i)) (fun j : ℕ × Small (Δ i) => small j.1 (Δ i) j.2) (names i) :=
      hselected id i
    have hmono : ∀ᶠ s in (U : Filter (ℕ → ℕ)), StrictMono (fun i : Fin k => s i) := by
      apply Filter.eventually_map.mp
      rw [← Ultrafilter.coe_map, hU k (fun i => (i : ℕ)) (fun _ _ h => h)]
      exact eventually_sequenceMarginal_strictMono hD k
    let values (r : L.SortType) (b : Base r ⊕ (ℕ × Small r)) (s : ℕ → ℕ) :=
      Sum.elim (base r) (fun j => large (s j.1) r (inc r j.2)) b
    have hval (r : L.SortType) (b : Base r ⊕ (ℕ × Small r)) :
        Sum.elim (fun a => e r (base r a)) (fun j => lifted j.1 r (inc r j.2)) b =
          raw.completionEmbedding r (values r b) := by
      cases b <;> rfl
    have hvalues (s : ℕ → ℕ) (i : Fin m) :
        values (Δ i) (names i) s =
          Sum.elim (base (Δ i)) (fun j : ℕ × Small (Δ i) => small (s j.1) (Δ i) j.2) (names i) := by
      unfold values
      cases names i with
      | inl a => rfl
      | inr j => exact (hinc (s j.1) (Δ i) j.2).symm
    simp only [hval]
    rw [formula_realize_sequenceUltrapower U values φ names]
    symm
    calc
      _ = TruthValue.ultralimit U (fun _ => φ.realize M (fun i =>
          Sum.elim (base (Δ i)) (fun j => small j.1 (Δ i) j.2) (names i))) := by
        apply Ultralimit.congr
        filter_upwards [hmono] with s hs
        have h := hind k (fun i => s i) (fun i => i) hs (fun _ _ hij => hij) φ selected
        simpa only [hvalues, hselected, hselectedId] using h
      _ = _ := Ultralimit.const _ _
  · intro initial hinit k Δ φ names
    let values (r : L.SortType) (a : Base r ⊕ Large r) (s : ℕ → ℕ) :=
      Sum.elim (base r) (large (s 0) r) a
    have hval (r : L.SortType) (a : Base r ⊕ Large r) :
        Sum.elim (fun b => e r (base r b)) (lifted 0 r) a =
          raw.completionEmbedding r (values r a) := by
      cases a <;> rfl
    simp only [hval]
    rw [formula_realize_sequenceUltrapower U values φ names]
    have hconstant : (fun s => φ.realize M (fun i => values (Δ i) (names i) s)) =
        (fun _ => φ.realize M (fun i => Sum.elim (base (Δ i)) (initial (Δ i)) (names i))) :=
      funext fun s => (hinit (s 0) φ names).symm
    rw [hconstant]
    exact (Ultralimit.const _ _).symm

variable {U : Structure.{u, v, w, x} L} {κ : Cardinal.{max u v w x}}
  {B S T : L.SortType → Type (max u v w x)}

/-- A small indiscernible sequence of subenumerations has an indiscernible
lift with prescribed first larger enumeration. The subenumerations of
the lift have the original full sequence type over the base. -/
theorem IsIndiscernibleOver.exists_lift_in_saturatedModel
    (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
    (hcountable : Cardinal.aleph0 < κ)
    (hbase : Cardinal.mk (Σ r, B r) < κ) (hsmall : Cardinal.mk (Σ r, S r) < κ)
    (hlarge : Cardinal.mk (Σ r, T r) < κ)
    (base : ∀ r, B r → U.Carrier r) (parameter : ∀ r, T r → U.Carrier r)
    (inc : ∀ r, S r → T r) (copies : ℕ → ∀ r, S r → U.Carrier r)
    (hzero : copies 0 = fun r a => parameter r (inc r a))
    (hind : IsIndiscernibleOver base copies) :
    ∃ image : ℕ → ∀ r, T r → U.Carrier r,
      image 0 = parameter ∧ IsIndiscernibleOver base image ∧
      ParameterInterpretationsHaveSameType (Parameters := fun r => B r ⊕ (ℕ × S r))
        U.toPrestructure U.toPrestructure
        (fun r => Sum.elim (base r) (fun j => copies j.1 r j.2))
        (fun r => Sum.elim (base r) (fun j => image j.1 r (inc r j.2))) := by
  have hbaseSmall : Cardinal.mk (Σ r, B r ⊕ S r) < κ := by
    rw [Cardinal.mk_congr (Equiv.sigmaSumDistrib B S), Cardinal.mk_sum]
    simpa only [Cardinal.lift_id] using Cardinal.add_lt_of_lt hcountable.le hbase hsmall
  have hautomorphism (i : ℕ) : ∃ σ : Isomorphism U.toPrestructure U.toPrestructure,
      (∀ r a, σ r (base r a) = base r a) ∧
      ∀ r a, σ r (parameter r (inc r a)) = copies i r a := by
    have htype : ParameterInterpretationsHaveSameType (Parameters := fun r => B r ⊕ S r)
        U.toPrestructure U.toPrestructure
        (fun r => Sum.elim (base r) (copies 0 r)) (fun r => Sum.elim (base r) (copies i r)) :=
      hind.sameTypeAt 0 i
    rw [hzero] at htype
    obtain ⟨σ, hσ⟩ := hhom (fun r => B r ⊕ S r) hbaseSmall
      (fun r => Sum.elim (base r) (fun a => parameter r (inc r a)))
      (fun r => Sum.elim (base r) (copies i r)) htype
    exact ⟨σ, fun r a => hσ r (.inl a), fun r a => hσ r (.inr a)⟩
  choose σ hσ using hautomorphism
  let large (i : ℕ) (r : L.SortType) (a : T r) := σ i r (parameter r a)
  have htypes (i : ℕ) : ParameterInterpretationsHaveSameType (Parameters := fun r => B r ⊕ T r)
      U.toPrestructure U.toPrestructure
      (fun r => Sum.elim (base r) (parameter r)) (fun r => Sum.elim (base r) (large i r)) := by
    intro k Δ φ names
    have heq (r : L.SortType) (a : B r ⊕ T r) :
        σ i r (Sum.elim (base r) (parameter r) a) = Sum.elim (base r) (large i r) a := by
      cases a with
      | inl a => exact (hσ i).1 r a
      | inr a => rfl
    have himage := Formula.realize_isomorphism (σ i) φ
      (fun j => Sum.elim (base (Δ j)) (parameter (Δ j)) (names j))
    change _ = φ.realize U.toPrestructure
      (fun j => σ i (Δ j) (Sum.elim (base (Δ j)) (parameter (Δ j)) (names j))) at himage
    simpa only [heq] using himage
  obtain ⟨N, e, lifted, hindLift, hsubtype, hfirst⟩ :=
    IsIndiscernibleOver.exists_indiscernible_lift base copies large inc (fun i r a => ((hσ i).2 r a).symm) hind
  let sourceBase (r : L.SortType) (a : B r) := e r (base r a)
  have hfirst' : ParameterInterpretationsHaveSameType (Parameters := fun r => B r ⊕ T r)
      N.toPrestructure U.toPrestructure
      (fun r => Sum.elim (sourceBase r) (lifted 0 r)) (fun r => Sum.elim (base r) (parameter r)) :=
    fun φ names => (hfirst parameter htypes φ names).symm
  obtain ⟨image, himageZero, hindImage, htransported⟩ :=
    IsIndiscernibleOver.exists_copy_of_first_sameType hsat base parameter sourceBase lifted hfirst' hindLift
      (CompleteTypeSpace.indiscernibleTestNames_small hcountable hbase hlarge)
  refine ⟨image, himageZero, hindImage, ?_⟩
  let select (r : L.SortType) : B r ⊕ (ℕ × S r) → (B r ⊕ T r) ⊕ (ℕ × T r)
    | .inl a => .inl (.inl a)
    | .inr a => .inr (a.1, inc r a.2)
  have hsource (r : L.SortType) (a : B r ⊕ (ℕ × S r)) :
      Sum.elim (Sum.elim (sourceBase r) (lifted 0 r)) (fun j => lifted j.1 r j.2) (select r a) =
        Sum.elim (sourceBase r) (fun j => lifted j.1 r (inc r j.2)) a := by
    cases a <;> rfl
  have htarget (r : L.SortType) (a : B r ⊕ (ℕ × S r)) :
      Sum.elim (Sum.elim (base r) (parameter r)) (fun j => image j.1 r j.2) (select r a) =
        Sum.elim (base r) (fun j => image j.1 r (inc r j.2)) a := by
    cases a <;> rfl
  intro k Δ φ names
  refine (hsubtype φ names).trans ?_
  simpa only [hsource, htarget] using htransported φ (fun i => select (Δ i) (names i))

namespace CompleteTypeSpace

variable {n : ℕ} {Γ : Context L n}

/-- Over a saturated strongly homogeneous ambient model, nondividing is
preserved by restricting the right-hand parameter names. -/
theorem DoesNotDivideOver.parameterRestriction
    (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
    (hcountable : Cardinal.aleph0 < κ)
    (hbase : Cardinal.mk (Σ r, B r) < κ) (hsmall : Cardinal.mk (Σ r, S r) < κ)
    (hlarge : Cardinal.mk (Σ r, T r) < κ)
    {base : ∀ r, B r → U.Carrier r} {parameter : ∀ r, T r → U.Carrier r}
    (inc : ∀ r, S r → T r) {p : CompleteTypeSpace U.toPrestructure parameter Γ}
    (hp : DoesNotDivideOver base p) :
    DoesNotDivideOver base (CompleteTypeSpace.parameterRestriction inc U.toPrestructure parameter p) := by
  intro copies hzero hind
  obtain ⟨image, himageZero, hindImage, htransported⟩ :=
    IsIndiscernibleOver.exists_lift_in_saturatedModel hsat hhom hcountable hbase hsmall hlarge
      base parameter inc copies hzero hind
  obtain ⟨W, f, a, ha⟩ := hp image himageZero hindImage
  let source (i : ℕ) (r : L.SortType) (b : S r) := image i r (inc r b)
  exact exists_realizingCopies_of_parameterSameType hcountable.le (sequenceNames_small hcountable hsmall)
    (CompleteTypeProfile.restrictParameters inc p.1) source copies
    (fun φ names => (htransported φ (fun i => Sum.inr (names i))).symm) f a
    (fun i => (CompleteTypeProfile.restrictParameters_realizedCompleteTypeProfile inc W
      (fun r b => f r (image i r b)) a).symm.trans
        (congrArg (CompleteTypeProfile.restrictParameters inc) (ha i)))

/-- Right-hand parameter restriction also preserves nondividing tested in
elementary extensions of the saturated ambient model. -/
theorem DoesNotDivideOverInExtensions.parameterRestriction
    (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
    (hcountable : Cardinal.aleph0 < κ)
    (hbase : Cardinal.mk (Σ r, B r) < κ) (hsmall : Cardinal.mk (Σ r, S r) < κ)
    (hlarge : Cardinal.mk (Σ r, T r) < κ)
    {base : ∀ r, B r → U.Carrier r} {parameter : ∀ r, T r → U.Carrier r}
    (inc : ∀ r, S r → T r) {p : CompleteTypeSpace U.toPrestructure parameter Γ}
    (hp : DoesNotDivideOverInExtensions (U := U) base p) :
    DoesNotDivideOverInExtensions (U := U) base
      (CompleteTypeSpace.parameterRestriction inc U.toPrestructure parameter p) := by
  have hambient : DoesNotDivideOver base p :=
    (doesNotDivideOver_iff_inExtensions (U := U) hsat hcountable.le
      (indiscernibleTestNames_small hcountable hbase hlarge) base p).mpr hp
  apply (doesNotDivideOver_iff_inExtensions (U := U) hsat hcountable.le
    (indiscernibleTestNames_small hcountable hbase hsmall) base _).mp
  exact DoesNotDivideOver.parameterRestriction hsat hhom hcountable hbase hsmall hlarge inc hambient

end CompleteTypeSpace

end ContinuousLogic
