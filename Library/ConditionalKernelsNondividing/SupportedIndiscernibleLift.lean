import ConditionalKernelsNondividing.DefinableSupportLift
import ConditionalKernelsNondividing.FiniteNondividingTests

/-! Indiscernible lifting and right restriction through defining supports. -/

namespace ContinuousLogic

open Set

universe u v w x z

variable {L : Signature.{u, v, w}} {U : Structure.{u, v, w, x} L}
  {κ : Cardinal.{max u v w x}} {B S D : L.SortType → Type (max u v w x)}
  {T : L.SortType → Type z}

/-- A small indiscernible subenumeration lifts to an arbitrary larger
enumeration defined over a small support. The entire first enumeration is
prescribed, and the full type of the smaller sequence is preserved. -/
theorem IsIndiscernibleOver.exists_lift_in_saturatedModel_definableSupport
    (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
    (hcountable : Cardinal.aleph0 < κ)
    (hbase : Cardinal.mk (Σ r, B r) < κ) (hsmall : Cardinal.mk (Σ r, S r) < κ)
    (hsupport : Cardinal.mk (Σ r, D r) < κ)
    (base : ∀ r, B r → U.Carrier r) (support : ∀ r, D r → U.Carrier r)
    (parameter : ∀ r, T r → U.Carrier r)
    (hdef : ∀ r a, parameter r a ∈ definableClosure U
      (fun s => range (Sum.elim (base s) (support s))) r)
    (inc : ∀ r, S r → T r) (copies : ℕ → ∀ r, S r → U.Carrier r)
    (hzero : copies 0 = fun r a => parameter r (inc r a))
    (hind : IsIndiscernibleOver base copies) :
    ∃ image : ℕ → ∀ r, T r → U.Carrier r,
      image 0 = parameter ∧ IsIndiscernibleOver base image ∧
      ParameterInterpretationsHaveSameType U.toPrestructure U.toPrestructure
        (fun r => Sum.elim (base r) (fun j : ℕ × S r => copies j.1 r j.2))
        (fun r => Sum.elim (base r) (fun j : ℕ × S r => image j.1 r (inc r j.2))) := by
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
  let initial (r : L.SortType) := Sum.elim (support r) (parameter r)
  let large (i : ℕ) (r : L.SortType) (a : D r ⊕ T r) := σ i r (initial r a)
  let includeSmall (r : L.SortType) (a : S r) : D r ⊕ T r := .inr (inc r a)
  have htypes (i : ℕ) : ParameterInterpretationsHaveSameType U.toPrestructure U.toPrestructure
      (fun r => Sum.elim (base r) (initial r)) (fun r => Sum.elim (base r) (large i r)) := by
    intro k Δ φ names
    have heq (r : L.SortType) (a : B r ⊕ (D r ⊕ T r)) :
        σ i r (Sum.elim (base r) (initial r) a) = Sum.elim (base r) (large i r) a := by
      cases a with
      | inl a => exact (hσ i).1 r a
      | inr a => rfl
    have h := Formula.realize_isomorphism (σ i) φ
      (fun j => Sum.elim (base (Δ j)) (initial (Δ j)) (names j))
    change _ = φ.realize U.toPrestructure
      (fun j => σ i (Δ j) (Sum.elim (base (Δ j)) (initial (Δ j)) (names j))) at h
    simpa only [heq] using h
  obtain ⟨N, e, lifted, hindLift, hsubtype, hfirst⟩ :=
    IsIndiscernibleOver.exists_indiscernible_lift base copies large includeSmall
      (fun i r a => ((hσ i).2 r a).symm) hind
  let sourceBase (r : L.SortType) (a : B r) := e r (base r a)
  have hfirstType : ParameterInterpretationsHaveSameType U.toPrestructure N.toPrestructure
      (fun r => Sum.elim (base r) (initial r))
      (fun r => Sum.elim (sourceBase r) (lifted 0 r)) := hfirst initial htypes
  have hdefined (i : ℕ) (r : L.SortType) (a : T r) :
      lifted i r (.inr a) ∈ definableClosure N
        (fun s => range (Sum.elim (sourceBase s) (fun d => lifted i s (.inl d)))) r := by
    have htype : ParameterInterpretationsHaveSameType U.toPrestructure N.toPrestructure
        (fun s => Sum.elim (base s) (initial s))
        (fun s => Sum.elim (sourceBase s) (lifted i s)) :=
      fun φ names => (hfirstType φ names).trans (hindLift.sameTypeAt 0 i φ names)
    let select (s : L.SortType) : B s ⊕ D s → B s ⊕ (D s ⊕ T s) := Sum.map id Sum.inl
    have hs (s : L.SortType) (name : B s ⊕ D s) :
        Sum.elim (base s) (initial s) (select s name) = Sum.elim (base s) (support s) name := by
      cases name <;> rfl
    have ht (s : L.SortType) (name : B s ⊕ D s) :
        Sum.elim (sourceBase s) (lifted i s) (select s name) =
          Sum.elim (sourceBase s) (fun d => lifted i s (.inl d)) name := by
      cases name <;> rfl
    have h := ElementaryMap.ofParameterSameType_mem_definableClosure_subfamily
      (fun s => Sum.elim (base s) (initial s))
      (fun s => Sum.elim (sourceBase s) (lifted i s)) htype select r (.inr (.inr a))
      (by simpa only [hs] using hdef r a)
    simpa only [ht] using h
  obtain ⟨imageBig, hzeroBig, hindBig, htransported⟩ :=
    IsIndiscernibleOver.exists_copy_of_first_sameType_definableSupport hsat hcountable hbase hsupport
      base support parameter sourceBase lifted (fun φ names => (hfirstType φ names).symm)
      hdefined hdef hindLift
  let image (i : ℕ) (r : L.SortType) (a : T r) := imageBig i r (.inr a)
  refine ⟨image, ?_, hindBig.reindex_names (fun _ => Sum.inr), ?_⟩
  · funext r a
    exact congrFun (congrFun hzeroBig r) (.inr a)
  · intro k Δ φ names
    let select (r : L.SortType) : B r ⊕ (ℕ × S r) → B r ⊕ (ℕ × (D r ⊕ T r)) :=
      Sum.map id (fun j => (j.1, .inr (inc r j.2)))
    have hs (r : L.SortType) (a : B r ⊕ (ℕ × S r)) :
        Sum.elim (sourceBase r) (fun j => lifted j.1 r j.2) (select r a) =
          Sum.elim (sourceBase r) (fun j => lifted j.1 r (includeSmall r j.2)) a := by
      cases a <;> rfl
    have ht (r : L.SortType) (a : B r ⊕ (ℕ × S r)) :
        Sum.elim (base r) (fun j => imageBig j.1 r j.2) (select r a) =
          Sum.elim (base r) (fun j => image j.1 r (inc r j.2)) a := by
      cases a <;> rfl
    exact (hsubtype φ names).trans (by
      simpa only [hs, ht] using htransported φ (fun i => select (Δ i) (names i)))

namespace CompleteTypeSpace

variable {n : ℕ} {Γ : Context L n}

/-- Restricting right-hand parameter names preserves ordinary nondividing
when the original parameters have a small defining support. The original
right-hand naming family need not be small. -/
theorem DoesNotDivideOver.parameterRestriction_definableSupport
    {T : L.SortType → Type (max u v w x)}
    (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
    (hcountable : Cardinal.aleph0 < κ)
    (hbase : Cardinal.mk (Σ r, B r) < κ) (hsmall : Cardinal.mk (Σ r, S r) < κ)
    (hsupport : Cardinal.mk (Σ r, D r) < κ)
    {base : ∀ r, B r → U.Carrier r} (support : ∀ r, D r → U.Carrier r)
    {parameter : ∀ r, T r → U.Carrier r}
    (hdef : ∀ r a, parameter r a ∈ definableClosure U
      (fun s => range (Sum.elim (base s) (support s))) r)
    (inc : ∀ r, S r → T r) {p : CompleteTypeSpace U.toPrestructure parameter Γ}
    (hp : DoesNotDivideOver base p) :
    DoesNotDivideOver base (CompleteTypeSpace.parameterRestriction inc U.toPrestructure parameter p) := by
  intro copies hzero hind
  obtain ⟨image, himageZero, hindImage, htransported⟩ :=
    IsIndiscernibleOver.exists_lift_in_saturatedModel_definableSupport hsat hhom hcountable
      hbase hsmall hsupport base support parameter hdef inc copies hzero hind
  obtain ⟨W, f, a, ha⟩ := hp image himageZero hindImage
  let source (i : ℕ) (r : L.SortType) (b : S r) := image i r (inc r b)
  exact exists_realizingCopies_of_parameterSameType hcountable.le (sequenceNames_small hcountable hsmall)
    (CompleteTypeProfile.restrictParameters inc p.1) source copies
    (fun φ names => (htransported φ (fun i => Sum.inr (names i))).symm) f a
    (fun i => (CompleteTypeProfile.restrictParameters_realizedCompleteTypeProfile inc W
      (fun r b => f r (image i r b)) a).symm.trans
        (congrArg (CompleteTypeProfile.restrictParameters inc) (ha i)))

/-- The same support criterion gives right restriction for nondividing
tested in elementary extensions. Only the restricted names must be small. -/
theorem DoesNotDivideOverInExtensions.parameterRestriction_definableSupport
    {T : L.SortType → Type (max u v w x)}
    (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
    (hcountable : Cardinal.aleph0 < κ)
    (hbase : Cardinal.mk (Σ r, B r) < κ) (hsmall : Cardinal.mk (Σ r, S r) < κ)
    (hsupport : Cardinal.mk (Σ r, D r) < κ)
    {base : ∀ r, B r → U.Carrier r} (support : ∀ r, D r → U.Carrier r)
    {parameter : ∀ r, T r → U.Carrier r}
    (hdef : ∀ r a, parameter r a ∈ definableClosure U
      (fun s => range (Sum.elim (base s) (support s))) r)
    (inc : ∀ r, S r → T r) {p : CompleteTypeSpace U.toPrestructure parameter Γ}
    (hp : DoesNotDivideOverInExtensions (U := U) base p) :
    DoesNotDivideOverInExtensions (U := U) base
      (CompleteTypeSpace.parameterRestriction inc U.toPrestructure parameter p) := by
  have hambient : DoesNotDivideOver base p := by
    intro copies hfirst hind
    exact hp U (ElementaryEmbedding.id U.toPrestructure) copies hfirst hind
  apply (doesNotDivideOver_iff_inExtensions (U := U) hsat hcountable.le
    (indiscernibleTestNames_small hcountable hbase hsmall) base _).mp
  exact DoesNotDivideOver.parameterRestriction_definableSupport hsat hhom hcountable hbase hsmall
    hsupport support hdef inc hambient

end CompleteTypeSpace

end ContinuousLogic
