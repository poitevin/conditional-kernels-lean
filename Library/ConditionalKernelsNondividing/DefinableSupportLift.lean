import ConditionalKernelsNondividing.ElementaryMapDefinitions
import ConditionalKernelsNondividing.IndiscernibleLift

/-! Copying named families through small defining supports.

Only the support is copied by saturation. The resulting partial elementary
map extends to definable closures and carries all the other names, with no
bound on their number and no completeness assumption on the source.
-/

namespace ContinuousLogic

open Set

universe u v w x y z z'

variable {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
  {N : Structure.{u, v, w, y} L}

/-- A same-type correspondence extends over any family definable over its
source names if the target structure is complete. There is no bound on the
number of additional names. -/
theorem ParameterInterpretationsHaveSameType.exists_extension_of_definableClosure
    {Support : L.SortType → Type z} {Extra : L.SortType → Type z'}
    [∀ r, CompleteSpace (N.Carrier r)]
    {source : ∀ r, Support r → M.Carrier r} {target : ∀ r, Support r → N.Carrier r}
    (hsame : ParameterInterpretationsHaveSameType M.toPrestructure N.toPrestructure source target)
    (extra : ∀ r, Extra r → M.Carrier r)
    (hdef : ∀ r a, extra r a ∈ definableClosure M (fun s => range (source s)) r) :
    ∃ image : ∀ r, Extra r → N.Carrier r,
      ParameterInterpretationsHaveSameType M.toPrestructure N.toPrestructure
        (fun r => Sum.elim (source r) (extra r))
        (fun r => Sum.elim (target r) (image r)) := by
  let initial := ElementaryMap.ofParameterSameType source target hsame
  obtain ⟨extension, hext⟩ := initial.exists_definableClosure_extension
  let point (r : L.SortType) (a : Support r ⊕ Extra r) :
      definableClosure M (fun s => range (source s)) r :=
    ⟨Sum.elim (source r) (extra r) a, by
      cases a with
      | inl a => exact subset_definableClosure M _ r (mem_range_self a)
      | inr a => exact hdef r a⟩
  let image (r : L.SortType) (a : Extra r) := (extension r (point r (.inr a))).1
  have hvalue (r : L.SortType) (a : Support r ⊕ Extra r) :
      (extension r (point r a)).1 = Sum.elim (target r) (image r) a := by
    cases a with
    | inl a =>
      have h := congrArg Subtype.val (hext r ⟨source r a, mem_range_self a⟩)
      exact h.trans (ElementaryMap.ofParameterSameType_apply_source source target hsame r a)
    | inr a => rfl
  refine ⟨image, ?_⟩
  intro k Δ φ names
  have h := extension.sameType φ (fun i => point (Δ i) (names i))
  simpa only [hvalue] using h

variable {U V : Structure.{u, v, w, x} L} {κ : Cardinal.{max u v w x}}
  {B D : L.SortType → Type (max u v w x)} {T : L.SortType → Type z}

/-- Copy an entire sequence whose large enumerations are definable over
small supports, fixing its prescribed first enumeration. Only the base and
support sequence count toward the saturation bound. -/
theorem IsIndiscernibleOver.exists_copy_of_first_sameType_definableSupport
    (hsat : IsSaturated U.toPrestructure κ) (hcountable : Cardinal.aleph0 < κ)
    (hbase : Cardinal.mk (Σ r, B r) < κ) (hsupport : Cardinal.mk (Σ r, D r) < κ)
    (base : ∀ r, B r → U.Carrier r) (support : ∀ r, D r → U.Carrier r)
    (parameter : ∀ r, T r → U.Carrier r)
    (sourceBase : ∀ r, B r → V.Carrier r)
    (copies : ℕ → ∀ r, D r ⊕ T r → V.Carrier r)
    (hfirst : ParameterInterpretationsHaveSameType V.toPrestructure U.toPrestructure
      (fun r => Sum.elim (sourceBase r) (copies 0 r))
      (fun r => Sum.elim (base r) (Sum.elim (support r) (parameter r))))
    (hdef : ∀ i r a, copies i r (.inr a) ∈ definableClosure V
      (fun s => range (Sum.elim (sourceBase s) (fun d => copies i s (.inl d)))) r)
    (hparameter : ∀ r a, parameter r a ∈ definableClosure U
      (fun s => range (Sum.elim (base s) (support s))) r)
    (hind : IsIndiscernibleOver sourceBase copies) :
    ∃ image : ℕ → ∀ r, D r ⊕ T r → U.Carrier r,
      image 0 = (fun r => Sum.elim (support r) (parameter r)) ∧
      IsIndiscernibleOver base image ∧
      ParameterInterpretationsHaveSameType V.toPrestructure U.toPrestructure
        (fun r => Sum.elim (sourceBase r) (fun j : ℕ × (D r ⊕ T r) => copies j.1 r j.2))
        (fun r => Sum.elim (base r) (fun j : ℕ × (D r ⊕ T r) => image j.1 r j.2)) := by
  letI : ∀ r, CompleteSpace (U.Carrier r) :=
    hsat.completeSpace_carrier (Cardinal.aleph0_lt_iff_aleph_one_le.mp hcountable)
  let fixed (r : L.SortType) := Sum.elim (base r) (support r)
  let sourceFixed (r : L.SortType) := Sum.elim (sourceBase r) (fun d => copies 0 r (.inl d))
  have hfixed : ParameterInterpretationsHaveSameType V.toPrestructure U.toPrestructure sourceFixed fixed := by
    intro k Δ φ names
    let select (r : L.SortType) : B r ⊕ D r → B r ⊕ (D r ⊕ T r) := Sum.map id Sum.inl
    have hs (r : L.SortType) (a : B r ⊕ D r) :
        Sum.elim (sourceBase r) (copies 0 r) (select r a) = sourceFixed r a := by
      cases a <;> rfl
    have ht (r : L.SortType) (a : B r ⊕ D r) :
        Sum.elim (base r) (Sum.elim (support r) (parameter r)) (select r a) = fixed r a := by
      cases a <;> rfl
    simpa only [hs, ht] using hfirst φ (fun i => select (Δ i) (names i))
  obtain ⟨supportImage, hsupportImage⟩ := hsat.exists_parameterFamily_sameType_extending
    sourceFixed fixed hfixed (fun r (j : ℕ × D r) => copies j.1 r (.inl j.2))
    (CompleteTypeSpace.indiscernibleTestNames_small hcountable hbase hsupport)
  let sourceBasis (r : L.SortType) :=
    Sum.elim (sourceFixed r) (fun j : ℕ × D r => copies j.1 r (.inl j.2))
  let targetBasis (r : L.SortType) := Sum.elim (fixed r) (supportImage r)
  have hlargeDef (r : L.SortType) (j : ℕ × T r) :
      copies j.1 r (.inr j.2) ∈ definableClosure V (fun s => range (sourceBasis s)) r := by
    apply definableClosure_mono V (fun s => ?_) r (hdef j.1 r j.2)
    rintro _ ⟨a, rfl⟩
    cases a with
    | inl b => exact ⟨.inl (.inl b), rfl⟩
    | inr d => exact ⟨.inr (j.1, d), rfl⟩
  obtain ⟨largeImage, hlargeImage⟩ :=
    hsupportImage.exists_extension_of_definableClosure
      (fun r (j : ℕ × T r) => copies j.1 r (.inr j.2)) hlargeDef
  let image (i : ℕ) (r : L.SortType) :=
    Sum.elim (fun d => supportImage r (i, d)) (fun a => largeImage r (i, a))
  let allSource (r : L.SortType) :=
    Sum.elim (sourceBasis r) (fun j : ℕ × T r => copies j.1 r (.inr j.2))
  let allTarget (r : L.SortType) := Sum.elim (targetBasis r) (largeImage r)
  let select (r : L.SortType) : B r ⊕ (ℕ × (D r ⊕ T r)) →
      ((B r ⊕ D r) ⊕ (ℕ × D r)) ⊕ (ℕ × T r)
    | .inl a => .inl (.inl (.inl a))
    | .inr (i, .inl d) => .inl (.inr (i, d))
    | .inr (i, .inr a) => .inr (i, a)
  have hs (r : L.SortType) (a : B r ⊕ (ℕ × (D r ⊕ T r))) :
      allSource r (select r a) = Sum.elim (sourceBase r) (fun j => copies j.1 r j.2) a := by
    rcases a with b | ⟨i, d | a⟩ <;> rfl
  have ht (r : L.SortType) (a : B r ⊕ (ℕ × (D r ⊕ T r))) :
      allTarget r (select r a) = Sum.elim (base r) (fun j => image j.1 r j.2) a := by
    rcases a with b | ⟨i, d | a⟩ <;> rfl
  have hsequence : ParameterInterpretationsHaveSameType V.toPrestructure U.toPrestructure
      (fun r => Sum.elim (sourceBase r) (fun j : ℕ × (D r ⊕ T r) => copies j.1 r j.2))
      (fun r => Sum.elim (base r) (fun j : ℕ × (D r ⊕ T r) => image j.1 r j.2)) := by
    intro k Δ φ names
    have h := hlargeImage φ (fun i => select (Δ i) (names i))
    change φ.realize V.toPrestructure (fun i => allSource (Δ i) (select (Δ i) (names i))) =
      φ.realize U.toPrestructure (fun i => allTarget (Δ i) (select (Δ i) (names i))) at h
    simpa only [hs, ht] using h
  have hsupportZero (r : L.SortType) (d : D r) : supportImage r (0, d) = support r d :=
    (ParameterInterpretationsHaveSameType.value_eq_iff (M := V) (N := U)
      (Parameters := fun s => (B s ⊕ D s) ⊕ (ℕ × D s))
      (source := sourceBasis) (target := targetBasis)
      hsupportImage r (.inr (0, d)) (.inl (.inr d))).mp rfl
  have hzeroType : ParameterInterpretationsHaveSameType U.toPrestructure U.toPrestructure
      (fun r => Sum.elim (base r) (Sum.elim (support r) (parameter r)))
      (fun r => Sum.elim (base r) (image 0 r)) := by
    intro k Δ φ names
    have h := hsequence φ (fun i => Sum.map id (fun a => (0, a)) (names i))
    have hsource (r : L.SortType) (a : B r ⊕ (D r ⊕ T r)) :
        Sum.elim (sourceBase r) (fun j => copies j.1 r j.2) (Sum.map id (fun a => (0, a)) a) =
          Sum.elim (sourceBase r) (copies 0 r) a := by cases a <;> rfl
    have htarget (r : L.SortType) (a : B r ⊕ (D r ⊕ T r)) :
        Sum.elim (base r) (fun j => image j.1 r j.2) (Sum.map id (fun a => (0, a)) a) =
          Sum.elim (base r) (image 0 r) a := by cases a <;> rfl
    exact (hfirst φ names).symm.trans (by simpa only [hsource, htarget] using h)
  refine ⟨image, ?_, ?_, hsequence⟩
  · funext r a
    cases a with
    | inl d => exact hsupportZero r d
    | inr a =>
      let original (s : L.SortType) := Sum.elim (base s) (Sum.elim (support s) (parameter s))
      let copied (s : L.SortType) := Sum.elim (base s) (image 0 s)
      let includeSupport (s : L.SortType) : B s ⊕ D s → B s ⊕ (D s ⊕ T s) :=
        Sum.map id Sum.inl
      have hsupportValue (s : L.SortType) (b : B s ⊕ D s) :
          original s (includeSupport s b) = Sum.elim (base s) (support s) b := by
        cases b <;> rfl
      have hfixed : ∀ s b, original s (includeSupport s b) = copied s (includeSupport s b) := by
        intro s b
        cases b with
          | inl b => rfl
          | inr d => exact (hsupportZero s d).symm
      exact (ElementaryMap.ofParameterSameType_eq_of_fixed_subfamily original copied hzeroType
        includeSupport hfixed r (.inr (.inr a))
        (by simpa only [hsupportValue] using hparameter r a)).symm
  · intro k first second hf hs' m Δ φ names
    let chooseNames (indices : Fin k → ℕ) (r : L.SortType) :
        B r ⊕ (Fin k × (D r ⊕ T r)) → B r ⊕ (ℕ × (D r ⊕ T r)) :=
      Sum.map id (fun j => (indices j.1, j.2))
    have hvalue (indices : Fin k → ℕ) :
        φ.realize V.toPrestructure (fun i => Sum.elim (sourceBase (Δ i))
          (fun j => copies (indices j.1) (Δ i) j.2) (names i)) =
        φ.realize U.toPrestructure (fun i => Sum.elim (base (Δ i))
          (fun j => image (indices j.1) (Δ i) j.2) (names i)) := by
      have hsource (r : L.SortType) (a : B r ⊕ (Fin k × (D r ⊕ T r))) :
          Sum.elim (sourceBase r) (fun j => copies j.1 r j.2) (chooseNames indices r a) =
            Sum.elim (sourceBase r) (fun j => copies (indices j.1) r j.2) a := by
        cases a <;> rfl
      have htarget (r : L.SortType) (a : B r ⊕ (Fin k × (D r ⊕ T r))) :
          Sum.elim (base r) (fun j => image j.1 r j.2) (chooseNames indices r a) =
            Sum.elim (base r) (fun j => image (indices j.1) r j.2) a := by
        cases a <;> rfl
      simpa only [hsource, htarget] using hsequence φ (fun i => chooseNames indices (Δ i) (names i))
    exact (hvalue first).symm.trans ((hind k first second hf hs' φ names).trans (hvalue second))

end ContinuousLogic
