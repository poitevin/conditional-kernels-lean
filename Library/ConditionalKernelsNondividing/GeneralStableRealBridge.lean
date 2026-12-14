import ConditionalKernelsNondividing.GeneralStableRealNonforking
import ConditionalKernelsNondividing.UniversalStableBridge

/-! The GENERAL bridge for RAW original real types and dividing tests.
One given A-invariant real global type determines all nondividing source
extensions; no invariant-extension existence is assumed over A. -/

namespace ContinuousLogic.CountableImaginaryFamily

open CompleteTypeSpace CountableDefinableMetricQuotientFamily

noncomputable section

universe u v w x

variable {L : Signature.{u, v, w}} [Nonempty L.SortType] {U : Structure.{u, v, w, x} L}

local notation "F" => family U.toPrestructure
local notation "δ" => distances U.toPrestructure
local notation "h" => approximates U.toPrestructure
local notation "hδ" => isPseudometric U.toPrestructure
local notation "V" => universalStructure U

omit [Nonempty L.SortType] in
/-- The SAME given invariant source global type has all mixed definitions
over actual imaginary algebraic closure of its real base. -/
theorem realInvariant_interpreted_algebraicFormulaSections
    {κ : Cardinal.{max u v w x}} (hsat : IsSaturated U.toPrestructure κ)
    (hhom : IsStronglyHomogeneous U κ) (hκ : Cardinal.aleph0 < κ)
    (hstable : HasStableFormulas U.toPrestructure)
    (A : ∀ s, Set (U.Carrier s))
    (hD : Cardinal.mk (Σ s, LiftedSubsetNames V (universalAlgebraicBase U A) s) < κ)
    {n : ℕ} {Γ : Context L n} (q : OverModel U.toPrestructure Γ)
    (hq : IsInvariantOver (liftedSubsetParameter U A) q) :
    HasDefinableFormulaSections (liftedSubsetParameter V (universalAlgebraicBase U A))
      (interpretType F δ h hδ q) :=
  invariant_has_algebraicFormulaSections hsat hhom hκ hstable A hD
    (isInvariantOver_realBase_interpretType F δ h hδ hq)

omit [Nonempty L.SortType] in
/-- Agreement of the RAW real restriction over A determines the ACTUAL
expanded real-base restriction, including formulas quantifying imaginaries. -/
theorem actualRealBase_restriction_eq_of_realRestriction_eq
    (A : ∀ s, Set (U.Carrier s)) {n : ℕ} {Γ : Context L n}
    (Q R : OverModel (V).toPrestructure (Sum.inl ∘ Γ))
    (he : parameterRestriction (liftedSubsetParameter U A) U.toPrestructure (fun _ a => a)
        (restrictRealType F δ h Q) =
      parameterRestriction (liftedSubsetParameter U A) U.toPrestructure (fun _ a => a)
        (restrictRealType F δ h R)) :
    parameterRestriction (liftedSubsetParameter V (universalRealBase U A)) (V).toPrestructure
        (fun _ a => a) Q =
      parameterRestriction (liftedSubsetParameter V (universalRealBase U A)) (V).toPrestructure
        (fun _ a => a) R := by
  let base := liftedSubsetParameter U A
  have hnames : parameterRestriction (realParameter F δ h base) (V).toPrestructure (fun _ a => a) Q =
      parameterRestriction (realParameter F δ h base) (V).toPrestructure (fun _ a => a) R := by
    apply restrictRealNamedType_injective F δ h base hδ
    exact (restrictRealNamedType_parameterRestriction F δ h base Q).trans
      (he.trans (restrictRealNamedType_parameterRestriction F δ h base R).symm)
  apply CompleteTypeSpace.ext
  intro φ
  have hv := congrFun (congrArg Subtype.val hnames) (φ.reindexParameters (realBaseNameBackward A))
  change Q.1 ((φ.reindexParameters (realBaseNameBackward A)).reindexParameters
      (realParameter F δ h base)) =
    R.1 ((φ.reindexParameters (realBaseNameBackward A)).reindexParameters
      (realParameter F δ h base)) at hv
  simp only [reindexParameters_reindexParameters] at hv
  have hparameters : (fun s name => realParameter F δ h base s (realBaseNameBackward A s name)) =
      liftedSubsetParameter V (universalRealBase U A) :=
    funext fun s => funext (realBaseNameBackward_value A s)
  rw [hparameters] at hv
  exact hv

/-- Every RAW source ordinary nondividing extension of the real base
type of ONE A-invariant global q equals q's restriction. Both q and the
competing type use the ORIGINAL language and actual extension tests. -/
theorem real_existsUnique_nondividingExtension_of_invariant
    {κ : Cardinal.{max u v w x}} (hsat : IsSaturated U.toPrestructure κ)
    (hhom : IsStronglyHomogeneous U κ) (hκ : Cardinal.aleph0 < κ)
    (hstable : HasStableFormulas U.toPrestructure)
    {A B : ∀ s, Set (U.Carrier s)} (hAB : ∀ s, A s ⊆ B s)
    (hA : Cardinal.mk (Σ s, LiftedSubsetNames U A s) < κ)
    (hB : Cardinal.mk (Σ s, LiftedSubsetNames U B s) < κ)
    (hD : Cardinal.mk (Σ s, LiftedSubsetNames V (universalAlgebraicBase U A) s) < κ)
    {n : ℕ} {Γ : Context L n} (q : OverModel U.toPrestructure Γ)
    (hq : IsInvariantOver (liftedSubsetParameter U A) q) :
    ∃! p : CompleteTypeSpace U.toPrestructure (liftedSubsetParameter U B) Γ,
      subsetRestriction hAB p =
        parameterRestriction (liftedSubsetParameter U A) U.toPrestructure (fun _ a => a) q ∧
      DoesNotDivideOverInExtensions (liftedSubsetParameter U A) p := by
  let Q := interpretType F δ h hδ q
  have hQ : IsInvariantOver (liftedSubsetParameter V (universalRealBase U A)) Q :=
    isInvariantOver_realBase_interpretType F δ h hδ hq
  have hQdefs := invariant_has_algebraicFormulaSections hsat hhom hκ hstable A hD hQ
  refine ⟨parameterRestriction (liftedSubsetParameter U B) U.toPrestructure (fun _ a => a) q,
    ⟨subsetRestriction_restrictGlobal hAB q,
      CompleteTypeSpace.IsInvariantOver.restriction_doesNotDivideOverInExtensions
        hsat hhom hκ hA hB (liftedSubsetParameter U B) hq⟩, ?_⟩
  intro p hp
  obtain ⟨R, hR, hrB⟩ := (real_doesNotDivide_iff_exists_algebraicDefinableExtension
    hsat hhom hκ hstable A hA hD (liftedSubsetParameter U B) hB p).mp hp.2
  have hrA : parameterRestriction (liftedSubsetParameter U A) U.toPrestructure (fun _ a => a)
      (restrictRealType F δ h R) =
      parameterRestriction (liftedSubsetParameter U A) U.toPrestructure (fun _ a => a) q :=
    ((subsetRestriction_restrictGlobal hAB (restrictRealType F δ h R)).symm.trans
      (congrArg (subsetRestriction hAB) hrB)).trans hp.1
  have hrE := actualRealBase_restriction_eq_of_realRestriction_eq A R Q
    (by simpa only [Q, restrictRealType_interpretType] using hrA)
  have hrD := eq_algebraicRestriction_of_realBaseInvariant hsat hhom hκ A hA hD hQ
    ((subsetRestriction_restrictGlobal (subset_algebraicClosure V (universalRealBase U A)) R).trans hrE)
  obtain ⟨S, _, hunique⟩ := existsUnique_invariantExtension_algebraicClosure
    hsat hhom hκ hstable A hA hD
      (parameterRestriction (liftedSubsetParameter V (universalAlgebraicBase U A))
        (V).toPrestructure (fun _ a => a) Q)
  have heq : R = Q := (hunique R ⟨hR.isInvariantOver, hrD⟩).trans
    (hunique Q ⟨hQdefs.isInvariantOver, rfl⟩).symm
  have hreal : restrictRealType F δ h R = q :=
    (congrArg (restrictRealType F δ h) heq).trans (restrictRealType_interpretType F δ h hδ q)
  exact hrB.symm.trans (congrArg (fun r : OverModel U.toPrestructure Γ =>
    parameterRestriction (liftedSubsetParameter U B) U.toPrestructure (fun _ a => a) r) hreal)

omit [Nonempty L.SortType] in
def realBaseIntoAlgebraicNames (A : ∀ s, Set (U.Carrier s)) (s : L.SortType)
    (name : LiftedSubsetNames U A s) :
    LiftedSubsetNames V (universalAlgebraicBase U A) (.inl s) :=
  ULift.up ⟨name.down.1, subset_algebraicClosure V (universalRealBase U A) (.inl s) name.down.2⟩

omit [Nonempty L.SortType] in
def restrictAlgebraicTypeToRealBase (A : ∀ s, Set (U.Carrier s))
    {n : ℕ} {Γ : Context L n}
    (p : CompleteTypeSpace (V).toPrestructure
      (liftedSubsetParameter V (universalAlgebraicBase U A)) (Sum.inl ∘ Γ)) :
    CompleteTypeSpace U.toPrestructure (liftedSubsetParameter U A) Γ :=
  (realLanguage F).restrictType (V).toPrestructure (realBaseIntoAlgebraicNames A)
    (liftedSubsetParameter V (universalAlgebraicBase U A)) p

omit [Nonempty L.SortType] in
theorem restrictAlgebraicTypeToRealBase_global
    (A : ∀ s, Set (U.Carrier s)) {n : ℕ} {Γ : Context L n}
    (Q : OverModel (V).toPrestructure (Sum.inl ∘ Γ)) :
    restrictAlgebraicTypeToRealBase A
        (parameterRestriction (liftedSubsetParameter V (universalAlgebraicBase U A))
          (V).toPrestructure (fun _ a => a) Q) =
      parameterRestriction (liftedSubsetParameter U A) U.toPrestructure (fun _ a => a)
        (restrictRealType F δ h Q) := by
  let namedD := liftedSubsetParameter V (universalAlgebraicBase U A)
  let left := fun R : OverModel (V).toPrestructure (Sum.inl ∘ Γ) =>
    restrictAlgebraicTypeToRealBase A (parameterRestriction namedD (V).toPrestructure (fun _ a => a) R)
  let right := fun R : OverModel (V).toPrestructure (Sum.inl ∘ Γ) =>
    parameterRestriction (liftedSubsetParameter U A) U.toPrestructure (fun _ a => a)
      (restrictRealType F δ h R)
  have hleft : Continuous left :=
    ((realLanguage F).continuous_restrictType (V).toPrestructure
      (realBaseIntoAlgebraicNames A) namedD).comp
        (continuous_parameterRestriction namedD (V).toPrestructure (fun _ a => a))
  have hright : Continuous right :=
    (continuous_parameterRestriction (liftedSubsetParameter U A) U.toPrestructure (fun _ a => a)).comp
      (continuous_restrictRealType F δ h)
  change left Q = right Q
  refine (denseRange_realizedType (domain := Sum.inl ∘ Γ) (V).toPrestructure (fun _ a => a)).induction_on Q
    (p := fun R => left R = right R) (isClosed_eq hleft hright) ?_
  intro a
  simp only [left, right, restrictAlgebraicTypeToRealBase, parameterRestriction_realizedType,
    restrictRealType]
  change (realLanguage F).restrictType (V).toPrestructure (realBaseIntoAlgebraicNames A)
      namedD (realizedType (V).toPrestructure namedD a) =
    parameterRestriction (liftedSubsetParameter U A) U.toPrestructure (fun _ x => x)
      ((realLanguage F).restrictType (V).toPrestructure (fun _ x => x) (fun _ x => x)
        (realizedType (V).toPrestructure (fun _ x => x) a))
  rw [(realLanguage F).restrictType_realizedType (V).toPrestructure
      (realBaseIntoAlgebraicNames A) namedD a,
    (realLanguage F).restrictType_realizedType (V).toPrestructure
      (fun _ x => x) (fun _ x => x) a]
  exact (parameterRestriction_realizedType (liftedSubsetParameter U A)
    U.toPrestructure (fun _ x => x) a).symm

omit [Nonempty L.SortType] in
/-- The actual interpreted q|acl(A) is the ONLY imaginary extension
of the RAW original real base type q|A. The hypothesis is explicitly
an ORIGINAL-language restriction of the competing imaginary type. -/
theorem real_eq_algebraicRestriction_of_invariant
    {κ : Cardinal.{max u v w x}} (hsat : IsSaturated U.toPrestructure κ)
    (hhom : IsStronglyHomogeneous U κ) (hκ : Cardinal.aleph0 < κ)
    (A : ∀ s, Set (U.Carrier s))
    (hA : Cardinal.mk (Σ s, LiftedSubsetNames U A s) < κ)
    (hD : Cardinal.mk (Σ s, LiftedSubsetNames V (universalAlgebraicBase U A) s) < κ)
    {n : ℕ} {Γ : Context L n} (q : OverModel U.toPrestructure Γ)
    (hq : IsInvariantOver (liftedSubsetParameter U A) q)
    (p : CompleteTypeSpace (V).toPrestructure
      (liftedSubsetParameter V (universalAlgebraicBase U A)) (Sum.inl ∘ Γ))
    (hp : restrictAlgebraicTypeToRealBase A p =
      parameterRestriction (liftedSubsetParameter U A) U.toPrestructure (fun _ a => a) q) :
    p = parameterRestriction (liftedSubsetParameter V (universalAlgebraicBase U A))
      (V).toPrestructure (fun _ a => a) (interpretType F δ h hδ q) := by
  let Q := interpretType F δ h hδ q
  obtain ⟨R, hr⟩ := parameterRestriction_surjective
    (liftedSubsetParameter V (universalAlgebraicBase U A)) (V).toPrestructure (fun _ a => a) p
  have hrA := (restrictAlgebraicTypeToRealBase_global A R).symm.trans
    ((congrArg (restrictAlgebraicTypeToRealBase A) hr).trans hp)
  have hrE := actualRealBase_restriction_eq_of_realRestriction_eq A R Q
    (by simpa only [Q, restrictRealType_interpretType] using hrA)
  have hQ := isInvariantOver_realBase_interpretType F δ h hδ hq
  exact eq_algebraicRestriction_of_realBaseInvariant hsat hhom hκ A hA hD hQ
    ((congrArg (subsetRestriction (subset_algebraicClosure V (universalRealBase U A))) hr).symm.trans
      ((subsetRestriction_restrictGlobal (subset_algebraicClosure V (universalRealBase U A)) R).trans hrE))

/-- The interpretation of one real invariant global type is the unique
global type extending its real base type and invariant over imaginary acl(A). -/
theorem real_existsUnique_global_nonforkingExtension_of_invariant
    {κ : Cardinal.{max u v w x}} (hsat : IsSaturated U.toPrestructure κ)
    (hhom : IsStronglyHomogeneous U κ) (hκ : Cardinal.aleph0 < κ)
    (hstable : HasStableFormulas U.toPrestructure)
    (A : ∀ s, Set (U.Carrier s))
    (hA : Cardinal.mk (Σ s, LiftedSubsetNames U A s) < κ)
    (hD : Cardinal.mk (Σ s, LiftedSubsetNames V (universalAlgebraicBase U A) s) < κ)
    {n : ℕ} {Γ : Context L n} (q : OverModel U.toPrestructure Γ)
    (hq : IsInvariantOver (liftedSubsetParameter U A) q) :
    ∃! Q : OverModel (V).toPrestructure (Sum.inl ∘ Γ),
      parameterRestriction (liftedSubsetParameter U A) U.toPrestructure (fun _ a => a)
          (restrictRealType F δ h Q) =
        parameterRestriction (liftedSubsetParameter U A) U.toPrestructure (fun _ a => a) q ∧
      IsInvariantOver (liftedSubsetParameter V (universalAlgebraicBase U A)) Q := by
  let Q := interpretType F δ h hδ q
  have hQ := (realInvariant_interpreted_algebraicFormulaSections
    hsat hhom hκ hstable A hD q hq).isInvariantOver
  refine ⟨Q, ⟨by rw [show restrictRealType F δ h Q = q from restrictRealType_interpretType F δ h hδ q],
    hQ⟩, ?_⟩
  intro R hR
  let restrictD (R : OverModel (V).toPrestructure (Sum.inl ∘ Γ)) :=
    parameterRestriction (liftedSubsetParameter V (universalAlgebraicBase U A))
      (V).toPrestructure (fun _ a => a) R
  have hRD : restrictD R = restrictD Q :=
    real_eq_algebraicRestriction_of_invariant hsat hhom hκ A hA hD q hq (restrictD R)
      ((restrictAlgebraicTypeToRealBase_global A R).trans hR.1)
  obtain ⟨_, _, hunique⟩ := existsUnique_invariantExtension_algebraicClosure
    hsat hhom hκ hstable A hA hD (restrictD Q)
  exact (hunique R ⟨hR.2, hRD⟩).trans (hunique Q ⟨hQ, rfl⟩).symm

end
end ContinuousLogic.CountableImaginaryFamily
