import ConditionalKernelsNondividing.CountableCodePreservation
import ConditionalKernelsNondividing.CountableQuotientSaturation
import ConditionalKernelsNondividing.CountableDefinableMetricQuotientFamilyRealRestriction

/-! Strong homogeneity of simultaneous completed countable quotient expansions. -/

namespace ContinuousLogic.CountableDefinableMetricQuotientFamily

noncomputable section

open CountableDefinableMetricQuotient (Tuple profileCode mapTuple)

universe u v w a x z

variable {L : Signature.{u, v, w}} {ι : Type a} (F : Schema L ι)

/-- Restrict a normalized partial elementary map in the quotient language to any family
of names for real points in its domain. -/
theorem partialMap_realSameType
    {M N : Prestructure.{u, v, w, x} L}
    (δM : Distances F M) (hM : Approximates F δM)
    (δN : Distances F N) (hN : Approximates F δN)
    (p : CarrierSubsetPartialMap (expand F δM hM) (expand F δN hN))
    {Names : L.SortType → Type z} (names : ∀ s, Names s → p.Names (.inl s)) :
    ParameterInterpretationsHaveSameType M N
      (fun s name => (names s name).down.1)
      (fun s name => p.target (.inl s) (names s name)) := by
  intro n Γ φ parameters
  have hv := p.sameType ((realLanguage F).liftFormula φ) (fun j => names (Γ j) (parameters j))
  simpa only [SignatureMorphism.realize_liftFormula] using hv

/-- A countable quotient expansion of an uncountably saturated strongly homogeneous real
model is strongly homogeneous at the lifted cardinal. The expanded partial map is extended
only to a small real code base; no total-carrier bound or cardinal regularity is needed. -/
theorem isStronglyHomogeneous_expand
    {U : Structure.{u, v, w, x} L} {κ : Cardinal.{max u v w x}}
    (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
    (hκ : Cardinal.aleph0 < κ)
    (δ : Distances F U.toPrestructure) (h : Approximates F δ) (hδ : IsPseudometric F δ) :
    IsStronglyHomogeneous (expandStructure F U δ h) (Cardinal.lift.{a} κ) := by
  let V := expandStructure F U δ h
  change IsStronglyHomogeneous V (Cardinal.lift.{a} κ)
  intro Names hNames source target hsame
  choose code hcode using fun s (name : Names s) =>
    realizeValueCode_surjective_of_isSaturated F hsat hκ δ h hδ s (source s name)
  let codeValues : ∀ s, Names s → V.Carrier s := fun s name => realizeValueCode F δ h (code s name)
  have hsource : codeValues = source := by
    funext s name
    exact hcode s name
  have hsameCode : ParameterInterpretationsHaveSameType V.toPrestructure V.toPrestructure codeValues target := by
    rw [hsource]
    exact hsame
  let initial : CarrierSubsetPartialMap V.toPrestructure V.toPrestructure :=
    CarrierSubsetPartialMap.ofParameterSameType (M := V) (N := V) codeValues target hsameCode
  have hsmall : Cardinal.lift.{max u v w x} (Cardinal.mk (Σ s, Names s)) <
      Cardinal.lift.{max u a (max u v w a x)} κ := by
    simpa only [Cardinal.lift_lift] using
      (Cardinal.lift_lt.2 hNames :
        Cardinal.lift.{max u v w x} (Cardinal.mk (Σ s, Names s)) <
          Cardinal.lift.{max u v w x} (Cardinal.lift.{a} κ))
  obtain ⟨A, hA, hCodeIn⟩ := exists_small_realCodeBase F U hκ code hsmall
  let RealNames := LiftedSubsetNames U A
  let RealIndex := Σ r, RealNames r
  let Index := (Σ s, Names s) ⊕ ULift.{a} RealIndex
  let point : Index → ULift.{max u v w a x} (TotalCarrier V.toPrestructure) := fun
    | .inl name => ULift.up ⟨name.1, codeValues name.1 name.2⟩
    | .inr name => ULift.up ⟨.inl name.down.1, name.down.2.down.1⟩
  let S : Set (TotalCarrier V.toPrestructure) := {value | ULift.up value ∈ Set.range point}
  have hκI : Cardinal.aleph0 < Cardinal.lift.{a} κ := by
    simpa only [Cardinal.lift_aleph0] using
      (Cardinal.lift_lt.2 hκ : Cardinal.lift.{a} (Cardinal.aleph0 : Cardinal.{max u v w x}) <
        Cardinal.lift.{a} κ)
  have hIndex : Cardinal.mk Index < Cardinal.lift.{a} κ := by
    simp only [Index, Cardinal.mk_sum, Cardinal.mk_uLift, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hκI.le hNames (Cardinal.lift_lt.2 hA)
  let unpack : Set.range point → ULift.{max u v w a x} S :=
    fun b => ULift.up ⟨b.val.down, b.property⟩
  have hunpack : Function.Surjective unpack := by
    intro b
    exact ⟨⟨ULift.up b.down.1, b.down.2⟩, rfl⟩
  have hSsmall : Cardinal.mk (ULift.{max u v w a x} S) < Cardinal.lift.{a} κ :=
    (Cardinal.mk_le_of_surjective hunpack).trans_lt
      ((Cardinal.mk_range_le (f := point)).trans_lt hIndex)
  have hS : initial.domain ⊆ S := by
    rintro ⟨s, value⟩ hv
    rcases hv with ⟨name, hname⟩
    refine ⟨Sum.inl ⟨s, name⟩, ?_⟩
    change (ULift.up (⟨s, codeValues s name⟩ : TotalCarrier V.toPrestructure) :
      ULift.{max u v w a x} (TotalCarrier V.toPrestructure)) =
        ULift.up (⟨s, value⟩ : TotalCarrier V.toPrestructure)
    rw [hname]
  have hsatV : IsSaturated V.toPrestructure (Cardinal.lift.{a} κ) :=
    isSaturated_expand F hsat hκ δ h hδ
  obtain ⟨final, hinit, hdom⟩ := CarrierSubsetPartialMap.exists_extension_with_domain
    (M := V) (N := V) initial hsatV S hS hSsmall
  have hrealDomain (r : L.SortType) (name : RealNames r) :
      (⟨.inl r, name.down.1⟩ : TotalCarrier V.toPrestructure) ∈ final.domain := by
    rw [hdom]
    exact ⟨Sum.inr (ULift.up ⟨r, name⟩), rfl⟩
  let namesReal : ∀ r, RealNames r → final.Names (.inl r) :=
    fun r name => final.nameOfMem (.inl r) name.down.1 (hrealDomain r name)
  let targetReal : ∀ r, RealNames r → U.Carrier r :=
    fun r name => final.target (.inl r) (namesReal r name)
  have hsameReal : ParameterInterpretationsHaveSameType U.toPrestructure U.toPrestructure
      (liftedSubsetParameter U A) targetReal :=
    partialMap_realSameType F δ h δ h final namesReal
  obtain ⟨σ, hσ⟩ := hhom (LiftedSubsetNames U A) hA (liftedSubsetParameter U A) targetReal hsameReal
  let τ := mapAutomorphism F δ h hδ σ
  have hDomParam (s : (signature F).SortType) (name : Names s) :
      (⟨s, codeValues s name⟩ : TotalCarrier V.toPrestructure) ∈ final.domain :=
    hinit.domain_subset (CarrierSubsetPartialMap.ofParameterSameType_source_mem
      (M := V) (N := V) codeValues target hsameCode s name)
  have hTargetParam (s : (signature F).SortType) (name : Names s) :
      final.target s (final.nameOfMem s (codeValues s name) (hDomParam s name)) = target s name := by
    exact (CarrierSubsetPartialMap.target_nameOfMem_eq_of_extends hinit s (codeValues s name)
      (CarrierSubsetPartialMap.ofParameterSameType_source_mem
        (M := V) (N := V) codeValues target hsameCode s name) (hDomParam s name)).trans
      (CarrierSubsetPartialMap.ofParameterSameType_target
        (M := V) (N := V) codeValues target hsameCode s name)
  refine ⟨τ, ?_⟩
  intro s name
  rw [← congrFun (congrFun hsource s) name]
  cases s with
  | inl r =>
    let c := code (.inl r) name
    have hcA : c ∈ A r := hCodeIn (.inl r) name 0
    let b : LiftedSubsetNames U A r := ULift.up ⟨c, hcA⟩
    change τ (.inl r) c = target (.inl r) name
    calc
      _ = σ r c := (mapAutomorphism_isCodeLift F δ h hδ σ).1 r c
      _ = final.target (.inl r) (final.nameOfMem (.inl r) c (hDomParam (.inl r) name)) := hσ r b
      _ = target (.inl r) name := hTargetParam (.inl r) name
  | inr i =>
    let c := code (.inr i) name
    have hcoords (j : ℕ) : (⟨.inl (F.domain i j), c j⟩ : TotalCarrier V.toPrestructure) ∈ final.domain :=
      hrealDomain (F.domain i j) (ULift.up ⟨c j, hCodeIn (.inr i) name j⟩)
    let d : Tuple (F.domain i) U.toPrestructure := fun j => final.target (.inl (F.domain i j))
      (final.nameOfMem (.inl (F.domain i j)) (c j) (hcoords j))
    have htuple : mapTuple σ.toEmbedding c = d := by
      funext j
      exact hσ (F.domain i j) (ULift.up ⟨c j, hCodeIn (.inr i) name j⟩)
    have hpreserve := partialMap_profileCode F (M := U.toPrestructure) (N := U.toPrestructure)
      δ h hδ δ h hδ final i c (hDomParam (.inr i) name) hcoords
    change τ (.inr i) (profileCode U.toPrestructure (δ i) c) = target (.inr i) name
    have himage : τ (.inr i) (profileCode U.toPrestructure (δ i) c) =
        profileCode U.toPrestructure (δ i) d :=
      ((mapAutomorphism_isCodeLift F δ h hδ σ).2 i c).trans
        (congrArg (profileCode U.toPrestructure (δ i)) htuple)
    exact himage.trans (hpreserve.symm.trans (hTargetParam (.inr i) name))

end

end ContinuousLogic.CountableDefinableMetricQuotientFamily
