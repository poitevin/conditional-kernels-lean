import NakanoLattices.Nondividing.BandLawCoherence
import ConditionalKernelsNondividing.GlobalGeometricExtension
import ConditionalKernelsNondividing.Nondividing
import ConditionalKernelsNondividing.PredicateParameterFamilyTypes

/-! The coherent extensions give a complete invariant type over the model. -/

namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing ContinuousLogic GurarijBanachLattice MeasureTheory
  Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

universe u

variable {C : Type u} [CompleteBooleanAlgebra C]
  {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}
  {L : LanguageParameters} (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)
  {n : ℕ} {Γ : Context (nakanoSignature L) n}

local notation "X" => BooleanNakanoSpace μ p
local notation "M" => originalBallStructure (m := μ) L hp
local notation "P" => (M).toPrestructure
local notation "Family" => (∀ r, Set (ClosedBall X r))
local notation "Names[" A "]" => LiftedSubsetNames M A
local notation "param[" A "]" => liftedSubsetParameter M A
local notation "s[" A "]" => parameterSupport (realBallParameters A)
local notation "σ" => fun x : X => booleanScalarSupport (fun f : ℕ → C => ⨆ n, f n)
  (fun _ => isLUB_iSup) x.scalar
local notation "Global" => CompleteTypeSpace P (fun _ x => x) Γ
local notation "restrict[" B "]" => CompleteTypeSpace.parameterRestriction (domain := Γ) (param[B]) P (fun _ x => x)
local notation "tp[" B "](" x ")" => CompleteTypeSpace.realizedType P (param[B]) x

/-- The restrictions of a global complete type are the prescribed
extension types over every small intermediate parameter family. -/
def HasBandLawRestrictions (A : Family) (κ : Cardinal.{u}) (a : X)
    (v : (P).Assignment Γ) (q : Global) : Prop :=
  ∀ B : Family, (∀ r, A r ⊆ B r) → Cardinal.mk (Σ r, Names[B] r) < κ →
    ∀ w : (P).Assignment Γ, IsBandLawExtension hp A B a v w →
      restrict[B] q = tp[B](w)

private def inclusionOfNames {B D : Family} (h : ∀ r, B r ⊆ D r)
    (r : BallRadius) (x : Names[B] r) : Names[D] r :=
  ULift.up ⟨x.down.1, h r x.down.2⟩

private theorem small_union {κ : Cardinal.{u}} {B D : Family}
    (hκ : Cardinal.aleph0 ≤ κ) (hB : Cardinal.mk (Σ r, Names[B] r) < κ)
    (hD : Cardinal.mk (Σ r, Names[D] r) < κ) :
    Cardinal.mk (Σ r, Names[fun r => B r ∪ D r] r) < κ := by
  let send : ((Σ r, Names[B] r) ⊕ (Σ r, Names[D] r)) → (Σ r, Names[fun r => B r ∪ D r] r)
    | .inl ⟨r, x⟩ => ⟨r, ULift.up ⟨x.down.1, Or.inl x.down.2⟩⟩
    | .inr ⟨r, x⟩ => ⟨r, ULift.up ⟨x.down.1, Or.inr x.down.2⟩⟩
  have hs : Function.Surjective send := by
    rintro ⟨r, ⟨⟨x, hx | hx⟩⟩⟩
    · exact ⟨.inl ⟨r, ULift.up ⟨x, hx⟩⟩, rfl⟩
    · exact ⟨.inr ⟨r, ULift.up ⟨x, hx⟩⟩, rfl⟩
  apply (Cardinal.mk_le_of_surjective hs).trans_lt
  simpa only [Cardinal.mk_sum, Cardinal.lift_id] using Cardinal.add_lt_of_lt hκ hB hD

private structure SmallBase (A : Family) (κ : Cardinal.{u}) where
  family : Family
  le_family : ∀ r, A r ⊆ family r
  small : Cardinal.mk (Σ r, Names[family] r) < κ

private theorem eval_of_restriction {q : Global} {B : Family} {w : (P).Assignment Γ}
    (h : restrict[B] q = tp[B](w)) (φ : ParameterizedFormula (nakanoSignature L) (Names[B]) Γ) :
    q.1 (φ.reindexParameters (param[B])) = φ.value P (param[B]) w :=
  congrFun (congrArg Subtype.val h) φ

set_option maxHeartbeats 1100000 in
/-- Compactness of the complete type space glues the prescribed extensions
over all small parameter families. -/
theorem exists_globalBandLawType
    {K : CompactNakanoRange} (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    (hM : (atomlessCompactRangeTheory L K).Models P)
    {κ : Cardinal.{u}} (hsat : IsSaturated P κ) (hκ : Cardinal.aleph0 < κ)
    (hhom : IsStronglyHomogeneous M κ) (A : Family) (hA : Cardinal.mk (Σ r, Names[A] r) < κ)
    (a : X) (ha : 0 ≤ a) (haA : a ∈ ClosedBanachSublattice.generated (realBallParameters A))
    (v : (P).Assignment Γ) (hcover : ∀ i, σ (projectBall (s[A]) (v i)).1 ≤ σ a) :
    ∃ q : Global, HasBandLawRestrictions hp A κ a v q := by
  classical
  let I := SmallBase hp A κ
  letI : Nonempty I := ⟨⟨A, fun _ => Subset.rfl, hA⟩⟩
  choose w hw using fun B : I => exists_bandLawExtension hp hK hM hsat hκ A B.family B.le_family
    B.small a ha (anchorSupport_le_parameterSupport haA) v hcover
  let fiber (B : I) : Set Global := {q | restrict[B.family] q = tp[B.family](w B)}
  have hclosed (B : I) : IsClosed (fiber B) :=
    isClosed_eq (CompleteTypeSpace.continuous_parameterRestriction (param[B.family]) P (fun _ x => x))
      continuous_const
  have hnonempty (B : I) : (fiber B).Nonempty :=
    ⟨CompleteTypeSpace.realizedType P (fun _ x => x) (w B),
      CompleteTypeSpace.parameterRestriction_realizedType (param[B.family]) P (fun _ x => x) (w B)⟩
  have hanti {B D : I} (hBD : ∀ r, B.family r ⊆ D.family r) : fiber D ⊆ fiber B := by
    intro q hq
    change restrict[D.family] q = tp[D.family](w D) at hq
    change restrict[B.family] q = tp[B.family](w B)
    apply CompleteTypeSpace.ext
    intro φ
    let inc := inclusionOfNames hp hBD
    have h := eval_of_restriction hp hq (φ.reindexParameters inc)
    rw [CompleteTypeSpace.reindexParameters_reindexParameters,
      ParameterizedFormula.value_reindexParameters] at h
    have ht := bandLawExtension_sameType_restriction hp hM hsat hκ hhom hA B.le_family hBD
      ha haA hcover (hw D) (hw B)
    exact h.trans (ht.formulaValue_eq φ)
  have hdir : Directed (· ⊇ ·) fiber := by
    intro B D
    let U : I :=
      ⟨fun r => B.family r ∪ D.family r, fun r x hx => Or.inl (B.le_family r hx),
        small_union hp hκ.le B.small D.small⟩
    exact ⟨U, hanti (fun _ _ hx => Or.inl hx), hanti (fun _ _ hx => Or.inr hx)⟩
  obtain ⟨q, hq⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    fiber hdir hnonempty (fun B => (hclosed B).isCompact) hclosed
  refine ⟨q, fun B hAB hB z hz => ?_⟩
  let b : I := ⟨B, hAB, hB⟩
  have hb : restrict[B] q = tp[B](w b) := mem_iInter.mp hq b
  rw [hb]
  apply CompleteTypeSpace.ext
  intro φ
  exact (bandLawExtension_sameType_restriction hp hM hsat hκ hhom hA hAB (fun _ => Subset.rfl)
    ha haA hcover (hw b) hz).formulaValue_eq φ

private theorem small_finite_supplement {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    (A : Family) (hA : Cardinal.mk (Σ r, Names[A] r) < κ)
    (F : Finset (Σ r, (P).Carrier r)) :
    Cardinal.mk (Σ r, Names[fun r => A r ∪ {x | ⟨r, x⟩ ∈ F}] r) < κ := by
  let send : (Σ r, SupplementNames P (Names[A]) F r) →
      (Σ r, Names[fun r => A r ∪ {x | ⟨r, x⟩ ∈ F}] r)
    | ⟨r, .inl x⟩ => ⟨r, ULift.up ⟨x.down.1, Or.inl x.down.2⟩⟩
    | ⟨r, .inr x⟩ => ⟨r, ULift.up ⟨x.1, Or.inr x.2⟩⟩
  have hs : Function.Surjective send := by
    rintro ⟨r, ⟨⟨x, hx | hx⟩⟩⟩
    · exact ⟨⟨r, .inl (ULift.up ⟨x, hx⟩)⟩, rfl⟩
    · exact ⟨⟨r, .inr ⟨x, hx⟩⟩, rfl⟩
  exact (Cardinal.mk_le_of_surjective hs).trans_lt (supplementNames_small hκ hA F)

/-- The restrictions to the small parameter families determine the global
complete type since every formula uses only finitely many names. -/
theorem HasBandLawRestrictions.eq
    {K : CompactNakanoRange} (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    (hM : (atomlessCompactRangeTheory L K).Models P)
    {κ : Cardinal.{u}} (hsat : IsSaturated P κ) (hκ : Cardinal.aleph0 < κ)
    (A : Family) (hA : Cardinal.mk (Σ r, Names[A] r) < κ)
    (a : X) (ha : 0 ≤ a) (haA : σ a ≤ s[A])
    (v : (P).Assignment Γ) (hcover : ∀ i, σ (projectBall (s[A]) (v i)).1 ≤ σ a)
    {q q' : Global} (hq : HasBandLawRestrictions hp A κ a v q)
    (hq' : HasBandLawRestrictions hp A κ a v q') : q = q' := by
  apply CompleteTypeSpace.eq_of_supplementRestrictions (param[A])
  intro F
  let B : Family := fun r => A r ∪ {x | ⟨r, x⟩ ∈ F}
  have hAB : ∀ r, A r ⊆ B r := fun _ _ hx => Or.inl hx
  have hB : Cardinal.mk (Σ r, Names[B] r) < κ := small_finite_supplement hp hκ.le A hA F
  obtain ⟨w, hw⟩ := exists_bandLawExtension hp hK hM hsat hκ A B hAB hB a ha haA v hcover
  let inc (r : BallRadius) : SupplementNames P (Names[A]) F r → Names[B] r
    | .inl x => ULift.up ⟨x.down.1, Or.inl x.down.2⟩
    | .inr x => ULift.up ⟨x.1, Or.inr x.2⟩
  have hinc : (fun r x => param[B] r (inc r x)) = supplementParameter («M» := P) (param[A]) F := by
    funext r x
    cases x <;> rfl
  apply CompleteTypeSpace.ext
  intro φ
  have h := eval_of_restriction hp (hq B hAB hB w hw) (φ.reindexParameters inc)
  have h' := eval_of_restriction hp (hq' B hAB hB w hw) (φ.reindexParameters inc)
  have he := h.trans h'.symm
  rw [CompleteTypeSpace.reindexParameters_reindexParameters, hinc] at he
  exact he

local notation "Θ" => cutModular (m := μ) (p := p)
local notation "bound" => cutModular_toReal_le_modularBound (m := μ) L hp
local notation "diffBound" => abs_cutModular_toReal_sub_le_on_ball (m := μ) L hp
local notation "eval" => booleanScalarEvaluation (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)
local notation "dcl[" A "]" => realDefinableClosure («Θ» := Θ) (hbound := bound) (hdiff := diffBound) A
local notation "TypeEq[" A "](" x "," y ")" => ParameterizedTuplesHaveSameType P P (param[A]) (param[A]) x y

set_option maxHeartbeats 1400000 in
/-- A base-fixing automorphism permutes the prescribed restrictions of the
global type. Uniqueness gives invariance of the whole type. -/
theorem HasBandLawRestrictions.isInvariantOver
    {K : CompactNakanoRange} (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    (hM : (atomlessCompactRangeTheory L K).Models P)
    (hfull : (eval p.scalar).value K.values K.compact.measurableSet = ⊤)
    {κ : Cardinal.{u}} (hsat : IsSaturated P κ) (hκ : Cardinal.aleph0 < κ)
    (hhom : IsStronglyHomogeneous M κ) (A : Family) (hA : Cardinal.mk (Σ r, Names[A] r) < κ)
    (a : X) (ha : 0 ≤ a) (haA : a ∈ ClosedBanachSublattice.generated (realBallParameters A))
    (v : (P).Assignment Γ) (hcover : ∀ i, σ (projectBall (s[A]) (v i)).1 ≤ σ a)
    {q : Global} (hq : HasBandLawRestrictions hp A κ a v q) :
    CompleteTypeSpace.IsInvariantOver (param[A]) q := by
  intro f hfix φ
  let J := latticeIsometryOfModularBallEmbedding Θ Θ bound bound diffBound diffBound f.toEmbedding
  have hfixA : f.Fixes A := fun r x hx => hfix r (ULift.up ⟨x, hx⟩)
  have hAf : (fun r => f r '' A r) = A := by
    funext r
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rwa [hfixA r y hy]
    · intro hx
      exact ⟨x, hx, hfixA r x hx⟩
  have haD : a ∈ dcl[A] :=
    generated_realBallParameters_subset_realDefinableClosure hsat hhom hκ.le A hA haA
  have hfD : a ∈ (fixedRealSublattice («Θ» := Θ) (hbound := bound) (hdiff := diffBound) A : Set X) :=
    realDefinableClosure_eq_fixedRealSublattice hsat hhom hκ.le A hA ▸ haD
  have hJa : J a = a := (mem_fixedRealSublattice_iff A a).mp hfD f hfixA
  let fv := f.toEmbedding.mapAssignment v
  have htype : TypeEq[A](v, fv) :=
    (parameterizedSameType_iff_exists_automorphism hhom hκ.le A hA _ _).mpr
      ⟨f, hfixA, fun _ => rfl⟩
  have hproj := ((parameterizedSameType_iff_parameterBandProjections hp A hM hhom hκ.le hA v fv).mp htype).1
  have hA_law := sameSupportLaw_of_parameterizedSameType hp A hK hM hfull hsat hhom hκ hA a ha haD
    (fun i => projectBall (s[A]) (v i)) (fun i => projectBall (s[A]) (fv i)) hproj
  let qf : Global := CompleteTypeSpace.pullbackAlong (ElementaryEmbedding.ofIsomorphism f) q
  have hqf : HasBandLawRestrictions hp A κ a v qf := by
    intro B hAB hB w hw
    let D : Family := fun r => f r '' B r
    let fw := f.toEmbedding.mapAssignment w
    have hAD (r : BallRadius) : A r ⊆ D r := fun x hx => ⟨x, hAB r hx, hfixA r x hx⟩
    have hD := liftedSubsetNames_automorphism_image_small hp f B hB
    have hmove : IsBandLawExtension hp A D a fv fw :=
      (congrArg₂ (fun base anchor => IsBandLawExtension hp base D anchor fv fw) hAf hJa).mp
        (hw.automorphism_image hp f ha)
    have hfw : IsBandLawExtension hp A D a v fw :=
      ⟨fun c => (htype c).trans (hmove.1 c), hmove.2.1,
        fun F hF R hR => (hmove.2.2 F hF R hR).trans (hA_law F hF R hR).symm⟩
    apply CompleteTypeSpace.ext
    intro ψ
    let inc (r : BallRadius) (x : Names[B] r) : Names[D] r :=
      ULift.up ⟨f r x.down.1, mem_image_of_mem (f r) x.down.2⟩
    have hh := eval_of_restriction hp (hq D hAD hD fw hfw) (ψ.reindexParameters inc)
    rw [CompleteTypeSpace.reindexParameters_reindexParameters,
      ParameterizedFormula.value_reindexParameters] at hh
    change q.1 (ψ.reindexParameters (fun r x => f r (param[B] r x))) =
      ψ.value P (fun r x => f r (param[B] r x)) fw at hh
    change qf.1 (ψ.reindexParameters (param[B])) = ψ.value P (param[B]) w
    simp only [qf, CompleteTypeSpace.pullbackAlong_val, CompleteTypeProfile.restrictParameters]
    change q.1 ((ψ.reindexParameters (param[B])).reindexParameters (fun r x => f r x)) =
      ψ.value P (param[B]) w
    rw [CompleteTypeSpace.reindexParameters_reindexParameters]
    exact hh.trans (ParameterizedFormula.value_isomorphism f (param[B])
      (fun r x => f r (param[B] r x)) (fun _ _ => rfl) ψ w).symm
  have he := HasBandLawRestrictions.eq hp hK hM hsat hκ A hA a ha
    (anchorSupport_le_parameterSupport haA) v hcover hqf hq
  simpa only [qf, CompleteTypeSpace.pullbackAlong_val, CompleteTypeProfile.restrictParameters] using
    congrFun (congrArg Subtype.val he) φ

/-- Proposition 9.4(3). The compatible extension types define a complete
global extension of the original type, invariant over the smaller base. -/
theorem exists_invariant_globalBandLawType
    {K : CompactNakanoRange} (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    (hM : (atomlessCompactRangeTheory L K).Models P)
    (hfull : (eval p.scalar).value K.values K.compact.measurableSet = ⊤)
    {κ : Cardinal.{u}} (hsat : IsSaturated P κ) (hκ : Cardinal.aleph0 < κ)
    (hhom : IsStronglyHomogeneous M κ) (A : Family) (hA : Cardinal.mk (Σ r, Names[A] r) < κ)
    (v : (P).Assignment Γ) :
    ∃ a ∈ ClosedBanachSublattice.generated (realBallParameters A), 0 ≤ a ∧
      (∀ i, σ (projectBall (s[A]) (v i)).1 ≤ σ a) ∧
      ∃ q : Global, HasBandLawRestrictions hp A κ a v q ∧ restrict[A] q = tp[A](v) ∧
        CompleteTypeSpace.IsInvariantOver (param[A]) q := by
  let u := fun i => (projectBall (s[A]) (v i)).1
  have hAu (i : Fin n) : σ (u i) ≤ s[A] := by
    change σ (eventProjection (s[A]) (v i).1) ≤ s[A]
    dsimp only
    rw [support_eventProjection]
    exact inf_le_left
  obtain ⟨a, haA, ha, hcov, _⟩ := exists_parameterCoveringAnchor (realBallParameters A) u hAu
  have hcover (i : Fin n) : σ (u i) ≤ σ a := (mem_principalBand_iff_support_le a _).mp (hcov i)
  obtain ⟨q, hq⟩ := exists_globalBandLawType hp hK hM hsat hκ hhom A hA a ha haA v hcover
  refine ⟨a, haA, ha, hcover, q, hq, ?_,
    hq.isInvariantOver hp hK hM hfull hsat hκ hhom A hA a ha haA v hcover⟩
  obtain ⟨w, hw⟩ := exists_bandLawExtension hp hK hM hsat hκ A A (fun _ => Subset.rfl)
    hA a ha (anchorSupport_le_parameterSupport haA) v hcover
  rw [hq A (fun _ => Subset.rfl) hA w hw]
  apply CompleteTypeSpace.ext
  intro φ
  exact (hw.1.formulaValue_eq φ).symm

set_option maxHeartbeats 1000000 in
/-- A nonzero complementary component prevents realization of the global
extension in the original model. Naming a hypothetical realization forces
it into the band of the smaller base. -/
theorem HasBandLawRestrictions.ne_realizedType_of_nonzero_complement
    {K : CompactNakanoRange} (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    (hM : (atomlessCompactRangeTheory L K).Models P)
    {κ : Cardinal.{u}} (hsat : IsSaturated P κ) (hκ : Cardinal.aleph0 < κ)
    (hhom : IsStronglyHomogeneous M κ) (A : Family) (hA : Cardinal.mk (Σ r, Names[A] r) < κ)
    (a : X) (ha : 0 ≤ a) (haA : σ a ≤ s[A])
    (v : (P).Assignment Γ) (hcover : ∀ i, σ (projectBall (s[A]) (v i)).1 ≤ σ a)
    (hne : ∃ i, eventProjection (s[A])ᶜ (v i).1 ≠ 0) {q : Global}
    (hq : HasBandLawRestrictions hp A κ a v q) (z : (P).Assignment Γ) :
    q ≠ CompleteTypeSpace.realizedType P (fun _ x => x) z := by
  classical
  intro hqz
  let F : Finset (Σ r, (P).Carrier r) := Finset.univ.image (fun i : Fin n => ⟨Γ i, z i⟩)
  let B : Family := fun r => A r ∪ {x | ⟨r, x⟩ ∈ F}
  have hAB : ∀ r, A r ⊆ B r := fun _ _ hx => Or.inl hx
  have hB : Cardinal.mk (Σ r, Names[B] r) < κ := small_finite_supplement hp hκ.le A hA F
  have hzB (i : Fin n) : z i ∈ B (Γ i) := by
    right
    change (⟨Γ i, z i⟩ : Σ r, (P).Carrier r) ∈ F
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  obtain ⟨w, hw⟩ := exists_bandLawExtension hp hK hM hsat hκ A B hAB hB a ha haA v hcover
  have hEq := hq B hAB hB w hw
  rw [hqz, CompleteTypeSpace.parameterRestriction_realizedType] at hEq
  have ht : TypeEq[B](w, z) :=
    realizedCompleteTypeProfile_eq_iff.mp (congrArg Subtype.val hEq.symm)
  obtain ⟨f, hf, hmap⟩ :=
    (parameterizedSameType_iff_exists_automorphism hhom hκ.le B hB w z).mp ht
  have hwz : w = z := funext fun i =>
    (f.toEmbedding.injective (Γ i)) ((hmap i).trans (hf (Γ i) (z i) (hzB i)).symm)
  rw [hwz] at hw
  obtain ⟨i, hne⟩ := hne
  have hsB : σ (z i).1 ≤ s[B] := support_le_parameterSupport ⟨⟨Γ i, ⟨z i, hzB i⟩⟩, rfl⟩
  have hPA : eventProjection (s[A]) (z i).1 = (z i).1 :=
    (congrArg Subtype.val (hw.2.1 i)).symm.trans ((eventProjection_eq_self_iff _ _).mpr hsB)
  have hz0 : eventProjection (s[A])ᶜ (z i).1 = 0 := by
    have h := eventProjection_add_compl (s[A]) (z i).1
    rw [hPA] at h
    exact add_left_cancel (h.trans (add_zero ((z i).1)).symm)
  obtain ⟨g, hg, hgmap⟩ :=
    (parameterizedSameType_iff_exists_automorphism hhom hκ.le A hA v z).mp hw.1
  have hIm : (fun r => g r '' A r) = A := by
    funext r
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rwa [hg r y hy]
    · intro hx
      exact ⟨x, hx, hg r x hx⟩
  have hS : s[fun r => g r '' A r] = s[A] :=
    congrArg (fun family : Family => s[family]) hIm
  have hproj := (parameterProjectionBalls_natural hp A g (v i)).2
  rw [hS, hgmap i] at hproj
  let J := latticeIsometryOfModularBallEmbedding Θ Θ bound bound diffBound diffBound g.toEmbedding
  have hJ : J (eventProjection (s[A])ᶜ (v i).1) = eventProjection (s[A])ᶜ (z i).1 :=
    (latticeIsometryOfModularBallEmbedding_apply_ball Θ Θ bound bound diffBound diffBound
      g.toEmbedding _ (projectBall (s[A])ᶜ (v i))).trans (congrArg Subtype.val hproj)
  apply hne
  apply J.toLinearIsometry.injective
  rw [hJ, J.map_zero, hz0]

/-- When the complementary tuple is nonzero, the compactness realization
of the global extension lies in a proper elementary extension. -/
theorem HasBandLawRestrictions.realized_in_proper_elementaryExtension
    {K : CompactNakanoRange} (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    (hM : (atomlessCompactRangeTheory L K).Models P)
    {κ : Cardinal.{u}} (hsat : IsSaturated P κ) (hκ : Cardinal.aleph0 < κ)
    (hhom : IsStronglyHomogeneous M κ) (A : Family) (hA : Cardinal.mk (Σ r, Names[A] r) < κ)
    (a : X) (ha : 0 ≤ a) (haA : σ a ≤ s[A])
    (v : (P).Assignment Γ) (hcover : ∀ i, σ (projectBall (s[A]) (v i)).1 ≤ σ a)
    (hne : ∃ i, eventProjection (s[A])ᶜ (v i).1 ≠ 0) {q : Global}
    (hq : HasBandLawRestrictions hp A κ a v q) :
    let e := CompleteTypeSpace.ultrapowerElementaryEmbedding q
    let tuple := CompleteTypeSpace.ultrapowerTuple q
    CompleteTypeSpace.typeOfElementaryExtension (parameter := fun _ x => x) e tuple = q ∧
    ∃ i : Fin n, tuple i ∉ Set.range (e (Γ i)) := by
  classical
  intro e tuple
  have hreal :
    CompleteTypeSpace.typeOfElementaryExtension (parameter := fun _ x => x)
      e tuple = q :=
    Subtype.ext (CompleteTypeSpace.realizedCompleteTypeProfile_ultrapowerTuple q)
  refine ⟨hreal, ?_⟩
  by_contra! h
  choose z hz using h
  have heq : e.toEmbedding.mapAssignment z = tuple := funext hz
  rw [← heq, CompleteTypeSpace.typeOfElementaryExtension_mapAssignment] at hreal
  exact hq.ne_realizedType_of_nonzero_complement hp hK hM hsat hκ hhom A hA a ha haA v hcover hne z
    hreal.symm

end
end NakanoLattices.BooleanNakanoSpace
