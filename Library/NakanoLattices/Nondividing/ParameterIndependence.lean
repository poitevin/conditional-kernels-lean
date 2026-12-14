import NakanoLattices.Nondividing.SmallSets
import NakanoLattices.ConditionalLaws.ProjectedRatios

/-! Nondividing and independence of the original parameter algebras. -/

namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing ContinuousLogic ContinuousLogic.CompleteTypeSpace
  GurarijBanachLattice MeasureTheory Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

universe u

variable {C : Type u} [CompleteBooleanAlgebra C]
  {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}
  {L : LanguageParameters} (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)

local notation "X" => BooleanNakanoSpace μ p
local notation "M" => originalBallStructure (m := μ) L hp
local notation "P" => (M).toPrestructure
local notation "Family" => (∀ r, Set (ClosedBall X r))
local notation "param[" A "]" => liftedSubsetParameter M A
local notation "s[" A "]" => parameterSupport (realBallParameters A)
local notation "σ" => booleanScalarSupport (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)
local notation "Θ" => cutModular (m := μ) (p := p)
local notation "bound" => cutModular_toReal_le_modularBound (m := μ) L hp
local notation "diffBound" => abs_cutModular_toReal_sub_le_on_ball (m := μ) L hp
local notation "dcl[" A "]" => realDefinableClosure («Θ» := Θ) (hbound := bound) (hdiff := diffBound) A
local notation "H[" A "," a "]" => supportRatioAlgebra (realBallParameters A) a
local notation "Indep[" A "," a "]" =>
  BooleanConditionalIndependence (conditionalScaleSupportMeasure a) (conditionalScaleSupportMeasure_finite a)
    (H[A,a]) (supportRatioAlgebra_countablyClosed (realBallParameters A) a)

local instance (e : C) : CompleteBooleanAlgebra (Iic e) := principalIdealCompleteBooleanAlgebra e

private theorem realBallParameters_union (A S : Family) :
    realBallParameters (fun r => A r ∪ S r) = realBallParameters A ∪ realBallParameters S := by
  ext x
  constructor
  · rintro ⟨⟨r, y⟩, rfl⟩
    rcases y.2 with hy | hy
    · exact Or.inl ⟨⟨r, ⟨y.1, hy⟩⟩, rfl⟩
    · exact Or.inr ⟨⟨r, ⟨y.1, hy⟩⟩, rfl⟩
  · rintro (⟨⟨r, y⟩, rfl⟩ | ⟨⟨r, y⟩, rfl⟩)
    · exact ⟨⟨r, ⟨y.1, Or.inl y.2⟩⟩, rfl⟩
    · exact ⟨⟨r, ⟨y.1, Or.inr y.2⟩⟩, rfl⟩

/-- The support of the two families together is the join of their
original Boolean supports. -/
theorem parameterSupport_union_realFamilies (A S : Family) : s[fun r => A r ∪ S r] = s[A] ⊔ s[S] := by
  apply le_antisymm
  · apply iSup_le
    rintro ⟨_, ⟨⟨r, x⟩, rfl⟩⟩
    rcases x.2 with hx | hx
    · exact (support_le_parameterSupport (A := realBallParameters A)
        ⟨⟨r, ⟨x.1, hx⟩⟩, rfl⟩).trans le_sup_left
    · exact (support_le_parameterSupport (A := realBallParameters S)
        ⟨⟨r, ⟨x.1, hx⟩⟩, rfl⟩).trans le_sup_right
  · apply sup_le <;> apply iSup_le <;> intro x
    · exact support_le_parameterSupport (realBallParameters_mono (fun _ _ hx => Or.inl hx) x.2)
    · exact support_le_parameterSupport (realBallParameters_mono (fun _ _ hx => Or.inr hx) x.2)

/-- The two enlarged bands meet in the original band exactly when each
left-hand vector has the same projection onto the base and the right-hand band. -/
theorem parameterSupport_inf_eq_iff_projections {A B S : Family} (hAB : ∀ r, A r ⊆ B r) :
    s[fun r => A r ∪ S r] ⊓ s[B] = s[A] ↔
      ∀ r (x : S r), projectBall (s[B]) x.1 = projectBall (s[A]) x.1 := by
  have hle : s[A] ≤ s[B] := by
    apply iSup_le
    intro x
    exact support_le_parameterSupport (realBallParameters_mono hAB x.2)
  have htest (x : X) :
      σ x.scalar ⊓ s[B] ≤ s[A] ↔ eventProjection (s[B]) x = eventProjection (s[A]) x := by
    rw [← sub_eq_zero, eventProjection_sub_of_le hle, eventProjection_eq_zero_iff]
    simpa only [disjoint_iff, inf_assoc, inf_left_comm, inf_comm] using
      (disjoint_compl_right_iff (x := σ x.scalar ⊓ s[B]) (y := s[A])).symm
  rw [parameterSupport_union_realFamilies, inf_sup_right, inf_eq_left.mpr hle, sup_eq_left]
  change (⨆ x : realBallParameters S, σ x.1.scalar) ⊓ s[B] ≤ s[A] ↔ _
  rw [iSup_inf_eq, iSup_le_iff]
  constructor
  · intro h r x
    exact Subtype.ext ((htest x.1.1).mp (h ⟨x.1.1, ⟨⟨r, x⟩, rfl⟩⟩))
  · intro h
    rintro ⟨_, ⟨⟨r, x⟩, rfl⟩⟩
    exact (htest x.1.1).mpr (congrArg Subtype.val (h r x))

private theorem supportRatioAlgebra_finite_mono (S T : Set X) (a : X) :
    Monotone (fun F : Finset T => supportRatioAlgebra (S ∪ Subtype.val '' (F : Set T)) a) := by
  intro F G hFG
  exact supportRatioAlgebra_mono a (union_subset_union_right S (Set.image_mono hFG))

/-- The union of the algebras for finite selections is a Boolean subalgebra
of the same weighted support. -/
theorem supportRatioAlgebra_finite_union_isBooleanSubalgebra (S T : Set X) (a : X) :
    ∃ D : BooleanSubalgebra (Iic (σ a.scalar)),
      (D : Set (Iic (σ a.scalar))) =
        {c | ∃ F : Finset T, c ∈ supportRatioAlgebra (S ∪ Subtype.val '' (F : Set T)) a} := by
  classical
  let R (F : Finset T) := supportRatioAlgebra (S ∪ Subtype.val '' (F : Set T)) a
  have hmono : Monotone R := supportRatioAlgebra_finite_mono S T a
  exact ⟨{
    carrier := {c | ∃ F, c ∈ R F}
    infClosed' := fun {_} ⟨F, hx⟩ {_} ⟨G, hy⟩ =>
      ⟨F ∪ G, (R (F ∪ G)).inf_mem (hmono Finset.subset_union_left hx) (hmono Finset.subset_union_right hy)⟩
    supClosed' := fun {_} ⟨F, hx⟩ {_} ⟨G, hy⟩ =>
      ⟨F ∪ G, (R (F ∪ G)).sup_mem (hmono Finset.subset_union_left hx) (hmono Finset.subset_union_right hy)⟩
    compl_mem' := fun ⟨F, hx⟩ => ⟨F, (R F).compl_mem hx⟩
    bot_mem' := ⟨∅, (R ∅).bot_mem⟩ }, rfl⟩

/-- The sigma algebra of an arbitrary enlarged parameter family is
generated by the directed union over its finite selections. -/
theorem supportRatioAlgebra_union_eq_sigmaClosure_finite (S T : Set X) (a : X) :
    supportRatioAlgebra (S ∪ T) a =
      booleanSigmaClosure {c | ∃ F : Finset T, c ∈ supportRatioAlgebra (S ∪ Subtype.val '' (F : Set T)) a} := by
  classical
  apply le_antisymm
  · apply booleanSigmaClosure_le (booleanSigmaClosure_countableSupClosed _)
    intro c hc
    apply subset_booleanSigmaClosure
    rcases hc with hc | ⟨x, hx | hx, q, rfl⟩
    · exact ⟨∅, subset_booleanSigmaClosure (Or.inl hc)⟩
    · exact ⟨∅, subset_booleanSigmaClosure (Or.inr ⟨x, Or.inl hx, q, rfl⟩)⟩
    · exact ⟨{⟨x, hx⟩}, subset_booleanSigmaClosure
        (Or.inr ⟨x, Or.inr ⟨⟨x, hx⟩, Finset.mem_singleton_self _, rfl⟩, q, rfl⟩)⟩
  · apply booleanSigmaClosure_le (supportRatioAlgebra_countablyClosed _ a)
    rintro c ⟨F, hc⟩
    exact supportRatioAlgebra_mono a (union_subset_union_right S (by
      rintro _ ⟨x, _, rfl⟩
      exact x.2)) hc

/-- The anchor ratio sees only the projection of a vector onto any event
containing the support of the anchor. -/
theorem supportRatio_eq_supportRatio_eventProjection (a x : X) (ha : 0 ≤ a) {e : C}
    (he : σ a.scalar ≤ e) : supportRatio a x = supportRatio a (eventProjection e x) := by
  have h := supportRatio_eq_supportRatio_principalProjection a (eventProjection e x) ha
  rw [eventProjection_comp_eventProjection, inf_eq_left.mpr he] at h
  exact (supportRatio_eq_supportRatio_principalProjection a x ha).trans h.symm

/-- Adjoining a parameter whose projection vanishes on the anchor band
adds only the cuts of the zero scalar. -/
theorem supportRatioAlgebra_insert_of_projection_zero (A : Set X) (a x : X)
    (ha : 0 ≤ a) {e : C} (he : σ a.scalar ≤ e) (hx : eventProjection e x = 0) :
    supportRatioAlgebra (insert x A) a = supportRatioAlgebra A a := by
  have hz : supportRatio a x = booleanScalarConst (fun f : ℕ → Iic (σ a.scalar) => ⨆ n, f n)
      (fun _ => isLUB_iSup) 0 := by
    rw [supportRatio_eq_supportRatio_eventProjection a x ha he, hx,
      ← zero_smul ℝ a, supportRatio_smul, booleanScalarSmul_zero]
  apply le_antisymm
  · apply booleanSigmaClosure_le (supportRatioAlgebra_countablyClosed A a)
    rintro _ (⟨q, rfl⟩ | ⟨y, hy, q, rfl⟩)
    · exact subset_booleanSigmaClosure (Or.inl (mem_range_self q))
    · rcases mem_insert_iff.mp hy with rfl | hy
      · rw [hz, booleanScalarConst_cut]
        split
        · exact (supportRatioAlgebra A a).top_mem
        · exact (supportRatioAlgebra A a).bot_mem
      · exact subset_booleanSigmaClosure (Or.inr ⟨y, hy, q, rfl⟩)
  · exact supportRatioAlgebra_mono a (subset_insert x A)

private theorem lawAgreement_projection_iff {k : ℕ} (S T : Set X) (a : X) (ha : 0 ≤ a) {e : C}
    (he : σ a.scalar ≤ e) (v : Fin k → X) :
    SupportConditionalLawAgreement S T a (fun i => eventProjection e (v i)) (fun i => eventProjection e (v i)) ↔
      SupportConditionalLawAgreement S T a v v := by
  have h : (fun i => supportRatio a (eventProjection e (v i))) = fun i => supportRatio a (v i) :=
    funext fun i => (supportRatio_eq_supportRatio_eventProjection a (v i) ha he).symm
  unfold SupportConditionalLawAgreement supportConditionalLaw
  rw [h]

section Nondividing

variable {K : CompactNakanoRange} (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
  (hM : (atomlessCompactRangeTheory L K).Models (originalBallStructure (m := μ) L hp).toPrestructure)
  (hfull : (booleanScalarEvaluation (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup) p.scalar).value
    K.values K.compact.measurableSet = ⊤)
  {κ : Cardinal.{u}} (hsat : IsSaturated (originalBallStructure (m := μ) L hp).toPrestructure κ)
  (hκ : Cardinal.aleph0 < κ) (hhom : IsStronglyHomogeneous (originalBallStructure (m := μ) L hp) κ)
  {A B : ∀ r, Set (ClosedBall (BooleanNakanoSpace μ p) r)} (hAB : ∀ r, A r ⊆ B r)
  (hA : Cardinal.mk (Σ r, LiftedSubsetNames (originalBallStructure (m := μ) L hp) A r) < κ)
  (hB : Cardinal.mk (Σ r, LiftedSubsetNames (originalBallStructure (m := μ) L hp) B r) < κ)

include hK hM hfull hsat hκ hhom hAB hA hB

/-- Once the finite tuple passes the nondividing tests, its law agrees
at every anchor in the base, including an anchor covering only part of the tuple. -/
theorem FiniteTupleBandLawConditions.law_at_definableAnchor
    {n : ℕ} {Γ : Context (nakanoSignature L) n} {v : (P).Assignment Γ}
    (hv : FiniteTupleBandLawConditions hp A B v)
    (a : X) (ha : 0 ≤ a) (haD : a ∈ dcl[A]) :
    SupportConditionalLawAgreement (realBallParameters A) (realBallParameters B) a
      (fun i => (v i).1) (fun i => (v i).1) := by
  let u := fun i => eventProjection (s[A]) (v i).1
  have hu (i : Fin n) : σ (u i).scalar ≤ s[A] := (support_eventProjection _ _).trans_le inf_le_left
  obtain ⟨b, hbA, hb, hbc, _⟩ := exists_parameterCoveringAnchor (realBallParameters A) u hu
  have hbD : b ∈ dcl[A] :=
    generated_realBallParameters_subset_realDefinableClosure hsat hhom hκ.le A hA hbA
  have hold := hv.2 b hb hbD (fun i => (mem_principalBand_iff_support_le b _).mp (hbc i))
  have hlaw := supportConditionalLaw_agreement_changeDefinableAnchors b hp A B hK hM hfull
    hsat hhom hκ hA hB (realBallParameters_mono hAB) a hb ha hbD haD u hbc hold
  have he := mem_eventBand_iff.mp
    (realDefinableClosure_subset_parameterBand hp hK hM hsat hκ A hhom hA haD)
  exact (lawAgreement_projection_iff (realBallParameters A) (realBallParameters B) a ha he
    (fun i => (v i).1)).mp hlaw

set_option maxHeartbeats 1800000 in
/-- Corollary 9.13. The right-hand family includes the base. The two
enlarged bands meet in the base band, and the two local conditioning
algebras are independent at every positive anchor in definable closure. -/
theorem familyDoesNotDivideOverInExtensions_iff_parameterSupport_and_independence
    (S : Family) :
    FamilyDoesNotDivideOverInExtensions (param[A]) (param[B]) (param[S]) ↔
      s[fun r => A r ∪ S r] ⊓ s[B] = s[A] ∧
      ∀ a : X, 0 < a → a ∈ dcl[A] → Indep[A,a] (H[fun r => A r ∪ S r,a]) (H[B,a]) := by
  classical
  rw [familyDoesNotDivideOverInExtensions_iff_finiteTupleBandLawConditions hp hK hM hfull
    hsat hκ hhom hAB hA hB]
  let SA := realBallParameters A
  let SS := realBallParameters S
  have hproj := parameterSupport_inf_eq_iff_projections (S := S) hAB
  constructor
  · intro h
    refine ⟨hproj.mpr ?_, ?_⟩
    · intro r x
      let Γ : Context (nakanoSignature L) 1 := fun _ => r
      let selected : Assignment (LiftedSubsetNames M S) Γ := fun _ => ULift.up x
      exact (h selected).1 0
    · intro a ha haD
      let R (F : Finset SS) := supportRatioAlgebra (SA ∪ Subtype.val '' (F : Set SS)) a
      have hmono : Monotone R := supportRatioAlgebra_finite_mono SA SS a
      have hdir : Directed (· ≤ ·) R :=
        fun F G => ⟨F ∪ G, hmono Finset.subset_union_left, hmono Finset.subset_union_right⟩
      have hR (F : Finset SS) : Indep[A,a] (R F) (H[B,a]) := by
        let tag (x : SS) : Σ r, S r := Classical.choose x.2
        have htag (x : SS) : (tag x).2.1.1 = x.1 := Classical.choose_spec x.2
        let enumerate := Fintype.equivFin (↥F)
        let name (i : Fin (Fintype.card (↥F))) := tag (enumerate.symm i).1
        let Γ : Context (nakanoSignature L) (Fintype.card (↥F)) := fun i => (name i).1
        let selected : Assignment (LiftedSubsetNames M S) Γ := fun i => ULift.up (name i).2
        let x : Fin (Fintype.card (↥F)) → X := fun i => (param[S] (Γ i) (selected i)).1
        have hx : range x = Subtype.val '' (F : Set SS) := by
          ext y
          constructor
          · rintro ⟨i, rfl⟩
            exact ⟨(enumerate.symm i).1, (enumerate.symm i).2, (htag (enumerate.symm i).1).symm⟩
          · rintro ⟨y, hy, rfl⟩
            refine ⟨enumerate ⟨y, hy⟩, ?_⟩
            change (tag (enumerate.symm (enumerate ⟨y, hy⟩)).1).2.1.1 = y.1
            rw [Equiv.symm_apply_apply]
            exact htag y
        have hlaw := (h selected).law_at_definableAnchor hp hK hM hfull hsat hκ hhom hAB hA hB a ha.le haD
        have hi := (supportConditionalLawAgreement_self_iff_independence (realBallParameters_mono hAB) a x).mp hlaw
        rwa [← supportRatioAlgebra_union_range, hx] at hi
      rw [realBallParameters_union, supportRatioAlgebra_union_eq_sigmaClosure_finite]
      exact booleanConditionalIndependence_sigmaClosure_of_directed (conditionalScaleSupportMeasure a)
        (conditionalScaleSupportMeasure_finite a) (H[A,a]) (H[B,a])
        (supportRatioAlgebra_countablyClosed (realBallParameters A) a)
        (supportRatioAlgebra_countablyClosed (realBallParameters B) a)
        (supportRatioAlgebra_mono a (realBallParameters_mono hAB)) R hdir
        (fun _ => supportRatioAlgebra_countablyClosed _ a) hR
  · rintro ⟨hb, hi⟩ n Γ selected
    refine ⟨fun i => hproj.mp hb (Γ i) (selected i).down, ?_⟩
    intro a ha haD _
    rcases eq_or_lt_of_le ha with ha | ha'
    · subst a
      exact lawAgreement_zeroAnchor (realBallParameters A) (realBallParameters B) _ _
    · let x : Fin n → X := fun i => (param[S] (Γ i) (selected i)).1
      have hx : range x ⊆ realBallParameters S := by
        rintro _ ⟨i, rfl⟩
        exact ⟨⟨Γ i, (selected i).down⟩, rfl⟩
      have hsub : booleanAdjoinTuple (fun i => supportRatio a (x i)) (H[A,a]) ≤
          H[fun r => A r ∪ S r,a] := by
        rw [← supportRatioAlgebra_union_range, realBallParameters_union]
        exact supportRatioAlgebra_mono a (union_subset_union_right _ hx)
      have hIndep : Indep[A,a] (booleanAdjoinTuple (fun i => supportRatio a (x i)) (H[A,a])) (H[B,a]) :=
        fun F G boundF boundG hF hG hFA hGB => hi a ha' haD F G boundF boundG hF hG (fun r => hsub (hFA r)) hGB
      have hlaw := (supportConditionalLawAgreement_self_iff_independence (realBallParameters_mono hAB) a x).mpr hIndep
      have he := mem_eventBand_iff.mp
        (realDefinableClosure_subset_parameterBand hp hK hM hsat hκ A hhom hA haD)
      exact (lawAgreement_projection_iff (realBallParameters A) (realBallParameters B) a ha he x).mpr hlaw

end Nondividing

end
end NakanoLattices.BooleanNakanoSpace
