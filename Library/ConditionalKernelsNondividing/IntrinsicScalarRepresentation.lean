import ConditionalKernelsNondividing.IntrinsicRationalScalars

/-! The scalar representation theorem for a GIVEN event representation.
Every intrinsic rational-cut scalar in an actual measure algebra comes
from a genuine measurable finite real function. Arbitrary, possibly
incomplete measures are allowed. No scalar representation is assumed. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Set

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

namespace MeasureAlgebra

/-- Countable event joins exist for EVERY measure, without a complete
lattice instance or finite measure. -/
theorem isLUB_ofSet_iUnion {ι : Type*} [Countable ι]
    (s : ι → Set Ω) (hs : ∀ i, MeasurableSet (s i)) :
    IsLUB (range (fun i => ofSet μ (s i) (hs i)))
      (ofSet μ (⋃ i, s i) (MeasurableSet.iUnion hs)) := by
  constructor
  · rintro _ ⟨i, rfl⟩
    exact (ofSet_le_iff μ (hs i) (MeasurableSet.iUnion hs)).mpr
      (Eventually.of_forall fun _ h => mem_iUnion.mpr ⟨i, h⟩)
  · intro e he
    rw [← ofSet_representative μ e, ofSet_le_iff]
    have hall : ∀ i, s i ≤ᵐ[μ] (representative μ e).1 := by
      intro i
      apply (ofSet_le_iff μ (hs i) (representative μ e).2).mp
      simpa only [ofSet_representative] using he ⟨i, rfl⟩
    filter_upwards [ae_all_iff.mpr hall] with ω hω
    intro h
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    exact hω i hi

/-- The corresponding countable event meets also need no finiteness. -/
theorem isGLB_ofSet_iInter {ι : Type*} [Countable ι]
    (s : ι → Set Ω) (hs : ∀ i, MeasurableSet (s i)) :
    IsGLB (range (fun i => ofSet μ (s i) (hs i)))
      (ofSet μ (⋂ i, s i) (MeasurableSet.iInter hs)) := by
  constructor
  · rintro _ ⟨i, rfl⟩
    exact (ofSet_le_iff μ (MeasurableSet.iInter hs) (hs i)).mpr
      (Eventually.of_forall fun _ h => mem_iInter.mp h i)
  · intro e he
    rw [← ofSet_representative μ e, ofSet_le_iff]
    have hall : ∀ i, (representative μ e).1 ≤ᵐ[μ] s i := by
      intro i
      apply (ofSet_le_iff μ (representative μ e).2 (hs i)).mp
      simpa only [ofSet_representative] using he ⟨i, rfl⟩
    filter_upwards [ae_all_iff.mpr hall] with ω hω
    exact fun h => mem_iInter.mpr fun i => hω i h

end MeasureAlgebra

abbrev RepresentedRationalScalar := IntrinsicRationalScalar (MeasureAlgebra μ)
  (MeasureAlgebra.ofSet μ ∅ MeasurableSet.empty)
  (MeasureAlgebra.ofSet μ univ MeasurableSet.univ)

/-- The ACTUAL rational cuts of a measurable scalar satisfy the
intrinsic scalar axioms. No event/scalar representation is supplied. -/
def scalarToIntrinsic (F : Ω →ₘ[μ] ℝ) : RepresentedRationalScalar μ where
  cut r := MeasureAlgebra.ofSet μ ((F : Ω → ℝ) ⁻¹' Ioi (r : ℝ))
    (F.measurable measurableSet_Ioi)
  antitone_cut := by
    intro r s hrs
    apply (MeasureAlgebra.ofSet_le_iff μ _ _).mpr
    exact Eventually.of_forall fun ω h => (show (r : ℝ) ≤ s by exact_mod_cast hrs).trans_lt h
  rounded r := by
    have hU : (⋃ s : {s : ℚ // r < s}, (F : Ω → ℝ) ⁻¹' Ioi (s.1 : ℝ)) =
        (F : Ω → ℝ) ⁻¹' Ioi (r : ℝ) := by
      ext ω
      simp only [mem_iUnion, mem_preimage, mem_Ioi]
      constructor
      · rintro ⟨s, hs⟩
        exact (show (r : ℝ) < s.1 by exact_mod_cast s.2).trans hs
      · intro h
        obtain ⟨s, hrs, hsF⟩ := exists_rat_btwn h
        exact ⟨⟨s, by exact_mod_cast hrs⟩, hsF⟩
    simpa only [hU] using MeasureAlgebra.isLUB_ofSet_iUnion μ
      (fun s : {s : ℚ // r < s} => (F : Ω → ℝ) ⁻¹' Ioi (s.1 : ℝ))
      (fun _ => F.measurable measurableSet_Ioi)
  exhaustive := by
    have hU : (⋃ r : ℚ, (F : Ω → ℝ) ⁻¹' Ioi (r : ℝ)) = univ := by
      ext ω
      simp only [mem_iUnion, mem_preimage, mem_Ioi, mem_univ, iff_true]
      exact exists_rat_lt (F ω)
    simpa only [hU] using MeasureAlgebra.isLUB_ofSet_iUnion μ
      (fun r : ℚ => (F : Ω → ℝ) ⁻¹' Ioi (r : ℝ))
      (fun _ => F.measurable measurableSet_Ioi)
  finite := by
    have hI : (⋂ r : ℚ, (F : Ω → ℝ) ⁻¹' Ioi (r : ℝ)) = ∅ := by
      ext ω
      simp only [mem_iInter, mem_preimage, mem_Ioi, mem_empty_iff_false, iff_false]
      obtain ⟨r, hr⟩ := exists_rat_gt (F ω)
      exact fun h => (not_lt_of_gt hr) (h r)
    simpa only [hI] using MeasureAlgebra.isGLB_ofSet_iInter μ
      (fun r : ℚ => (F : Ω → ℝ) ⁻¹' Ioi (r : ℝ))
      (fun _ => F.measurable measurableSet_Ioi)

/-- Arbitrary measurable representatives of an intrinsic cut system
satisfy every scalar cut axiom simultaneously on ONE conull set. -/
theorem intrinsicCuts_ae_cutSystem (f : RepresentedRationalScalar μ) :
    ∀ᵐ ω ∂μ, RationalUpperCutSystem
      (fun r => ω ∈ (MeasureAlgebra.representative μ (f.cut r)).1) := by
  let s (r : ℚ) := MeasureAlgebra.representative μ (f.cut r)
  have he (r : ℚ) : MeasureAlgebra.ofSet μ (s r).1 (s r).2 = f.cut r :=
    MeasureAlgebra.ofSet_representative μ (f.cut r)
  have hcover : MeasureAlgebra.ofSet μ (⋃ r, (s r).1)
      (MeasurableSet.iUnion fun r => (s r).2) =
      MeasureAlgebra.ofSet μ univ MeasurableSet.univ := by
    apply (MeasureAlgebra.isLUB_ofSet_iUnion μ (fun r => (s r).1) (fun r => (s r).2)).unique
    simpa only [he] using f.exhaustive
  have hempty : MeasureAlgebra.ofSet μ (⋂ r, (s r).1)
      (MeasurableSet.iInter fun r => (s r).2) =
      MeasureAlgebra.ofSet μ ∅ MeasurableSet.empty := by
    apply (MeasureAlgebra.isGLB_ofSet_iInter μ (fun r => (s r).1) (fun r => (s r).2)).unique
    simpa only [he] using f.finite
  have hn : ∀ᵐ ω ∂μ, ∃ r, ω ∈ (s r).1 :=
    ((MeasureAlgebra.ofSet_eq_iff μ _ _).mp hcover).mono
      fun _ h => mem_iUnion.mp ((Iff.of_eq h).mpr trivial)
  have hp : ∀ᵐ ω ∂μ, ∃ r, ω ∉ (s r).1 := by
    filter_upwards [(MeasureAlgebra.ofSet_eq_iff μ _ _).mp hempty] with ω hω
    classical
    have hnot : ¬ ∀ r, ω ∈ (s r).1 := fun h => (Iff.of_eq hω).mp (mem_iInter.mpr h)
    exact not_forall.mp hnot
  have hd : ∀ (r t : ℚ), ∀ᵐ ω ∂μ, r < t → ω ∈ (s t).1 → ω ∈ (s r).1 := by
    intro r t
    by_cases hrt : r < t
    · have hle : MeasureAlgebra.ofSet μ (s t).1 (s t).2 ≤
          MeasureAlgebra.ofSet μ (s r).1 (s r).2 := by
        simpa only [he] using f.antitone_cut hrt.le
      exact ((MeasureAlgebra.ofSet_le_iff μ _ _).mp hle).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => False.elim (hrt h)
  have hr : ∀ r : ℚ, ∀ᵐ ω ∂μ, ω ∈ (s r).1 → ∃ t, r < t ∧ ω ∈ (s t).1 := by
    intro r
    have hrounded : MeasureAlgebra.ofSet μ (⋃ t : {t : ℚ // r < t}, (s t.1).1)
        (MeasurableSet.iUnion fun t => (s t.1).2) = MeasureAlgebra.ofSet μ (s r).1 (s r).2 := by
      apply (MeasureAlgebra.isLUB_ofSet_iUnion μ (fun t : {t : ℚ // r < t} => (s t.1).1)
        (fun t => (s t.1).2)).unique
      simpa only [he] using f.rounded r
    exact ((MeasureAlgebra.ofSet_eq_iff μ _ _).mp hrounded).mono fun ω h hω => by
      obtain ⟨t, ht⟩ := mem_iUnion.mp ((Iff.of_eq h).mpr hω)
      exact ⟨t.1, t.2, ht⟩
  filter_upwards [hn, hp, ae_all_iff.mpr (fun r => ae_all_iff.mpr (hd r)),
    ae_all_iff.mpr hr] with ω hn hp hd hr
  exact ⟨hn, hp, hd, hr⟩

/-- Every intrinsic scalar over an actual represented event order has
a genuine measurable finite-real representative. This is SURJECTIVITY,
not merely determination of scalars already known to be represented. -/
theorem scalarToIntrinsic_surjective : Function.Surjective (scalarToIntrinsic μ) := by
  intro f
  obtain ⟨F, hF⟩ := exists_scalar_of_ae_rationalCutSystem
    (fun r => (MeasureAlgebra.representative μ (f.cut r)).1)
    (fun r => (MeasureAlgebra.representative μ (f.cut r)).2)
    (intrinsicCuts_ae_cutSystem μ f)
  refine ⟨F, IntrinsicRationalScalar.ext fun r => ?_⟩
  exact (hF r).trans (MeasureAlgebra.ofSet_representative μ (f.cut r))

theorem scalarToIntrinsic_injective : Function.Injective (scalarToIntrinsic μ) := by
  intro F G h
  exact scalar_eq_of_rat_upper_events_eq F G (fun r => congrArg (fun f => f.cut r) h)

/-- The represented scalar order is EXACTLY the intrinsic rational-cut
order, on arbitrary measures and without integrability restrictions. -/
theorem scalarToIntrinsic_le_iff (F G : Ω →ₘ[μ] ℝ) :
    scalarToIntrinsic μ F ≤ scalarToIntrinsic μ G ↔ F ≤ G := by
  constructor
  · intro h
    have hcuts : ∀ r : ℚ, ∀ᵐ ω ∂μ, (r : ℝ) < F ω → (r : ℝ) < G ω :=
      fun r => (MeasureAlgebra.ofSet_le_iff μ (F.measurable measurableSet_Ioi)
        (G.measurable measurableSet_Ioi)).mp (h r)
    apply AEEqFun.coeFn_le.mp
    filter_upwards [ae_all_iff.mpr hcuts] with ω hω
    by_contra hle
    obtain ⟨r, hGr, hrF⟩ := exists_rat_btwn (lt_of_not_ge hle)
    exact (not_lt_of_gt hGr) (hω r hrF)
  · intro h r
    apply (MeasureAlgebra.ofSet_le_iff μ (F.measurable measurableSet_Ioi)
      (G.measurable measurableSet_Ioi)).mpr
    exact (AEEqFun.coeFn_le.mpr h).mono fun _ hFG hr => hr.trans_le hFG

/-- A constructed order identification of ALL intrinsic scalars with
measurable real classes, including unbounded/nonintegrable scalars. -/
def representedIntrinsicScalarOrderIso : (Ω →ₘ[μ] ℝ) ≃o RepresentedRationalScalar μ where
  toEquiv := Equiv.ofBijective (scalarToIntrinsic μ)
    ⟨scalarToIntrinsic_injective μ, scalarToIntrinsic_surjective μ⟩
  map_rel_iff' := scalarToIntrinsic_le_iff μ _ _

/-- A GIVEN event representation induces an onto scalar representation.
The only supplied isomorphism concerns EVENTS; the scalar isomorphism
and measurable representatives are constructed by the cut theorem. -/
def intrinsicScalarRepresentation {C : Type*} [PartialOrder C] {zero one : C}
    (e : C ≃o MeasureAlgebra μ)
    (hzero : e zero = MeasureAlgebra.ofSet μ ∅ MeasurableSet.empty)
    (hone : e one = MeasureAlgebra.ofSet μ univ MeasurableSet.univ) :
    IntrinsicRationalScalar C zero one ≃o (Ω →ₘ[μ] ℝ) :=
  (IntrinsicRationalScalar.orderIso e hzero hone).trans
    (representedIntrinsicScalarOrderIso μ).symm

/-- The constructed scalar has EXACTLY the represented intrinsic cuts. -/
theorem intrinsicScalarRepresentation_cut {C : Type*} [PartialOrder C] {zero one : C}
    (e : C ≃o MeasureAlgebra μ)
    (hzero : e zero = MeasureAlgebra.ofSet μ ∅ MeasurableSet.empty)
    (hone : e one = MeasureAlgebra.ofSet μ univ MeasurableSet.univ)
    (f : IntrinsicRationalScalar C zero one) (r : ℚ) :
    e (f.cut r) = MeasureAlgebra.ofSet μ
      ((intrinsicScalarRepresentation μ e hzero hone f : Ω → ℝ) ⁻¹' Ioi (r : ℝ))
      ((intrinsicScalarRepresentation μ e hzero hone f).measurable measurableSet_Ioi) := by
  have h := (representedIntrinsicScalarOrderIso μ).apply_symm_apply
    (IntrinsicRationalScalar.orderIso e hzero hone f)
  exact (congrArg (fun g => g.cut r) h).symm

end
end ConditionalKernelsNondividing
