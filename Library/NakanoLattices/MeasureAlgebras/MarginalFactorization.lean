import NakanoLattices.MeasureAlgebras.CoordinateModel
import ConditionalKernelsNondividing.SigmaBooleanSubalgebras
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-! The first-coordinate subalgebra and factorization through its marginal. -/

namespace NakanoLattices

open ConditionalKernelsNondividing Filter MeasureTheory Set

noncomputable section

variable {Z₁ Z₂ : Type*} [MeasurableSpace Z₁] [MeasurableSpace Z₂]
  (ρ : Measure (Z₁ × Z₂))

/-- The first marginal of the given measure on the product. -/
abbrev firstMarginal : Measure Z₁ := Measure.map Prod.fst ρ

variable [SigmaFinite ρ]

local instance : CompleteBooleanAlgebra (MeasureAlgebra ρ) := coordinateModelBooleanAlgebra ρ

/-- The first coordinate takes a measurable set to the class of its cylinder. -/
def firstCoordinate : SigmaBooleanEvaluation Z₁ (MeasureAlgebra ρ) (coordinateModelCountableSup ρ) :=
  (canonicalCoordinate ρ).comap Prod.fst measurable_fst

@[simp] theorem firstCoordinate_value (s : Set Z₁) (hs : MeasurableSet s) :
    (firstCoordinate ρ).value s hs = MeasureAlgebra.ofSet ρ (Prod.fst ⁻¹' s) (measurable_fst hs) :=
  rfl

theorem firstCoordinate_distribution :
    coordinateDistribution (firstCoordinate ρ) (coordinateModelCountableSup_isLUB ρ)
      (coordinateModelMeasureData ρ) = firstMarginal ρ := by
  ext s hs
  rw [coordinateDistribution_apply _ _ _ hs, firstCoordinate_value, Measure.map_apply measurable_fst hs]
  exact MeasureAlgebra.mass_ofSet ρ _ (measurable_fst hs)

local notation "β" => firstCoordinate ρ
local notation "hc" => coordinateModelCountableSup_isLUB ρ

/-- The Boolean subalgebra of the original quotient consisting of first-coordinate events. -/
def firstCoordinateSubalgebra : BooleanSubalgebra (MeasureAlgebra ρ) where
  carrier := range (fun s : {s : Set Z₁ // MeasurableSet s} => (β).value s.1 s.2)
  supClosed' := by
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
    exact ⟨⟨s.1 ∪ t.1, s.2.union t.2⟩, (β).map_union hc s.1 t.1 s.2 t.2⟩
  infClosed' := by
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
    exact ⟨⟨s.1 ∩ t.1, s.2.inter t.2⟩, (β).map_inter hc s.1 t.1 s.2 t.2⟩
  compl_mem' := by
    rintro _ ⟨s, rfl⟩
    exact ⟨⟨s.1ᶜ, s.2.compl⟩, (β).map_compl s.1 s.2⟩
  bot_mem' := ⟨⟨∅, MeasurableSet.empty⟩, (β).map_empty⟩

theorem mem_firstCoordinateSubalgebra_iff (a : MeasureAlgebra ρ) :
    a ∈ firstCoordinateSubalgebra ρ ↔
      ∃ s : Set Z₁, ∃ hs : MeasurableSet s, (β).value s hs = a :=
  ⟨fun ⟨s, hs⟩ => ⟨s.1, s.2, hs⟩, fun ⟨s, hs, ha⟩ => ⟨⟨s, hs⟩, ha⟩⟩

theorem firstCoordinateSubalgebra_countableSupClosed :
    IsCountableSupClosed (coordinateModelCountableSup ρ) (firstCoordinateSubalgebra ρ) := by
  classical
  intro a ha
  choose s hs h using fun n => (mem_firstCoordinateSubalgebra_iff ρ (a n)).mp (ha n)
  apply (mem_firstCoordinateSubalgebra_iff ρ _).mpr
  refine ⟨⋃ n, s n, MeasurableSet.iUnion hs, ?_⟩
  rw [(β).map_iUnion s hs, show (fun n => (β).value (s n) (hs n)) = a from funext h]

private def firstMarginalEvent (a : MeasureAlgebra (firstMarginal ρ)) : firstCoordinateSubalgebra ρ :=
  let s := MeasureAlgebra.representative (firstMarginal ρ) a
  ⟨(β).value s.1 s.2, (mem_firstCoordinateSubalgebra_iff ρ _).mpr ⟨s.1, s.2, rfl⟩⟩

private theorem firstMarginalEvent_ofSet (s : Set Z₁) (hs : MeasurableSet s) :
    (firstMarginalEvent ρ (MeasureAlgebra.ofSet (firstMarginal ρ) s hs)).1 = (β).value s hs := by
  let a := MeasureAlgebra.ofSet (firstMarginal ρ) s hs
  let t := MeasureAlgebra.representative (firstMarginal ρ) a
  have hπ : MeasurePreserving (Prod.fst : Z₁ × Z₂ → Z₁) ρ (firstMarginal ρ) :=
    ⟨measurable_fst, rfl⟩
  apply (MeasureAlgebra.ofSet_eq_iff ρ (measurable_fst t.2) (measurable_fst hs)).mpr
  exact hπ.quasiMeasurePreserving.preimage_ae_eq
    ((MeasureAlgebra.ofSet_eq_iff (firstMarginal ρ) t.2 hs).mp
      (MeasureAlgebra.ofSet_representative (firstMarginal ρ) a))

/-- Pullback along the first projection identifies the marginal measure algebra
with the first-coordinate subalgebra, in its inherited order. -/
def firstMarginalOrderIso : MeasureAlgebra (firstMarginal ρ) ≃o firstCoordinateSubalgebra ρ := by
  let j := OrderEmbedding.ofMapLEIff (firstMarginalEvent ρ) (by
    intro a b
    let s := MeasureAlgebra.representative (firstMarginal ρ) a
    let t := MeasureAlgebra.representative (firstMarginal ρ) b
    have hmeas : MeasurableSet {x : Z₁ | x ∈ s.1 → x ∈ t.1} := by
      convert s.2.compl.union t.2 using 1
      ext x
      simp only [mem_setOf_eq, mem_union, mem_compl_iff, imp_iff_not_or]
    change MeasureAlgebra.ofSet ρ (Prod.fst ⁻¹' s.1) (measurable_fst s.2) ≤
      MeasureAlgebra.ofSet ρ (Prod.fst ⁻¹' t.1) (measurable_fst t.2) ↔ a ≤ b
    calc
      _ ↔ ∀ᵐ x ∂ρ, Prod.fst x ∈ s.1 → Prod.fst x ∈ t.1 :=
        MeasureAlgebra.ofSet_le_iff ρ _ _
      _ ↔ ∀ᵐ x ∂firstMarginal ρ, x ∈ s.1 → x ∈ t.1 :=
        (ae_map_iff measurable_fst.aemeasurable hmeas).symm
      _ ↔ a ≤ b := by
        rw [← (MeasureAlgebra.ofSet_representative (firstMarginal ρ) a),
          ← (MeasureAlgebra.ofSet_representative (firstMarginal ρ) b)]
        exact (MeasureAlgebra.ofSet_le_iff (firstMarginal ρ) s.2 t.2).symm)
  exact RelIso.ofSurjective j (by
    intro a
    obtain ⟨s, hs, he⟩ := (mem_firstCoordinateSubalgebra_iff ρ a.1).mp a.2
    exact ⟨MeasureAlgebra.ofSet (firstMarginal ρ) s hs,
      Subtype.ext ((firstMarginalEvent_ofSet ρ s hs).trans he)⟩)

@[simp] theorem firstMarginalOrderIso_ofSet (s : Set Z₁) (hs : MeasurableSet s) :
    ((firstMarginalOrderIso ρ) (MeasureAlgebra.ofSet (firstMarginal ρ) s hs)).1 =
      (β).value s hs :=
  firstMarginalEvent_ofSet ρ s hs

/-- The isomorphism uses the original event masses on both algebras. -/
theorem firstMarginalOrderIso_mass (a : MeasureAlgebra (firstMarginal ρ)) :
    MeasureAlgebra.mass ρ ((firstMarginalOrderIso ρ) a).1 = MeasureAlgebra.mass (firstMarginal ρ) a := by
  let s := MeasureAlgebra.representative (firstMarginal ρ) a
  rw [← MeasureAlgebra.ofSet_representative (firstMarginal ρ) a,
    firstMarginalOrderIso_ofSet, firstCoordinate_value, MeasureAlgebra.mass_ofSet,
    MeasureAlgebra.mass_ofSet, Measure.map_apply measurable_fst s.2]

/-- Evaluation of a measurable first-coordinate function in the original product algebra. -/
abbrev firstCoordinateScalar (h : Z₁ → ℝ) (hh : Measurable h) :
    IntrinsicRealScalar (MeasureAlgebra ρ) ⊥ ⊤ :=
  coordinateScalar (β) hc h hh

theorem firstCoordinateScalar_cut_mem (h : Z₁ → ℝ) (hh : Measurable h) (t : ℝ) :
    (firstCoordinateScalar ρ h hh).cut t ∈ firstCoordinateSubalgebra ρ :=
  (mem_firstCoordinateSubalgebra_iff ρ _).mpr ⟨h ⁻¹' Ioi t, hh measurableSet_Ioi, rfl⟩

/-- A scalar whose rational cuts are first-coordinate events has a measurable
factor on the first coordinate. -/
theorem exists_firstCoordinateScalar_toRational_eq
    (f : IntrinsicRationalScalar (MeasureAlgebra ρ) ⊥ ⊤)
    (hf : ∀ q : ℚ, f.cut q ∈ firstCoordinateSubalgebra ρ) :
    ∃ h : Z₁ → ℝ, ∃ hh : Measurable h, (firstCoordinateScalar ρ h hh).toRational = f :=
  exists_coordinateScalar_of_liftable_rationalCuts (β) hc f
    (fun q => (mem_firstCoordinateSubalgebra_iff ρ (f.cut q)).mp (hf q))

theorem exists_firstCoordinateScalar_eq (f : IntrinsicRealScalar (MeasureAlgebra ρ) ⊥ ⊤)
    (hf : ∀ q : ℚ, f.cut (q : ℝ) ∈ firstCoordinateSubalgebra ρ) :
    ∃ h : Z₁ → ℝ, ∃ hh : Measurable h, firstCoordinateScalar ρ h hh = f := by
  obtain ⟨h, hh, heq⟩ := exists_firstCoordinateScalar_toRational_eq ρ f.toRational hf
  exact ⟨h, hh, IntrinsicRealScalar.toRational_injective heq⟩

variable [SigmaFinite (firstMarginal ρ)]

local instance : CompleteBooleanAlgebra (MeasureAlgebra (firstMarginal ρ)) :=
  coordinateModelBooleanAlgebra (firstMarginal ρ)

local notation "J" => firstMarginalOrderIso ρ

private theorem firstCoordinateScalar_cut_eq_marginal (h : Z₁ → ℝ) (hh : Measurable h) (t : ℝ) :
    ((J) ((coordinateModelScalar (firstMarginal ρ) h hh).cut t)).1 =
      (firstCoordinateScalar ρ h hh).cut t :=
  firstMarginalOrderIso_ofSet ρ _ (hh measurableSet_Ioi)

/-- Two factors on the first coordinate give the same scalar precisely when they
agree almost everywhere for the marginal measure. -/
theorem firstCoordinateScalar_eq_iff_ae {h g : Z₁ → ℝ} (hh : Measurable h) (hg : Measurable g) :
    firstCoordinateScalar ρ h hh = firstCoordinateScalar ρ g hg ↔ h =ᵐ[firstMarginal ρ] g := by
  rw [← coordinateModelScalar_eq_iff_ae (firstMarginal ρ) hh hg]
  constructor
  · intro heq
    apply IntrinsicRealScalar.ext_rat
    intro q
    apply (J).injective
    apply Subtype.ext
    rw [firstCoordinateScalar_cut_eq_marginal, firstCoordinateScalar_cut_eq_marginal, heq]
  · intro heq
    apply IntrinsicRealScalar.ext_rat
    intro q
    rw [← firstCoordinateScalar_cut_eq_marginal, ← firstCoordinateScalar_cut_eq_marginal, heq]

theorem firstCoordinateScalar_toRational_eq_iff_ae {h g : Z₁ → ℝ}
    (hh : Measurable h) (hg : Measurable g) :
    (firstCoordinateScalar ρ h hh).toRational = (firstCoordinateScalar ρ g hg).toRational ↔
      h =ᵐ[firstMarginal ρ] g :=
  IntrinsicRealScalar.toRational_injective.eq_iff.trans (firstCoordinateScalar_eq_iff_ae ρ hh hg)

end
end NakanoLattices
