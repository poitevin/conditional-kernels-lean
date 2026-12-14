import NakanoLattices.MeasureAlgebras.BooleanDensityIntegral

/-! Borel coordinate distributions on original Boolean events. -/

namespace NakanoLattices

open MeasureTheory Set
open scoped ENNReal

noncomputable section

section CountableJoins

variable {C Z : Type*} [BooleanAlgebra C] [MeasurableSpace Z]
  {cSup : (ℕ → C) → C} (hcSup : ∀ f, IsLUB (range f) (cSup f))

include hcSup in
private theorem countableSup_inf_right (a : C) (f : ℕ → C) :
    cSup (fun n => f n ⊓ a) = cSup f ⊓ a := by
  apply (hcSup _).unique
  constructor
  · rintro _ ⟨n, rfl⟩
    exact inf_le_inf_right a ((hcSup f).1 (mem_range_self n))
  · intro b hb
    apply (isCompl_compl : IsCompl a aᶜ).le_sup_right_iff_inf_left_le.mp
    apply (hcSup f).2
    rintro _ ⟨n, rfl⟩
    exact (isCompl_compl : IsCompl a aᶜ).le_sup_right_iff_inf_left_le.mpr
      (hb (mem_range_self n))

variable (β : SigmaBooleanEvaluation Z C cSup) (m : BooleanSigmaMeasureData C cSup)

/-- Restrict a Boolean coordinate to a measurable subtype of Boolean value one. -/
def coordinateOnFullSubtype {D : Set Z} (hD : MeasurableSet D)
    (hfull : β.value D hD = ⊤) : SigmaBooleanEvaluation D C cSup where
  value s hs := β.value (Subtype.val '' s)
    ((MeasurableEmbedding.subtype_coe hD).measurableSet_image' hs)
  map_empty := by simpa only [image_empty] using β.map_empty
  map_compl s hs := by
    have hImage : Subtype.val '' sᶜ = D ∩ (Subtype.val '' s)ᶜ := by
      rw [image_compl_eq_range_diff_image Subtype.val_injective, Subtype.range_coe, diff_eq]
    have hs' := (MeasurableEmbedding.subtype_coe hD).measurableSet_image' hs
    change β.value (Subtype.val '' sᶜ) _ = (β.value (Subtype.val '' s) _)ᶜ
    calc
      _ = β.value (D ∩ (Subtype.val '' s)ᶜ) (hD.inter hs'.compl) := by
        congr 1
      _ = _ := by rw [β.map_inter hcSup _ _ hD hs'.compl, hfull, top_inf_eq, β.map_compl]
  map_iUnion s hs := by
    have hs' (i : ℕ) := (MeasurableEmbedding.subtype_coe hD).measurableSet_image' (hs i)
    calc
      _ = β.value (⋃ i, Subtype.val '' s i) (MeasurableSet.iUnion hs') := by
        congr 1
        exact image_iUnion
      _ = _ := β.map_iUnion _ hs'

include hcSup in
/-- Intersect each Borel value with the original event before taking its
mass. Only the specified countable joins are needed. -/
def sigmaCoordinateEventDistribution (a : C) : Measure Z :=
  Measure.ofMeasurable (fun s hs => m.mass (β.value s hs ⊓ a))
    (by
      change m.mass (β.value ∅ MeasurableSet.empty ⊓ a) = 0
      rw [β.map_empty, bot_inf_eq, (m.mass_eq_zero_iff _).mpr rfl])
    (by
      intro s hs hd
      change m.mass (β.value (⋃ i, s i) (MeasurableSet.iUnion hs) ⊓ a) =
        ∑' i, m.mass (β.value (s i) (hs i) ⊓ a)
      rw [β.map_iUnion s hs, ← countableSup_inf_right hcSup]
      apply m.mass_disjointSup
      intro i j hij
      apply Disjoint.mono inf_le_left inf_le_left
      apply disjoint_iff.mpr
      rw [← β.map_inter hcSup _ _ (hs i) (hs j)]
      calc
        β.value (s i ∩ s j) ((hs i).inter (hs j)) = β.value ∅ MeasurableSet.empty := by
          congr 1
          exact Set.disjoint_iff_inter_eq_empty.mp (hd hij)
        _ = ⊥ := β.map_empty)

theorem sigmaCoordinateEventDistribution_apply (a : C) {s : Set Z} (hs : MeasurableSet s) :
    sigmaCoordinateEventDistribution hcSup β m a s = m.mass (a ⊓ β.value s hs) := by
  rw [sigmaCoordinateEventDistribution, Measure.ofMeasurable_apply s hs, inf_comm]

@[simp]
theorem sigmaCoordinateEventDistribution_univ (a : C) :
    sigmaCoordinateEventDistribution hcSup β m a univ = m.mass a := by
  rw [sigmaCoordinateEventDistribution_apply hcSup β m a MeasurableSet.univ,
    β.map_univ, inf_top_eq]

@[simp]
theorem sigmaCoordinateEventDistribution_top :
    sigmaCoordinateEventDistribution hcSup β m ⊤ = coordinateDistribution β hcSup m := by
  ext s hs
  rw [sigmaCoordinateEventDistribution_apply hcSup β m ⊤ hs,
    coordinateDistribution_apply β hcSup m hs, top_inf_eq]

theorem isFiniteMeasure_sigmaCoordinateEventDistribution (h : m.mass ⊤ ≠ ∞) (a : C) :
    IsFiniteMeasure (sigmaCoordinateEventDistribution hcSup β m a) :=
  ⟨by
    rw [sigmaCoordinateEventDistribution_univ]
    exact (booleanMeasureMass_mono cSup hcSup m le_top).trans_lt (lt_top_iff_ne_top.mpr h)⟩

end CountableJoins

variable {C Z : Type*} [CompleteBooleanAlgebra C] [MeasurableSpace Z]

local notation "joinSeq" => fun a : ℕ → C => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "MData" => BooleanSigmaMeasureData C joinSeq

/-- The event distribution for an algebra equipped with arbitrary joins. -/
def coordinateEventDistribution (β : SigmaBooleanEvaluation Z C joinSeq) (m : MData) (a : C) :
    Measure Z :=
  sigmaCoordinateEventDistribution joinLUB β m a

variable (β : SigmaBooleanEvaluation Z C (fun a => ⨆ n : ℕ, a n))
  (m : BooleanSigmaMeasureData C (fun a => ⨆ n : ℕ, a n))

theorem coordinateEventDistribution_apply (a : C) {s : Set Z} (hs : MeasurableSet s) :
    coordinateEventDistribution β m a s = m.mass (a ⊓ β.value s hs) :=
  sigmaCoordinateEventDistribution_apply joinLUB β m a hs

@[simp]
theorem coordinateEventDistribution_univ (a : C) :
    coordinateEventDistribution β m a univ = m.mass a := by
  rw [coordinateEventDistribution_apply β m a MeasurableSet.univ, β.map_univ, inf_top_eq]

theorem isFiniteMeasure_coordinateEventDistribution (h : m.mass ⊤ ≠ ∞) (a : C) :
    IsFiniteMeasure (coordinateEventDistribution β m a) :=
  ⟨by rw [coordinateEventDistribution_univ]; exact lt_top_iff_ne_top.mpr (booleanMass_ne_top m h a)⟩

/-- A Boolean event below a Borel value is concentrated on that Borel set. -/
theorem ae_mem_coordinateEventDistribution {a : C} {s : Set Z} (hs : MeasurableSet s)
    (ha : a ≤ β.value s hs) :
    ∀ᵐ x ∂coordinateEventDistribution β m a, x ∈ s := by
  rw [ae_iff]
  change coordinateEventDistribution β m a sᶜ = 0
  rw [coordinateEventDistribution_apply β m a hs.compl, β.map_compl s hs,
    (le_compl_iff_disjoint_right.mp (show a ≤ (β.value s hs)ᶜᶜ by rwa [compl_compl])).eq_bot,
    (m.mass_eq_zero_iff _).mpr rfl]

/-- Finite Boolean decompositions give the corresponding sums of coordinate
distributions, since intersections preserve the joins and disjointness. -/
theorem coordinateEventDistribution_finset_sup {ι : Type*} (a : ι → C)
    (hd : Pairwise fun i j => Disjoint (a i) (a j)) (s : Finset ι) :
    coordinateEventDistribution β m (s.sup a) = ∑ i ∈ s, coordinateEventDistribution β m (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext t ht
    simp [coordinateEventDistribution_apply β m _ ht, (m.mass_eq_zero_iff _).mpr rfl]
  | @insert i s hi ih =>
    have hd' : Disjoint (a i) (s.sup a) :=
      Finset.disjoint_sup_right.mpr fun j hj => hd (fun hij => hi (hij ▸ hj))
    rw [Finset.sup_insert, Finset.sum_insert hi, ← ih]
    ext t ht
    simp only [coordinateEventDistribution_apply β m _ ht, Measure.add_apply, inf_sup_right]
    exact booleanMeasureMass_sup_of_disjoint joinSeq joinLUB m (hd'.mono inf_le_left inf_le_left)

theorem coordinateEventDistribution_iSup {ι : Type*} [Fintype ι] (a : ι → C)
    (hd : Pairwise fun i j => Disjoint (a i) (a j)) :
    coordinateEventDistribution β m (⨆ i, a i) = ∑ i, coordinateEventDistribution β m (a i) := by
  simpa only [Finset.sup_univ_eq_iSup] using
    coordinateEventDistribution_finset_sup β m a hd Finset.univ

/-- Integrating a positive-part Borel evaluation on an original event agrees
with integrating the Borel function against that event's distribution. -/
theorem booleanPositiveIntegral_on_coordinate (a : C) (f : Z → ℝ) (hf : Measurable f) :
    booleanPositiveIntegral joinSeq joinLUB m
      (booleanPositivePartOn a (coordinateScalar β joinLUB f hf).toRational) =
        ∫⁻ x, ENNReal.ofReal (f x) ∂coordinateEventDistribution β m a := by
  rw [lintegral_ofReal_eq_distribution _ f hf]
  unfold booleanPositiveIntegral intrinsicPositiveIntegral
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [booleanPositivePartOn_realCut _ _ (show 0 < t from ht).le,
    booleanScalarReal_coordinate, coordinateScalar_cut]
  exact (coordinateEventDistribution_apply β m a (hf (measurableSet_Ioi (a := t)))).symm

/-- A scalar inequality is an almost-everywhere inequality for every
event distribution of the joint coordinate. -/
theorem coordinateEventDistribution_ae_le (a : C) {f g : Z → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (h : (coordinateScalar β joinLUB f hf).toRational ≤
      (coordinateScalar β joinLUB g hg).toRational) :
    f ≤ᵐ[coordinateEventDistribution β m a] g := by
  have hcut := (coordinateScalar_le_iff joinSeq joinLUB β f g hf hg).mp h
  change ∀ᵐ x ∂coordinateEventDistribution β m a, f x ≤ g x
  rw [ae_iff]
  simp only [not_le]
  rw [coordinateEventDistribution_apply β m a (measurableSet_lt hg hf), hcut, inf_bot_eq]
  exact (m.mass_eq_zero_iff ⊥).mpr rfl

/-- Signed integration on an original event, defined by its two
positive-part integrals. -/
def booleanSignedEventIntegral (f : IntrinsicRationalScalar C ⊥ ⊤) (a : C) : ℝ :=
  (booleanWeightedEventMass joinSeq joinLUB m f a).toReal -
    (booleanWeightedEventMass joinSeq joinLUB m (booleanScalarNeg joinSeq joinLUB f) a).toReal

/-- Signed integration on an original event agrees with integration on
the Borel value space. -/
theorem booleanSignedEventIntegral_coordinate (a : C) (f : Z → ℝ) (hf : Measurable f)
    (hI : Integrable f (coordinateEventDistribution β m a)) :
    booleanSignedEventIntegral m (coordinateScalar β joinLUB f hf).toRational a =
      ∫ x, f x ∂coordinateEventDistribution β m a := by
  unfold booleanSignedEventIntegral
  rw [booleanScalarNeg_coordinate joinSeq joinLUB β,
    booleanWeightedEventMass, booleanWeightedEventMass,
    booleanPositiveIntegral_on_coordinate, booleanPositiveIntegral_on_coordinate]
  exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part hI).symm

end
end NakanoLattices
