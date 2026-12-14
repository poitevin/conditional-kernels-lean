import NakanoFoundations.PrincipalIdeal
import NakanoLattices.MeasureAlgebras.BooleanScalarIntegral

/-! Weighting the original relative Boolean algebra by a positive cut scalar. -/

namespace NakanoLattices

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

set_option autoImplicit false

variable {C : Type*} [BooleanAlgebra C]
  (cSup : (ℕ → C) → C) (hcSup : ∀ f, IsLUB (range f) (cSup f))
  (m : BooleanSigmaMeasureData C cSup)

local notation "S" => IntrinsicRationalScalar C ⊥ ⊤

private theorem isLUB_inf_range {ι : Type*} {u : ι → C} {s : C}
    (h : IsLUB (range u) s) (e : C) : IsLUB (range fun i => e ⊓ u i) (e ⊓ s) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact inf_le_inf_left e (h.1 (mem_range_self i))
  · intro b hb
    rw [inf_comm]
    apply (isCompl_compl : IsCompl e eᶜ).le_sup_right_iff_inf_left_le.mp
    apply h.2
    rintro _ ⟨i, rfl⟩
    apply (isCompl_compl : IsCompl e eᶜ).le_sup_right_iff_inf_left_le.mpr
    rw [inf_comm]
    exact hb (mem_range_self i)

/-- The positive part of a cut scalar on an event, extended by zero
outside the event. -/
def booleanScalarPositivePartOn (e : C) (f : S) : S where
  cut q := if q < 0 then ⊤ else e ⊓ f.cut q
  antitone_cut := by
    intro q v h
    by_cases hq : q < 0
    · simp [hq]
    · simp [hq, not_lt.mpr ((not_lt.mp hq).trans h), inf_le_inf_left _ (f.antitone_cut h)]
  rounded q := by
    by_cases hq : q < 0
    · obtain ⟨v, hqv, hv⟩ := exists_between hq
      simp only [if_pos hq]
      exact ⟨fun _ _ => le_top, fun b hb => by
        simpa only [if_pos hv] using hb (mem_range_self (⟨v, hqv⟩ : {v : ℚ // q < v}))⟩
    · have hv (v : {v : ℚ // q < v}) : ¬v.1 < 0 := not_lt.mpr ((not_lt.mp hq).trans v.2.le)
      simpa only [if_neg hq, if_neg (hv _)] using isLUB_inf_range (f.rounded q) e
  exhaustive := ⟨fun _ _ => le_top, fun _ hb => by simpa using hb (mem_range_self (-1 : ℚ))⟩
  finite := ⟨fun _ _ => bot_le, fun b hb => by
    apply f.finite.2
    rintro _ ⟨q, rfl⟩
    let v := max q 0
    have hv : ¬v < 0 := not_lt.mpr (le_max_right _ _)
    exact ((by simpa only [if_neg hv] using hb (mem_range_self v) : b ≤ e ⊓ f.cut v).trans
      inf_le_right).trans (f.antitone_cut (le_max_left _ _))⟩

theorem booleanScalarPositivePartOn_coordinate {Z : Type*} [MeasurableSpace Z]
    (β : SigmaBooleanEvaluation Z C cSup) {A : Set Z} (hA : MeasurableSet A)
    (f : Z → ℝ) (hf : Measurable f) (hpos : ∀ z, 0 ≤ f z) :
    booleanScalarPositivePartOn (β.value A hA) (coordinateScalar β hcSup f hf).toRational =
      (coordinateScalar β hcSup (A.indicator f) (hf.indicator hA)).toRational := by
  apply IntrinsicRationalScalar.ext
  intro q
  change (if q < 0 then ⊤ else β.value A hA ⊓ β.value (f ⁻¹' Ioi (q : ℝ)) (hf measurableSet_Ioi)) =
    β.value (A.indicator f ⁻¹' Ioi (q : ℝ)) ((hf.indicator hA) measurableSet_Ioi)
  by_cases hq : q < 0
  · have hq' : (q : ℝ) < 0 := by exact_mod_cast hq
    have he : A.indicator f ⁻¹' Ioi (q : ℝ) = univ := eq_univ_of_forall fun z => by
      change (q : ℝ) < A.indicator f z
      by_cases hz : z ∈ A
      · rw [indicator_of_mem hz]; exact hq'.trans_le (hpos z)
      · rwa [indicator_of_notMem hz]
    rw [if_pos hq]
    calc
      _ = β.value univ MeasurableSet.univ := β.map_univ.symm
      _ = _ := by congr 1; exact he.symm
  · have hq' : ¬ (q : ℝ) < 0 := by exact_mod_cast hq
    have he : A.indicator f ⁻¹' Ioi (q : ℝ) = A ∩ f ⁻¹' Ioi (q : ℝ) := by
      ext z
      by_cases hz : z ∈ A <;> simp [hz, hq']
    rw [if_neg hq, ← β.map_inter hcSup _ _ hA (hf measurableSet_Ioi)]
    congr 1
    exact he.symm

theorem booleanScalarPositivePartOn_realCut (e : C) (f : S) {t : ℝ} (ht : 0 ≤ t) :
    (booleanScalarReal cSup hcSup (booleanScalarPositivePartOn e f)).cut t =
      e ⊓ (booleanScalarReal cSup hcSup f).cut t := by
  let g := booleanScalarReal cSup hcSup (booleanScalarPositivePartOn e f)
  let w := booleanScalarReal cSup hcSup f
  have he (q : {q : ℚ // t < (q : ℝ)}) : g.cut (q.val : ℝ) = e ⊓ w.cut q.val := by
    have hq : ¬q.val < 0 := not_lt.mpr (by exact_mod_cast ht.trans q.2.le)
    simp [g, w, booleanScalarPositivePartOn, hq]
  have hs := g.rounded t
  rw [show (fun q : {q : ℚ // t < (q : ℝ)} => g.cut (q.val : ℝ)) =
    (fun q : {q : ℚ // t < (q : ℝ)} => e ⊓ w.cut q.val) from funext he] at hs
  exact hs.unique (isLUB_inf_range (w.rounded t) e)

theorem booleanPositiveIntegral_eq_zero_iff_posCut (f : S) :
    booleanPositiveIntegral cSup hcSup m f = 0 ↔ f.cut 0 = ⊥ := by
  let β := booleanScalarEvaluation cSup hcSup f
  have he : (coordinateScalar β hcSup id measurable_id).toRational = f :=
    IntrinsicRationalScalar.ext fun q => booleanScalarEvaluation_cut cSup hcSup f q
  conv_lhs => rw [← he, booleanPositiveIntegral_coordinate]
  rw [lintegral_eq_zero_iff measurable_id.ennreal_ofReal, EventuallyEq, ae_iff]
  have hset : {z : ℝ | ¬ ENNReal.ofReal z = 0} = Ioi (0 : ℝ) := by
    ext z
    simp [ENNReal.ofReal_eq_zero]
  change coordinateDistribution β hcSup m {z : ℝ | ¬ ENNReal.ofReal z = 0} = 0 ↔ _
  rw [hset, coordinateDistribution_apply β hcSup m measurableSet_Ioi, m.mass_eq_zero_iff]
  have h0 : β.value (Ioi (0 : ℝ)) measurableSet_Ioi = f.cut 0 := by
    simpa [β] using booleanScalarEvaluation_cut cSup hcSup f 0
  rw [h0]

/-- Weight an original Boolean event by the positive part of a cut scalar. -/
def booleanWeightedEventMass (f : S) (e : C) : ℝ≥0∞ :=
  booleanPositiveIntegral cSup hcSup m (booleanScalarPositivePartOn e f)

theorem booleanWeightedEventMass_eq_zero_iff (f : S) (e : C) :
    booleanWeightedEventMass cSup hcSup m f e = 0 ↔ e ⊓ f.cut 0 = ⊥ := by
  rw [booleanWeightedEventMass, booleanPositiveIntegral_eq_zero_iff_posCut]
  rfl

theorem booleanWeightedEventMass_eq_lintegral (f : S) (e : C) :
    booleanWeightedEventMass cSup hcSup m f e =
      ∫⁻ t in Ioi (0 : ℝ), m.mass (e ⊓ (booleanScalarReal cSup hcSup f).cut t) := by
  unfold booleanWeightedEventMass booleanPositiveIntegral intrinsicPositiveIntegral
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [booleanScalarPositivePartOn_realCut cSup hcSup e f (show 0 < t from ht).le]

theorem booleanWeightedEventMass_disjointSup (f : S) (u : ℕ → C)
    (hdis : Pairwise fun i j => Disjoint (u i) (u j)) :
    booleanWeightedEventMass cSup hcSup m f (cSup u) =
      ∑' i, booleanWeightedEventMass cSup hcSup m f (u i) := by
  have hsum (t : ℝ) :
      m.mass (cSup u ⊓ (booleanScalarReal cSup hcSup f).cut t) =
        ∑' i, m.mass (u i ⊓ (booleanScalarReal cSup hcSup f).cut t) := by
    let b := (booleanScalarReal cSup hcSup f).cut t
    have h := (hcSup (fun i => b ⊓ u i)).unique (isLUB_inf_range (hcSup u) b)
    change m.mass (cSup u ⊓ b) = ∑' i, m.mass (u i ⊓ b)
    rw [inf_comm (cSup u), ← h, m.mass_disjointSup (fun i => b ⊓ u i)]
    · simp only [inf_comm b]
    · exact fun i j hij => (hdis hij).mono inf_le_right inf_le_right
  simp_rw [booleanWeightedEventMass_eq_lintegral, hsum]
  apply lintegral_tsum
  intro i
  apply Measurable.aemeasurable
  apply Antitone.measurable
  intro a b hab
  exact booleanMeasureMass_mono cSup hcSup m
    (inf_le_inf_left _ ((booleanScalarReal cSup hcSup f).antitone_cut hab))

/-- The weighted mass on the whole positive support is the original
positive integral. -/
theorem booleanWeightedEventMass_posCut (f : S) :
    booleanWeightedEventMass cSup hcSup m f (f.cut 0) = booleanPositiveIntegral cSup hcSup m f := by
  rw [booleanWeightedEventMass_eq_lintegral]
  unfold booleanPositiveIntegral intrinsicPositiveIntegral
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hle := (booleanScalarReal cSup hcSup f).antitone_cut (show 0 ≤ t from ht.le)
  have h0 : (booleanScalarReal cSup hcSup f).cut 0 = f.cut 0 :=
    by simpa using booleanScalarReal_rat cSup hcSup f 0
  rw [h0] at hle
  rw [inf_eq_right.mpr hle]

/-- Weight an original relative algebra below the positive support. -/
def booleanWeightedMeasureDataOn (f : S) {e : C} (he : e ≤ f.cut 0) :
    letI := principalIdealBooleanAlgebra e
    BooleanSigmaMeasureData (Iic e) (principalIdealCountableSup cSup hcSup e) := by
  letI := principalIdealBooleanAlgebra e
  exact {
    mass := fun b => booleanWeightedEventMass cSup hcSup m f b.1
    mass_eq_zero_iff := fun b => by
      rw [booleanWeightedEventMass_eq_zero_iff, inf_eq_left.mpr (b.2.trans he)]
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    mass_disjointSup := fun u hu => by
      apply booleanWeightedEventMass_disjointSup
      intro i j hij
      exact disjoint_iff.mpr (congrArg Subtype.val (disjoint_iff.mp (hu hij))) }

/-- The positive support, with the weighted mass and its original countable joins. -/
def booleanWeightedMeasureData (f : S) :
    letI := principalIdealBooleanAlgebra (f.cut 0)
    BooleanSigmaMeasureData (Iic (f.cut 0)) (principalIdealCountableSup cSup hcSup (f.cut 0)) :=
  booleanWeightedMeasureDataOn cSup hcSup m f le_rfl

end
end NakanoLattices
