import NakanoLattices.MetricImaginaries.BinaryProductRange

/-! Proposition 11.9. Cut the original event by the last coordinate.
All mass comparisons are made in the product measure algebra. -/

namespace NakanoLattices.MetricImaginaries.BinaryProduct

open ConditionalKernelsNondividing MeasureTheory Set
open scoped ENNReal

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

variable (K : CompactNakanoRange)

attribute [local instance] productComplete productBoolean productLattice

local notation "β" => canonicalCoordinate (μ K)
local notation "joins" => coordinateModelCountableSup (μ K)
local notation "hj" => coordinateModelCountableSup_isLUB (μ K)
local notation "massData" => coordinateModelMeasureData (μ K)

def uniformEvents : SigmaBooleanEvaluation unitInterval (Events K) joins :=
  (β).comap (uniformCoord K) (uniform_preserving K).measurable

theorem uniform_distribution :
    coordinateDistribution (uniformEvents K) hj massData = volume := by
  ext U hU
  rw [coordinateDistribution_apply _ _ _ hU]
  change MeasureAlgebra.mass (μ K) (MeasureAlgebra.ofSet (μ K) _
    ((uniform_preserving K).measurable hU)) = _
  rw [MeasureAlgebra.mass_ofSet]
  exact (uniform_preserving K).measure_preimage hU.nullMeasurableSet

def cut (t : unitInterval) := (uniformEvents K).value (Iic t) measurableSet_Iic

theorem cut_mono : Monotone (cut K) :=
  fun _ _ h => coordinateValue_mono joins hj (uniformEvents K) measurableSet_Iic
    measurableSet_Iic (Iic_subset_Iic.mpr h)

theorem cut_zero : cut K 0 = ⊥ := by
  apply ((massData).mass_eq_zero_iff _).mp
  rw [cut, ← coordinateDistribution_apply (uniformEvents K) hj massData measurableSet_Iic, uniform_distribution,
    unitInterval.volume_Iic]
  simp

theorem cut_one : cut K 1 = ⊤ := by
  have h : Iic (1 : unitInterval) = univ := eq_univ_of_forall fun x => x.property.2
  simpa only [cut, h] using (uniformEvents K).map_univ

/-- The right endpoint belongs to the strip and the left endpoint does not. -/
theorem strip_mass (s t : unitInterval) :
    (massData).mass (cut K t ⊓ (cut K s)ᶜ) = ENNReal.ofReal ((t : ℝ) - s) := by
  have hs : cut K t ⊓ (cut K s)ᶜ = (uniformEvents K).value (Ioc s t) measurableSet_Ioc := by
    rw [cut, cut, ← (uniformEvents K).map_compl, ← (uniformEvents K).map_inter hj]
    congr 1
    ext x
    simp [and_comm]
  rw [hs, ← coordinateDistribution_apply (uniformEvents K) hj massData measurableSet_Ioc, uniform_distribution,
    unitInterval.volume_Ioc]

def mass (S : Events K) := ((massData).mass S).toReal

theorem finite (S : Events K) : (massData).mass S ≠ ∞ :=
  MeasureAlgebra.mass_ne_top (μ K) S

theorem mass_mono : Monotone (mass K) :=
  fun _ _ h => ENNReal.toReal_mono (finite K _) (booleanMeasureMass_mono joins hj massData h)

theorem partition (S H : Events K) :
    mass K S = mass K (S ⊓ H) + mass K (S ⊓ Hᶜ) := by
  have hd : Disjoint (S ⊓ H) (S ⊓ Hᶜ) := disjoint_compl_right.mono inf_le_right inf_le_right
  rw [mass, mass, mass, ← ENNReal.toReal_add (finite K _) (finite K _),
    ← booleanMeasureMass_sup_of_disjoint joins hj massData hd, sup_inf_inf_compl]

def cumulative (S : Events K) (t : unitInterval) : ℝ := mass K (S ⊓ cut K t)

theorem cumulative_mono (S : Events K) : Monotone (cumulative K S) :=
  fun _ _ h => mass_mono K (inf_le_inf_left _ (cut_mono K h))

theorem increment (S : Events K) {s t : unitInterval} (h : s ≤ t) :
    cumulative K S t - cumulative K S s ≤ (t : ℝ) - s := by
  have hsum := partition K (S ⊓ cut K t) (cut K s)
  rw [inf_assoc, inf_eq_right.mpr (cut_mono K h), inf_assoc] at hsum
  rw [cumulative, cumulative, hsum, add_sub_cancel_left]
  refine (mass_mono K inf_le_right).trans ?_
  rw [mass, strip_mass, ENNReal.toReal_ofReal (sub_nonneg.mpr h)]

theorem lipschitz (S : Events K) : LipschitzWith 1 (cumulative K S) := by
  have hordered (s t : unitInterval) (h : s ≤ t) :
      dist (cumulative K S t) (cumulative K S s) ≤ dist t s := by
    change dist _ _ ≤ dist (t : ℝ) (s : ℝ)
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (cumulative_mono K S h)),
      abs_of_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ t from h))]
    exact increment K S h
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [NNReal.coe_one, one_mul]
  rcases le_total t s with h | h
  · exact hordered t s h
  · rw [dist_comm, dist_comm s t]
    exact hordered s t h

theorem endpoints (S : Events K) :
    cumulative K S 0 = 0 ∧ cumulative K S 1 = mass K S := by
  rw [cumulative, cumulative, cut_zero, cut_one, inf_bot_eq, inf_top_eq, mass,
    ((massData).mass_eq_zero_iff _).mpr rfl, ENNReal.toReal_zero]
  exact ⟨rfl, rfl⟩

/-- The intermediate value argument chooses a cut, even when the event
already depends on the last coordinate. -/
theorem bisect (S : Events K) (hne : S ≠ ⊥) :
    ∃ t : unitInterval, 0 < mass K S / 2 ∧
      (massData).mass (S ⊓ cut K t) = (massData).mass S / 2 ∧
      (massData).mass (S ⊓ (cut K t)ᶜ) = (massData).mass S / 2 := by
  have hpos : 0 < mass K S :=
    ENNReal.toReal_pos (((massData).mass_eq_zero_iff S).not.mpr hne) (finite K S)
  have hmid : mass K S / 2 ∈ Icc (cumulative K S 0) (cumulative K S 1) := by
    rw [(endpoints K S).1, (endpoints K S).2]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 (lipschitz K S).continuous hmid
  change mass K (S ⊓ cut K t) = mass K S / 2 at ht
  have half (b : Events K) (h : mass K b = mass K S / 2) :
      (massData).mass b = (massData).mass S / 2 := by
    apply (ENNReal.toReal_eq_toReal_iff' (finite K _) (ENNReal.div_ne_top (finite K _) (by norm_num))).mp
    rw [ENNReal.toReal_div, ENNReal.toReal_ofNat]
    exact h
  exact ⟨t, half_pos hpos, half _ ht, half _ (by linarith [partition K S (cut K t)])⟩

theorem atomless (S : Events K) (hne : S ≠ ⊥) : ∃ b : Events K, ⊥ < b ∧ b < S := by
  obtain ⟨t, hpos, hl, hr⟩ := bisect K S hne
  have nonempty (b : Events K) (h : (massData).mass b = (massData).mass S / 2) : b ≠ ⊥ := by
    intro hz
    have he := ((massData).mass_eq_zero_iff b).mpr hz
    rw [h] at he
    have he' := congrArg ENNReal.toReal he
    rw [ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_zero] at he'
    exact hpos.ne' he'
  refine ⟨_, bot_lt_iff_ne_bot.mpr (nonempty _ hl), lt_of_le_of_ne inf_le_left ?_⟩
  intro he
  apply nonempty _ hr
  calc
    _ = (S ⊓ cut K t) ⊓ (cut K t)ᶜ := congrArg (· ⊓ (cut K t)ᶜ) he.symm
    _ = ⊥ := by rw [inf_assoc, inf_compl_eq_bot, inf_bot_eq]

end
end NakanoLattices.MetricImaginaries.BinaryProduct
