import NakanoLattices.Conditioning.ConditionalExpectationRules
import NakanoLattices.MeasureAlgebras.BooleanCoordinateConvergence
import NakanoLattices.MeasureAlgebras.BooleanScalarRestriction
import NakanoLattices.MeasureAlgebras.BooleanWeightedEvents
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Change of density with the original Boolean algebra fixed. -/

namespace NakanoLattices

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

noncomputable section

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joinSeq" => fun a : ℕ → C => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "Mass" => BooleanSigmaMeasureData C joinSeq
local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤
local notation "mulS" => booleanScalarMul joinSeq joinLUB
local notation "weight" => booleanWeightedEventMass joinSeq joinLUB
local notation "posI" => booleanPositiveIntegral joinSeq joinLUB
local notation "eventI" => booleanSignedEventIntegral
local notation "law" => coordinateEventDistribution

/-- A density of full positive support gives a measure on the same
event algebra, with the same countable joins. -/
def booleanWeightedMeasureDataFull (μ : Mass) (g : Scalar) (hpos : g.cut 0 = ⊤) : Mass where
  mass := weight μ g
  mass_eq_zero_iff a := by
    rw [booleanWeightedEventMass_eq_zero_iff, hpos, inf_top_eq]
  mass_disjointSup := booleanWeightedEventMass_disjointSup joinSeq joinLUB μ g

theorem booleanWeightedMeasureDataFull_top (μ : Mass) (g : Scalar) (hpos : g.cut 0 = ⊤) :
    (booleanWeightedMeasureDataFull μ g hpos).mass ⊤ = posI μ g := by
  change weight μ g ⊤ = _
  rw [← hpos, booleanWeightedEventMass_posCut]

theorem booleanWeightedMeasureDataFull_finite (μ : Mass) (g : Scalar) (hpos : g.cut 0 = ⊤)
    (hg : posI μ g ≠ ∞) : (booleanWeightedMeasureDataFull μ g hpos).mass ⊤ ≠ ∞ := by
  rwa [booleanWeightedMeasureDataFull_top]

section Coordinates

variable {Z : Type*} [MeasurableSpace Z]

private theorem eventLaw_density_positive (μ : Mass) (β : SigmaBooleanEvaluation Z C joinSeq)
    (a : C) {G : Z → ℝ} (hG : Measurable G)
    (hpos : (coordinateScalar β joinLUB G hG).toRational.cut 0 = ⊤) :
    ∀ᵐ z ∂law β μ a, 0 < G z := by
  have hs : β.value (G ⁻¹' Ioi 0) (hG measurableSet_Ioi) = ⊤ := by
    simpa only [IntrinsicRealScalar.toRational, coordinateScalar_cut, Rat.cast_zero] using hpos
  have ha : a ≤ β.value (G ⁻¹' Ioi 0) (hG measurableSet_Ioi) := hs.symm ▸ le_top
  exact ae_mem_coordinateEventDistribution β μ (hG measurableSet_Ioi) ha

/-- On the Borel value space of a coordinate, weighting the original
event measure becomes weighting its value law by the density coordinate. -/
theorem coordinateEventDistribution_weightedFull (μ : Mass) (β : SigmaBooleanEvaluation Z C joinSeq)
    (a : C) {G : Z → ℝ} (hG : Measurable G)
    (hpos : (coordinateScalar β joinLUB G hG).toRational.cut 0 = ⊤) :
    law β (booleanWeightedMeasureDataFull μ (coordinateScalar β joinLUB G hG).toRational hpos) a =
      (law β μ a).withDensity (fun z => ENNReal.ofReal (G z)) := by
  ext A hA
  rw [coordinateEventDistribution_apply β _ a hA, withDensity_apply _ hA,
    coordinateEventDistribution_restrict μ β a hA]
  exact booleanPositiveIntegral_on_coordinate β μ _ G hG

private theorem weight_event_le (μ : Mass) (g : Scalar) (hpos : g.cut 0 = ⊤) (a : C) :
    weight μ g a ≤ posI μ g := by
  let ν := booleanWeightedMeasureDataFull μ g hpos
  have h := booleanMeasureMass_mono joinSeq joinLUB ν (show a ≤ ⊤ from le_top)
  rwa [booleanWeightedMeasureDataFull_top μ g hpos] at h

private theorem eventLaw_density_integrable (μ : Mass) (β : SigmaBooleanEvaluation Z C joinSeq)
    (a : C) {G : Z → ℝ} (hG : Measurable G)
    (hpos : (coordinateScalar β joinLUB G hG).toRational.cut 0 = ⊤)
    (hfin : posI μ (coordinateScalar β joinLUB G hG).toRational ≠ ∞) :
    Integrable G (law β μ a) := by
  have hI : (∫⁻ z, ENNReal.ofReal (G z) ∂law β μ a) ≠ ∞ := by
    rw [← booleanPositiveIntegral_on_coordinate β μ a G hG]
    exact ne_top_of_le_ne_top hfin (weight_event_le μ _ hpos a)
  refine (integrable_toReal_of_lintegral_ne_top hG.ennreal_ofReal.aemeasurable hI).congr ?_
  filter_upwards [eventLaw_density_positive μ β a hG hpos] with z hz
  exact ENNReal.toReal_ofReal hz.le

end Coordinates

/-- The signed event integral for the weighted measure is the signed
event integral of the product with the density in the original measure. -/
theorem booleanSignedEventIntegral_weightedFull (μ : Mass) (g : Scalar) (hpos : g.cut 0 = ⊤)
    (f : Scalar) (a : C) :
    eventI (booleanWeightedMeasureDataFull μ g hpos) f a = eventI μ (mulS g f) a := by
  let x : Fin 2 → Scalar := ![g, f]
  let β := intrinsicJointBorel joinSeq joinLUB x
  let G : (Fin 2 → ℝ) → ℝ := Function.eval 0
  let F : (Fin 2 → ℝ) → ℝ := Function.eval 1
  have hG : Measurable G := measurable_pi_apply 0
  have hF : Measurable F := measurable_pi_apply 1
  have hGg : (coordinateScalar β joinLUB G hG).toRational = g := jointCoordinate_eq x 0
  have hFf : (coordinateScalar β joinLUB F hF).toRational = f := jointCoordinate_eq x 1
  let ν := booleanWeightedMeasureDataFull μ g hpos
  have hGpos : (coordinateScalar β joinLUB G hG).toRational.cut 0 = ⊤ := hGg ▸ hpos
  have hν : law β ν a = (law β μ a).withDensity (fun z => ENNReal.ofReal (G z)) := by
    rw [← coordinateEventDistribution_weightedFull μ β a hG hGpos]
    simp only [ν, hGg]
  have hweight (V : (Fin 2 → ℝ) → ℝ) (hV : Measurable V) :
      weight ν (coordinateScalar β joinLUB V hV).toRational a =
        weight μ (coordinateScalar β joinLUB (fun z => G z * V z) (hG.mul hV)).toRational a := by
    unfold booleanWeightedEventMass
    rw [booleanPositiveIntegral_on_coordinate, booleanPositiveIntegral_on_coordinate, hν,
      lintegral_withDensity_eq_lintegral_mul _ hG.ennreal_ofReal hV.ennreal_ofReal]
    apply lintegral_congr_ae
    filter_upwards [eventLaw_density_positive μ β a hG hGpos] with z hz
    exact (ENNReal.ofReal_mul hz.le).symm
  change eventI ν f a = _
  rw [← hFf, ← hGg, booleanScalarMul_coordinate]
  unfold booleanSignedEventIntegral
  rw [booleanScalarNeg_coordinate, booleanScalarNeg_coordinate, hweight F hF, hweight _ hF.neg]
  congr 2
  simp only [mul_neg]

/-- The multiplier \(g\wedge n\) in the change-of-measure proof. -/
def booleanDensityTruncation (g : Scalar) (n : ℕ) : Scalar :=
  intrinsicJointBorelApply joinSeq joinLUB (fun _ : Fin 1 => g) (fun z => min (z 0) n)
    ((measurable_pi_apply (0 : Fin 1)).min measurable_const)

private theorem densityTruncation_coordinate {Z : Type*} [MeasurableSpace Z]
    (β : SigmaBooleanEvaluation Z C joinSeq) (G : Z → ℝ) (hG : Measurable G) (n : ℕ) :
    booleanDensityTruncation (coordinateScalar β joinLUB G hG).toRational n =
      (coordinateScalar β joinLUB (fun z => min (G z) n) (hG.min measurable_const)).toRational := by
  unfold booleanDensityTruncation
  exact intrinsicJointBorelApply_of_coordinate joinSeq joinLUB β (fun _ : Fin 1 => G)
    (fun _ => hG) _ _

theorem booleanDensityTruncation_bounded (μ : Mass) (g : Scalar) (hpos : g.cut 0 = ⊤) (n : ℕ) :
    BooleanScalarBoundedBy (n : ℝ≥0) (booleanDensityTruncation g n) := by
  let x : Fin 1 → Scalar := fun _ => g
  let β := intrinsicJointBorel joinSeq joinLUB x
  let G : (Fin 1 → ℝ) → ℝ := Function.eval 0
  have hG : Measurable G := measurable_pi_apply 0
  have hGg : (coordinateScalar β joinLUB G hG).toRational = g := jointCoordinate_eq x 0
  have hGpos : (coordinateScalar β joinLUB G hG).toRational.cut 0 = ⊤ := hGg ▸ hpos
  rw [← hGg, densityTruncation_coordinate β G hG n]
  apply coordinate_boundedBy_of_ae μ β (hG.min measurable_const)
  filter_upwards [eventLaw_density_positive μ β ⊤ hG hGpos] with z hz
  rw [abs_of_nonneg (le_min hz.le (Nat.cast_nonneg _))]
  exact min_le_right _ _

/-- On each original event, the products with the truncated densities
converge in signed integral to the product with the density. -/
theorem tendsto_booleanSignedEventIntegral_truncated_mul (μ : Mass) (g : Scalar)
    (hpos : g.cut 0 = ⊤) (hfin : posI μ g ≠ ∞)
    (f : Scalar) (M : ℝ≥0) (hf : BooleanScalarBoundedBy M f) (a : C) :
    Tendsto (fun n => eventI μ (mulS (booleanDensityTruncation g n) f) a) atTop
      (𝓝 (eventI μ (mulS g f) a)) := by
  let x : Fin 2 → Scalar := ![g, f]
  let β := intrinsicJointBorel joinSeq joinLUB x
  let G : (Fin 2 → ℝ) → ℝ := Function.eval 0
  let F : (Fin 2 → ℝ) → ℝ := Function.eval 1
  have hG : Measurable G := measurable_pi_apply 0
  have hF : Measurable F := measurable_pi_apply 1
  have hGg : (coordinateScalar β joinLUB G hG).toRational = g := jointCoordinate_eq x 0
  have hFf : (coordinateScalar β joinLUB F hF).toRational = f := jointCoordinate_eq x 1
  have hGpos : (coordinateScalar β joinLUB G hG).toRational.cut 0 = ⊤ := hGg ▸ hpos
  have hGI := eventLaw_density_integrable μ β a hG hGpos (by rwa [hGg])
  have hGa := eventLaw_density_positive μ β a hG hGpos
  have hFa := eventCoordinate_ae_abs_le μ β a hF (by rwa [hFf] : BooleanScalarBoundedBy M _)
  let V (n : ℕ) (z : (Fin 2 → ℝ)) := min (G z) n * F z
  have hV (n : ℕ) : Measurable (V n) := (hG.min measurable_const).mul hF
  have hbound (n : ℕ) : ∀ᵐ z ∂law β μ a, ‖V n z‖ ≤ (M : ℝ) * G z := by
    filter_upwards [hGa, hFa] with z hz hFz
    rw [Real.norm_eq_abs]
    change |min (G z) (n : ℝ) * F z| ≤ (M : ℝ) * G z
    rw [abs_mul, abs_of_nonneg (le_min hz.le (Nat.cast_nonneg _)), mul_comm (M : ℝ)]
    exact mul_le_mul (min_le_left _ _) hFz (abs_nonneg _) hz.le
  have hlim (z : Fin 2 → ℝ) : Tendsto (fun n => V n z) atTop (𝓝 (G z * F z)) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (G z)
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn => ?_)
    exact congrArg (· * F z) (min_eq_left (hN.le.trans (by exact_mod_cast hn))).symm
  letI := principalIdealBooleanAlgebra a
  let joins := principalIdealCountableSup joinSeq joinLUB a
  let hj := principalIdealCountableSup_isLUB joinSeq joinLUB a
  let ma := principalIdealSigmaMeasureData joinSeq joinLUB μ a
  let βa := booleanEvaluationRestrict joinSeq joinLUB a β
  have hρ : coordinateDistribution βa hj ma = law β μ a := by
    ext s hs
    rw [coordinateDistribution_apply βa hj ma hs, coordinateEventDistribution_apply β μ a hs]
    rfl
  let val (W : (Fin 2 → ℝ) → ℝ) (hW : Measurable W) := (coordinateScalar βa hj W hW).toRational
  have hle (W T : (Fin 2 → ℝ) → ℝ) (hW : Measurable W) (hT : Measurable T)
      (h : W ≤ᵐ[law β μ a] T) : val W hW ≤ val T hT := by
    apply (coordinateScalar_le_iff joins hj βa W T hW hT).mpr
    change ∀ᵐ z ∂law β μ a, W z ≤ T z at h
    rw [← hρ, ae_iff] at h
    simp only [not_le] at h
    rw [coordinateDistribution_apply βa hj ma (measurableSet_lt hT hW)] at h
    exact (ma.mass_eq_zero_iff _).mp h
  let B (z : Fin 2 → ℝ) := (M : ℝ) * G z
  have hB : Measurable B := measurable_const.mul hG
  have hB₀ : (fun _ => (0 : ℝ)) ≤ᵐ[law β μ a] B := by
    filter_upwards [hGa] with z hz
    exact mul_nonneg M.coe_nonneg hz.le
  have hb : booleanScalarConst joins hj 0 ≤ val B hB := by
    rw [booleanScalarConst_coordinate joins hj βa 0]
    exact hle _ _ measurable_const hB hB₀
  have hfinB : booleanPositiveIntegral joins hj ma (val B hB) < ∞ := by
    rw [booleanPositiveIntegral_coordinate, hρ]
    exact (hasFiniteIntegral_iff_ofReal hB₀).mp (hGI.const_mul (M : ℝ)).hasFiniteIntegral
  have hdom (n : ℕ) : booleanScalarAbs joins hj (val (V n) (hV n)) ≤ val B hB := by
    show booleanScalarAbs joins hj (coordinateScalar βa hj (V n) (hV n)).toRational ≤ _
    rw [booleanScalarAbs_coordinate]
    exact hle _ _ (hV n).abs hB (by simpa only [Real.norm_eq_abs] using hbound n)
  have hAE := booleanAEConverges_coordinate_of_tendstoOn joins hj βa V (fun z => G z * F z)
    hV (hG.mul hF) MeasurableSet.univ βa.map_univ (fun z _ => hlim z)
  obtain ⟨_, _, _, _, hconv⟩ := booleanDominatedConvergence joins hj ma
    (fun n => val (V n) (hV n)) (val _ (hG.mul hF)) (val B hB) hAE hb hfinB hdom
  have hevent (W : (Fin 2 → ℝ) → ℝ) (hW : Measurable W) :
      eventI μ (coordinateScalar β joinLUB W hW).toRational a =
        booleanSignedIntegral joins hj ma (val W hW) := by
    unfold booleanSignedEventIntegral booleanSignedIntegral val
    rw [booleanScalarNeg_coordinate joinSeq joinLUB β, booleanScalarNeg_coordinate joins hj βa,
      booleanWeightedEventMass, booleanWeightedEventMass, booleanPositiveIntegral_on_coordinate,
      booleanPositiveIntegral_on_coordinate, booleanPositiveIntegral_coordinate,
      booleanPositiveIntegral_coordinate, hρ]
  have he (n : ℕ) : eventI μ (mulS (booleanDensityTruncation g n) f) a =
      booleanSignedIntegral joins hj ma (val (V n) (hV n)) := by
    rw [← hGg, ← hFf, densityTruncation_coordinate β G hG n, booleanScalarMul_coordinate]
    exact hevent (V n) (hV n)
  have he' : eventI μ (mulS g f) a =
      booleanSignedIntegral joins hj ma (val (fun z => G z * F z) (hG.mul hF)) := by
    rw [← hGg, ← hFf, booleanScalarMul_coordinate]
    exact hevent _ (hG.mul hF)
  rw [he']
  exact hconv.congr fun n => (he n).symm

/-- The density-change clause of Proposition 6.3. Truncated pullout and
dominated convergence give the tests for the same expectation under the
new measure on the same original Boolean algebra. -/
theorem booleanConditionalExpectation_withDensity (μ : Mass) (hμ : μ.mass ⊤ ≠ ∞)
    (H : BooleanSubalgebra C) (hH : IsCountableSupClosed joinSeq H)
    (g : Scalar) (hpos : g.cut 0 = ⊤) (hfin : posI μ g ≠ ∞) (hgH : ∀ q, g.cut q ∈ H)
    (f : Scalar) (M : ℝ≥0) (hf : BooleanScalarBoundedBy M f) :
    booleanConditionalExpectation (booleanWeightedMeasureDataFull μ g hpos)
      (booleanWeightedMeasureDataFull_finite μ g hpos hfin) H hH f M hf =
    booleanConditionalExpectation μ hμ H hH f M hf := by
  let ν := booleanWeightedMeasureDataFull μ g hpos
  have hν := booleanWeightedMeasureDataFull_finite μ g hpos hfin
  let u := booleanConditionalExpectation μ hμ H hH f M hf
  have hu := booleanConditionalExpectation_spec μ hμ H hH f M hf
  have hU := booleanConditionalExpectation_spec ν hν H hH f M hf
  refine booleanConditionalExpectation_unique ν hν hU.1 hu.1 hU.2 ⟨hu.2.1, ?_⟩
  intro a ha
  have htr (n : ℕ) (q : ℚ) : (booleanDensityTruncation g n).cut q ∈ H := by
    rw [booleanDensityTruncation, intrinsicJointBorelApply_cut]
    exact conditioning_jointBorelValue_mem μ hμ H hH _ (fun _ r => hgH r) _
  have htest (n : ℕ) : eventI μ (mulS (booleanDensityTruncation g n) u) a =
      eventI μ (mulS (booleanDensityTruncation g n) f) a :=
    booleanSignedEventIntegral_mul_of_conditioning μ hμ H hH (booleanDensityTruncation g n)
      f u (n : ℝ≥0) M (booleanDensityTruncation_bounded μ g hpos n) hf hu.1 (htr n) hu.2 a ha
  have hfI := tendsto_booleanSignedEventIntegral_truncated_mul μ g hpos hfin f M hf a
  have huI := tendsto_booleanSignedEventIntegral_truncated_mul μ g hpos hfin u M hu.1 a
  change eventI ν u a = eventI ν f a
  rw [show ν = booleanWeightedMeasureDataFull μ g hpos from rfl,
    booleanSignedEventIntegral_weightedFull μ g hpos, booleanSignedEventIntegral_weightedFull μ g hpos]
  exact tendsto_nhds_unique (huI.congr htest) hfI

end
end NakanoLattices
