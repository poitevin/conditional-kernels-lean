import NakanoLattices.QuantifierElimination.SaturatedDecomposition
import NakanoLattices.Reconstruction.ModelModularBalls
import NakanoLattices.Reconstruction.ModelOrderBandAtomlessness
import NakanoLattices.Reconstruction.ModelOrderProduct
import NakanoLattices.Reconstruction.CompactClassification

/-! Copying a decomposition in an abstract saturated model on its original bands. -/

namespace NakanoLattices

open Axioms2 ConditionalKernelsNondividing ContinuousLogic GurarijBanachLattice MeasureTheory
  Nakano.ContinuousLogic Nakano.ContinuousLogic.NakanoTheory BanachLatticeTheory Set
open scoped ENNReal

noncomputable section

universe v w

variable {L : LanguageParameters} {I : WeightedDefect.ExponentInterval}
  {M : Structure.{0, 0, 0, v} (nakanoSignature L)}
  (hM : Theory.Models (reconstructionTheory L I) M.toPrestructure)
  [∀ n, CompleteSpace (M.Carrier n)]

set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 800000

local notation "E" => ClosedBallModel.CompletedSeparatedDirectedPoint (modelReduct hM)
local notation "J" => Icc I.lower I.upper

local instance : RealBanachLattice E where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

local instance : ConditionallyCompleteLattice E := modelConditionallyCompleteLattice hM

instance modelOrderProductExponentLaw_finite (C : PrincipalBandCover E) (x : E) :
    IsFiniteMeasure (modelOrderProductExponentLaw hM C x) :=
  ⟨by rw [modelOrderProductExponentLaw_mass]; exact ENNReal.ofReal_lt_top⟩

/-- The law is independent of the chosen family of principal bands. -/
theorem modelOrderProductExponentLaw_independent (C D : PrincipalBandCover E) (x : E) :
    modelOrderProductExponentLaw hM C x = modelOrderProductExponentLaw hM D x := by
  letI : CompactSpace J := isCompact_iff_compactSpace.mp isCompact_Icc
  apply measure_eq_of_dyadicMoments_eq
  intro j
  simp_rw [Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact (modelOrderProduct_scaling hM C x (by positivity)).symm.trans
    (modelOrderProduct_scaling hM D x (by positivity))

section Anchor

variable (u : ClosedBallModel.CompletedSeparatedDirectedPoint (modelReduct hM)) (hu : 0 ≤ u)
include hM u hu

local notation "U" => (principalBandSublattice u hu).Space
local notation "unit" => principalBandUnit u hu

local instance : RealBanachLattice U := (principalBandSublattice u hu).spaceRealBanachLattice
local instance : ConditionallyCompleteLattice U :=
  conditionallyCompleteLatticeOfDisjointSequences
    (principalBand_disjointSequences_normNull (model_disjointSequences_normNull hM) hu)
local notation "cSup" => fun a : ℕ → BandEvents U => ⨆ n, a n
local notation "hcSup" => fun _ => isLUB_iSup
local notation "μ" => modelOrderBandMeasureData hM u hu
local notation "χ" => modelOrderBandIndicator hM u hu
local notation "βR" => booleanScalarEvaluation cSup hcSup (modelOrderBandExponent hM u hu)

private def modelOrderBandIntervalCoordinate :
    letI := modelOrderBandAlgebra hM u hu
    SigmaBooleanEvaluation J (BandEvents U) cSup := by
  letI := modelOrderBandAlgebra hM u hu
  exact coordinateOnFullSubtype hcSup βR measurableSet_Icc (modelOrderBandExponent_value_Icc hM u hu)

/-- The exponent law of an original band event, taking values in the enclosing interval. -/
def modelOrderBandIntervalLaw (a : BandEvents U) : Measure J := by
  letI := modelOrderBandAlgebra hM u hu
  exact sigmaCoordinateEventDistribution hcSup (modelOrderBandIntervalCoordinate hM u hu) μ a

private theorem modelOrderBandIntervalLaw_map (a : BandEvents U) :
    Measure.map Subtype.val (modelOrderBandIntervalLaw hM u hu a) =
      modelOrderBand_exponentDistribution hM u hu a := by
  letI := modelOrderBandAlgebra hM u hu
  ext s hs
  rw [Measure.map_apply measurable_subtype_coe hs, modelOrderBandIntervalLaw,
    sigmaCoordinateEventDistribution_apply hcSup _ _ _ (measurable_subtype_coe hs)]
  have hsub := MeasurableEmbedding.subtype_coe (measurableSet_Icc : MeasurableSet J)
  have hs' := hsub.measurableSet_image' (measurable_subtype_coe hs)
  change (μ).mass (a ⊓ (βR).value (Subtype.val '' (Subtype.val ⁻¹' s : Set J)) hs') =
    coordinateEventDistribution βR μ a s
  rw [coordinateEventDistribution_apply βR μ a hs]
  have himage : Subtype.val '' (Subtype.val ⁻¹' s : Set J) = s ∩ J := by
    rw [image_preimage_eq_inter_range, Subtype.range_coe]
  have heq : (βR).value (Subtype.val '' (Subtype.val ⁻¹' s : Set J)) hs' =
      (βR).value s hs := calc
    _ = (βR).value (s ∩ J) (hs.inter measurableSet_Icc) := by congr 1
    _ = _ := by rw [(βR).map_inter hcSup _ _ hs measurableSet_Icc,
      modelOrderBandExponent_value_Icc hM u hu, inf_top_eq]
  exact congrArg (fun b => (μ).mass (a ⊓ b)) heq

/-- The modular of an order projection is the scaling moment of its event law. -/
theorem modelOrderBandIntervalLaw_scaling (a : BandEvents U) {t : ℝ} (ht : 0 < t) :
    modelModular hM (t • (χ a).1) = ∫ q : J, t ^ (q : ℝ) ∂modelOrderBandIntervalLaw hM u hu a := by
  have h := modelOrderBand_indicatorMoment hM u hu a (Real.log t)
  change modelModular hM (Real.exp (Real.log t) • (χ a).1) =
    ∫ q : ℝ, Real.exp (Real.log t * q) ∂modelOrderBand_exponentDistribution hM u hu a at h
  rw [Real.exp_log ht, ← modelOrderBandIntervalLaw_map hM u hu a,
    integral_map measurable_subtype_coe.aemeasurable (by fun_prop)] at h
  simpa only [Real.rpow_def_of_pos ht, mul_comm] using h

private theorem orderProductLaw_eq_bandIntervalLaw (C : PrincipalBandCover E) (a : BandEvents U) :
    modelOrderProductExponentLaw hM C (χ a).1 = modelOrderBandIntervalLaw hM u hu a := by
  letI := modelOrderBandAlgebra hM u hu
  have hfin : (μ).mass ⊤ ≠ ∞ := by
    rw [modelOrderBandMeasureData_mass]
    exact ENNReal.ofReal_ne_top
  haveI : IsFiniteMeasure (modelOrderBandIntervalLaw hM u hu a) :=
    isFiniteMeasure_sigmaCoordinateEventDistribution hcSup (modelOrderBandIntervalCoordinate hM u hu) μ hfin a
  letI : CompactSpace J := isCompact_iff_compactSpace.mp isCompact_Icc
  apply measure_eq_of_dyadicMoments_eq
  intro j
  simp_rw [Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact (modelOrderProduct_scaling hM C (χ a).1 (by positivity)).symm.trans
    (modelOrderBandIntervalLaw_scaling hM u hu a (by positivity))

/-- The law of a scaled indicator is concentrated wherever its original event lies. -/
theorem modelOrderProductExponentLaw_scaledIndicator_compl_zero
    (C : PrincipalBandCover E) (a : BandEvents U) {s : Set ℝ} (hs : MeasurableSet s)
    (ha : letI := modelOrderBandAlgebra hM u hu; a ≤ (βR).value s hs)
    {t : ℝ} (ht : 0 < t) :
    modelOrderProductExponentLaw hM C (t • (χ a).1) (Subtype.val ⁻¹' sᶜ) = 0 := by
  letI := modelOrderBandAlgebra hM u hu
  have hreal : modelOrderBand_exponentDistribution hM u hu a sᶜ = 0 :=
    ae_iff.mp (ae_mem_coordinateEventDistribution βR μ hs ha)
  rw [← modelOrderBandIntervalLaw_map, Measure.map_apply measurable_subtype_coe hs.compl] at hreal
  rw [modelOrderProductExponentLaw_smul_of_pos hM C _ ht,
    orderProductLaw_eq_bandIntervalLaw hM u hu C a]
  exact withDensity_absolutelyContinuous _ _ hreal

private theorem modelOrderBandIndicator_top :
    letI := modelOrderBandAlgebra hM u hu
    (χ (⊤ : BandEvents U)).1 = u := by
  letI := modelOrderBandAlgebra hM u hu
  change ((⊤ : BandEvents U).positiveProjection unit).1 = _
  rw [show (⊤ : BandEvents U).positiveProjection unit = unit from
    BandEvents.positiveProjection_wholeBand (by exact hu)]
  rfl

private theorem orderProductLaw_eq_bandCoordinateDistribution (C : PrincipalBandCover E) :
    letI := modelOrderBandAlgebra hM u hu
    modelOrderProductExponentLaw hM C u =
      coordinateDistribution (modelOrderBandIntervalCoordinate hM u hu) hcSup μ := by
  letI := modelOrderBandAlgebra hM u hu
  calc
    _ = modelOrderProductExponentLaw hM C (χ (⊤ : BandEvents U)).1 := by
      rw [modelOrderBandIndicator_top hM u hu]
    _ = modelOrderBandIntervalLaw hM u hu ⊤ := orderProductLaw_eq_bandIntervalLaw hM u hu C ⊤
    _ = _ := sigmaCoordinateEventDistribution_top hcSup _ _

end Anchor

/-- In a saturated model of reconstruction and fragmentation, split a positive
anchor into a prescribed finite list of exponent laws on the enclosing interval.
All finite partitions are taken on that anchor's original order-band algebra. -/
theorem exists_model_orderBand_copy_laws (C : PrincipalBandCover E)
    (hfrag : Theory.Models (fragmentationTheory L standardFragmentationGuardSchedule) M.toPrestructure)
    {κ : Cardinal.{v}} (hsat : IsSaturated M.toPrestructure κ) (hκ : 1 < κ)
    {r : BallRadius} (v : ClosedBall E r) (hv : 0 ≤ v.1)
    {n : ℕ} (source : Fin n → Measure J) [∀ i, IsFiniteMeasure (source i)]
    (hsource : Measure.sum source = modelOrderProductExponentLaw hM C v.1) :
    ∃ x : Fin n → ClosedBall E r,
      BanachLatticeFormula.IsPositiveDisjointDecomposition v.1 (fun i => (x i).1) ∧
      ∀ i, modelOrderProductExponentLaw hM C (x i).1 = source i := by
  cases n with
  | zero =>
    have hzero := congrArg (fun μ : Measure J => μ univ) hsource
    change (Measure.sum source) univ = modelOrderProductExponentLaw hM C v.1 univ at hzero
    rw [Measure.sum_fintype, Finset.univ_eq_empty, Finset.sum_empty, Measure.coe_zero, Pi.zero_apply,
      modelOrderProductExponentLaw_mass] at hzero
    have hvzero := (modelModular_eq_zero_iff hM v.1).mp
      (le_antisymm (ENNReal.ofReal_eq_zero.mp hzero.symm) (modelModular_nonneg hM v.1))
    refine ⟨Fin.elim0, ⟨?_, fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact hvzero
  | succ k =>
    let U := (principalBandSublattice v.1 hv).Space
    letI : RealBanachLattice U := (principalBandSublattice v.1 hv).spaceRealBanachLattice
    letI : ConditionallyCompleteLattice U :=
      conditionallyCompleteLatticeOfDisjointSequences
        (principalBand_disjointSequences_normNull (model_disjointSequences_normNull hM) hv)
    letI : CompleteBooleanAlgebra (BandEvents U) := modelOrderBandAlgebra hM v.1 hv
    let unit := principalBandUnit v.1 hv
    have hu : 0 ≤ unit := hv
    let χ := modelOrderBandIndicator hM v.1 hv
    let part (a : BandEvents U) : ClosedBall E r :=
      ⟨(χ a).1, (norm_le_norm_of_abs_le_abs (by
        have h := a.positiveProjection_isComponent hu
        change |(a.positiveProjection unit).1| ≤ |v.1|
        rw [abs_of_nonneg (show 0 ≤ (a.positiveProjection unit).1 from h.1), abs_of_nonneg hv]
        exact h.2.1)).trans v.2⟩
    have hsat' := hsat.of_isomorphism (modelReconstructedModularIsomorphism hM)
    have hscale (x : E) (j : ℕ) :
        (ENNReal.ofReal (modelModular hM (((2 : ℝ) ^ j) • x))).toReal =
        ∫ q : J, ((2 : ℝ) ^ j) ^ (q : ℝ) ∂modelOrderProductExponentLaw hM C x := by
      rw [ENNReal.toReal_ofReal (modelModular_nonneg hM _)]
      exact modelOrderProduct_scaling hM C x (by positivity)
    have hfin : (modelOrderBandMeasureData hM v.1 hv).mass ⊤ < ∞ := by
      rw [modelOrderBandMeasureData_mass]
      exact ENNReal.ofReal_lt_top
    refine exists_decomposition_matching_boolean_laws_of_isSaturated
      (fun x => ENNReal.ofReal (modelModular hM x)) (modelModular_reconstructedBall_bound hM)
        (modelModular_reconstructedBall_diff hM) hsat' hκ v isCompact_Icc
        (modelOrderProductExponentLaw hM C) hscale
        (fun _ => isLUB_iSup) (modelOrderBandIntervalCoordinate hM v.1 hv)
        (modelOrderBandMeasureData hM v.1 hv) hfin
        (fun a ha => modelOrderBand_exists_nonzero_proper_of_fragmentation hM hfrag v.1 hv a ha)
        part ?_ (fun a => orderProductLaw_eq_bandIntervalLaw hM v.1 hv C a) source
        (hsource.trans (orderProductLaw_eq_bandCoordinateDistribution hM v.1 hv C))
    · intro a hd hj
      have hsum := BandEvents.sum_projection_eq_of_iSup_eq_top a hd
        (Finset.sup_univ_eq_iSup a ▸ hj) unit
      simp_rw [BandEvents.projection_apply_of_nonneg _ hu] at hsum
      refine ⟨?_, fun i => ?_, fun i j hij => ?_⟩
      · simpa only [part, modelOrderBandIndicator, ← Submodule.coe_sum] using
          congrArg Subtype.val hsum.symm
      · obtain ⟨hp, hle, hmeet⟩ := (a i).positiveProjection_isComponent hu
        exact ⟨hv, hp, hle, congrArg Subtype.val hmeet⟩
      · have hi := ((a i).positiveProjection_spec hu).2.1
        have hj := ((a j).positiveProjection_spec hu).2.1
        have h := BandEvents.positiveProjection_latticeDisjoint hu (hd (ne_of_lt hij))
        change |(a i).positiveProjection unit| ⊓ |(a j).positiveProjection unit| = 0 at h
        rw [abs_of_nonneg hi, abs_of_nonneg hj] at h
        exact congrArg Subtype.val h

/-- Exponent laws add over a finite disjoint family of nonnegative elements of
the abstract model. Apply disjoint additivity to the dyadic modular moments. -/
theorem modelOrderProductExponentLaw_finset_sum (C : PrincipalBandCover E)
    {ι : Type*} (x : ι → E) (hx : ∀ i, 0 ≤ x i)
    (hd : Pairwise (fun i j => LatticeDisjoint (x i) (x j))) (s : Finset ι) :
    modelOrderProductExponentLaw hM C (∑ i ∈ s, x i) =
      ∑ i ∈ s, modelOrderProductExponentLaw hM C (x i) := by
  classical
  letI : CompactSpace J := isCompact_iff_compactSpace.mp isCompact_Icc
  have hadd (a b : E) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : LatticeDisjoint a b) :
      modelOrderProductExponentLaw hM C (a + b) =
        modelOrderProductExponentLaw hM C a + modelOrderProductExponentLaw hM C b := by
    apply measure_eq_of_dyadicMoments_eq
    intro j
    simp_rw [Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
    let t : ℝ := (2 : ℝ) ^ j
    have ht : 0 < t := by positivity
    have hcont : Continuous (fun q : J => t ^ (q : ℝ)) :=
      (Real.continuous_const_rpow ht.ne').comp continuous_subtype_val
    have hint (z : E) : Integrable (fun q : J => t ^ (q : ℝ))
        (modelOrderProductExponentLaw hM C z) :=
      integrableOn_univ.mp (hcont.continuousOn.integrableOn_compact isCompact_univ)
    change (∫ q : J, t ^ (q : ℝ) ∂modelOrderProductExponentLaw hM C (a + b)) =
      ∫ q : J, t ^ (q : ℝ) ∂(modelOrderProductExponentLaw hM C a + modelOrderProductExponentLaw hM C b)
    have hs : t • (a + b) = t • a + t • b := smul_add t a b
    rw [integral_add_measure (hint a) (hint b), ← modelOrderProduct_scaling hM C _ ht,
      ← modelOrderProduct_scaling hM C _ ht, ← modelOrderProduct_scaling hM C _ ht, hs]
    exact modelModular_disjoint_add hM (LatticeDisjoint.smul ha hb hab t t)
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    apply Measure.measure_univ_eq_zero.mp
    rw [modelOrderProductExponentLaw_mass, modelModular_zero, ENNReal.ofReal_zero]
  | @insert i s hi ih =>
    let pieces : s → E := fun j => x j.1
    have hd' : Pairwise (fun j k => LatticeDisjoint (pieces j) (pieces k)) :=
      fun j k hjk => hd (fun h => hjk (Subtype.ext h))
    have hs : LatticeDisjoint (x i) (∑ j ∈ s, x j) := by
      simpa only [pieces, Finset.sum_coe_sort] using
        LatticeDisjoint.sum_right_of_pairwise (x i) pieces hd'
          (fun j => hd (fun h => hi (h ▸ j.property))) Finset.univ
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      hadd _ _ (hx i) (Finset.sum_nonneg fun j _ => hx j) hs, ih]

section CompactTarget

variable {K : CompactNakanoRange}

section CompactLaw

attribute [local instance] modelOrderProductBandAlgebra

variable (hMK : Theory.Models (reconstructionTheory L K.enclosingInterval) M.toPrestructure)
  (C : PrincipalBandCover (modelReduct hMK).CompletedSeparatedDirectedPoint)

/-- The exponent law viewed on the compact range itself. -/
def modelOrderProductCompactLaw (x : (modelReduct hMK).CompletedSeparatedDirectedPoint) :
    Measure K.values :=
  (Measure.map Subtype.val (modelOrderProductExponentLaw hMK C x)).comap Subtype.val

instance modelOrderProductCompactLaw_finite (x : (modelReduct hMK).CompletedSeparatedDirectedPoint) :
    IsFiniteMeasure (modelOrderProductCompactLaw hMK C x) := by
  unfold modelOrderProductCompactLaw
  letI : IsFiniteMeasure (Measure.map Subtype.val (modelOrderProductExponentLaw hMK C x)) :=
    (modelOrderProductExponentLaw hMK C x).isFiniteMeasure_map Subtype.val
  infer_instance

@[simp]
theorem modelOrderProductCompactLaw_zero : modelOrderProductCompactLaw hMK C 0 = 0 := by
  have hzero : modelOrderProductExponentLaw hMK C 0 = 0 := by
    apply Measure.measure_univ_eq_zero.mp
    rw [modelOrderProductExponentLaw_mass, modelModular_zero, ENNReal.ofReal_zero]
  rw [modelOrderProductCompactLaw, hzero, Measure.map_zero, Measure.comap_zero]

/-- Compact containment makes restriction to the compact range preserve the
entire exponent law. -/
theorem modelOrderProductCompactLaw_map
    (hc : Theory.Models (compactContainmentTheory L (CompactContainmentPolynomials.choose K))
      M.toPrestructure)
    (x : (modelReduct hMK).CompletedSeparatedDirectedPoint) :
    Measure.map Subtype.val (modelOrderProductCompactLaw hMK C x) =
      Measure.map Subtype.val (modelOrderProductExponentLaw hMK C x) := by
  have hK := K.compact.isClosed.measurableSet
  rw [modelOrderProductCompactLaw, map_comap_subtype_coe hK]
  apply Measure.restrict_eq_self_of_ae_mem
  have hfull := (modelOrderProduct_models_compactContainment_iff hMK C _).mp hc
  rw [ae_iff]
  change (Measure.map Subtype.val (modelOrderProductExponentLaw hMK C x)) K.valuesᶜ = 0
  rw [Measure.map_apply measurable_subtype_coe hK.compl]
  apply modelOrderProductExponentLaw_preimage_eq_zero hMK C x hK.compl
  rw [modelOrderProductExponentValue_compl hMK C hK, hfull, compl_top]

/-- A positive scale tests the exponent law on the compact range itself. -/
theorem modelOrderProductCompactLaw_scaling
    (hc : Theory.Models (compactContainmentTheory L (CompactContainmentPolynomials.choose K))
      M.toPrestructure)
    (x : (modelReduct hMK).CompletedSeparatedDirectedPoint) {t : ℝ} (ht : 0 < t) :
    modelModular hMK (t • x) = ∫ q : K.values, t ^ (q : ℝ) ∂modelOrderProductCompactLaw hMK C x := by
  let test (q : ℝ) := t ^ q
  have htest : Continuous test := Real.continuous_const_rpow ht.ne'
  rw [modelOrderProduct_scaling hMK C x ht]
  change (∫ q, test (q : ℝ) ∂modelOrderProductExponentLaw hMK C x) =
    ∫ q, test (q : ℝ) ∂modelOrderProductCompactLaw hMK C x
  calc
    _ = ∫ q, test q ∂Measure.map Subtype.val (modelOrderProductExponentLaw hMK C x) :=
      (integral_map measurable_subtype_coe.aemeasurable htest.aestronglyMeasurable).symm
    _ = ∫ q, test q ∂Measure.map Subtype.val (modelOrderProductCompactLaw hMK C x) :=
      congrArg (fun ρ : Measure ℝ => ∫ q, test q ∂ρ) (modelOrderProductCompactLaw_map hMK C hc x).symm
    _ = _ := integral_map measurable_subtype_coe.aemeasurable htest.aestronglyMeasurable

end CompactLaw

omit [∀ n, CompleteSpace (M.Carrier n)] in
/-- The norm and modular reconstruction clauses of the compact atomless theory. -/
theorem atomlessCompactModel_reconstruction
    (hT : Theory.Models (atomlessCompactRangeTheory L K) M.toPrestructure) :
    Theory.Models (reconstructionTheory L K.enclosingInterval) M.toPrestructure :=
  fun condition hc => hT condition (Or.inl (Or.inl (Or.inl hc)))

/-- Copy a finite disjoint decomposition into the original balls of an abstract
model of the compact atomless theory, with the same exponent laws on the compact set. -/
theorem exists_atomlessCompactModel_copy_decomposition
    (hT : Theory.Models (atomlessCompactRangeTheory L K) M.toPrestructure)
    {S : Structure.{0, 0, 0, w} (nakanoSignature L)}
    [∀ n, CompleteSpace (S.Carrier n)]
    (hS : Theory.Models (reconstructionTheory L K.enclosingInterval) S.toPrestructure)
    (hSC : Theory.Models (compactContainmentTheory L (CompactContainmentPolynomials.choose K))
      S.toPrestructure)
    (sourceCover : PrincipalBandCover (modelReduct hS).CompletedSeparatedDirectedPoint)
    (targetCover : PrincipalBandCover (modelReduct (atomlessCompactModel_reconstruction hT)).CompletedSeparatedDirectedPoint)
    {κ : Cardinal.{v}} (hsat : IsSaturated M.toPrestructure κ) (hκ : 1 < κ)
    {r : BallRadius} (u : (modelReduct hS).CompletedSeparatedDirectedPoint)
    (v : ClosedBall (modelReduct (atomlessCompactModel_reconstruction hT)).CompletedSeparatedDirectedPoint r)
    (hv : 0 ≤ v.1)
    (hlaw : modelOrderProductCompactLaw hS sourceCover u =
      modelOrderProductCompactLaw (atomlessCompactModel_reconstruction hT) targetCover v.1)
    {n : ℕ} (x : Fin n → (modelReduct hS).CompletedSeparatedDirectedPoint)
    (hsum : u = ∑ i, x i) (hpos : ∀ i, 0 ≤ x i)
    (hd : Pairwise (fun i j => LatticeDisjoint (x i) (x j))) :
    ∃ y : Fin n → ClosedBall (modelReduct (atomlessCompactModel_reconstruction hT)).CompletedSeparatedDirectedPoint r,
      BanachLatticeFormula.IsPositiveDisjointDecomposition v.1 (fun i => (y i).1) ∧
      ∀ i, modelOrderProductCompactLaw (atomlessCompactModel_reconstruction hT) targetCover (y i).1 =
        modelOrderProductCompactLaw hS sourceCover (x i) := by
  let hR := atomlessCompactModel_reconstruction hT
  have hfrag : Theory.Models (fragmentationTheory L standardFragmentationGuardSchedule) M.toPrestructure :=
    fun condition hc => hT condition (Or.inr hc)
  have hTC : Theory.Models (compactContainmentTheory L (CompactContainmentPolynomials.choose K))
      M.toPrestructure := fun condition hc => hT condition (Or.inl (Or.inl (Or.inr hc)))
  have hinterval : modelOrderProductExponentLaw hS sourceCover u =
      modelOrderProductExponentLaw hR targetCover v.1 := by
    apply (MeasurableEmbedding.subtype_coe
      (measurableSet_Icc : MeasurableSet (Icc K.lower K.upper))).map_injective
    have hmap := congrArg (Measure.map (Subtype.val : K.values → ℝ)) hlaw
    exact (modelOrderProductCompactLaw_map hS sourceCover hSC u).symm.trans
      (hmap.trans (modelOrderProductCompactLaw_map hR targetCover hTC v.1))
  have hsource : Measure.sum (fun i => modelOrderProductExponentLaw hS sourceCover (x i)) =
      modelOrderProductExponentLaw hR targetCover v.1 := by
    rw [Measure.sum_fintype, ← modelOrderProductExponentLaw_finset_sum hS sourceCover x hpos hd Finset.univ,
      ← hsum, hinterval]
  obtain ⟨y, hy, hcopy⟩ := exists_model_orderBand_copy_laws hR targetCover hfrag
    hsat hκ v hv (fun i => modelOrderProductExponentLaw hS sourceCover (x i)) hsource
  refine ⟨y, hy, fun i => ?_⟩
  exact congrArg (fun ρ : Measure (Icc K.lower K.upper) =>
    (Measure.map Subtype.val ρ).comap (Subtype.val : K.values → ℝ)) (hcopy i)

end CompactTarget

end

end NakanoLattices
