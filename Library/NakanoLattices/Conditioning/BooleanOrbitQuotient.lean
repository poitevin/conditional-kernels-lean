import NakanoLattices.Conditioning.BooleanOrbitLaw
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! The topology of the orbit laws on the Borel value space. -/

namespace NakanoLattices.BooleanMeasureAction

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

noncomputable section

set_option autoImplicit false

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousSMul G X] [MeasurableSMul G X]

local notation "Ω" => MulAction.orbitRel.Quotient G X
local notation "π" => @Quotient.mk' X (MulAction.orbitRel G X)
local notation "ρ" => compactGroupHaar G

omit [T2Space G] [MeasurableSMul G X] in
/-- Haar probability on an orbit has that orbit as its support. -/
theorem orbitMeasure_support (x : X) :
    (orbitMeasure (G := G) x).support = MulAction.orbit G x := by
  letI : Measure.IsHaarMeasure ρ := by unfold compactGroupHaar; infer_instance
  have hcont : Continuous (fun g : G => g • x) := continuous_id.smul continuous_const
  have hclosed : IsClosed (MulAction.orbit G x) := isCompact_range hcont |>.isClosed
  refine le_antisymm (Measure.support_subset_of_isClosed hclosed ?_) ?_
  · rw [mem_ae_iff, orbitMeasure, Measure.map_apply hcont.measurable hclosed.isOpen_compl.measurableSet]
    have h : (fun g : G => g • x) ⁻¹' (MulAction.orbit G x)ᶜ = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun g hg => hg ⟨g, rfl⟩
    rw [h, measure_empty]
  · intro y hy
    rw [Measure.support_eq_forall_isOpen]
    intro U hyU hU
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp hy
    rw [orbitMeasure, Measure.map_apply hcont.measurable hU.measurableSet]
    exact (hU.preimage hcont).measure_pos ρ ⟨g, hyU⟩

/-- The law on a quotient orbit is well defined by right invariance of Haar probability. -/
def orbitQuotientProbability : Ω → ProbabilityMeasure X :=
  Quotient.lift
    (fun x => ⟨orbitMeasure (G := G) x, orbitMeasure_isProbabilityMeasure x⟩)
    (fun x y h => by
      obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
      exact Subtype.ext (orbitMeasure_smul g y))

omit [TopologicalSpace X] [T2Space X] [BorelSpace X] [ContinuousSMul G X] in
@[simp] theorem orbitQuotientProbability_mk (x : X) :
    (orbitQuotientProbability (π x) : Measure X) = orbitMeasure (G := G) x := rfl

omit [T2Space G] [T2Space X] [MeasurableSpace X] [BorelSpace X] [MeasurableSMul G X] in
/-- A continuous test on the value space has a continuous Haar average. -/
theorem continuous_orbitAverage (f : X → ℝ) (hf : Continuous f) :
    Continuous (orbitAverage (G := G) f) := by
  rw [← continuousOn_univ]
  refine continuousOn_integral_of_compact_support (μ := ρ) (k := univ) isCompact_univ ?_
    (fun _ _ _ h => (h (mem_univ _)).elim)
  exact (hf.comp (continuous_snd.smul continuous_fst)).continuousOn

omit [T2Space X] in
theorem continuous_orbitQuotientProbability [CompactSpace X] :
    Continuous (orbitQuotientProbability (G := G) (X := X)) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral.mpr
  intro f
  apply (isQuotientMap_quotient_mk' (s := MulAction.orbitRel G X)).continuous_iff.mpr
  change Continuous (fun x => ∫ y, f y ∂orbitMeasure (G := G) x)
  simpa only [← orbitAverage_eq_integral f f.continuous.measurable] using
    continuous_orbitAverage (G := G) f f.continuous

theorem injective_orbitQuotientProbability :
    Function.Injective (orbitQuotientProbability (G := G) (X := X)) := by
  intro a b hab
  induction a using Quotient.inductionOn with
  | _ x =>
    induction b using Quotient.inductionOn with
    | _ y =>
      have h := congrArg (fun p : ProbabilityMeasure X => (p : Measure X).support) hab
      change (orbitMeasure (G := G) x).support = (orbitMeasure (G := G) y).support at h
      simp only [orbitMeasure_support] at h
      apply Quotient.sound
      change MulAction.orbitRel G X x y
      rw [MulAction.orbitRel_apply, ← h]
      exact MulAction.mem_orbit_self x


/-- The integral of a Borel test as a function of the quotient orbit. -/
def orbitQuotientTest (f : X → ℝ) (o : Ω) : ℝ :=
  ∫ y, f y ∂(orbitQuotientProbability o : Measure X)

omit [TopologicalSpace X] [T2Space X] [BorelSpace X] [ContinuousSMul G X] in
theorem orbitQuotientTest_mk (f : X → ℝ) (hf : Measurable f) (x : X) :
    orbitQuotientTest f (π x) = orbitAverage (G := G) f x :=
  (orbitAverage_eq_integral f hf x).symm

omit [T2Space X] in
theorem continuous_orbitQuotientTest [CompactSpace X] (f : C(X, ℝ)) :
    Continuous (orbitQuotientTest (G := G) f) :=
  (ProbabilityMeasure.continuous_integral_continuousMap f).comp continuous_orbitQuotientProbability

section CountableTests

variable [CompactSpace X] [MetrizableSpace X]

omit [T2Space X] [ContinuousSMul G X] in
private theorem continuous_orbitQuotientTest_test (o : Ω) :
    Continuous (fun f : C(X, ℝ) => orbitQuotientTest f o) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro f k
  let μ : Measure X := orbitQuotientProbability o
  letI : IsProbabilityMeasure μ := (orbitQuotientProbability o).2
  have hi (v : C(X, ℝ)) : Integrable v μ :=
    v.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace v)
  change dist (∫ x, f x ∂μ) (∫ x, k x ∂μ) ≤ _
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, ← integral_sub (hi f) (hi k)]
  simpa only [probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := μ)
      (Filter.Eventually.of_forall fun x => ContinuousMap.norm_coe_le_norm (f - k) x))

/-- Countably many continuous tests identify an orbit by its probability law. -/
def orbitTestSequence (o : Ω) (n : ℕ) : ℝ :=
  orbitQuotientTest (denseSeq C(X, ℝ) n) o

theorem orbitTestSequence_closedEmbedding :
    Topology.IsClosedEmbedding (orbitTestSequence (G := G) (X := X)) := by
  refine (continuous_pi fun n => continuous_orbitQuotientTest (denseSeq C(X, ℝ) n)).isClosedEmbedding ?_
  intro o p h
  apply injective_orbitQuotientProbability
  apply Subtype.ext
  letI : IsProbabilityMeasure (orbitQuotientProbability o : Measure X) := (orbitQuotientProbability o).2
  letI : IsProbabilityMeasure (orbitQuotientProbability p : Measure X) := (orbitQuotientProbability p).2
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure
    (μ := (orbitQuotientProbability o : Measure X)) (ν := (orbitQuotientProbability p : Measure X)) ?_
  have hall (f : C(X, ℝ)) : orbitQuotientTest f o = orbitQuotientTest f p := by
    have hc := isClosed_eq (continuous_orbitQuotientTest_test o) (continuous_orbitQuotientTest_test p)
    have hsub : range (denseSeq C(X, ℝ)) ⊆
        {v | orbitQuotientTest v o = orbitQuotientTest v p} := by
      rintro _ ⟨n, rfl⟩
      exact congrFun h n
    apply hc.closure_subset_iff.mpr hsub
    rw [(denseRange_denseSeq C(X, ℝ)).closure_range]
    exact mem_univ _
  intro f
  exact hall f.toContinuousMap

instance orbitQuotient_metrizableSpace : MetrizableSpace Ω :=
  orbitTestSequence_closedEmbedding.isEmbedding.metrizableSpace

instance orbitQuotient_measurableSpace : MeasurableSpace Ω := borel Ω

instance orbitQuotient_borelSpace : BorelSpace Ω := ⟨rfl⟩

theorem measurable_orbitQuotientTest [MeasurableSMul₂ G X] (f : X → ℝ) (hf : Measurable f) :
    Measurable (orbitQuotientTest (G := G) f) := by
  letI : MetricSpace X := metrizableSpaceMetric X
  letI : CompleteSpace X := completeSpace_iff_isComplete_univ.mpr isCompact_univ.isComplete
  have hπ : Measurable π := continuous_quotient_mk'.measurable
  intro D hD
  apply (hπ.measurableSet_preimage_iff_of_surjective (Quotient.mk'_surjective (s := MulAction.orbitRel G X))).mp
  simpa only [← preimage_comp, Function.comp_def, orbitQuotientTest_mk f hf] using
    measurable_orbitAverage (G := G) f hf hD


variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joinSeq" => fun a : ℕ → C => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "fixed[" a "]" => booleanFixedAlgebra (BooleanMeasureAction.event a)
local notation "eval[" β "," f "," hf "]" => IntrinsicRealScalar.toRational (coordinateScalar β joinLUB f hf)

/-- Evaluate the orbit of the original Boolean coordinate using inverse images. -/
def orbitCoordinate (β : SigmaBooleanEvaluation X C joinSeq) : SigmaBooleanEvaluation Ω C joinSeq :=
  β.comap π continuous_quotient_mk'.measurable

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [BorelSpace G]
  [T2Space X] [ContinuousSMul G X] [CompactSpace X] [MetrizableSpace X] in
/-- Every Borel event of the orbit coordinate is fixed on the original algebra. -/
theorem orbitCoordinate_value_fixed {m : BooleanSigmaMeasureData C joinSeq}
    (act : BooleanMeasureAction G C m) (β : SigmaBooleanEvaluation X C joinSeq)
    (he : act.CoordinateEquivariant β) (D : Set Ω) (hD : MeasurableSet D) :
    (orbitCoordinate β).value D hD ∈ fixed[act] := by
  intro g
  change act.event g (β.value (π ⁻¹' D) (continuous_quotient_mk'.measurable hD)) = _
  rw [he g]
  change β.value ((fun x : X => g⁻¹ • x) ⁻¹' (π ⁻¹' D)) _ = β.value (π ⁻¹' D) _
  congr 1
  ext x
  simp only [mem_preimage]
  have hπ : π (g⁻¹ • x) = π x :=
    Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g⁻¹, rfl⟩)
  rw [hπ]

/-- The conditional distribution identity of Proposition 6.20 on the orbit quotient. -/
theorem conditionalExpectation_eq_orbitQuotientTest [MeasurableSMul₂ G X]
    {m : BooleanSigmaMeasureData C joinSeq} (act : BooleanMeasureAction G C m)
    (hm : m.mass ⊤ ≠ ∞) (β : SigmaBooleanEvaluation X C joinSeq)
    (he : act.CoordinateEquivariant β) (f : X → ℝ) (hf : Measurable f)
    (M : ℝ≥0) (hM : ∀ x, |f x| ≤ M) :
    booleanConditionalExpectation m hm (fixed[act]) (booleanFixedAlgebra_countableSupClosed act.event)
      eval[β,f,hf] M (coordinate_boundedBy_of_pointwise β f hf M hM) =
      eval[(orbitCoordinate β),(orbitQuotientTest (G := G) f),(measurable_orbitQuotientTest f hf)] := by
  rw [conditionalExpectation_eq_orbitAverage act hm β he f hf M hM]
  apply IntrinsicRationalScalar.ext
  intro q
  simp only [IntrinsicRealScalar.toRational, coordinateScalar_cut, orbitCoordinate,
    SigmaBooleanEvaluation.comap]
  congr 1
  ext x
  simp only [mem_preimage, orbitQuotientTest_mk f hf]

end CountableTests

end
end NakanoLattices.BooleanMeasureAction
