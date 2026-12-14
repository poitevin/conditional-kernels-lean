import ConditionalKernelsNondividing.FreshCopy
import ConditionalKernelsNondividing.ResidualTypeClassification
import ConditionalKernelsNondividing.SampledSupportedExtension
import ConditionalKernelsNondividing.SupportedExtensionReturn
import ConditionalKernelsNondividing.SupportedExtensionUniqueness
import ContinuousLogic.Types.Topology

/-! Existence, uniqueness, and compatibility of geometric extensions in concrete models. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter GurarijBanachLattice MeasureTheory Nakano.Analysis Nakano.ContinuousLogic Set

universe v z

variable {Ω : Type v} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}
  {parameters : LanguageParameters} {interval : WeightedDefect.ExponentInterval}
  {n : ℕ} {Γ : Context (nakanoSignature parameters) n}

local instance nakanoRealBanachLatticeForGeometricExtensions : RealBanachLattice (p.Space μ) where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

/-- The unbundled lattice vectors underlying a many-sorted family of names. -/
def namedVectors {Names : BallRadius → Type z}
    (param : ∀ r : BallRadius, Names r → ClosedBall (p.Space μ) r) : (Σ r, Names r) → p.Space μ :=
  fun i => (param i.1 i.2).1

local notation "latticeOf(" param ")" => parameterLatticeCarrier (namedVectors param)
local notation "Assignments" => Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ

private theorem namedLattice_mono {Names More : BallRadius → Type z}
    (small : ∀ r : BallRadius, Names r → ClosedBall (p.Space μ) r)
    (large : ∀ r : BallRadius, More r → ClosedBall (p.Space μ) r)
    (inc : ∀ r, Names r → More r) (hinc : ∀ r x, small r x = large r (inc r x)) :
    latticeOf(small) ⊆ latticeOf(large) := by
  apply ClosedBanachSublattice.generated_minimal
  rintro _ ⟨⟨r, x⟩, rfl⟩
  exact ClosedBanachSublattice.subset_generated _ ⟨⟨r, inc r x⟩, congrArg Subtype.val (hinc r x).symm⟩

variable (hp : parameters.Compatible p)

local notation "Model" => standardNakanoStructure parameters p μ hp
local notation "M₀" => Structure.toPrestructure Model

/-- A geometric extension keeps the type over the smaller family, puts
the residual part outside the larger parameter band, and preserves the
supported kernel on the chosen covering anchor. -/
def IsGeometricExtension {Names More : BallRadius → Type z}
    (small : ∀ r : BallRadius, Names r → ClosedBall (p.Space μ) r)
    (large : ∀ r : BallRadius, More r → ClosedBall (p.Space μ) r)
    (a : p.Space μ) (u w : Assignments) : Prop :=
  realizedCompleteTypeProfile M₀ small u = realizedCompleteTypeProfile M₀ small w ∧
  (∀ i, (assignmentParameterBandResidual latticeOf(small) w i).1 ∈ latticeDisjointComplement latticeOf(large)) ∧
  concreteAnchoredKernel (parameterConditioning a large) a (assignmentParameterBandPart latticeOf(small) w) =ᵐ[
    anchorMeasure μ p a.1]
    concreteAnchoredKernel (parameterConditioning a small) a (assignmentParameterBandPart latticeOf(small) u)

/-- The kernel equation is vacuous at the zero anchor. It can be used
when the supported tuple is zero. -/
theorem isGeometricExtension_self_zero_iff {Names More : BallRadius → Type z}
    (small : ∀ r : BallRadius, Names r → ClosedBall (p.Space μ) r)
    (large : ∀ r : BallRadius, More r → ClosedBall (p.Space μ) r) (w : Assignments) :
    IsGeometricExtension hp small large 0 w w ↔
      ∀ i, (assignmentParameterBandResidual latticeOf(small) w i).1 ∈ latticeDisjointComplement latticeOf(large) := by
  refine ⟨fun h => h.2.1, fun h => ⟨rfl, h, ?_⟩⟩
  have hmeasure : anchorMeasure μ p (0 : p.Space μ).1 = 0 :=
    Measure.measure_univ_eq_zero.mp
      ((anchorMeasure_univ_eq_modular μ p (0 : p.Space μ).1).trans (Exponent.Space.modular_zero p μ))
  rw [hmeasure, ae_zero]
  exact Filter.eventually_bot

/-- The residual disjointness test is equivalent to the supported
component staying unchanged upon enlarging the parameter family. -/
theorem assignmentParameterBandPart_eq_iff_residual_disjoint {Names More : BallRadius → Type z}
    (small : ∀ r : BallRadius, Names r → ClosedBall (p.Space μ) r)
    (large : ∀ r : BallRadius, More r → ClosedBall (p.Space μ) r)
    (inc : ∀ r, Names r → More r) (hinc : ∀ r x, small r x = large r (inc r x))
    (w : Assignments) :
    assignmentParameterBandPart latticeOf(large) w = assignmentParameterBandPart latticeOf(small) w ↔
      ∀ i, (assignmentParameterBandResidual latticeOf(small) w i).1 ∈ latticeDisjointComplement latticeOf(large) := by
  constructor
  · intro h i
    have heq := congrArg Subtype.val (congrFun h i)
    change parameterBandPart latticeOf(large) (w i).1 = parameterBandPart latticeOf(small) (w i).1 at heq
    change (w i).1 - parameterBandPart latticeOf(small) (w i).1 ∈ latticeDisjointComplement latticeOf(large)
    rw [← heq]
    exact parameterBandResidual_mem latticeOf(large) (w i).1
  · intro h
    exact funext fun i => Subtype.ext
      (parameterBand_parts_eq_of_residual_mem_larger (namedLattice_mono small large inc hinc) (w i).1 (h i)).1

/-- Geometric extensions have the same complete type over the larger
family, even if their prescribed kernels use different covering anchors. -/
theorem completeProfile_eq_of_isGeometricExtension
    {Names More : BallRadius → Type v}
    (small : ∀ r : BallRadius, Names r → ClosedBall (p.Space μ) r)
    (large : ∀ r : BallRadius, More r → ClosedBall (p.Space μ) r)
    (inc : ∀ r, Names r → More r) (hinc : ∀ r x, small r x = large r (inc r x))
    {κ : Cardinal.{v}} (hhom : IsStronglyHomogeneous Model κ) (hinfinite : Cardinal.aleph0 ≤ κ)
    (hsmall : Cardinal.mk (Σ r, Names r) < κ) (hlarge : Cardinal.mk (Σ r, More r) < κ)
    (hM : Theory.Models (Axioms2.theory parameters interval) M₀)
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (a b : p.Space μ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haS : a ∈ latticeOf(small)) (hbS : b ∈ latticeOf(small))
    {u w₁ w₂ : Assignments} (hua : ∀ i, (assignmentParameterBandPart latticeOf(small) u i).1 ∈ principalBand a)
    (hub : ∀ i, (assignmentParameterBandPart latticeOf(small) u i).1 ∈ principalBand b)
    (h₁ : IsGeometricExtension hp small large a u w₁) (h₂ : IsGeometricExtension hp small large b u w₂) :
    realizedCompleteTypeProfile M₀ large w₁ = realizedCompleteTypeProfile M₀ large w₂ := by
  obtain ⟨ht₁, hr₁, hk₁⟩ := h₁
  obtain ⟨ht₂, hr₂, hk₂⟩ := h₂
  have hsub := namedLattice_mono small large inc hinc
  have hparts (w : Assignments) (hr : ∀ i,
      (assignmentParameterBandResidual latticeOf(small) w i).1 ∈ latticeDisjointComplement latticeOf(large)) :
      assignmentParameterBandPart latticeOf(large) w = assignmentParameterBandPart latticeOf(small) w ∧
      assignmentParameterBandResidual latticeOf(large) w = assignmentParameterBandResidual latticeOf(small) w :=
    ⟨funext fun i => Subtype.ext (parameterBand_parts_eq_of_residual_mem_larger hsub (w i).1 (hr i)).1,
      funext fun i => Subtype.ext (parameterBand_parts_eq_of_residual_mem_larger hsub (w i).1 (hr i)).2⟩
  obtain ⟨hp₁, hres₁⟩ :=
    (completeProfile_eq_iff_supported_and_residual hp small hhom hinfinite hsmall hM hqe u w₁).mp ht₁
  obtain ⟨hp₂, hres₂⟩ :=
    (completeProfile_eq_iff_supported_and_residual hp small hhom hinfinite hsmall hM hqe u w₂).mp ht₂
  apply (completeProfile_eq_iff_supported_and_residual hp large hhom hinfinite hlarge hM hqe w₁ w₂).mpr
  change realizedCompleteTypeProfile M₀ large (assignmentParameterBandPart latticeOf(large) w₁) =
      realizedCompleteTypeProfile M₀ large (assignmentParameterBandPart latticeOf(large) w₂) ∧
    realizedCompleteTypeProfile M₀ (parameterFreeInterpretation M₀) (assignmentParameterBandResidual latticeOf(large) w₁) =
      realizedCompleteTypeProfile M₀ (parameterFreeInterpretation M₀) (assignmentParameterBandResidual latticeOf(large) w₂)
  rw [(hparts w₁ hr₁).1, (hparts w₂ hr₂).1, (hparts w₁ hr₁).2, (hparts w₂ hr₂).2]
  have hs : small = fun r x => large r (inc r x) := funext fun r => funext (hinc r)
  subst small
  exact ⟨completeProfile_eq_of_prescribedKernels_coveringAnchors hp large inc hhom hinfinite hsmall hM hqe
    a b ha hb haS hbS hua hub hp₁ hp₂ hk₁ hk₂, hres₁.symm.trans hres₂⟩

/-- The geometric extension condition depends on the base tuple through
its complete type over the smaller family. -/
theorem isGeometricExtension_congr_baseProfile
    {Names More : BallRadius → Type v}
    (small : ∀ r : BallRadius, Names r → ClosedBall (p.Space μ) r)
    (large : ∀ r : BallRadius, More r → ClosedBall (p.Space μ) r)
    {κ : Cardinal.{v}} (hhom : IsStronglyHomogeneous Model κ) (hinfinite : Cardinal.aleph0 ≤ κ)
    (hsmall : Cardinal.mk (Σ r, Names r) < κ)
    (hM : Theory.Models (Axioms2.theory parameters interval) M₀)
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (a : p.Space μ) (ha : 0 ≤ a) (haS : a ∈ latticeOf(small))
    {u u' w : Assignments}
    (htype : realizedCompleteTypeProfile M₀ small u = realizedCompleteTypeProfile M₀ small u')
    (h : IsGeometricExtension hp small large a u w) :
    IsGeometricExtension hp small large a u' w := by
  have hpart := ((completeProfile_eq_iff_supported_and_residual hp small hhom hinfinite
    hsmall hM hqe u u').mp htype).1
  have hkernel := concreteAnchoredKernel_ae_eq_of_completeProfile_eq hp small hhom hinfinite hsmall
    a ha haS hpart
  exact ⟨htype.symm.trans h.1, h.2.1, h.2.2.trans hkernel⟩

/-- Restricting the larger parameter family leaves the extension geometric
by antitonicity of disjoint complements and the conditional expectation tower. -/
theorem isGeometricExtension_of_larger_family
    {Names Mid More : BallRadius → Type z}
    (middle : ∀ r : BallRadius, Mid r → ClosedBall (p.Space μ) r)
    (large : ∀ r : BallRadius, More r → ClosedBall (p.Space μ) r)
    (inc : ∀ r, Mid r → More r) (base : ∀ r, Names r → Mid r)
    {a : p.Space μ} {u w : Assignments}
    (hinc : ∀ r x, middle r x = large r (inc r x))
    (h : IsGeometricExtension hp (fun r x => middle r (base r x)) large a u w) :
    IsGeometricExtension hp (fun r x => middle r (base r x)) middle a u w := by
  let small := fun r (x : Names r) => middle r (base r x)
  obtain ⟨htype, hdis, hkernel⟩ := h
  refine ⟨htype, fun i => latticeDisjointComplement_antitone
    (namedLattice_mono middle large inc hinc) (hdis i), ?_⟩
  letI : IsFiniteMeasure (anchorMeasure μ p a.1) := isFiniteMeasure_anchorMeasure a.property
  exact conditionalKernel_ae_eq_of_larger_ae_eq_of_le
    (parameterConditioning_le_of_family a small middle base (fun _ _ => rfl))
    (parameterConditioning_le_of_family a middle large inc hinc)
    (parameterConditioning_le_ambient a large)
    (measurable_anchoredRatios a (fun i =>
      (assignmentParameterBandPart latticeOf(small) w i).1)).aemeasurable hkernel

/-- The complete type of a geometric extension restricts to the direct
geometric extension over an intermediate family. -/
theorem parameterRestriction_realizedType_of_isGeometricExtension
    {Names Mid More : BallRadius → Type v}
    (large : ∀ r : BallRadius, More r → ClosedBall (p.Space μ) r)
    (inc : ∀ r, Mid r → More r) (base : ∀ r, Names r → Mid r)
    {κ : Cardinal.{v}} (hhom : IsStronglyHomogeneous Model κ) (hinfinite : Cardinal.aleph0 ≤ κ)
    (hsmall : Cardinal.mk (Σ r, Names r) < κ) (hmiddle : Cardinal.mk (Σ r, Mid r) < κ)
    (hM : Theory.Models (Axioms2.theory parameters interval) M₀)
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (a b : p.Space μ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haS : a ∈ latticeOf(fun r x => large r (inc r (base r x))))
    (hbS : b ∈ latticeOf(fun r x => large r (inc r (base r x))))
    {u w₁ w₂ : Assignments}
    (hua : ∀ i, (assignmentParameterBandPart latticeOf(fun r x => large r (inc r (base r x))) u i).1
      ∈ principalBand a)
    (hub : ∀ i, (assignmentParameterBandPart latticeOf(fun r x => large r (inc r (base r x))) u i).1
      ∈ principalBand b)
    (h₁ : IsGeometricExtension hp (fun r x => large r (inc r (base r x))) large a u w₁)
    (h₂ : IsGeometricExtension hp (fun r x => large r (inc r (base r x)))
      (fun r x => large r (inc r x)) b u w₂) :
    CompleteTypeSpace.parameterRestriction inc M₀ large (CompleteTypeSpace.realizedType M₀ large w₁) =
      CompleteTypeSpace.realizedType M₀ (fun r x => large r (inc r x)) w₂ := by
  rw [CompleteTypeSpace.parameterRestriction_realizedType]
  apply Subtype.ext
  let middle (r : BallRadius) (x : Mid r) := large r (inc r x)
  let small (r : BallRadius) (x : Names r) := middle r (base r x)
  have hrestrict : IsGeometricExtension hp small middle a u w₁ :=
    isGeometricExtension_of_larger_family hp middle large inc base (fun _ _ => rfl) h₁
  exact completeProfile_eq_of_isGeometricExtension hp small middle base (fun _ _ => rfl)
    hhom hinfinite hsmall hmiddle hM hqe a b ha hb haS hbS hua hub hrestrict h₂

variable {Y : Type v} [MeasurableSpace Y] {t : Exponent Y} {ν : Measure Y}
  (ht : parameters.Compatible t)

local notation "Target" => standardNakanoStructure parameters t ν ht
local notation "T₀" => Structure.toPrestructure Target

private theorem image_range_namedVectors {Names : BallRadius → Type z}
    (e : ElementaryEmbedding M₀ T₀) (param : ∀ r : BallRadius, Names r → ClosedBall (p.Space μ) r) :
    let J := latticeIsometryOfStandardNakanoEmbedding (p := p) (q := t) (μ := μ) (ν := ν) e.toEmbedding
    J '' range (namedVectors param) = range (namedVectors (fun r b => e r (param r b))) := by
  dsimp only
  rw [← range_comp]
  apply congrArg range
  funext i
  exact latticeIsometryOfStandardNakanoEmbedding_apply_ball (p := p) (q := t) (μ := μ) (ν := ν)
    e.toEmbedding i.1 (param i.1 i.2)

private theorem mapAssignment_namedBandParts {Names : BallRadius → Type z}
    (e : ElementaryEmbedding M₀ T₀) (param : ∀ r : BallRadius, Names r → ClosedBall (p.Space μ) r)
    (u : Assignments) :
    let imageParam := fun r (b : Names r) => e r (param r b)
    e.toEmbedding.mapAssignment (assignmentParameterBandPart latticeOf(param) u) =
      assignmentParameterBandPart latticeOf(imageParam) (e.toEmbedding.mapAssignment u) ∧
    e.toEmbedding.mapAssignment (assignmentParameterBandResidual latticeOf(param) u) =
      assignmentParameterBandResidual latticeOf(imageParam) (e.toEmbedding.mapAssignment u) := by
  dsimp only
  let J := latticeIsometryOfStandardNakanoEmbedding (p := p) (q := t) (μ := μ) (ν := ν) e.toEmbedding
  have hJ (r : BallRadius) (x : ClosedBall (p.Space μ) r) : J x.1 = (e r x).1 :=
    latticeIsometryOfStandardNakanoEmbedding_apply_ball (p := p) (q := t) (μ := μ) (ν := ν) e.toEmbedding r x
  have himage : J '' range (namedVectors param) = range (namedVectors (fun r b => e r (param r b))) :=
    image_range_namedVectors hp ht e param
  constructor
  · funext i
    apply Subtype.ext
    change (e (Γ i) (assignmentParameterBandPart latticeOf(param) u i)).1 =
      parameterBandPart latticeOf(fun r b => e r (param r b)) (e (Γ i) (u i)).1
    rw [← hJ, ← hJ]
    have h := map_parameterBandPart_generated_image J (range (namedVectors param)) (u i).1
    rw [himage] at h
    exact h
  · funext i
    apply Subtype.ext
    change (e (Γ i) (assignmentParameterBandResidual latticeOf(param) u i)).1 =
      parameterBandResidual latticeOf(fun r b => e r (param r b)) (e (Γ i) (u i)).1
    rw [← hJ, ← hJ]
    have h := map_parameterBandResidual_generated_image J (range (namedVectors param)) (u i).1
    rw [himage] at h
    exact h

/-- An elementary embedding preserves and reflects geometric extension
over the actual image families. -/
theorem isGeometricExtension_mapAssignment_iff {Names More : BallRadius → Type z}
    (e : ElementaryEmbedding M₀ T₀)
    (small : ∀ r : BallRadius, Names r → ClosedBall (p.Space μ) r)
    (large : ∀ r : BallRadius, More r → ClosedBall (p.Space μ) r)
    (inc : ∀ r, Names r → More r) (hinc : ∀ r x, small r x = large r (inc r x))
    (a : p.Space μ) (ha : 0 ≤ a) (u w : Assignments) :
    let J := latticeIsometryOfStandardNakanoEmbedding (p := p) (q := t) (μ := μ) (ν := ν) e.toEmbedding
    IsGeometricExtension ht (fun r x => e r (small r x)) (fun r x => e r (large r x))
      (J a) (e.toEmbedding.mapAssignment u) (e.toEmbedding.mapAssignment w) ↔
    IsGeometricExtension hp small large a u w := by
  let J := latticeIsometryOfStandardNakanoEmbedding (p := p) (q := t) (μ := μ) (ν := ν) e.toEmbedding
  have hJ (r : BallRadius) (x : ClosedBall (p.Space μ) r) : J x.1 = (e r x).1 :=
    latticeIsometryOfStandardNakanoEmbedding_apply_ball (p := p) (q := t) (μ := μ) (ν := ν) e.toEmbedding r x
  have hmod := modular_latticeIsometryOfStandardNakanoEmbedding
    (p := p) (q := t) (μ := μ) (ν := ν) e.toEmbedding
  let smallImage (r : BallRadius) (x : Names r) := e r (small r x)
  let largeImage (r : BallRadius) (x : More r) := e r (large r x)
  let uImage := e.toEmbedding.mapAssignment u
  let wImage := e.toEmbedding.mapAssignment w
  change IsGeometricExtension ht smallImage largeImage (J a) uImage wImage ↔
    IsGeometricExtension hp small large a u w
  have hprofile (x : Assignments) :
      realizedCompleteTypeProfile T₀ smallImage (e.toEmbedding.mapAssignment x) =
        realizedCompleteTypeProfile M₀ small x := by
    have hx := congrArg Subtype.val
      (CompleteTypeSpace.typeOfElementaryExtension_mapAssignment (parameter := small) e x)
    change realizedCompleteTypeProfile T₀ smallImage (e.toEmbedding.mapAssignment x) = _ at hx
    exact hx
  obtain ⟨hwPart, hwRes⟩ := mapAssignment_namedBandParts hp ht e small w
  have huPart := (mapAssignment_namedBandParts hp ht e small u).1
  unfold IsGeometricExtension
  rw [hprofile u, hprofile w]
  refine and_congr_right' (and_congr ?_ ?_)
  · have hdis (i : Fin n) (x : p.Space μ) :
        LatticeDisjoint (assignmentParameterBandResidual latticeOf(smallImage) wImage i).1 (J x) ↔
        LatticeDisjoint (assignmentParameterBandResidual latticeOf(small) w i).1 x := by
      have hcoord : J (assignmentParameterBandResidual latticeOf(small) w i).1 =
          (assignmentParameterBandResidual latticeOf(smallImage) wImage i).1 :=
        (hJ _ _).trans (congrArg Subtype.val (congrFun hwRes i))
      rw [← hcoord]
      unfold LatticeDisjoint
      rw [← J.map_latticeAbs, ← J.map_latticeAbs, ← J.map_inf, ← J.map_zero]
      exact J.toLinearIsometry.injective.eq_iff
    constructor
    · intro h i x hx
      apply (hdis i x).mp
      have hmem := map_mem_generated_image J hx
      rw [image_range_namedVectors hp ht e large] at hmem
      exact h i hmem
    · intro h i y hy
      have hy' : y ∈ ClosedBanachSublattice.generated (J '' range (namedVectors large)) := by
        rw [image_range_namedVectors hp ht e large]
        exact hy
      obtain ⟨x, hx, rfl⟩ := exists_mem_generated_of_mem_generated_image J hy'
      exact (hdis i x).mpr (h i hx)
  · let j (i : Σ r, Names r) : Σ r, More r := ⟨i.1, inc i.1 i.2⟩
    have hfamily (i : Σ r, Names r) : namedVectors small i = namedVectors large (j i) :=
      congrArg Subtype.val (hinc i.1 i.2)
    let U (i : Fin n) := (assignmentParameterBandPart latticeOf(small) u i).1
    let W (i : Fin n) := (assignmentParameterBandPart latticeOf(small) w i).1
    letI : IsFiniteMeasure (anchorMeasure ν t (J a).1) := isFiniteMeasure_anchorMeasure (J a).property
    let kernelEq (b : (Σ r, Names r) → t.Space ν) (c : (Σ r, More r) → t.Space ν)
        (u' w' : Fin n → t.Space ν) : Prop :=
      conditionalKernel (anchorConditioning (J a).1 t (fun i x => (c i).1 x))
          (anchorMeasure ν t (J a).1) (anchoredRatios (J a) w') =ᵐ[anchorMeasure ν t (J a).1]
        conditionalKernel (anchorConditioning (J a).1 t (fun i x => (b i).1 x))
          (anchorMeasure ν t (J a).1) (anchoredRatios (J a) u')
    have hs : J ∘ namedVectors small = namedVectors smallImage :=
      funext fun i => hJ i.1 (small i.1 i.2)
    have hl : J ∘ namedVectors large = namedVectors largeImage :=
      funext fun i => hJ i.1 (large i.1 i.2)
    have hu : J ∘ U = fun i => (assignmentParameterBandPart latticeOf(smallImage) uImage i).1 :=
      funext fun i => (hJ _ _).trans (congrArg Subtype.val (congrFun huPart i))
    have hw : J ∘ W = fun i => (assignmentParameterBandPart latticeOf(smallImage) wImage i).1 :=
      funext fun i => (hJ _ _).trans (congrArg Subtype.val (congrFun hwPart i))
    change kernelEq (namedVectors smallImage) (namedVectors largeImage)
      (fun i => (assignmentParameterBandPart latticeOf(smallImage) uImage i).1)
      (fun i => (assignmentParameterBandPart latticeOf(smallImage) wImage i).1) ↔ _
    rw [← hu, ← hw, ← hs, ← hl]
    exact ⟨fun h => (conditionalKernel_ae_eq_of_transport J a ha hmod (namedVectors small)
      (namedVectors large) j hfamily U W h.symm).symm,
      fun h => (conditionalKernel_ae_eq_transport J a ha hmod (namedVectors small)
        (namedVectors large) j hfamily U W h.symm).symm⟩

/-- Elementary embeddings of concrete Nakano models carry geometric
extensions to geometric extensions over the actual image families. -/
theorem isGeometricExtension_mapAssignment {Names More : BallRadius → Type z}
    (e : ElementaryEmbedding M₀ T₀)
    (small : ∀ r : BallRadius, Names r → ClosedBall (p.Space μ) r)
    (large : ∀ r : BallRadius, More r → ClosedBall (p.Space μ) r)
    (inc : ∀ r, Names r → More r) (hinc : ∀ r x, small r x = large r (inc r x))
    (a : p.Space μ) (ha : 0 ≤ a) {u w : Assignments}
    (h : IsGeometricExtension hp small large a u w) :
    let J := latticeIsometryOfStandardNakanoEmbedding (p := p) (q := t) (μ := μ) (ν := ν) e.toEmbedding
    IsGeometricExtension ht (fun r x => e r (small r x)) (fun r x => e r (large r x))
      (J a) (e.toEmbedding.mapAssignment u) (e.toEmbedding.mapAssignment w) :=
  (isGeometricExtension_mapAssignment_iff hp ht e small large inc hinc a ha u w).mpr h

/-- The image of a geometric extension type is the geometric extension
type of the image, including the case of an automorphism. -/
theorem elementaryEmbeddingMap_realizedType_of_isGeometricExtension
    {Names More : BallRadius → Type v}
    (e : ElementaryEmbedding M₀ T₀)
    (small : ∀ r : BallRadius, Names r → ClosedBall (p.Space μ) r)
    (large : ∀ r : BallRadius, More r → ClosedBall (p.Space μ) r)
    (inc : ∀ r, Names r → More r) (hinc : ∀ r x, small r x = large r (inc r x))
    {κ : Cardinal.{v}} (hhom : IsStronglyHomogeneous Target κ) (hinfinite : Cardinal.aleph0 ≤ κ)
    (hsmall : Cardinal.mk (Σ r, Names r) < κ) (hlarge : Cardinal.mk (Σ r, More r) < κ)
    (hT : Theory.Models (Axioms2.theory parameters interval) T₀)
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (a : p.Space μ) (b : t.Space ν) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haS : a ∈ latticeOf(small)) (hbS : b ∈ latticeOf(fun r x => e r (small r x)))
    {u w : Assignments} {w' : (T₀).Assignment Γ}
    (hua : ∀ i, (assignmentParameterBandPart latticeOf(small) u i).1 ∈ principalBand a)
    (hub : ∀ i, (assignmentParameterBandPart latticeOf(fun r x => e r (small r x))
      (e.toEmbedding.mapAssignment u) i).1 ∈ principalBand b)
    (h : IsGeometricExtension hp small large a u w)
    (h' : IsGeometricExtension ht (fun r x => e r (small r x)) (fun r x => e r (large r x))
      b (e.toEmbedding.mapAssignment u) w') :
    CompleteTypeSpace.elementaryEmbeddingMap e (CompleteTypeSpace.realizedType M₀ large w) =
      CompleteTypeSpace.realizedType T₀ (fun r x => e r (large r x)) w' := by
  let J := latticeIsometryOfStandardNakanoEmbedding (p := p) (q := t) (μ := μ) (ν := ν) e.toEmbedding
  let smallImage (r : BallRadius) (x : Names r) := e r (small r x)
  let largeImage (r : BallRadius) (x : More r) := e r (large r x)
  have hJa : J a ∈ latticeOf(smallImage) := by
    have ha' := map_mem_generated_image J haS
    rw [image_range_namedVectors hp ht e small] at ha'
    exact ha'
  have hJu : ∀ i, (assignmentParameterBandPart latticeOf(smallImage)
      (e.toEmbedding.mapAssignment u) i).1 ∈ principalBand (J a) := by
    intro i
    have hparts := (mapAssignment_namedBandParts hp ht e small u).1
    rw [← congrFun hparts i]
    change (e (Γ i) (assignmentParameterBandPart latticeOf(small) u i)).1 ∈ principalBand (J a)
    rw [← latticeIsometryOfStandardNakanoEmbedding_apply_ball e.toEmbedding]
    exact map_mem_principalBand J ha (hua i)
  have himage := completeProfile_eq_of_isGeometricExtension ht smallImage largeImage inc
    (fun r x => congrArg (e r) (hinc r x)) hhom hinfinite hsmall hlarge hT hqe
    (J a) b (nakanoIsometry_map_nonneg ha) hb hJa hbS hJu hub
    (isGeometricExtension_mapAssignment hp ht e small large inc hinc a ha h) h'
  have hprofile := congrArg Subtype.val
    (CompleteTypeSpace.typeOfElementaryExtension_mapAssignment (parameter := large) e w)
  change realizedCompleteTypeProfile T₀ largeImage (e.toEmbedding.mapAssignment w) =
    realizedCompleteTypeProfile M₀ large w at hprofile
  apply Subtype.ext
  exact hprofile.symm.trans himage

/-- A base-fixing automorphism transports a geometric extension while
keeping its anchor and its prescribed base type. -/
theorem isGeometricExtension_mapAssignment_of_fixes
    {Names More : BallRadius → Type v}
    (σ : Isomorphism M₀ M₀)
    (small : ∀ r : BallRadius, Names r → ClosedBall (p.Space μ) r)
    (large : ∀ r : BallRadius, More r → ClosedBall (p.Space μ) r)
    (inc : ∀ r, Names r → More r) (hinc : ∀ r x, small r x = large r (inc r x))
    (hfix : ∀ r x, σ r (small r x) = small r x)
    {κ : Cardinal.{v}} (hhom : IsStronglyHomogeneous Model κ) (hinfinite : Cardinal.aleph0 ≤ κ)
    (hsmall : Cardinal.mk (Σ r, Names r) < κ)
    (hM : Theory.Models (Axioms2.theory parameters interval) M₀)
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (a : p.Space μ) (ha : 0 ≤ a) (haS : a ∈ latticeOf(small))
    {u w : Assignments} (h : IsGeometricExtension hp small large a u w) :
    IsGeometricExtension hp small (fun r x => σ r (large r x)) a u (σ.toEmbedding.mapAssignment w) := by
  let e := ElementaryEmbedding.ofIsomorphism σ
  let J := latticeIsometryOfStandardNakanoEmbedding (p := p) (q := p) (μ := μ) (ν := μ) σ.toEmbedding
  let smallImage (r : BallRadius) (x : Names r) := σ r (small r x)
  have hJa : J a = a :=
    map_eq_of_mem_generated_parameterLattice J (namedVectors small)
      (fun i => (latticeIsometryOfStandardNakanoEmbedding_apply_ball (q := p) (ν := μ)
        σ.toEmbedding i.1 (small i.1 i.2)).trans (congrArg Subtype.val (hfix i.1 i.2))) haS
  have hparams : smallImage = small := funext fun r => funext (hfix r)
  have htype : realizedCompleteTypeProfile M₀ small (σ.toEmbedding.mapAssignment u) =
      realizedCompleteTypeProfile M₀ small u := by
    funext φ
    exact (ParameterizedFormula.value_isomorphism σ small small hfix φ u).symm
  have hmap : IsGeometricExtension hp smallImage (fun r x => σ r (large r x))
      (J a) (σ.toEmbedding.mapAssignment u) (σ.toEmbedding.mapAssignment w) :=
    isGeometricExtension_mapAssignment hp hp e small large inc hinc a ha h
  rw [hparams, hJa] at hmap
  exact isGeometricExtension_congr_baseProfile hp small _ hhom hinfinite hsmall hM hqe a ha haS htype hmap

/-- Geometric extension is a property of the complete type of the
extension tuple over the larger family. -/
theorem isGeometricExtension_of_completeProfile_eq
    {Names More : BallRadius → Type v}
    (small : ∀ r : BallRadius, Names r → ClosedBall (p.Space μ) r)
    (large : ∀ r : BallRadius, More r → ClosedBall (p.Space μ) r)
    (inc : ∀ r, Names r → More r) (hinc : ∀ r x, small r x = large r (inc r x))
    {κ : Cardinal.{v}} (hhom : IsStronglyHomogeneous Model κ) (hinfinite : Cardinal.aleph0 ≤ κ)
    (hsmall : Cardinal.mk (Σ r, Names r) < κ) (hlarge : Cardinal.mk (Σ r, More r) < κ)
    (hM : Theory.Models (Axioms2.theory parameters interval) M₀)
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (a : p.Space μ) (ha : 0 ≤ a) (haS : a ∈ latticeOf(small))
    {u w w' : Assignments} (h : IsGeometricExtension hp small large a u w)
    (htype : realizedCompleteTypeProfile M₀ large w = realizedCompleteTypeProfile M₀ large w') :
    IsGeometricExtension hp small large a u w' := by
  have hsame := realizedCompleteTypeProfile_eq_iff.mp htype
  obtain ⟨σ, hσ⟩ := hhom (ExtendedParameters More Γ) (extendedParameters_small Γ hinfinite hlarge)
    (extendParameterInterpretation large w) (extendParameterInterpretation large w') hsame.extendParameters
  have hfix (r : BallRadius) (x : More r) : σ r (large r x) = large r x := hσ r (.inl x)
  have hsmallFix (r : BallRadius) (x : Names r) : σ r (small r x) = small r x := by
    rw [hinc]
    exact hfix r (inc r x)
  have htuple : σ.toEmbedding.mapAssignment w = w' :=
    funext fun i => hσ (Γ i) (.inr (.ofIndex i))
  let imageLarge (r : BallRadius) (x : More r) := σ r (large r x)
  have hlargeImage : imageLarge = large := funext fun r => funext (hfix r)
  have himage : IsGeometricExtension hp small imageLarge a u (σ.toEmbedding.mapAssignment w) :=
    isGeometricExtension_mapAssignment_of_fixes hp σ small large inc hinc hsmallFix hhom hinfinite
      hsmall hM hqe a ha haS h
  rwa [hlargeImage, htuple] at himage

/-- If an anchor covers the prescribed supported tuple, the geometric
kernel equality persists on every other nonnegative base anchor. -/
theorem IsGeometricExtension.changeAnchor
    {Names More : BallRadius → Type v}
    (small : ∀ r : BallRadius, Names r → ClosedBall (p.Space μ) r)
    (large : ∀ r : BallRadius, More r → ClosedBall (p.Space μ) r)
    (inc : ∀ r, Names r → More r) (hinc : ∀ r x, small r x = large r (inc r x))
    {κ : Cardinal.{v}} (hhom : IsStronglyHomogeneous Model κ) (hinfinite : Cardinal.aleph0 ≤ κ)
    (hsmall : Cardinal.mk (Σ r, Names r) < κ)
    (hM : Theory.Models (Axioms2.theory parameters interval) M₀)
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (a b : p.Space μ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haS : a ∈ latticeOf(small)) (hbS : b ∈ latticeOf(small))
    {u w : Assignments}
    (hu : ∀ i, (assignmentParameterBandPart latticeOf(small) u i).1 ∈ principalBand a)
    (h : IsGeometricExtension hp small large a u w) :
    IsGeometricExtension hp small large b u w := by
  have hparts := ((completeProfile_eq_iff_supported_and_residual hp small hhom hinfinite
    hsmall hM hqe u w).mp h.1).1
  have hw := assignment_mem_principalBand_of_completeProfile_eq hp small hhom hinfinite hsmall
    a ha haS hparts hu
  let j (i : Σ r, Names r) : Σ r, More r := ⟨i.1, inc i.1 i.2⟩
  have hj (i : Σ r, Names r) : namedVectors small i = namedVectors large (j i) :=
    congrArg Subtype.val (hinc i.1 i.2)
  exact ⟨h.1, h.2.1, conditionalKernel_prescribed_ae_eq_changeCoveringAnchor
    (namedVectors small) (namedVectors large) j hj a b ha hb haS hbS
    (fun i => (assignmentParameterBandPart latticeOf(small) u i).1)
    (fun i => (assignmentParameterBandPart latticeOf(small) w i).1) hu hw h.2.2⟩

section RealizeInTarget

variable {Names More : BallRadius → Type v}
  (large : ∀ r : BallRadius, More r → ClosedBall (p.Space μ) r)
  (inc : ∀ r : BallRadius, Names r → More r) (a : p.Space μ)

local notation "smallBase" => fun r name => large r (inc r name)

set_option maxHeartbeats 1200000 in
/-- Return the supported part from an intermediate concrete model. Take
a disjoint copy of the residual from its double and recombine in the
strongly homogeneous target. -/
private theorem exists_isGeometricExtension_of_supportedExtension
    (inclusion : ElementaryEmbedding M₀ T₀)
    {X : Type v} [MeasurableSpace X] {q : Exponent X} {ρ : Measure X}
    (hq : parameters.Compatible q)
    {κ : Cardinal.{v}} (hsat : IsSaturated T₀ κ) (hhom : IsStronglyHomogeneous Target κ)
    (hinfinite : Cardinal.aleph0 ≤ κ) (hsmall : Cardinal.mk (Σ r, Names r) < κ)
    (hIntermediate : Cardinal.mk (Σ r, ElementaryEmbedding.LiftedSourceNames.{0, 0, 0, v, v}
      (standardNakanoStructure parameters q ρ hq).toPrestructure r) < κ)
    (hDouble : Cardinal.mk (Σ r, ElementaryEmbedding.LiftedSourceNames.{0, 0, 0, v, v}
      (standardNakanoStructure parameters (doubledExponent q) (doubledMeasure ρ) hq).toPrestructure r) < κ)
    (hT : Theory.Models (Axioms2.theory parameters interval) T₀)
    (hN : Theory.Models (Axioms2.theory parameters interval)
      (standardNakanoStructure parameters q ρ hq).toPrestructure)
    (hD : Theory.Models (Axioms2.theory parameters interval)
      (standardNakanoStructure parameters (doubledExponent q) (doubledMeasure ρ) hq).toPrestructure)
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (haS : a ∈ latticeOf(smallBase))
    {ra : BallRadius} (anchor : ClosedBall (p.Space μ) ra) (haBall : anchor.1 = a)
    (u : Assignments)
    (hSupported :
      let N := standardNakanoStructure parameters q ρ hq
      let uF := assignmentParameterBandPart latticeOf(smallBase) u
      ∃ base : ElementaryEmbedding M₀ N.toPrestructure,
        ∃ α : q.Space ρ, 0 ≤ α ∧
          (∀ r (x : ClosedBall (p.Space μ) r), x.1 = a → (base r x).1 = α) ∧
          ∃ w : N.toPrestructure.Assignment Γ, (∀ i, (w i).1 ∈ principalBand α) ∧
            CompleteTypeSpace.typeOfElementaryExtension (parameter := smallBase) base w =
              CompleteTypeSpace.realizedType M₀ smallBase uF ∧
            concreteAnchoredKernel (parameterConditioning α (fun r b => base r (large r b))) α w
              =ᵐ[anchorMeasure ρ q α.1]
            concreteAnchoredKernel (parameterConditioning α (fun r b => base r (smallBase r b))) α
              (base.toEmbedding.mapAssignment uF)) :
    ∃ w : (T₀).Assignment Γ, IsGeometricExtension ht (fun r b => inclusion r (smallBase r b))
      (fun r b => inclusion r (large r b)) (inclusion ra anchor).1 (inclusion.toEmbedding.mapAssignment u) w := by
  let uF := assignmentParameterBandPart latticeOf(smallBase) u
  let uR := assignmentParameterBandResidual latticeOf(smallBase) u
  let uT := inclusion.toEmbedding.mapAssignment u
  let targetSmall := fun r b => inclusion r (smallBase r b)
  let targetLarge := fun r b => inclusion r (large r b)
  let β := (inclusion ra anchor).1
  obtain ⟨base, α, hα, haBase, supported, hsupp, htype, hK⟩ := hSupported
  obtain ⟨returnMap, hagree, hsupport, htype, hkernel⟩ :=
    exists_returnEmbedding_of_supportedExtension hp large inc ht inclusion (r := q) (ρ := ρ)
      hq hsat hIntermediate
      anchor uF base α hα (haBase ra anchor haBall) supported hsupp htype hK
  let f := returnMap.toEmbedding.mapAssignment supported
  obtain ⟨g, hgType, hgDisjoint⟩ := exists_fresh_disjoint_tuple_in_saturatedModel_of_models hq ht
    returnMap hsat hDouble hN hD hqe (base.toEmbedding.mapAssignment uR)
  have hresB (i : Fin n) : (g i).1 ∈ latticeDisjointComplement latticeOf(targetLarge) := by
    have hSet : ∀ x ∈ range (namedVectors targetLarge),
        ∃ (r : BallRadius) (y : ClosedBall (q.Space ρ) r), (returnMap r y).1 = x := by
      rintro _ ⟨⟨r, b⟩, rfl⟩
      exact ⟨r, base r (large r b), congrArg Subtype.val (hagree r (large r b))⟩
    have h := mem_disjointComplement_parameterBand_of_disjoint_model hq ht returnMap
      (range (namedVectors targetLarge)) hSet (g i).1 (hgDisjoint i)
    rwa [latticeDisjointComplement_triple] at h
  have hsub := namedLattice_mono targetSmall targetLarge inc (fun _ _ => rfl)
  have hresA (i : Fin n) : (g i).1 ∈ latticeDisjointComplement latticeOf(targetSmall) :=
    latticeDisjointComplement_antitone hsub (hresB i)
  let J := latticeIsometryOfStandardNakanoEmbedding (p := p) (q := t) (μ := μ) (ν := ν) inclusion.toEmbedding
  have hβ : β ∈ latticeOf(targetSmall) := by
    have he : J a = β := by
      rw [← haBall]
      exact latticeIsometryOfStandardNakanoEmbedding_apply_ball
        (p := p) (q := t) (μ := μ) (ν := ν) inclusion.toEmbedding ra anchor
    have hmap := map_mem_generated_image J haS
    have hset : J '' range (namedVectors smallBase) = range (namedVectors targetSmall) :=
      image_range_namedVectors hp ht inclusion smallBase
    rwa [he, hset] at hmap
  have hfA (i : Fin n) : (f i).1 ∈ latticeDisjointComplement (latticeDisjointComplement latticeOf(targetSmall)) := by
    intro z hz
    exact mem_principalBand_iff.mp (hsupport i) z (hz hβ)
  obtain ⟨hPart, hRes⟩ := mapAssignment_namedBandParts hp ht inclusion smallBase u
  have hPart' : inclusion.toEmbedding.mapAssignment uF = assignmentParameterBandPart latticeOf(targetSmall) uT :=
    hPart
  have hRes' : inclusion.toEmbedding.mapAssignment uR = assignmentParameterBandResidual latticeOf(targetSmall) uT :=
    hRes
  have hFType : realizedCompleteTypeProfile T₀ targetSmall (assignmentParameterBandPart latticeOf(targetSmall) uT) =
      realizedCompleteTypeProfile T₀ targetSmall f := by
    have h₁ := congrArg Subtype.val (CompleteTypeSpace.typeOfElementaryExtension_mapAssignment
      (parameter := smallBase) inclusion uF)
    have h₂ := congrArg Subtype.val htype
    change realizedCompleteTypeProfile T₀ targetSmall (inclusion.toEmbedding.mapAssignment uF) = _ at h₁
    change realizedCompleteTypeProfile T₀ targetSmall f = _ at h₂
    exact (congrArg (realizedCompleteTypeProfile T₀ targetSmall) hPart').symm.trans (h₁.trans h₂.symm)
  have hGType : realizedCompleteTypeProfile T₀ (parameterFreeInterpretation T₀)
        (assignmentParameterBandResidual latticeOf(targetSmall) uT) =
      realizedCompleteTypeProfile T₀ (parameterFreeInterpretation T₀) g := by
    exact (congrArg (realizedCompleteTypeProfile T₀ (parameterFreeInterpretation T₀)) hRes').symm.trans
      ((parameterFreeProfile_mapAssignment inclusion uR).trans
        (hgType.trans (parameterFreeProfile_mapAssignment base uR)).symm)
  obtain ⟨w, hwF, hwG, hwType⟩ := exists_assignment_recombiningBandParts ht targetSmall
    hhom hinfinite hsmall hT hqe uT f g hfA hresA hFType hGType
  have hwF' : assignmentParameterBandPart latticeOf(targetSmall) w = f := hwF
  have hwG' : assignmentParameterBandResidual latticeOf(targetSmall) w = g := hwG
  refine ⟨w, hwType, ?_, ?_⟩
  · change ∀ i, (assignmentParameterBandResidual latticeOf(targetSmall) w i).1 ∈
      latticeDisjointComplement latticeOf(targetLarge)
    rw [hwG']
    exact hresB
  · change concreteAnchoredKernel (parameterConditioning β targetLarge) β
        (assignmentParameterBandPart latticeOf(targetSmall) w) =ᵐ[anchorMeasure ν t β.1]
        concreteAnchoredKernel (parameterConditioning β targetSmall) β (assignmentParameterBandPart latticeOf(targetSmall) uT)
    rw [hwF', ← hPart']
    exact hkernel

/-- The intermediate concrete model obtained by sampling the supported
part of the original tuple on its anchor. -/
noncomputable def sampledGeometricExtensionModel
    (param : ∀ r : BallRadius, Names r → ClosedBall (p.Space μ) r) (anchor : p.Space μ)
    (u : Assignments) : Structure.{0, 0, 0, v} (nakanoSignature parameters) :=
  let uF := assignmentParameterBandPart latticeOf(param) u
  let sample := anchorSamplingMeasure anchor (parameterConditioning_le_ambient anchor param)
    (fun i => (uF i).1)
  standardNakanoStructure parameters (anchorExtensionExponent p (Fin n → ℝ))
    (anchorExtensionMeasure anchor sample) hp

/-- A sampled supported tuple and a fresh disjoint residual give a
geometric witness over an arbitrary strictly localizable source. -/
theorem exists_isGeometricExtension_in_saturatedModel_by_sampling
    (localization : Axioms2.StrictLocalization μ)
    (inclusion : ElementaryEmbedding M₀ T₀)
    {κ : Cardinal.{v}} (hsat : IsSaturated T₀ κ) (hhom : IsStronglyHomogeneous Target κ)
    (hinfinite : Cardinal.aleph0 ≤ κ) (hsmall : Cardinal.mk (Σ r, Names r) < κ)
    (hμ : IsAtomlessMeasure μ) (hinterval : interval.Contains p)
    (hessential : p.HasEssentialRange μ (Icc interval.lower interval.upper))
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (ha : 0 ≤ a) (haS : a ∈ latticeOf(smallBase))
    {ra : BallRadius} (anchor : ClosedBall (p.Space μ) ra) (haBall : anchor.1 = a)
    (u : Assignments) (hu : ∀ i, (assignmentParameterBandPart latticeOf(smallBase) u i).1 ∈ principalBand a)
    (hIntermediate : Cardinal.mk (Σ r, ElementaryEmbedding.LiftedSourceNames.{0, 0, 0, v, v}
      (sampledGeometricExtensionModel hp smallBase a u).toPrestructure r) < κ) :
    ∃ w : (T₀).Assignment Γ, IsGeometricExtension ht (fun r b => inclusion r (smallBase r b))
      (fun r b => inclusion r (large r b)) (inclusion ra anchor).1 (inclusion.toEmbedding.mapAssignment u) w := by
  let uF := assignmentParameterBandPart latticeOf(smallBase) u
  let hm := parameterConditioning_le_ambient a smallBase
  let F := fun i => (uF i).1
  let sample := anchorSamplingMeasure a hm F
  let q := anchorExtensionExponent p (Fin n → ℝ)
  let ρ := anchorExtensionMeasure a sample
  have hq : parameters.Compatible q := hp
  let theory := Axioms2.theory parameters interval
  have hM := Axioms2.strictlyLocalizable_standard_models parameters p μ hp
    localization interval hμ hinterval hessential
  have hSupported := exists_sampledSupportedExtension a hp large inc localization
    hμ hinterval hessential hqe ha uF hu
  have hN : Theory.Models theory (standardNakanoStructure parameters q ρ hq).toPrestructure := by
    obtain ⟨base, _⟩ := hSupported
    exact (base.models_iff theory).mp hM
  let hfst := measurePreserving_fst_anchorSampling a hm F
  have hD := doubled_standard_models_of_strictLocalization (p := q) (μ := ρ) hq
    (anchorExtensionStrictLocalization a sample localization)
    (isAtomlessMeasure_anchorExtension a sample hfst hμ) hinterval
    ((hasEssentialRange_anchorExtension_iff a sample hfst _).mpr hessential)
  have hDouble := doubledLiftedSourceNames_small (p := q) (μ := ρ) hq hinfinite hIntermediate
  exact exists_isGeometricExtension_of_supportedExtension hp ht large inc a inclusion (q := q) (ρ := ρ) hq
    hsat hhom hinfinite hsmall hIntermediate hDouble ((inclusion.models_iff theory).mp hM)
    hN hD hqe haS anchor haBall u hSupported

end RealizeInTarget

variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Names More : BallRadius → Type v}
  (large : ∀ r : BallRadius, More r → ClosedBall (p.Space μ) r)
  (inc : ∀ r : BallRadius, Names r → More r) (a : p.Space μ)

local notation "smallBase" => fun r name => large r (inc r name)
local notation "productExp" => anchorProductExponent p
local notation "productMeasure" => anchorProductMeasure a (parameterConditioning_le_ambient a smallBase)
local notation "ProductModel" => standardNakanoStructure parameters productExp productMeasure hp
local notation "DoubleProduct" =>
  standardNakanoStructure parameters (doubledExponent productExp) (doubledMeasure productMeasure) hp

set_option maxHeartbeats 1200000 in
/-- A concrete base with the required modelhood witnesses admits a geometric extension in a
saturated, strongly homogeneous concrete target. The anchored relative
product supplies the supported part. Doubling that product supplies a
joint residual copy disjoint from the entire relative product model. -/
private theorem exists_isGeometricExtension_in_saturatedModel_of_models
    (inclusion : ElementaryEmbedding M₀ T₀)
    {κ : Cardinal.{v}} (hsat : IsSaturated T₀ κ) (hhom : IsStronglyHomogeneous Target κ)
    (hinfinite : Cardinal.aleph0 ≤ κ) (hsmall : Cardinal.mk (Σ r, Names r) < κ)
    (hProduct : Cardinal.mk (Σ r, ElementaryEmbedding.LiftedSourceNames.{0, 0, 0, v, v}
      (Structure.toPrestructure ProductModel) r) < κ)
    (hDouble : Cardinal.mk (Σ r, ElementaryEmbedding.LiftedSourceNames.{0, 0, 0, v, v}
      (Structure.toPrestructure DoubleProduct) r) < κ)
    (hT : Theory.Models (Axioms2.theory parameters interval) T₀)
    (hM : Theory.Models (Axioms2.theory parameters interval) M₀)
    (hN : Theory.Models (Axioms2.theory parameters interval) (Structure.toPrestructure ProductModel))
    (hD : Theory.Models (Axioms2.theory parameters interval) (Structure.toPrestructure DoubleProduct))
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (ha : 0 ≤ a) (haS : a ∈ latticeOf(smallBase))
    {ra : BallRadius} (anchor : ClosedBall (p.Space μ) ra) (haBall : anchor.1 = a)
    (u : Assignments) (hu : ∀ i, (assignmentParameterBandPart latticeOf(smallBase) u i).1 ∈ principalBand a) :
    ∃ w : (T₀).Assignment Γ, IsGeometricExtension ht (fun r b => inclusion r (smallBase r b))
      (fun r b => inclusion r (large r b)) (inclusion ra anchor).1 (inclusion.toEmbedding.mapAssignment u) w := by
  have hSupported := exists_supportedExtension_over_imageParameters_of_models
    a hp large inc ha hM hN hqe (assignmentParameterBandPart latticeOf(smallBase) u) hu
  exact exists_isGeometricExtension_of_supportedExtension hp ht large inc a inclusion
    (q := productExp) (ρ := productMeasure) hp
    hsat hhom hinfinite hsmall hProduct hDouble hT hN hD hqe haS anchor haBall u hSupported

/-- The finite-base geometric extension, with explicit size bounds on
the anchored relative product and its double. -/
theorem exists_isGeometricExtension_in_saturatedModel [IsFiniteMeasure μ]
    (inclusion : ElementaryEmbedding M₀ T₀)
    {κ : Cardinal.{v}} (hsat : IsSaturated T₀ κ) (hhom : IsStronglyHomogeneous Target κ)
    (hinfinite : Cardinal.aleph0 ≤ κ) (hsmall : Cardinal.mk (Σ r, Names r) < κ)
    (hProduct : Cardinal.mk (Σ r, ElementaryEmbedding.LiftedSourceNames.{0, 0, 0, v, v}
      (Structure.toPrestructure ProductModel) r) < κ)
    (hDouble : Cardinal.mk (Σ r, ElementaryEmbedding.LiftedSourceNames.{0, 0, 0, v, v}
      (Structure.toPrestructure DoubleProduct) r) < κ)
    (hT : Theory.Models (Axioms2.theory parameters interval) T₀)
    (hμ : IsAtomlessMeasure μ) (hinterval : interval.Contains p)
    (hessential : p.HasEssentialRange μ (Icc interval.lower interval.upper))
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (ha : 0 ≤ a) (haS : a ∈ latticeOf(smallBase))
    {ra : BallRadius} (anchor : ClosedBall (p.Space μ) ra) (haBall : anchor.1 = a)
    (u : Assignments) (hu : ∀ i, (assignmentParameterBandPart latticeOf(smallBase) u i).1 ∈ principalBand a) :
    ∃ w : (T₀).Assignment Γ, IsGeometricExtension ht (fun r b => inclusion r (smallBase r b))
      (fun r b => inclusion r (large r b)) (inclusion ra anchor).1 (inclusion.toEmbedding.mapAssignment u) w := by
  have hm := parameterConditioning_le_ambient a smallBase
  obtain ⟨hM, hN⟩ := anchoredRelativeProduct_standard_models a hm hp hμ hinterval hessential
  have hD := doubled_standard_models (p := productExp) (μ := productMeasure) hp
    (isAtomlessMeasure_anchorProductMeasure a hm hμ) hinterval
    ((hasEssentialRange_anchorProduct_iff a hm _).mpr hessential)
  exact exists_isGeometricExtension_in_saturatedModel_of_models hp ht large inc a inclusion hsat hhom
    hinfinite hsmall hProduct hDouble hT hM hN hD hqe ha haS anchor haBall u hu

/-- The localizable standard Borel geometric extension combines the
returned supported part with a joint residual copy. Smallness of the
relative product suffices for the residual return step. -/
theorem exists_isGeometricExtension_in_saturatedModel_of_strictLocalization
    (localization : Axioms2.StrictLocalization μ)
    (inclusion : ElementaryEmbedding M₀ T₀)
    {κ : Cardinal.{v}} (hsat : IsSaturated T₀ κ) (hhom : IsStronglyHomogeneous Target κ)
    (hinfinite : Cardinal.aleph0 ≤ κ) (hsmall : Cardinal.mk (Σ r, Names r) < κ)
    (hProduct : Cardinal.mk (Σ r, ElementaryEmbedding.LiftedSourceNames.{0, 0, 0, v, v}
      (Structure.toPrestructure ProductModel) r) < κ)
    (hT : Theory.Models (Axioms2.theory parameters interval) T₀)
    (hμ : IsAtomlessMeasure μ) (hinterval : interval.Contains p)
    (hessential : p.HasEssentialRange μ (Icc interval.lower interval.upper))
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (ha : 0 ≤ a) (haS : a ∈ latticeOf(smallBase))
    {ra : BallRadius} (anchor : ClosedBall (p.Space μ) ra) (haBall : anchor.1 = a)
    (u : Assignments) (hu : ∀ i, (assignmentParameterBandPart latticeOf(smallBase) u i).1 ∈ principalBand a) :
    ∃ w : (T₀).Assignment Γ, IsGeometricExtension ht (fun r b => inclusion r (smallBase r b))
      (fun r b => inclusion r (large r b)) (inclusion ra anchor).1 (inclusion.toEmbedding.mapAssignment u) w := by
  have hm := parameterConditioning_le_ambient a smallBase
  obtain ⟨hM, hN⟩ := anchoredRelativeProduct_standard_models_of_strictLocalization
    a hm hp localization hμ hinterval hessential
  have hD := doubled_standard_models_of_strictLocalization (p := productExp) (μ := productMeasure) hp
    (anchorProductStrictLocalization a hm localization) (isAtomlessMeasure_anchorProductMeasure a hm hμ) hinterval
    ((hasEssentialRange_anchorProduct_iff a hm _).mpr hessential)
  have hDouble := doubledLiftedSourceNames_small (p := productExp) (μ := productMeasure) hp hinfinite hProduct
  exact exists_isGeometricExtension_in_saturatedModel_of_models hp ht large inc a inclusion hsat hhom
    hinfinite hsmall hProduct hDouble hT hM hN hD hqe ha haS anchor haBall u hu

end ConditionalKernelsNondividing
