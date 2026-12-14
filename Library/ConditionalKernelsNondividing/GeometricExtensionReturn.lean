import ConditionalKernelsNondividing.GeometricExtension
import ContinuousLogic.Elementary.TransfiniteZigzag
import ContinuousLogic.Types.AlgebraicTransitivity

/-! Realizing geometric extensions inside a saturated concrete model. -/

namespace ConditionalKernelsNondividing

open Cardinal ContinuousLogic GurarijBanachLattice MeasureTheory Nakano.Analysis Nakano.ContinuousLogic
open scoped ENNReal

universe v

variable {Ω Y : Type v} [MeasurableSpace Ω] [MeasurableSpace Y]
  {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}
  {parameters : LanguageParameters} {interval : WeightedDefect.ExponentInterval}
  (hp : parameters.Compatible p) (hq : parameters.Compatible q)
  {n : ℕ} {Γ : Context (nakanoSignature parameters) n}

local notation "Model" => standardNakanoStructure parameters p μ hp
local notation "Extension" => standardNakanoStructure parameters q ν hq
local notation "M" => Structure.toPrestructure Model
local notation "N" => Structure.toPrestructure Extension

set_option maxHeartbeats 1200000 in
/-- A geometric witness in a concrete elementary extension can be realized
in the saturated base. Only the larger family of parameters needs to be
small. The type used for the realization names the original tuple and the
anchor as well, so the witness retains the prescribed kernel. -/
theorem exists_isGeometricExtension_of_elementaryExtension
    (e : ElementaryEmbedding M N)
    (hM : Theory.Models (Axioms2.theory parameters interval) M)
    (hbound : (2 : ℝ≥0∞) ^ interval.upper ≤ (parameters.k₀ : ℝ≥0∞))
    {κ : Cardinal.{v}} (hsat : IsSaturated M κ) (hinfinite : ℵ₀ ≤ κ)
    {Names More : BallRadius → Type v}
    (large : ∀ r : BallRadius, More r → (M).Carrier r)
    (inc : ∀ r, Names r → More r) (hsmall : #(Σ r, More r) < κ)
    {ra : BallRadius} (anchor : (M).Carrier ra) (ha : 0 ≤ anchor.1)
    (u : (M).Assignment Γ) (w : (N).Assignment Γ)
    (hw : IsGeometricExtension hq (fun r x => e r (large r (inc r x)))
      (fun r x => e r (large r x)) (e ra anchor).1 (e.toEmbedding.mapAssignment u) w) :
    ∃ z : (M).Assignment Γ,
      IsGeometricExtension hp (fun r x => large r (inc r x)) large anchor.1 u z := by
  let small := fun r x => large r (inc r x)
  let anchorTuple : (M).Assignment (Context.singleton ra) := fun _ => anchor
  let param := extendParameterInterpretation (extendParameterInterpretation large anchorTuple) u
  let image := extendParameterInterpretation (extendParameterInterpretation
    (fun r x => e r (large r x)) (e.toEmbedding.mapAssignment anchorTuple))
    (e.toEmbedding.mapAssignment u)
  have hlookup {k : ℕ} {Δ : Context (nakanoSignature parameters) k} (tuple : (M).Assignment Δ) :
      ∀ {r : BallRadius} (var : Context.Variable Δ r),
        var.lookup (e.toEmbedding.mapAssignment tuple) = e r (var.lookup tuple)
    | _, .ofIndex _ => rfl
  have himage (r : BallRadius) (name : ExtendedParameters
      (ExtendedParameters More (Context.singleton ra)) Γ r) : image r name = e r (param r name) := by
    rcases name with (name | var)
    · rcases name with (name | var)
      · rfl
      · exact hlookup anchorTuple var
    · exact hlookup u var
  have hsame : ParameterInterpretationsHaveSameType N M image param := by
    intro k Δ φ x
    simpa only [himage] using (e.map_formula φ (fun i => param (Δ i) (x i))).symm
  have hparam := extendedParameters_small Γ hinfinite
    (extendedParameters_small (Context.singleton ra) hinfinite hsmall)
  obtain ⟨z, hz⟩ := hsat.exists_parameterExtension image param hparam hsame w
  let cardinal := max ℵ₁ (saturationCardinalAbove Extension)
  have hinfinite' : ℵ₀ ≤ cardinal := aleph0_lt_aleph_one.le.trans (le_max_left _ _)
  let E := saturatedElementaryExtension Model cardinal hinfinite'
  letI : ∀ r, CompleteSpace (E.target.Carrier r) :=
    E.isSaturated.completeSpace_carrier (le_max_left _ _)
  have hE := (E.embedding.models_iff (Axioms2.theory parameters interval)).mp hM
  obtain ⟨X, m, ρ, t, _, ht, _, _, _, ⟨iso⟩⟩ :=
    (Axioms2.models_iff_hasAtomlessNakanoPresentation hbound E.target).mp hE
  letI : MeasurableSpace X := m
  let target := (standardNakanoStructure parameters t ρ ht).toPrestructure
  let i := (ElementaryEmbedding.ofIsomorphism iso).comp E.embedding
  have htarget : IsSaturated target cardinal := E.isSaturated.of_isomorphism iso
  let sourceNames := extendParameterInterpretation image w
  let targetNames := extendParameterInterpretation param z
  have hnames : ParameterInterpretationsHaveSameType N target sourceNames
      (fun r x => i r (targetNames r x)) := by
    intro k Δ φ x
    exact (hz φ x).trans (i.map_formula φ (fun j => targetNames (Δ j) (x j)))
  obtain ⟨j, hagree⟩ := CarrierSubsetPartialMap.exists_elementaryEmbedding_of_parameterSameType
    htarget ((source_lt_saturationCardinalAbove Extension).trans_le (le_max_right _ _))
    sourceNames (fun r x => i r (targetNames r x)) hnames
  have hlarge (r : BallRadius) (x : More r) : j r (e r (large r x)) = i r (large r x) :=
    hagree r (.inl (.inl (.inl x)))
  have hsmall' (r : BallRadius) (x : Names r) : j r (e r (small r x)) = i r (small r x) :=
    hlarge r (inc r x)
  have hanchor : j ra (e ra anchor) = i ra anchor := by
    simpa only [sourceNames, targetNames, image, param, extendParameterInterpretation,
      Context.Variable.lookup, Embedding.mapAssignment, anchorTuple] using
      hagree ra (.inl (.inl (.inr (.ofIndex 0))))
  have hu : j.toEmbedding.mapAssignment (e.toEmbedding.mapAssignment u) =
      i.toEmbedding.mapAssignment u := by
    funext k
    exact hagree (Γ k) (.inl (.inr (.ofIndex k)))
  have hresult : j.toEmbedding.mapAssignment w = i.toEmbedding.mapAssignment z := by
    funext k
    exact hagree (Γ k) (.inr (.ofIndex k))
  have himageAnchor : 0 ≤ (e ra anchor).1 := by
    rw [← latticeIsometryOfStandardNakanoEmbedding_apply_ball e.toEmbedding]
    exact nakanoIsometry_map_nonneg ha
  have hforward := isGeometricExtension_mapAssignment hq ht j
    (fun r x => e r (small r x)) (fun r x => e r (large r x)) inc (fun _ _ => rfl)
    (e ra anchor).1 himageAnchor hw
  dsimp only at hforward
  rw [latticeIsometryOfStandardNakanoEmbedding_apply_ball j.toEmbedding,
    hanchor, ← latticeIsometryOfStandardNakanoEmbedding_apply_ball i.toEmbedding] at hforward
  exact ⟨z, (isGeometricExtension_mapAssignment_iff hp ht i small large inc
    (fun _ _ => rfl) anchor.1 ha u z).mp (by
      simpa only [hsmall', hlarge, hu, hresult] using hforward)⟩

set_option maxHeartbeats 1200000 in
/-- An atomless strictly localizable model realizes geometric
extensions over its small named families as soon as it is saturated and
the scheduled theory has uniform quantifier elimination. An auxiliary
model is large enough to combine the sampled supported part with a
fresh disjoint residual. Saturation then realizes the witness back in
the base over the relevant names. -/
theorem exists_isGeometricExtension_of_strictLocalization
    (localization : Axioms2.StrictLocalization μ)
    (hμ : IsAtomlessMeasure μ) (hinterval : interval.Contains p)
    (hessential : p.HasEssentialRange μ (Set.Icc interval.lower interval.upper))
    (hbound : (2 : ℝ≥0∞) ^ interval.upper ≤ (parameters.k₀ : ℝ≥0∞))
    {κ : Cardinal.{v}} (hsat : IsSaturated M κ) (hinfinite : ℵ₀ ≤ κ)
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    {Names More : BallRadius → Type v}
    (large : ∀ r : BallRadius, More r → (M).Carrier r)
    (inc : ∀ r, Names r → More r)
    (hsmall : #(Σ r, Names r) < κ) (hlarge : #(Σ r, More r) < κ)
    {ra : BallRadius} (anchor : (M).Carrier ra) (ha : 0 ≤ anchor.1)
    (haS : anchor.1 ∈ parameterLatticeCarrier (namedVectors (fun r x => large r (inc r x))))
    (u : (M).Assignment Γ)
    (hu : ∀ i, (assignmentParameterBandPart
      (parameterLatticeCarrier (namedVectors (fun r x => large r (inc r x)))) u i).1 ∈
      principalBand anchor.1) :
    ∃ w : (M).Assignment Γ,
      IsGeometricExtension hp (fun r x => large r (inc r x)) large anchor.1 u w := by
  let small := fun r x => large r (inc r x)
  let sampled := sampledGeometricExtensionModel hp small anchor.1 u
  let cardinal := max (max ℵ₁ κ) (saturationCardinalAbove sampled)
  have hκ : κ ≤ cardinal := (le_max_right _ _).trans (le_max_left _ _)
  have hone : ℵ₁ ≤ cardinal := (le_max_left _ _).trans (le_max_left _ _)
  have hinfinite' : ℵ₀ ≤ cardinal := hinfinite.trans hκ
  let theory := Axioms2.theory parameters interval
  have hM : Theory.Models theory M :=
    Axioms2.strictlyLocalizable_standard_models parameters p μ hp localization interval hμ hinterval hessential
  let U := HomogeneousChainConstruction.universalDomain Model theory hM cardinal hinfinite'
  let inclusion := HomogeneousChainConstruction.universalDomainEmbedding Model theory hM cardinal hinfinite'
  letI : ∀ r, CompleteSpace (U.model.Carrier r) := U.saturated.completeSpace_carrier hone
  obtain ⟨X, m, ρ, t, _, ht, _, _, _, ⟨iso⟩⟩ :=
    (Axioms2.models_iff_hasAtomlessNakanoPresentation hbound U.model).mp U.models
  letI : MeasurableSpace X := m
  let target := standardNakanoStructure parameters t ρ ht
  let e := (ElementaryEmbedding.ofIsomorphism iso).comp inclusion
  have htarget : IsSaturated target.toPrestructure cardinal := U.saturated.of_isomorphism iso
  have hhom : IsStronglyHomogeneous target cardinal := by
    intro P hP source dest hsame
    let invert := ElementaryEmbedding.ofIsomorphism iso.symm
    have htype : ParameterInterpretationsHaveSameType U.model.toPrestructure U.model.toPrestructure
        (fun r x => iso.symm r (source r x)) (fun r x => iso.symm r (dest r x)) := by
      intro k Δ φ x
      exact (invert.map_formula φ (fun i => source (Δ i) (x i))).symm.trans
        ((hsame φ x).trans (invert.map_formula φ (fun i => dest (Δ i) (x i))))
    obtain ⟨σ, hσ⟩ := U.stronglyHomogeneous P hP
      (fun r x => iso.symm r (source r x)) (fun r x => iso.symm r (dest r x)) htype
    refine ⟨iso.comp (σ.comp iso.symm), fun r x => ?_⟩
    exact (congrArg (iso r) (hσ r x)).trans ((iso.toEquiv r).apply_symm_apply (dest r x))
  have hsampled := (source_lt_saturationCardinalAbove sampled).trans_le
    (le_max_right (max ℵ₁ κ) (saturationCardinalAbove sampled))
  obtain ⟨w, hw⟩ := exists_isGeometricExtension_in_saturatedModel_by_sampling hp ht
    large inc anchor.1 localization e htarget hhom hinfinite' (hsmall.trans_le hκ)
    hμ hinterval hessential hqe ha haS anchor rfl u hu hsampled
  exact exists_isGeometricExtension_of_elementaryExtension hp ht e hM hbound hsat
    hinfinite large inc hlarge anchor ha u w hw

end ConditionalKernelsNondividing
