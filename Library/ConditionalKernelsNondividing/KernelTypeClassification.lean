import Axioms2.Theory
import ConditionalKernelsNondividing.AnchorComponentTransport
import ConditionalKernelsNondividing.AnchoredKernelInvariance
import ConditionalKernelsNondividing.GeneratedKernelTypes
import ConditionalKernelsNondividing.ProjectiveDefinableMultiples
import ConditionalKernelsNondividing.TypeComparison

/-! Classification by a joint conditional kernel on one common anchor. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter GurarijBanachLattice MeasureTheory Nakano.Analysis Nakano.ContinuousLogic Set

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}
  {parameters : LanguageParameters} {interval : WeightedDefect.ExponentInterval}
  {Names : BallRadius → Type v} {n : ℕ} {Γ : Context (nakanoSignature parameters) n}

local instance : RealBanachLattice (p.Space μ) where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

variable (hparameters : parameters.Compatible p)
  (param : ∀ r, Names r → ClosedBall (p.Space μ) r)

local notation "M" => standardNakanoStructure parameters p μ hparameters
local notation "b" => fun i : Σ r, Names r => Subtype.val (param (Sigma.fst i) (Sigma.snd i))

/-- Strong homogeneity gives an onto modular-preserving lattice isometry
fixing the parameters and sending one realization to the other. -/
theorem exists_latticeIsometry_of_completeProfile_eq
    {κ : Cardinal.{v}} (hhom : IsStronglyHomogeneous M κ) (hinfinite : Cardinal.aleph0 ≤ κ)
    (hsmall : Cardinal.mk (Σ r, Names r) < κ)
    {u w : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ}
    (htype : realizedCompleteTypeProfile (Structure.toPrestructure M) param u =
      realizedCompleteTypeProfile (Structure.toPrestructure M) param w) :
    ∃ J : LatticeLinearIsometry (p.Space μ) (p.Space μ),
      Function.Surjective J ∧ (∀ x, p.modular μ (J x).1 = p.modular μ x.1) ∧
      (∀ i, J (b i) = b i) ∧ J ∘ (fun i => (u i).1) = (fun i => (w i).1) := by
  have hsame := realizedCompleteTypeProfile_eq_iff.mp htype
  obtain ⟨σ, hσ⟩ := hhom (ExtendedParameters Names Γ) (extendedParameters_small Γ hinfinite hsmall)
    (extendParameterInterpretation param u) (extendParameterInterpretation param w) hsame.extendParameters
  let J := latticeIsometryOfStandardNakanoEmbedding (p := p) (q := p) (μ := μ) (ν := μ) σ.toEmbedding
  have hJ : Function.Surjective J :=
    latticeIsometryOfStandardNakanoEmbedding_surjective (p := p) (q := p) (μ := μ) (ν := μ)
      σ.toEmbedding (fun r => (σ.bijective r).surjective)
  have hmod : ∀ x : p.Space μ, p.modular μ (J x).1 = p.modular μ x.1 :=
    modular_latticeIsometryOfStandardNakanoEmbedding (p := p) (q := p) (μ := μ) (ν := μ) σ.toEmbedding
  have hJb (i : Σ r, Names r) : J (b i) = b i := by
    have hparam : σ i.1 (param i.1 i.2) = param i.1 i.2 := hσ i.1 (Sum.inl i.2)
    exact (latticeIsometryOfStandardNakanoEmbedding_apply_ball (q := p) (ν := μ)
      σ.toEmbedding i.1 (param i.1 i.2)).trans (congrArg Subtype.val hparam)
  have htuple : J ∘ (fun i => (u i).1) = (fun i => (w i).1) := by
    funext i
    have hcoord : σ (Γ i) (u i) = w i := hσ (Γ i) (Sum.inr (Context.Variable.ofIndex i))
    exact (latticeIsometryOfStandardNakanoEmbedding_apply_ball (q := p) (ν := μ)
      σ.toEmbedding (Γ i) (u i)).trans (congrArg Subtype.val hcoord)
  exact ⟨J, hJ, hmod, hJb, htuple⟩

/-- In a strongly homogeneous canonical presentation, tuples of the same
type over the named parameters have equal kernels on every nonnegative
anchor from their norm-closed lattice. -/
theorem concreteAnchoredKernel_ae_eq_of_completeProfile_eq
    {κ : Cardinal.{v}} (hhom : IsStronglyHomogeneous M κ) (hinfinite : Cardinal.aleph0 ≤ κ)
    (hsmall : Cardinal.mk (Σ r, Names r) < κ)
    (a : p.Space μ) (ha : 0 ≤ a) (haMem : a ∈ ClosedBanachSublattice.generated (range b))
    {u w : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ}
    (htype : realizedCompleteTypeProfile (Structure.toPrestructure M) param u =
      realizedCompleteTypeProfile (Structure.toPrestructure M) param w) :
    concreteAnchoredKernel (parameterConditioning a param) a u =ᵐ[anchorMeasure μ p a.1]
      concreteAnchoredKernel (parameterConditioning a param) a w := by
  obtain ⟨J, hJ, hmod, hJb, htuple⟩ :=
    exists_latticeIsometry_of_completeProfile_eq hparameters param hhom hinfinite hsmall htype
  have hJa : J a = a := map_eq_of_mem_generated_parameterLattice J b hJb haMem
  have hK := conditionalKernel_normalizeTuple_ae_eq J hJ a ha hJa hmod b hJb (fun i => (u i).1)
  rw [htuple] at hK
  exact hK.symm

/-- On an anchor from the parameter lattice, a complete type determines
whether the tuple is supported on that anchor. -/
theorem assignment_mem_principalBand_of_completeProfile_eq
    {κ : Cardinal.{v}} (hhom : IsStronglyHomogeneous M κ) (hinfinite : Cardinal.aleph0 ≤ κ)
    (hsmall : Cardinal.mk (Σ r, Names r) < κ)
    (a : p.Space μ) (ha : 0 ≤ a) (haMem : a ∈ ClosedBanachSublattice.generated (range b))
    {u w : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ}
    (htype : realizedCompleteTypeProfile (Structure.toPrestructure M) param u =
      realizedCompleteTypeProfile (Structure.toPrestructure M) param w)
    (hu : ∀ i, (u i).1 ∈ principalBand a) : ∀ i, (w i).1 ∈ principalBand a := by
  obtain ⟨J, _, _, hJb, htuple⟩ :=
    exists_latticeIsometry_of_completeProfile_eq hparameters param hhom hinfinite hsmall htype
  have hJa : J a = a := map_eq_of_mem_generated_parameterLattice J b hJb haMem
  intro i
  have hi : J (u i).1 = (w i).1 := congrFun htuple i
  rw [← hi, ← hJa]
  exact map_mem_principalBand J ha (hu i)

/-- Equality of prescribed kernels on a common covering anchor determines
the complete type in a model with uniform quantifier elimination. -/
theorem completeProfile_eq_of_concreteAnchoredKernel_ae_eq
    (hM : Theory.Models (Axioms2.theory parameters interval) (Structure.toPrestructure M))
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (a : p.Space μ) (ha : 0 ≤ a)
    {u w : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ}
    (hu : ∀ i, (u i).1 ∈ principalBand a) (hw : ∀ i, (w i).1 ∈ principalBand a)
    (hK : concreteAnchoredKernel (parameterConditioning a param) a u =ᵐ[anchorMeasure μ p a.1]
      concreteAnchoredKernel (parameterConditioning a param) a w) :
    realizedCompleteTypeProfile (Structure.toPrestructure M) param u =
      realizedCompleteTypeProfile (Structure.toPrestructure M) param w := by
  have hvanish (f : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ)
      (hf : ∀ i, (f i).1 ∈ principalBand a) :
      ∀ᵐ ω ∂μ, a.1 ω = 0 → assignmentValues f ω = 0 := by
    filter_upwards [ae_all_iff.mpr fun i : Fin n =>
      mem_principalBand_iff_ae_vanishes.mp (hf i)] with ω hω hz
    exact funext fun i => hω i hz
  exact completeProfile_eq_of_quantifierFreeRestriction_eq hqe hM hM
    (quantifierFreeRestriction_eq_of_generatedKernel_ae_eq hparameters a
      (ae_nonneg_of_nakano_nonneg ha) param (hvanish u hu) (hvanish w hw) hK)

/-- On a common covering anchor, equality of the joint conditional kernels
is equivalent to equality of complete types, given strong homogeneity
over the named parameters and uniform quantifier elimination. -/
theorem completeProfile_eq_iff_concreteAnchoredKernel_ae_eq
    {κ : Cardinal.{v}} (hhom : IsStronglyHomogeneous M κ) (hinfinite : Cardinal.aleph0 ≤ κ)
    (hsmall : Cardinal.mk (Σ r, Names r) < κ)
    (hM : Theory.Models (Axioms2.theory parameters interval) (Structure.toPrestructure M))
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (a : p.Space μ) (ha : 0 ≤ a) (haMem : a ∈ ClosedBanachSublattice.generated (range b))
    {u w : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ}
    (hu : ∀ᵐ ω ∂μ, a.1 ω = 0 → assignmentValues u ω = 0)
    (hw : ∀ᵐ ω ∂μ, a.1 ω = 0 → assignmentValues w ω = 0) :
    realizedCompleteTypeProfile (Structure.toPrestructure M) param u =
        realizedCompleteTypeProfile (Structure.toPrestructure M) param w ↔
      concreteAnchoredKernel (parameterConditioning a param) a u =ᵐ[anchorMeasure μ p a.1]
        concreteAnchoredKernel (parameterConditioning a param) a w := by
  constructor
  · exact concreteAnchoredKernel_ae_eq_of_completeProfile_eq
      hparameters param hhom hinfinite hsmall a ha haMem
  · intro hK
    exact completeProfile_eq_of_quantifierFreeRestriction_eq hqe hM hM
      (quantifierFreeRestriction_eq_of_generatedKernel_ae_eq
        hparameters a (ae_nonneg_of_nakano_nonneg ha) param hu hw hK)

/-- For supported tuples, the family of kernels on parameter-lattice anchors
classifies the complete type. The two tuples admit a single common covering
anchor, so that equality on that anchor suffices. -/
theorem completeProfile_eq_iff_forall_concreteAnchoredKernel_ae_eq
    {κ : Cardinal.{v}} (hhom : IsStronglyHomogeneous M κ) (hinfinite : Cardinal.aleph0 ≤ κ)
    (hsmall : Cardinal.mk (Σ r, Names r) < κ)
    (hM : Theory.Models (Axioms2.theory parameters interval) (Structure.toPrestructure M))
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    {u w : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ}
    (hu : ∀ i, (u i).1 ∈ latticeDisjointComplement (latticeDisjointComplement
      (ClosedBanachSublattice.generated (range b) : Set (p.Space μ))))
    (hw : ∀ i, (w i).1 ∈ latticeDisjointComplement (latticeDisjointComplement
      (ClosedBanachSublattice.generated (range b) : Set (p.Space μ)))) :
    realizedCompleteTypeProfile (Structure.toPrestructure M) param u =
        realizedCompleteTypeProfile (Structure.toPrestructure M) param w ↔
      ∀ a : p.Space μ, 0 ≤ a → a ∈ ClosedBanachSublattice.generated (range b) →
        concreteAnchoredKernel (parameterConditioning a param) a u =ᵐ[anchorMeasure μ p a.1]
          concreteAnchoredKernel (parameterConditioning a param) a w := by
  constructor
  · intro h a ha haMem
    exact concreteAnchoredKernel_ae_eq_of_completeProfile_eq
      hparameters param hhom hinfinite hsmall a ha haMem h
  · intro h
    let S := ClosedBanachSublattice.generated (range b)
    let f : Fin n ⊕ Fin n → p.Space μ := Sum.elim (fun i => (u i).1) (fun i => (w i).1)
    have hf (i : Fin n ⊕ Fin n) :
        f i ∈ latticeDisjointComplement (latticeDisjointComplement (S : Set (p.Space μ))) := by
      cases i with
      | inl i => exact hu i
      | inr i => exact hw i
    obtain ⟨a, haMem, ha, hband, _⟩ := exists_coveringAnchor_tuple S f hf
    exact completeProfile_eq_of_concreteAnchoredKernel_ae_eq hparameters param hM hqe a ha
      (fun i => hband (Sum.inl i)) (fun i => hband (Sum.inr i)) (h a ha haMem)

end ConditionalKernelsNondividing
