import ConditionalKernelsNondividing.CoveringAnchorKernels
import ConditionalKernelsNondividing.KernelTypeClassification

/-! Geometric uniqueness of the supported extension across covering anchors. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter GurarijBanachLattice MeasureTheory Nakano.Analysis Nakano.ContinuousLogic Set

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}
  {parameters : LanguageParameters} {interval : WeightedDefect.ExponentInterval}
  {Names More : BallRadius → Type v} {n : ℕ} {Γ : Context (nakanoSignature parameters) n}
  (hp : parameters.Compatible p)
  (big : ∀ r, More r → ClosedBall (p.Space μ) r) (inc : ∀ r, Names r → More r)

local instance nakanoRealBanachLatticeForSupportedUniqueness : RealBanachLattice (p.Space μ) where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

local notation "M" => standardNakanoStructure parameters p μ hp
local notation "small" => fun r name => big r (inc r name)
local notation "params" => fun i : Σ r, Names r => Subtype.val (small (Sigma.fst i) (Sigma.snd i))

/-- Two supported extensions of the same smaller-base type have the same
larger-base type if they preserve its kernel, even when the two kernel
equalities use different covering anchors from the smaller parameter lattice. -/
theorem completeProfile_eq_of_prescribedKernels_coveringAnchors
    {κ : Cardinal.{v}} (hhom : IsStronglyHomogeneous M κ) (hinfinite : Cardinal.aleph0 ≤ κ)
    (hsmall : Cardinal.mk (Σ r, Names r) < κ)
    (hM : Theory.Models (Axioms2.theory parameters interval) (Structure.toPrestructure M))
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (a b : p.Space μ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haS : a ∈ ClosedBanachSublattice.generated (range params))
    (hbS : b ∈ ClosedBanachSublattice.generated (range params))
    {u w w' : (Structure.toPrestructure M).Assignment Γ}
    (hua : ∀ i, (u i).1 ∈ principalBand a) (hub : ∀ i, (u i).1 ∈ principalBand b)
    (hW : realizedCompleteTypeProfile (Structure.toPrestructure M) small u =
      realizedCompleteTypeProfile (Structure.toPrestructure M) small w)
    (hW' : realizedCompleteTypeProfile (Structure.toPrestructure M) small u =
      realizedCompleteTypeProfile (Structure.toPrestructure M) small w')
    (hKa : concreteAnchoredKernel (parameterConditioning a big) a w =ᵐ[anchorMeasure μ p a.1]
      concreteAnchoredKernel (parameterConditioning a small) a u)
    (hKb : concreteAnchoredKernel (parameterConditioning b big) b w' =ᵐ[anchorMeasure μ p b.1]
      concreteAnchoredKernel (parameterConditioning b small) b u) :
    realizedCompleteTypeProfile (Structure.toPrestructure M) big w =
      realizedCompleteTypeProfile (Structure.toPrestructure M) big w' := by
  have hwA := assignment_mem_principalBand_of_completeProfile_eq hp small hhom hinfinite hsmall
    a ha haS hW hua
  have hw'A := assignment_mem_principalBand_of_completeProfile_eq hp small hhom hinfinite hsmall
    a ha haS hW' hua
  have hw'B := assignment_mem_principalBand_of_completeProfile_eq hp small hhom hinfinite hsmall
    b hb hbS hW' hub
  let j (i : Σ r, Names r) : Σ r, More r := ⟨i.1, inc i.1 i.2⟩
  have hKb' := conditionalKernel_prescribed_ae_eq_changeCoveringAnchor params
    (fun i : Σ r, More r => (big i.1 i.2).1) j (fun _ => rfl) b a hb ha hbS haS
    (fun i => (u i).1) (fun i => (w' i).1) hub hw'B hKb
  exact completeProfile_eq_of_concreteAnchoredKernel_ae_eq hp big hM hqe a ha hwA hw'A
    (hKa.trans hKb'.symm)

end ConditionalKernelsNondividing
