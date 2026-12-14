import ConditionalKernelsNondividing.GeometricExtensionReturn
import ConditionalKernelsNondividing.Stationarity

/-! The conditional-law criterion for nondividing under the stationarity inputs. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter GurarijBanachLattice MeasureTheory Nakano.Analysis Nakano.ContinuousLogic
open scoped ENNReal

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}
  {parameters : LanguageParameters} {interval : WeightedDefect.ExponentInterval}
  {n : ℕ} {Γ : Context (nakanoSignature parameters) n}

variable (hp : parameters.Compatible p)

local notation "Model" => standardNakanoStructure parameters p μ hp
local notation "M₀" => Structure.toPrestructure Model
local notation "Assignments" => Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ
local notation "named(" A ")" => liftedSubsetParameter Model A
local notation "latticeOf(" A ")" => parameterLatticeCarrier (namedVectors named(A))
local notation "restrictTo(" A ")" =>
  CompleteTypeSpace.parameterRestriction named(A) M₀ (fun _ x => x)

/-- The finite-tuple nondividing criterion in a concrete presentation,
assuming the stable condition criterion and uniqueness of invariant
extensions over the prescribed algebraically closed base. -/
theorem realizedType_doesNotDivideOverInExtensions_iff_kernel_and_residual
    {A B D : ∀ r : BallRadius, Set (ClosedBall (p.Space μ) r)}
    (hAB : ∀ r, A r ⊆ B r) (hAD : ∀ r, A r ⊆ D r)
    {κ : Cardinal.{v}} (hsat : IsSaturated M₀ κ) (hhom : IsStronglyHomogeneous Model κ)
    (hcountable : Cardinal.aleph0 < κ)
    (hA : Cardinal.mk (Σ r, LiftedSubsetNames Model A r) < κ)
    (hB : Cardinal.mk (Σ r, LiftedSubsetNames Model B r) < κ)
    (hD : Cardinal.mk (Σ r, LiftedSubsetNames Model D r) < κ)
    (hpreserved : ∀ σ : Isomorphism M₀ M₀, σ.Fixes A → ∀ r x, x ∈ D r → σ r x ∈ D r)
    (criterion : CompleteTypeSpace.ExactValueInvariantExtensionCriterion (U := Model) named(A) named(D) Γ)
    (hstationarity : ∀ {r s : CompleteTypeSpace M₀ (fun _ x => x) Γ},
      CompleteTypeSpace.IsInvariantOver named(D) r → CompleteTypeSpace.IsInvariantOver named(D) s →
      restrictTo(D) r = restrictTo(D) s → r = s)
    (hM : Theory.Models (Axioms2.theory parameters interval) M₀)
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (a : p.Space μ) (ha : 0 ≤ a) (haS : a ∈ latticeOf(A))
    (w : Assignments) (hw : ∀ i, (assignmentParameterBandPart latticeOf(A) w i).1 ∈ principalBand a)
    (hex : ∀ F : Finset (Σ r, (M₀).Carrier r), ∃ z : Assignments,
      IsGeometricExtension hp named(A) (supplementParameter (M := M₀) named(A) F) a w z)
    (hgeom : ∃ z : Assignments, IsGeometricExtension hp named(A) named(B) a w z) :
    CompleteTypeSpace.DoesNotDivideOverInExtensions (U := Model) named(A)
      (CompleteTypeSpace.realizedType M₀ named(B) w) ↔
    (∀ i, (assignmentParameterBandResidual latticeOf(A) w i).1 ∈ latticeDisjointComplement latticeOf(B)) ∧
      concreteAnchoredKernel (parameterConditioning a named(B)) a (assignmentParameterBandPart latticeOf(A) w)
        =ᵐ[anchorMeasure μ p a.1]
      concreteAnchoredKernel (parameterConditioning a named(A)) a (assignmentParameterBandPart latticeOf(A) w) := by
  let inc := CompleteTypeSpace.subsetNameInclusion (U := Model) hAB
  have nondividing_of_geometric {z : Assignments}
      (hz : IsGeometricExtension hp named(A) named(B) a w z) :
      CompleteTypeSpace.DoesNotDivideOverInExtensions (U := Model) named(A)
        (CompleteTypeSpace.realizedType M₀ named(B) z) :=
    realizedType_of_isGeometricExtension_doesNotDivideOverInExtensions hp named(A) named(B) inc
      (fun _ _ => rfl) hsat hhom hcountable hA hB hM hqe a ha haS w hw hex z hz
  constructor
  · intro hnd
    obtain ⟨z, hz⟩ := hgeom
    obtain ⟨q, hq, _⟩ := existsUnique_globalType_of_geometricExtensions hp named(A)
      hhom hcountable.le hA hM hqe a ha haS w hw hex
    have hinv : CompleteTypeSpace.IsInvariantOver named(A) q := fun σ hfix φ =>
      globalType_of_geometricExtensions_invariant hp named(A) hhom hcountable.le hA hM hqe
        a ha haS w hw hex q hq σ hfix φ
    obtain ⟨_, _, hunique⟩ := CompleteTypeSpace.existsUnique_nondividingExtension_of_invariant
      hsat hhom hcountable hAD hAB hA hD hB hpreserved criterion hstationarity hinv
    have hqB : restrictTo(B) q = CompleteTypeSpace.realizedType M₀ named(B) z :=
      HasGeometricSupplementRestrictions.parameterRestriction_realizedType hp named(B) inc (fun _ _ => rfl) hq hz
    have hrestriction (y : Assignments) :
        CompleteTypeSpace.subsetRestriction hAB (CompleteTypeSpace.realizedType M₀ named(B) y) =
          CompleteTypeSpace.realizedType M₀ named(A) y :=
      CompleteTypeSpace.parameterRestriction_realizedType inc M₀ named(B) y
    have hzA : CompleteTypeSpace.subsetRestriction hAB (CompleteTypeSpace.realizedType M₀ named(B) z) =
        restrictTo(A) q := by
      rw [← hqB, CompleteTypeSpace.subsetRestriction_restrictGlobal]
    have hwA : CompleteTypeSpace.subsetRestriction hAB (CompleteTypeSpace.realizedType M₀ named(B) w) =
        restrictTo(A) q :=
      (hrestriction w).trans ((Subtype.ext hz.1).trans ((hrestriction z).symm.trans hzA))
    have heq := (hunique _ ⟨hzA, nondividing_of_geometric hz⟩).trans (hunique _ ⟨hwA, hnd⟩).symm
    exact (isGeometricExtension_of_completeProfile_eq hp named(A) named(B) inc (fun _ _ => rfl)
      hhom hcountable.le hA hB hM hqe a ha haS hz (congrArg Subtype.val heq)).2
  · intro h
    exact nondividing_of_geometric ⟨rfl, h⟩

/-- The finite-tuple criterion on an atomless strictly localizable
base, with its geometric realizations supplied by saturation. -/
theorem realizedType_doesNotDivideOverInExtensions_iff_kernel_and_residual_of_strictLocalization
    {A B D : ∀ r : BallRadius, Set (ClosedBall (p.Space μ) r)}
    (hAB : ∀ r, A r ⊆ B r) (hAD : ∀ r, A r ⊆ D r)
    {κ : Cardinal.{v}} (hsat : IsSaturated M₀ κ) (hhom : IsStronglyHomogeneous Model κ)
    (hcountable : Cardinal.aleph0 < κ)
    (hA : Cardinal.mk (Σ r, LiftedSubsetNames Model A r) < κ)
    (hB : Cardinal.mk (Σ r, LiftedSubsetNames Model B r) < κ)
    (hD : Cardinal.mk (Σ r, LiftedSubsetNames Model D r) < κ)
    (hpreserved : ∀ σ : Isomorphism M₀ M₀, σ.Fixes A → ∀ r x, x ∈ D r → σ r x ∈ D r)
    (criterion : CompleteTypeSpace.ExactValueInvariantExtensionCriterion (U := Model) named(A) named(D) Γ)
    (hstationarity : ∀ {r s : CompleteTypeSpace M₀ (fun _ x => x) Γ},
      CompleteTypeSpace.IsInvariantOver named(D) r → CompleteTypeSpace.IsInvariantOver named(D) s →
      restrictTo(D) r = restrictTo(D) s → r = s)
    (localization : Axioms2.StrictLocalization μ)
    (hμ : IsAtomlessMeasure μ) (hinterval : interval.Contains p)
    (hessential : p.HasEssentialRange μ (Set.Icc interval.lower interval.upper))
    (hbound : (2 : ℝ≥0∞) ^ interval.upper ≤ (parameters.k₀ : ℝ≥0∞))
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (a : p.Space μ) (ha : 0 ≤ a) (haS : a ∈ latticeOf(A))
    (w : Assignments) (hw : ∀ i, (assignmentParameterBandPart latticeOf(A) w i).1 ∈ principalBand a) :
    CompleteTypeSpace.DoesNotDivideOverInExtensions (U := Model) named(A)
      (CompleteTypeSpace.realizedType M₀ named(B) w) ↔
    (∀ i, (assignmentParameterBandResidual latticeOf(A) w i).1 ∈ latticeDisjointComplement latticeOf(B)) ∧
      concreteAnchoredKernel (parameterConditioning a named(B)) a (assignmentParameterBandPart latticeOf(A) w)
        =ᵐ[anchorMeasure μ p a.1]
      concreteAnchoredKernel (parameterConditioning a named(A)) a (assignmentParameterBandPart latticeOf(A) w) := by
  have hM := Axioms2.strictlyLocalizable_standard_models parameters p μ hp
    localization interval hμ hinterval hessential
  obtain ⟨ra, hra⟩ := exists_ballRadius_ge ‖a‖
  let anchor : ClosedBall (p.Space μ) ra := ⟨a, hra⟩
  have hex (F : Finset (Σ r, (M₀).Carrier r)) :
      ∃ z : Assignments,
        IsGeometricExtension hp named(A) (supplementParameter (M := M₀) named(A) F) a w z :=
    exists_isGeometricExtension_of_strictLocalization hp localization hμ hinterval hessential hbound
      hsat hcountable.le hqe (supplementParameter named(A) F) (fun _ x => .inl x)
      hA (supplementNames_small hcountable.le hA F) anchor ha haS w hw
  have hgeom : ∃ z : Assignments, IsGeometricExtension hp named(A) named(B) a w z :=
    exists_isGeometricExtension_of_strictLocalization hp localization hμ hinterval hessential hbound
      hsat hcountable.le hqe named(B) (CompleteTypeSpace.subsetNameInclusion (U := Model) hAB)
      hA hB anchor ha haS w hw
  exact realizedType_doesNotDivideOverInExtensions_iff_kernel_and_residual hp hAB hAD
    hsat hhom hcountable hA hB hD hpreserved criterion hstationarity hM hqe a ha haS w hw hex hgeom

end ConditionalKernelsNondividing
