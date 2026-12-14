import ConditionalKernelsNondividing.CanonicalParameterFamilies

/-! The exact size of the imaginary canonical-parameter family is the formula-schema index size. -/

namespace ContinuousLogic.CompleteTypeSpace.CanonicalBaseRepresentation

open CountableDefinableMetricQuotientFamily

noncomputable section

universe u v w x

variable {L : Signature.{u, v, w}} {U : Structure.{u, v, w, x} L}
  {n : ℕ} {Γ : Context L n} {q : OverModel U.toPrestructure Γ}
  (R : CanonicalBaseRepresentation q)

local notation "V" => expandStructure R.schema U R.distances R.approximates

/-- Exactly one canonical-parameter name occurs in each imaginary formula-schema sort,
while every original real sort contributes no names. -/
def canonicalParameterNamesEquiv :
    (Σ s, LiftedSubsetNames V R.canonicalParameterFamily s) ≃
      ULift.{max u v w x} (FormulaSchema Γ) where
  toFun i := match i with
    | ⟨.inl _, a⟩ => False.elim a.down.2
    | ⟨.inr θ, _⟩ => ULift.up θ
  invFun θ := ⟨.inr θ.down, ULift.up ⟨R.canonicalParameter θ.down, Set.mem_singleton _⟩⟩
  left_inv := by
    rintro ⟨s, a⟩
    cases s with
    | inl r => exact False.elim a.down.2
    | inr θ =>
      refine Sigma.ext rfl (heq_of_eq ?_)
      apply ULift.ext
      apply Subtype.ext
      exact (show a.down.1 = R.canonicalParameter θ from a.down.2).symm
  right_inv := by
    rintro ⟨θ⟩
    rfl

/-- The canonical family has the lifted cardinality of the formula-schema index set. -/
theorem mk_liftedCanonicalParameterFamily :
    Cardinal.mk (Σ s, LiftedSubsetNames V R.canonicalParameterFamily s) =
      Cardinal.lift.{max u v w x} (Cardinal.mk (FormulaSchema Γ)) := by
  simpa only [Cardinal.mk_uLift] using Cardinal.mk_congr R.canonicalParameterNamesEquiv

/-- Canonical-family smallness depends only on the signature and object-variable context. -/
theorem canonicalParameterFamily_small_iff {κ : Cardinal.{max u v w x}} :
    Cardinal.mk (Σ s, LiftedSubsetNames V R.canonicalParameterFamily s) < κ ↔
      Cardinal.lift.{max u v w x} (Cardinal.mk (FormulaSchema Γ)) < κ := by
  rw [R.mk_liftedCanonicalParameterFamily]

/-- The real/imaginary interdefinability criterion can use an explicit formula-schema
cardinal bound in place of an assumption about the chosen canonical parameters. -/
theorem definableClosure_realImage_eq_canonicalParameterFamily_of_schemaSmall
    {κ : Cardinal.{max u v w x}}
    (hsat : IsSaturated R.expansion κ) (hhom : IsStronglyHomogeneous V κ)
    (hcountable : Cardinal.aleph0 < κ)
    (S : ∀ s, Set (U.Carrier s)) [Countable (Σ s, LiftedSubsetNames U S s)]
    (hschemas : Cardinal.lift.{max u v w x} (Cardinal.mk (FormulaSchema Γ)) < κ)
    (hstabilizer : ∀ σ : Isomorphism U.toPrestructure U.toPrestructure,
      (∀ φ : ParameterizedFormula L U.Carrier Γ,
        q.1 (φ.reindexParameters (fun s a => σ s a)) = q.1 φ) ↔ σ.Fixes S) :
    definableClosure V (ConditionalKernelsNondividing.sortedParameterImage (M := U) (N := V)
      Sum.inl (fun _ a => a) S) = definableClosure V R.canonicalParameterFamily :=
  R.definableClosure_realImage_eq_canonicalParameterFamily hsat hhom hcountable S
    (R.canonicalParameterFamily_small_iff.mpr hschemas) hstabilizer

end

end ContinuousLogic.CompleteTypeSpace.CanonicalBaseRepresentation
