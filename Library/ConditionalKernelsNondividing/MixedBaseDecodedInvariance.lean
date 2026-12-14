import ConditionalKernelsNondividing.InvariantDecodedTypes
import ConditionalKernelsNondividing.IndexedRealRestriction

/-! Decoding preserves invariance over arbitrary MIXED bases. The real
indexed type is obtained by restricting an indexed type in the expansion;
no real support for the mixed base is required. -/

namespace ContinuousLogic.CountableDefinableMetricQuotientFamily

open CompleteTypeSpace
open CountableDefinableMetricQuotient (Tuple)

noncomputable section

universe u v w a x y

variable {L : Signature.{u, v, w}} {ι : Type a} {U : Structure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L}
    (F : Schema L ι) (δ : Distances F U.toPrestructure) (h : Approximates F δ)
    (hδ : IsPseudometric F δ)
    {k : ℕ} (Ξ : Context (signature F) k) (enumeration : ℕ ≃ Fin k × ℕ)

local notation "Γ" => countableCodeArrayContext F Ξ enumeration
local notation "V" => expandStructure F U δ h

include hδ in
/-- A fixed expanded real-coordinate type has a real restriction fixed
by the real part of that same expanded automorphism. -/
theorem restrictRealType_fixed_of_expanded_fixed
    {n : ℕ} {Ω : Context L n}
    (Q : OverModel (V).toPrestructure (Sum.inl ∘ Ω))
    (τ : Isomorphism (V).toPrestructure (V).toPrestructure)
    (hQ : pullbackAlong (ElementaryEmbedding.ofIsomorphism τ) Q = Q) :
    pullbackAlong (ElementaryEmbedding.ofIsomorphism (restrictAutomorphism F δ h τ))
      (restrictRealType F δ h Q) = restrictRealType F δ h Q := by
  apply (interpretType_fixed_iff F δ h hδ _ _).mp
  rw [interpretType_restrictRealType, mapAutomorphism_restrictAutomorphism]
  exact hQ

/-- Decode any realizing real code tuple of an expanded indexed type.
Finite invariance over an arbitrary mixed D passes to the mixed decoded
global type on ALL parameter values. D need not have real codes in A,
be small, or be algebraically closed. -/
theorem typeOfDecodedCodeArray_isInvariantOver_mixedBase
    (Q : IndexedGlobalType (V).toPrestructure (Sum.inl ∘ Γ))
    (e : ElementaryEmbedding U.toPrestructure N) (tuple : Tuple Γ N)
    (hreal : ∀ n indices, typeOfElementaryExtension (parameter := fun _ a => a) e
      (fun j => tuple (indices j)) =
        (restrictRealIndexedType F δ h hδ Q).finiteType n indices)
    (codes : ∀ s, (V).Carrier s → ValueCode F U.toPrestructure s)
    (hcodes : ∀ s p, realizeValueCode F δ h (codes s p) = p)
    (D : ∀ s, Set ((V).Carrier s))
    (hQ : ∀ n indices, IsInvariantOver (liftedSubsetParameter V D) (Q.finiteType n indices)) :
    IsInvariantOver (liftedSubsetParameter V D)
      (typeOfDecodedCodeArray F δ h hδ Ξ enumeration e tuple) := by
  intro τ hτ
  let σ := restrictAutomorphism F δ h τ
  let q := restrictRealIndexedType F δ h hδ Q
  have hfixed : ∀ n indices, pullbackAlong (ElementaryEmbedding.ofIsomorphism σ)
      (q.finiteType n indices) = q.finiteType n indices := by
    intro n indices
    apply restrictRealType_fixed_of_expanded_fixed F δ h hδ (Q.finiteType n indices) τ
    apply CompleteTypeSpace.ext
    intro φ
    rw [pullbackAlong_val]
    exact hQ n indices τ hτ φ
  have hdecoded := typeOfDecodedCodeArray_fixed_of_namedDiagram F δ h hδ Ξ enumeration
    e tuple codes hcodes σ (q.namedParameters_sameType_of_invariant e tuple hreal
      (fun s (p : ULift.{u} (U.Carrier s)) => p.down) σ hfixed)
  dsimp only [σ] at hdecoded
  rw [mapAutomorphism_restrictAutomorphism] at hdecoded
  intro φ
  have hv := congrFun (congrArg Subtype.val hdecoded) φ
  rw [pullbackAlong_val] at hv
  exact hv

end
end ContinuousLogic.CountableDefinableMetricQuotientFamily
