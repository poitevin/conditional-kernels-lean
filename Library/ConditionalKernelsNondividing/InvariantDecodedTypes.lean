import ConditionalKernelsNondividing.DecodedIndexedTypes
import ConditionalKernelsNondividing.CountableQuotientStationarity

/-! Real-base invariance passes from an indexed real code type to its decoded mixed type. -/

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

/-- A realizing indexed code tuple whose finite types are invariant over a real
base decodes to a mixed global type invariant over that same base in the expansion.
All expansion automorphisms are covered by their real restrictions. -/
theorem typeOfDecodedCodeArray_isInvariantOver_realBase
    (q : IndexedGlobalType U.toPrestructure Γ)
    (e : ElementaryEmbedding U.toPrestructure N) (tuple : Tuple Γ N)
    (hreal : ∀ n indices, typeOfElementaryExtension (parameter := fun _ a => a) e
      (fun j => tuple (indices j)) = q.finiteType n indices)
    (codes : ∀ s, (V).Carrier s → ValueCode F U.toPrestructure s)
    (hcodes : ∀ s p, realizeValueCode F δ h (codes s p) = p)
    {A : ∀ s, Set (U.Carrier s)}
    (hq : ∀ n indices, IsInvariantOver (liftedSubsetParameter U A) (q.finiteType n indices)) :
    IsInvariantOver (liftedSubsetParameter V (realBase F δ h A))
      (typeOfDecodedCodeArray F δ h hδ Ξ enumeration e tuple) := by
  intro τ hτ
  let σ := restrictAutomorphism F δ h τ
  have hσ : σ.Fixes A := restrictAutomorphism_fixes F δ h τ
    (fun s p hp => hτ s (ULift.up ⟨p, hp⟩))
  have hfixed : ∀ n indices, pullbackAlong (ElementaryEmbedding.ofIsomorphism σ)
      (q.finiteType n indices) = q.finiteType n indices := by
    intro n indices
    apply CompleteTypeSpace.ext
    intro φ
    rw [pullbackAlong_val]
    exact hq n indices σ (fun s p => hσ s p.down.1 p.down.2) φ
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
