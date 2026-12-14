import ConditionalKernelsNondividing.IndexedNamedDiagrams
import ConditionalKernelsNondividing.ParameterizedCodeTransfer

/-! Global mixed types obtained by decoding a countable indexed real realization. -/

namespace ContinuousLogic.CountableDefinableMetricQuotientFamily

open CompleteTypeSpace
open CountableDefinableMetricQuotient (Tuple)

noncomputable section

universe u v w a x y

variable {L : Signature.{u, v, w}} {ι : Type a}
    {M : Prestructure.{u, v, w, x} L} {N : Prestructure.{u, v, w, y} L}
    (F : Schema L ι) (δ : Distances F M) (h : Approximates F δ) (hδ : IsPseudometric F δ)

/-- A code-preserving elementary lift commutes with realization of every full code. -/
theorem realizeValueCode_map_of_isCodeLift
    {δN : Distances F N} {hN : Approximates F δN}
    (e : ElementaryEmbedding M N) (E : Embedding (expand F δ h) (expand F δN hN))
    (he : IsCodeLift e E) {s : (signature F).SortType} (c : ValueCode F M s) :
    realizeValueCode F δN hN (mapValueCode F e c) = E s (realizeValueCode F δ h c) := by
  cases s with
  | inl r => exact (he.1 r c).symm
  | inr i => exact (he.2 i c).symm

variable {k : ℕ} (Ξ : Context (signature F) k) (enumeration : ℕ ≃ Fin k × ℕ)

local notation "Γ" => countableCodeArrayContext F Ξ enumeration
local notation "E₀" => expand F δ h

/-- The global mixed type of the decoded code array in a real elementary extension. -/
def typeOfDecodedCodeArray (e : ElementaryEmbedding M N) (tuple : Tuple Γ N) : OverModel E₀ Ξ :=
  typeOfElementaryExtension (parameter := fun _ p => p) (elementaryEmbed F δ h e hδ)
    (realizeCodes F (extendDistances F δ h e) (h.extend e)
      (decodeCountableCodeArray F Ξ enumeration tuple))

/-- Invariance of the full named real code diagram implies invariance of the decoded
mixed type. Full codes for the source parameters are explicit inputs; no source
saturation or stability hypothesis is used by this transfer theorem. -/
theorem typeOfDecodedCodeArray_fixed_of_namedDiagram
    (e : ElementaryEmbedding M N) (tuple : Tuple Γ N)
    (codes : ∀ s, (E₀).Carrier s → ValueCode F M s)
    (hcodes : ∀ s p, realizeValueCode F δ h (codes s p) = p)
    (σ : Isomorphism M M)
    (hsame : ParameterInterpretationsHaveSameType N N
      (countableNamedParameters.{u, v, w, y, x}
        (fun s (p : ULift.{u} (M.Carrier s)) => e s p.down) tuple)
      (countableNamedParameters.{u, v, w, y, x}
        (fun s (p : ULift.{u} (M.Carrier s)) => e s (σ s p.down)) tuple)) :
    pullbackAlong (ElementaryEmbedding.ofIsomorphism (mapAutomorphism F δ h hδ σ))
      (typeOfDecodedCodeArray F δ h hδ Ξ enumeration e tuple) =
        typeOfDecodedCodeArray F δ h hδ Ξ enumeration e tuple := by
  let B : L.SortType → Type (max u x) := fun s => ULift.{u} (M.Carrier s)
  let prefixNames (s : (signature F).SortType) (p : (E₀).Carrier s) (stage : ℕ) :
      Assignment B (codeContext F stage s) := fun j => ULift.up (truncateCode F stage (codes s p) j)
  let E := elementaryEmbed F δ h e hδ
  let τ := mapAutomorphism F δ h hδ σ
  let eσ := e.comp (ElementaryEmbedding.ofIsomorphism σ)
  let mapped : ∀ s, (E₀).Carrier s → ValueCode F N s := fun s p => mapValueCode F e (codes s p)
  let twisted : ∀ s, (E₀).Carrier s → ValueCode F N s := fun s p => mapValueCode F eσ (codes s p)
  have hmap : (fun s p => realizeValueCode F (extendDistances F δ h e) (h.extend e) (mapped s p)) =
      (fun s p => E s p) := by
    funext s p
    exact (realizeValueCode_map_of_isCodeLift F δ h e E.toEmbedding (embed_isCodeLift hδ e)
      (codes s p)).trans (congrArg (E s) (hcodes s p))
  have htwist : (fun s p => realizeValueCode F (extendDistances F δ h e) (h.extend e) (twisted s p)) =
      (fun s p => E s (τ s p)) := by
    funext s p
    exact (realizeValueCode_map_of_isCodeLift F δ h eσ (E.toEmbedding.comp τ.toEmbedding)
      ((embed_isCodeLift hδ e).comp (mapAutomorphism_isCodeLift F δ h hδ σ)) (codes s p)).trans
        (congrArg (fun p => E s (τ s p)) (hcodes s p))
  apply CompleteTypeSpace.ext
  intro φ
  rw [pullbackAlong_val]
  have heval := parameterizedFormula_value_decodedCodes_eq F Ξ enumeration B prefixNames
    (extendDistances F δ h e) (h.extend e) (hδ.extend h e)
    (extendDistances F δ h e) (h.extend e) (hδ.extend h e)
    (fun s p => e s p.down) (fun s p => e s (σ s p.down)) tuple tuple hsame mapped twisted
    (fun s p stage j => (congrFun (truncateCode_mapValueCode_eq F e stage (codes s p)) j).symm)
    (fun s p stage j => (congrFun (truncateCode_mapValueCode_eq F eσ stage (codes s p)) j).symm) φ
  rw [hmap, htwist] at heval
  change (φ.reindexParameters (fun s p => τ s p)).value
    (expand F (extendDistances F δ h e) (h.extend e)) (fun s p => E s p)
      (realizeCodes F (extendDistances F δ h e) (h.extend e)
        (decodeCountableCodeArray F Ξ enumeration tuple)) = _
  exact (φ.value_reindexParameters (fun s p => τ s p)
    (expand F (extendDistances F δ h e) (h.extend e)) (fun s p => E s p) _).trans heval.symm

end

end ContinuousLogic.CountableDefinableMetricQuotientFamily
