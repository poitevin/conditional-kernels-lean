import ConditionalKernelsNondividing.InvariantDecodedTypes

/-! Decoded indexed extensions preserve types over mixed parameters with supported real codes. -/

namespace ContinuousLogic.CountableDefinableMetricQuotientFamily

open CompleteTypeSpace
open CountableDefinableMetricQuotient (Tuple)

noncomputable section

universe u v w a x y

variable {L : Signature.{u, v, w}} {ι : Type a} {U : Structure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L}
    (F : Schema L ι) (δ : Distances F U.toPrestructure) (h : Approximates F δ)
    (hδ : IsPseudometric F δ)

local notation "V" => expandStructure F U δ h

/-- Every finite truncation stays in a real base containing the full code. -/
theorem CodeIn.truncate_mem {A : ∀ s, Set (U.Carrier s)}
    {s : (signature F).SortType} {code : ValueCode F U.toPrestructure s}
    (hc : CodeIn F A code) (stage : ℕ) (j : Fin (codeArity F stage s)) :
    truncateCode F stage code j ∈ A (codeContext F stage s j) := by
  cases s with
  | inl r => exact hc 0
  | inr i => exact hc j.val

/-- Name the finite prefixes of any supported real or imaginary code in A. -/
def supportedCodePrefixNames (A : ∀ s, Set (U.Carrier s))
    {s : (signature F).SortType} (code : ValueCode F U.toPrestructure s) (hc : CodeIn F A code)
    (stage : ℕ) : Assignment (LiftedSubsetNames U A) (codeContext F stage s) :=
  fun j => ULift.up ⟨truncateCode F stage code j, hc.truncate_mem F stage j⟩

set_option maxHeartbeats 1500000 in
/-- If the real indexed type extends the original diagram over A, then its
decoded mixed type extends the original mixed type over every parameter family
whose chosen full real codes lie in A. The named parameters may be imaginary. -/
theorem typeOfDecodedCodeArray_restrict_codedParameters
    {k : ℕ} (Ξ : Context (signature F) k) (enumeration : ℕ ≃ Fin k × ℕ)
    (original : ∀ j, ValueCode F U.toPrestructure (Ξ j))
    (q : IndexedGlobalType U.toPrestructure (countableCodeArrayContext F Ξ enumeration))
    (e : ElementaryEmbedding U.toPrestructure N)
    (tuple : Tuple (countableCodeArrayContext F Ξ enumeration) N)
    (hreal : ∀ n indices, typeOfElementaryExtension (parameter := fun _ a => a) e
      (fun j => tuple (indices j)) = q.finiteType n indices)
    {A : ∀ s, Set (U.Carrier s)}
    (hbase : ∀ n indices,
      parameterRestriction (liftedSubsetParameter U A) U.toPrestructure (fun _ a => a)
        (q.finiteType n indices) =
      realizedType U.toPrestructure (liftedSubsetParameter U A)
        (fun j => countableCodeArrayTuple F Ξ enumeration original (indices j)))
    {Names : (signature F).SortType → Type (max u v w a x)}
    (parameter : ∀ s, Names s → (V).Carrier s)
    (code : ∀ s, Names s → ValueCode F U.toPrestructure s)
    (hcodes : ∀ s name, realizeValueCode F δ h (code s name) = parameter s name)
    (hcodeIn : ∀ s name, CodeIn F A (code s name)) :
    parameterRestriction parameter (V).toPrestructure (fun _ p => p)
      (typeOfDecodedCodeArray F δ h hδ Ξ enumeration e tuple) =
    realizedType (V).toPrestructure parameter
      (realizeCodes F δ h original) := by
  let E := elementaryEmbed F δ h e hδ
  let mapped := fun s name => mapValueCode F e (code s name)
  let prefixNames (s : (signature F).SortType) (name : Names s) (stage : ℕ) :=
    supportedCodePrefixNames F A (code s name) (hcodeIn s name) stage
  have hparam : (fun s name => realizeValueCode F δ h (code s name)) = parameter :=
    funext fun s => funext (hcodes s)
  have hmap : (fun s name => realizeValueCode F (extendDistances F δ h e) (h.extend e) (mapped s name)) =
      (fun s name => E s (parameter s name)) := by
    funext s name
    exact (realizeValueCode_map_of_isCodeLift F δ h e E.toEmbedding (embed_isCodeLift hδ e)
      (code s name)).trans (congrArg (E s) (hcodes s name))
  have hprefix (s : (signature F).SortType) (name : Names s) (stage : ℕ)
      (j : Fin (codeArity F stage s)) :
      liftedSubsetParameter U A _ (prefixNames s name stage j) = truncateCode F stage (code s name) j := rfl
  apply CompleteTypeSpace.ext
  intro φ
  have heval := parameterizedFormula_value_decodedCodes_eq.{u, v, w, a, x, y, max v w x, max u v w a x}
    F Ξ enumeration
    (LiftedSubsetNames U A) prefixNames δ h hδ
    (extendDistances F δ h e) (h.extend e) (hδ.extend h e)
    (liftedSubsetParameter U A) (fun s p => e s (liftedSubsetParameter U A s p))
    (countableCodeArrayTuple F Ξ enumeration original) tuple
    (IndexedGlobalType.namedParameters_sameType_of_restriction.{u, v, w, x, y, max v w x}
      q e tuple hreal (liftedSubsetParameter U A)
      (countableCodeArrayTuple F Ξ enumeration original) hbase)
    code mapped hprefix (fun s p stage j => by
      rw [truncateCode_mapValueCode_eq]
      exact congrArg (e _) (hprefix s p stage j)) φ
  rw [hparam, hmap, decodeCountableCodeArray_tuple] at heval
  change (φ.reindexParameters parameter).value
    (expand F (extendDistances F δ h e) (h.extend e)) (fun s p => E s p)
      (realizeCodes F (extendDistances F δ h e) (h.extend e)
        (decodeCountableCodeArray F Ξ enumeration tuple)) = _
  exact (φ.value_reindexParameters parameter
    (expand F (extendDistances F δ h e) (h.extend e)) (fun s p => E s p) _).trans heval.symm

end

end ContinuousLogic.CountableDefinableMetricQuotientFamily
