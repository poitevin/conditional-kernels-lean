import ConditionalKernelsNondividing.ExpandedCodeNames
import ConditionalKernelsNondividing.NamedCodeTransfer
import ConditionalKernelsNondividing.IndexedRealRestriction
import ConditionalKernelsNondividing.DecodedIndexedTypes

/-! Decoded indexed real types retain their ACTUAL mixed base diagram.
Only object-code coordinates are adjoined to the base names. -/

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

local notation "codeCtx" => countableCodeArrayContext F Ξ enumeration
local notation "realCtx" => (fun n : ℕ => (Sum.inl (codeCtx n) : L.SortType ⊕ ι))
local notation "V" => expandStructure F U δ h

/-- A realizing real restriction of Q has exactly Q's expanded finite
types; this includes ALL mixed source parameters. -/
theorem typeOverExpansion_finiteType_eq
    (Q : IndexedGlobalType (V).toPrestructure (realCtx))
    (e : ElementaryEmbedding U.toPrestructure N) (tuple : Tuple codeCtx N)
    (hreal : ∀ n indices, typeOfElementaryExtension (parameter := fun _ a => a) e
      (fun j => tuple (indices j)) =
        (restrictRealIndexedType F δ h hδ Q).finiteType n indices)
    (n : ℕ) (indices : Fin n → ℕ) :
    typeOfElementaryExtension (parameter := fun _ a => a) (elementaryEmbed F δ h e hδ)
      (realAssignment F (extendDistances F δ h e) (h.extend e) (fun j => tuple (indices j))) =
      Q.finiteType n indices := by
  change typeOverExpansionInExtension F δ h hδ e (fun j => tuple (indices j)) = _
  rw [← interpretType_typeOfElementaryExtension, hreal]
  exact interpretType_restrictRealType F δ h hδ (Q.finiteType n indices)

/-- Decoding preserves the full ACTUAL restriction to any small mixed
base D. No real code for any D-parameter is supplied or supported in A. -/
theorem typeOfDecodedCodeArray_restrict_mixedBase
    {κ : Cardinal.{max u v w a x}} (hsat : IsSaturated (V).toPrestructure κ)
    (hκ : Cardinal.aleph0 < κ)
    (D : ∀ s, Set ((V).Carrier s))
    (hD : Cardinal.mk (Σ s, LiftedSubsetNames V D s) < κ)
    (Q : IndexedGlobalType (V).toPrestructure (realCtx))
    (e : ElementaryEmbedding U.toPrestructure N) (tuple : Tuple codeCtx N)
    (hreal : ∀ n indices, typeOfElementaryExtension (parameter := fun _ a => a) e
      (fun j => tuple (indices j)) =
        (restrictRealIndexedType F δ h hδ Q).finiteType n indices)
    (original : ∀ j, ValueCode F U.toPrestructure (Ξ j))
    (hbase : ∀ n indices,
      parameterRestriction (liftedSubsetParameter V D) (V).toPrestructure (fun _ a => a)
        (Q.finiteType n indices) =
      realizedType (V).toPrestructure (liftedSubsetParameter V D)
        (fun j => show (V).Carrier (realCtx (indices j)) from
          countableCodeArrayTuple F Ξ enumeration original (indices j))) :
    parameterRestriction (liftedSubsetParameter V D) (V).toPrestructure (fun _ a => a)
      (typeOfDecodedCodeArray F δ h hδ Ξ enumeration e tuple) =
      realizedType (V).toPrestructure (liftedSubsetParameter V D) (realizeCodes F δ h original) := by
  let E := elementaryEmbed F δ h e hδ
  let B := LiftedSubsetNames V D
  let base := liftedSubsetParameter V D
  let AllNames : (signature F).SortType → Type (max u v w a x) :=
    CountableTupleNames.{max u a, max u v a, max u w a, max v w x} B realCtx
  let W := expand F (extendDistances F δ h e) (h.extend e)
  let source : ∀ s, AllNames s → W.Carrier s :=
    countableNamedParameters (M := W) (fun s p => E s (base s p)) (Γ := realCtx)
      (fun i => show W.Carrier (realCtx i) from tuple i)
  let target : ∀ s, AllNames s → (V).Carrier s :=
    countableNamedParameters (M := (V).toPrestructure) base (Γ := realCtx)
      (fun i => show (V).Carrier (realCtx i) from countableCodeArrayTuple F Ξ enumeration original i)
  have hnames : Cardinal.mk (Σ s, AllNames s) < κ :=
    countableTupleNames_small hκ hD (realCtx)
  have hnamed : ParameterInterpretationsHaveSameType
      (expand F (extendDistances F δ h e) (h.extend e)) (V).toPrestructure source target := by
    apply ParameterInterpretationsHaveSameType.symm
    exact IndexedGlobalType.namedParameters_sameType_of_restriction.{max u a, max u v a,
      max u w a, x, y, max v w x} Q E (fun i => show W.Carrier (realCtx i) from tuple i)
      (typeOverExpansion_finiteType_eq F δ h hδ Ξ enumeration Q e tuple hreal)
      base (fun i => show (V).Carrier (realCtx i) from countableCodeArrayTuple F Ξ enumeration original i)
      hbase
  have htuples := parameterizedTuples_sameType_of_namedCodeCoordinates F
    (extendDistances F δ h e) (h.extend e) (hδ.extend h e) δ h hδ hsat
    source target hnames hnamed (decodeCountableCodeArray F Ξ enumeration tuple) original
    (decodedCoordinateName.{u, v, w, a, max v w x} F Ξ enumeration B)
    (fun j n => value_decodedCoordinateName.{u, v, w, a, y, max v w x} F Ξ enumeration B
      (extendDistances F δ h e) (h.extend e) (fun s p => E s (base s p)) tuple j n)
    (fun j n => by
      simpa only [decodeCountableCodeArray_tuple] using
        value_decodedCoordinateName.{u, v, w, a, x, max v w x} F Ξ enumeration B δ h base
          (countableCodeArrayTuple F Ξ enumeration original) j n)
  apply CompleteTypeSpace.ext
  intro φ
  have hv := htuples.formulaValue_eq (φ.reindexParameters (fun _ p => Sum.inl p))
  change (φ.reindexParameters (fun _ p => Sum.inl p)).value
      (expand F (extendDistances F δ h e) (h.extend e)) source
      (realizeCodes F (extendDistances F δ h e) (h.extend e)
        (decodeCountableCodeArray F Ξ enumeration tuple)) =
    (φ.reindexParameters (fun _ p => Sum.inl p)).value (V).toPrestructure target
      (realizeCodes F δ h original) at hv
  exact (φ.value_reindexParameters base
    (expand F (extendDistances F δ h e) (h.extend e)) (fun s p => E s p) _).trans
      (by simpa only [ParameterizedFormula.value_reindexParameters, source, target,
        countableNamedParameters] using hv)

end
end ContinuousLogic.CountableDefinableMetricQuotientFamily
