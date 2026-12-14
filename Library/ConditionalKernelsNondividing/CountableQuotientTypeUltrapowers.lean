import ConditionalKernelsNondividing.CountableCodeParameters

/-! Realizing mixed quotient types in expansions of completed real ultrapowers. -/

namespace ContinuousLogic.CountableDefinableMetricQuotientFamily

noncomputable section

open Filter Set
open scoped Topology

universe u v w a x z

variable {L : Signature.{u, v, w}} {ι : Type a} (F : Schema L ι)
  (U : Structure.{u, v, w, x} L)

local notation "Real" => Structure.toPrestructure U

/-- Every finite mixed real/imaginary complete type is realized by full codes in the
quotient expansion of a completed real ultrapower. Uncountable source saturation supplies
codes for the source tuples and parameters; the named parameter family need not be small.
This is an external realization theorem, not a saturation assertion about the source expansion. -/
theorem exists_realizedProfile_realUltrapower_of_isSaturated
    {κ : Cardinal.{max u v w x}} (hsat : IsSaturated Real κ) (hκ : Cardinal.aleph0 < κ)
    (δ : Distances F Real) (h : Approximates F δ) (hδ : IsPseudometric F δ)
    {Names : (signature F).SortType → Type z} {k : ℕ} {Ξ : Context (signature F) k}
    (parameter : ∀ s, Names s → (expand F δ h).Carrier s)
    (p : CompleteTypeSpace (expand F δ h) parameter Ξ) :
    let V := CompleteTypeSpace.realizingUltrafilter p
    let e := ReducedProduct.diagonalCompletedElementaryEmbedding V Real
    ∃ codes : ∀ j, ValueCode F
        (Structure.toPrestructure (ReducedProduct.completedReducedProduct V (fun _ => Real))) (Ξ j),
      realizedCompleteTypeProfile (expand F (extendDistances F δ h e) (h.extend e))
        (fun s name => embed F δ h hδ e s (parameter s name))
        (realizeCodes F (extendDistances F δ h e) (h.extend e) codes) = p.1 := by
  dsimp only
  let V := CompleteTypeSpace.realizingUltrafilter p
  have hcodes (profile : CompleteTypeProfile (signature F) Names Ξ) :
      ∃ codes : ∀ j, ValueCode F Real (Ξ j),
        realizeCodes F δ h codes = CompleteTypeSpace.tupleForRealizedProfile
          (M := expand F δ h) (parameter := parameter) profile :=
    realizeCodes_surjective_of_isSaturated F hsat hκ δ h hδ Ξ _
  choose objects hobjects using hcodes
  refine ⟨internalCodes F V Real objects, ?_⟩
  funext φ
  rw [realizedCompleteTypeProfile_apply,
    parameterizedFormula_value_internalCodes_of_isSaturated F V U hsat hκ δ h hδ parameter φ objects]
  have hsource :
      (fun profile => φ.value (expand F δ h) parameter (realizeCodes F δ h (objects profile))) =
        (fun profile => φ.value (expand F δ h) parameter
          (CompleteTypeSpace.tupleForRealizedProfile
            (M := expand F δ h) (parameter := parameter) profile)) := by
    funext profile
    rw [hobjects profile]
  rw [hsource]
  apply Ultralimit.eq_of_tendsto
  exact (continuous_apply φ).continuousAt.tendsto.comp
    (CompleteTypeSpace.tendsto_realizedProfile_approximatingTuple p)

/-- The same real-ultrapower codes realize the complete rational-condition type of the
expanded type-space point, including imaginary object variables and named parameters. -/
theorem exists_completeType_realUltrapower_of_isSaturated
    {κ : Cardinal.{max u v w x}} (hsat : IsSaturated Real κ) (hκ : Cardinal.aleph0 < κ)
    (δ : Distances F Real) (h : Approximates F δ) (hδ : IsPseudometric F δ)
    {Names : (signature F).SortType → Type z} {k : ℕ} {Ξ : Context (signature F) k}
    (parameter : ∀ s, Names s → (expand F δ h).Carrier s)
    (p : CompleteTypeSpace (expand F δ h) parameter Ξ) :
    let V := CompleteTypeSpace.realizingUltrafilter p
    let e := ReducedProduct.diagonalCompletedElementaryEmbedding V Real
    ∃ codes : ∀ j, ValueCode F
        (Structure.toPrestructure (ReducedProduct.completedReducedProduct V (fun _ => Real))) (Ξ j),
      TuplePartialType.completeType (expand F (extendDistances F δ h e) (h.extend e))
        (fun s name => embed F δ h hδ e s (parameter s name))
        (realizeCodes F (extendDistances F δ h e) (h.extend e) codes) =
          CompleteTypeProfile.conditionType p.1 := by
  obtain ⟨codes, hc⟩ := exists_realizedProfile_realUltrapower_of_isSaturated F U hsat hκ δ h hδ parameter p
  refine ⟨codes, ?_⟩
  rw [← CompleteTypeProfile.conditionType_realizedCompleteTypeProfile, hc]

end

end ContinuousLogic.CountableDefinableMetricQuotientFamily
