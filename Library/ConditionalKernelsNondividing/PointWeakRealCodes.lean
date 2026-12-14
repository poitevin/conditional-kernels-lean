import ConditionalKernelsNondividing.CodedPointWeakCode

/-! Singleton parameter names and trivial weak codes for real points. -/

namespace ContinuousLogic

noncomputable section

universe u v w a x

/-- A sorted singleton has countably many lifted names, even if the language
has arbitrarily many sorts. -/
theorem countable_liftedPointParameterNames {L : Signature.{u, v, w}}
    (U : Structure.{u, v, w, x} L) {s : L.SortType} (point : U.Carrier s) :
    Countable (Σ r, LiftedSubsetNames U (pointParameterFamily U point) r) := by
  let send (_ : Unit) : Σ r, LiftedSubsetNames U (pointParameterFamily U point) r :=
    ⟨s, ULift.up ⟨point, rfl⟩⟩
  have hsurj : Function.Surjective send := by
    rintro ⟨r, ⟨⟨value, he⟩⟩⟩
    change (⟨r, value⟩ : Σ t, U.Carrier t) = ⟨s, point⟩ at he
    cases he
    exact ⟨(), rfl⟩
  exact hsurj.countable

namespace CountableDefinableMetricQuotientFamily

variable {L : Signature.{u, v, w}} {ι : Type a} {U : Structure.{u, v, w, x} L}
    (F : Schema L ι) (δ : Distances F U.toPrestructure) (h : Approximates F δ)

local notation "V" => expandStructure F U δ h

/-- A real point has its own singleton as a countable real weak code, without
saturation, stability, or any assumptions on the quotient family. -/
theorem exists_countable_weakRealCode_realPoint (s : L.SortType) (point : U.Carrier s) :
    ∃ S : ∀ r, Set (U.Carrier r),
      Countable (Σ r, LiftedSubsetNames U S r) ∧
        IsWeakRealCode F δ h (s := .inl s) point S := by
  let S := pointParameterFamily U point
  refine ⟨S, countable_liftedPointParameterNames U point, ?_, ?_⟩
  · exact subset_definableClosure V (realBase F δ h S) (.inl s) rfl
  · intro t value hv
    cases t with
    | inl r =>
      have he : (⟨r, value⟩ : Σ t, U.Carrier t) = ⟨s, point⟩ := hv
      have hpoint : value ∈ pointParameterFamily V (show (V).Carrier (.inl s) from point) (.inl r) :=
        congrArg (fun p : Σ t, U.Carrier t => (⟨.inl p.1, p.2⟩ : Σ t, (V).Carrier t)) he
      exact subset_algebraicClosure V _ (.inl r) hpoint
    | inr i => exact False.elim hv

end CountableDefinableMetricQuotientFamily

end

end ContinuousLogic
