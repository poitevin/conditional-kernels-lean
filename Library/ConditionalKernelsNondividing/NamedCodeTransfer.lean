import ConditionalKernelsNondividing.NamedCodeDetermination

/-! Saturation transports mixed decoded tuples along a small named real
code diagram, retaining arbitrary additional MIXED parameter names. -/

namespace ContinuousLogic.CountableDefinableMetricQuotientFamily

noncomputable section

universe u v w a x y

variable {L : Signature.{u, v, w}} {ι : Type a} (F : Schema L ι)
  {M : Prestructure.{u, v, w, y} L} {U : Structure.{u, v, w, x} L}
  (δM : Distances F M) (hM : Approximates F δM) (hδM : IsPseudometric F δM)
  (δU : Distances F U.toPrestructure) (hU : Approximates F δU)
  (hδU : IsPseudometric F δU)

include hδM hδU in
/-- Agreement of a small full named code diagram transfers the ENTIRE
mixed tuple type, including every additional mixed parameter. The base
names themselves need not have real codes in any conditioning set. -/
theorem parameterizedTuples_sameType_of_namedCodeCoordinates
    {κ : Cardinal.{max u v w a x}}
    (hsat : IsSaturated (expand F δU hU) κ)
    {Names : (signature F).SortType → Type (max u v w a x)}
    (source : ∀ s, Names s → (expand F δM hM).Carrier s)
    (target : ∀ s, Names s → (expand F δU hU).Carrier s)
    (hsmall : Cardinal.mk (Σ s, Names s) < κ)
    (hsame : ParameterInterpretationsHaveSameType (expand F δM hM) (expand F δU hU) source target)
    {k : ℕ} {Ξ : Context (signature F) k}
    (c : ∀ j, ValueCode F M (Ξ j)) (d : ∀ j, ValueCode F U.toPrestructure (Ξ j))
    (names : ∀ j n, Names (.inl (fullCodeContext F (Ξ j) n)))
    (hsource : ∀ j n, source _ (names j n) = fullCodeTuple F (c j) n)
    (htarget : ∀ j n, target _ (names j n) = fullCodeTuple F (d j) n) :
    ParameterizedTuplesHaveSameType (expand F δM hM) (expand F δU hU) source target
      (realizeCodes F δM hM c) (realizeCodes F δU hU d) := by
  obtain ⟨b, hb⟩ := hsat.exists_parameterizedTuple_sameType_of_parameterSameType
    source target hsmall hsame (realizeCodes F δM hM c)
  have he : b = realizeCodes F δU hU d := by
    funext j
    exact lookup_eq_realizeCode_of_namedCoordinates F δM hM hδM δU hU hδU
      source target (realizeCodes F δM hM c) b hb (.ofIndex j)
      (c j) (d j) rfl (names j) (hsource j) (htarget j)
  exact Eq.mp (congrArg (fun tuple => ParameterizedTuplesHaveSameType
    (expand F δM hM) (expand F δU hU) source target (realizeCodes F δM hM c) tuple) he) hb

end
end ContinuousLogic.CountableDefinableMetricQuotientFamily
