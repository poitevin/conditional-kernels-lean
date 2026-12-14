import ConditionalKernelsNondividing.CodedPointWeakCode
import ConditionalKernelsNondividing.FiniteQuotientCountablePresentation
import ConditionalKernelsNondividing.QuotientRealClosures

/-! Definition 11.1 in the simultaneous completed quotient expansion. -/

namespace ContinuousLogic.CountableDefinableMetricQuotientFamily

open Set

set_option autoImplicit false
noncomputable section

universe u v w a x

variable {L : Signature.{u, v, w}} {ι : Type a} {U : Structure.{u, v, w, x} L}
    (F : Schema L ι) (δ : Distances F U.toPrestructure) (h : Approximates F δ)

local notation "V" => expandStructure F U δ h

/-- Both directions of interdefinability, in the same expansion as
`IsWeakRealCode`. The real family may use different ball sorts. -/
def IsRealCode {s : (signature F).SortType} (e : (V).Carrier s)
    (C : ∀ r, Set (U.Carrier r)) : Prop :=
  e ∈ definableClosure V (realBase F δ h C) s ∧
    ∀ r, realBase F δ h C r ⊆ definableClosure V (pointParameterFamily V e) r

variable {s : (signature F).SortType} {e : (expandStructure F U δ h).Carrier s}
  {C : ∀ r, Set (U.Carrier r)}

theorem IsRealCode.weak (hc : IsRealCode F δ h e C) : IsWeakRealCode F δ h e C :=
  ⟨hc.1, fun r => (hc.2 r).trans (definableClosure_subset_algebraicClosure V _ r)⟩

/-- The largest candidate for a real code consists of all the real
elements definable over the imaginary. -/
def realPartOfDcl (e : (V).Carrier s) (r : L.SortType) : Set (U.Carrier r) :=
  definableClosure V (pointParameterFamily V e) (.inl r)

theorem exists_realCode_iff (e : (V).Carrier s) :
    (∃ C, IsRealCode F δ h e C) ↔
      e ∈ definableClosure V (realBase F δ h (realPartOfDcl F δ h e)) s := by
  constructor
  · rintro ⟨C, he, hc⟩
    refine definableClosure_mono V (A := realBase F δ h C) ?_ s he
    rintro (r | i)
    · exact hc (.inl r)
    · exact Subset.rfl
  · intro he
    refine ⟨_, he, ?_⟩
    rintro (r | i)
    · exact Subset.rfl
    · exact empty_subset _

/-- The obstruction used for unordered pairs. This direction needs no
smallness hypothesis on the family of real fixed points. -/
theorem no_realCode_of_moved (e : (V).Carrier s)
    (g : Isomorphism (V).toPrestructure (V).toPrestructure)
    (hfix : g.Fixes (realBase F δ h (realPartOfDcl F δ h e))) (hmove : g s e ≠ e) :
    ¬ ∃ C, IsRealCode F δ h e C := by
  rw [exists_realCode_iff]
  exact fun he => hmove (definableClosure_subset_automorphismFixedPoints V _ s he g hfix)

end
end ContinuousLogic.CountableDefinableMetricQuotientFamily

namespace ContinuousLogic.Theory

open CountableDefinableMetricQuotientFamily CountableImaginaryFamily

set_option autoImplicit false
universe u v w x
variable {L : Signature.{u, v, w}} (T : Theory L)

/-- Every element of every completed quotient has a weak code in its own
model. Finite contexts occur by the finite quotient presentation. -/
def HasWeakEliminationOfMetricImaginaries : Prop :=
  ∀ (M : Structure.{u, v, w, x} L) [∀ r, CompleteSpace (M.Carrier r)],
    T.Models M.toPrestructure → ∀ (i : QuotientData M.toPrestructure)
      (e : (expansion M.toPrestructure).Carrier (.inr i)), ∃ C,
      IsWeakRealCode (family M.toPrestructure) (distances M.toPrestructure)
        (approximates M.toPrestructure) (U := M) (s := .inr i) e C

/-- Full elimination requires a real code in the same model. -/
def HasFullEliminationOfMetricImaginaries : Prop :=
  ∀ (M : Structure.{u, v, w, x} L) [∀ r, CompleteSpace (M.Carrier r)],
    T.Models M.toPrestructure → ∀ (i : QuotientData M.toPrestructure)
      (e : (expansion M.toPrestructure).Carrier (.inr i)), ∃ C,
      IsRealCode (family M.toPrestructure) (distances M.toPrestructure)
        (approximates M.toPrestructure) (U := M) (s := .inr i) e C

theorem HasFullEliminationOfMetricImaginaries.weak
    (h : HasFullEliminationOfMetricImaginaries.{u,v,w,x} T) :
    HasWeakEliminationOfMetricImaginaries.{u,v,w,x} T := by
  intro M hcomplete hM i e
  obtain ⟨C, hc⟩ := h M hM i e
  exact ⟨C, hc.weak _ _ _⟩

end ContinuousLogic.Theory
