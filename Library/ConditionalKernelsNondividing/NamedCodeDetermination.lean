import ConditionalKernelsNondividing.CountableCodePreservation
import ConditionalKernelsNondividing.FullCodeContexts
import ContinuousLogic.UniversalTheory

/-! A mixed point is determined by the named full real coordinates of its
code. Same-type transport works between different carrier universes and
with arbitrary additional mixed parameters. -/

namespace ContinuousLogic.CountableDefinableMetricQuotientFamily

open CountableDefinableMetricQuotient (Tuple profileCode prefixEvaluation truncate prefixContext)

noncomputable section

universe u v w a x y z

variable {L : Signature.{u, v, w}} {ι : Type a} (F : Schema L ι)
  {M : Prestructure.{u, v, w, x} L} {U : Structure.{u, v, w, y} L}
  (δM : Distances F M) (hM : Approximates F δM) (hδM : IsPseudometric F δM)
  (δU : Distances F U.toPrestructure) (hU : Approximates F δU)
  (hδU : IsPseudometric F δU)
  {Names : (signature F).SortType → Type z}
  (source : ∀ s, Names s → (expand F δM hM).Carrier s)
  (target : ∀ s, Names s → (expand F δU hU).Carrier s)
  {k : ℕ} {Ξ : Context (signature F) k}
  (a : (expand F δM hM).Assignment Ξ) (b : (expand F δU hU).Assignment Ξ)
  (hsame : ParameterizedTuplesHaveSameType (expand F δM hM) (expand F δU hU)
    source target a b)

include hsame hδM hδU in
/-- Transporting a tuple together with ALL real coordinates of a named
code forces the transported point to be the corresponding actual code.
The source and target may have different carrier universes. -/
theorem lookup_eq_realizeCode_of_namedCoordinates
    {s : (signature F).SortType} (v : Context.Variable Ξ s)
    (c : ValueCode F M s) (d : ValueCode F U.toPrestructure s)
    (ha : v.lookup a = realizeValueCode F δM hM c)
    (names : ∀ j, Names (.inl (fullCodeContext F s j)))
    (hsource : ∀ j, source _ (names j) = fullCodeTuple F c j)
    (htarget : ∀ j, target _ (names j) = fullCodeTuple F d j) :
    v.lookup b = realizeValueCode F δU hU d := by
  cases s with
  | inl r =>
    letI : PseudoMetricSpace (ValueCode F M (.inl r)) := M.carrierPseudoMetric r
    let ψ : ParameterizedFormula (signature F) Names Ξ := {
      formulaArity := 2
      formulaDomain := fun _ => .inl r
      source := Fin.cases (.variable v) (fun _ => .parameter (names 0))
      formula := .distance (.variable (.ofIndex 0)) (.variable (.ofIndex 1)) }
    have hv := hsame.formulaValue_eq ψ
    change normalizedDistance (expand F δM hM) (.inl r) (v.lookup a) (source _ (names 0)) =
      normalizedDistance (expand F δU hU) (.inl r) (v.lookup b) (target _ (names 0)) at hv
    have hs : source (.inl r) (names 0) = c := hsource 0
    have ht : target (.inl r) (names 0) = d := htarget 0
    have hc : v.lookup a = c := ha
    rw [hs, ht, hc] at hv
    have hzero : normalizedDistance (expand F δM hM) (.inl r) c c = trueValue :=
      (normalizedDistance_eq_trueValue_iff _ _ _ _).mpr (nndist_self (c : M.Carrier r))
    change normalizedDistance (expand F δM hM) (.inl r) c c =
      normalizedDistance (expand F δU hU) (.inl r) (v.lookup b) d at hv
    apply U.eq_of_nndist_eq_zero
    exact (normalizedDistance_eq_trueValue_iff _ _ _ _).mp (hv.symm.trans hzero)
  | inr i =>
    apply CountableDefinableMetricQuotient.eq_profileCode_of_selfPrefixEvaluation_eq
      (F.distances i) (hM i) (hδM i) (hU i) (hδU i) c d (v.lookup b)
    intro n
    let ψ : ParameterizedFormula (signature F) Names Ξ := {
      formulaArity := n + 1
      formulaDomain := Fin.cons (.inr i) (Sum.inl ∘ prefixContext (F.domain i) n)
      source := Fin.cases (.variable v) (fun j => .parameter (names j.val))
      formula := .predicate (.evaluate i n) (fun j => .variable (.ofIndex j)) }
    have hv := hsame.formulaValue_eq ψ
    change prefixEvaluation (v.lookup a) (fun j : Fin n => source _ (names j.val)) =
      prefixEvaluation (v.lookup b) (fun j : Fin n => target _ (names j.val)) at hv
    simpa only [ha, hsource, htarget, fullCodeTuple, realizeValueCode, truncate] using hv

end
end ContinuousLogic.CountableDefinableMetricQuotientFamily
