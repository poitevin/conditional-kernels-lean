import ConditionalKernelsNondividing.CompactFormulaEvaluations
import ConditionalKernelsNondividing.Nondividing
import ContinuousLogic.Elementary.StrongHomogeneity

/-! Indiscernible blocks have identical evaluations on compact definable sets.

Strong homogeneity moves two ordered disjoint blocks simultaneously while
fixing the base. Compactness then makes their uniform evaluation distance
zero, including comparisons between overlapping selections. Stability and
saturation are not needed for this internal result.
-/

namespace ContinuousLogic

open Set
open scoped BoundedContinuousFunction

noncomputable section

universe u v w x

private theorem strictMono_addCases_of_separated
    {k : ℕ} (first second : Fin k → ℕ)
    (hfirst : StrictMono first) (hsecond : StrictMono second)
    (hsep : ∀ i j, first i < second j) :
    StrictMono (Fin.addCases first second : Fin (k + k) → ℕ) := by
  intro i j
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;>
    refine Fin.addCases (fun b => ?_) (fun b => ?_) j
  · intro hab
    simp only [Fin.addCases_left]
    exact hfirst (by simpa using hab)
  · intro _
    simp only [Fin.addCases_left, Fin.addCases_right]
    exact hsep a b
  · intro hab
    have ha := a.isLt
    have hb := b.isLt
    change k + a.val < b.val at hab
    omega
  · intro hab
    simp only [Fin.addCases_right]
    apply hsecond
    change a.val < b.val
    change k + a.val < k + b.val at hab
    omega

variable {L : Signature.{u, v, w}} {U : Structure.{u, v, w, x} L}
  {Base Names : L.SortType → Type (max u v w x)}

/-- On a compact product of base-definable coordinate sets, every formula
on an indiscernible block has the same value for every increasing selection.
Only the family naming the base and two blocks must be small enough for
strong homogeneity. -/
theorem IsIndiscernibleOver.formula_value_eq_on_compact_definable_pi
    {κ : Cardinal.{max u v w x}} (hhom : IsStronglyHomogeneous U κ)
    (base : ∀ sort, Base sort → U.Carrier sort)
    {copies : ℕ → ∀ sort, Names sort → U.Carrier sort}
    (hind : IsIndiscernibleOver base copies)
    {k arity : ℕ} {domain : Context L arity}
    (hsmall : Cardinal.mk (Σ sort, Base sort ⊕ (Fin (k + k) × Names sort)) < κ)
    (formula : ParameterizedFormula L (fun sort => Base sort ⊕ (Fin k × Names sort)) domain)
    (sets : ∀ i, Set (U.Carrier (domain i)))
    (hcompact : ∀ i, IsCompact (sets i))
    (hdef : ∀ i, IsDefinableSetOver U (fun sort => range (base sort)) (sets i))
    (first second : Fin k → ℕ) (hfirst : StrictMono first) (hsecond : StrictMono second)
    {tuple : U.toPrestructure.Assignment domain} (htuple : tuple ∈ pi univ sets) :
    formula.value U.toPrestructure
        (fun sort => Sum.elim (base sort) (fun name => copies (first name.1) sort name.2)) tuple =
      formula.value U.toPrestructure
        (fun sort => Sum.elim (base sort) (fun name => copies (second name.1) sort name.2)) tuple := by
  have hclosed (i : Fin arity) : IsClosed (sets i) := by
    letI : T0Space (U.Carrier (domain i)) :=
      ⟨fun {_ _} h => U.eq_of_nndist_eq_zero <| NNReal.coe_eq_zero.mp <| by
        rw [← dist_nndist]
        exact Metric.inseparable_iff.mp h⟩
    letI : MetricSpace (U.Carrier (domain i)) :=
      MetricSpace.ofT0PseudoMetricSpace (U.Carrier (domain i))
    exact (hcompact i).isClosed
  letI : CompactSpace (pi univ sets) := isCompact_iff_compactSpace.mp (isCompact_univ_pi hcompact)
  let parameter (block : Fin k → ℕ) (sort : L.SortType) :=
    Sum.elim (base sort) (fun name : Fin k × Names sort => copies (block name.1) sort name.2)
  let lower (i : Fin k) := i.val
  let upper (i : Fin k) := k + i.val
  have hlower : StrictMono lower := fun _ _ h => h
  have hupper : StrictMono upper := fun _ _ h => Nat.add_lt_add_left h k
  have hsep : ∀ i j, lower i < upper j := by
    intro i j
    have hi := i.isLt
    dsimp [lower, upper]
    omega
  let reference : Fin (k + k) → ℕ := Fin.addCases lower upper
  have href : StrictMono reference := strictMono_addCases_of_separated lower upper hlower hupper hsep
  let d := dist (formula.compactEvaluation U.toPrestructure (pi univ sets) (parameter lower))
    (formula.compactEvaluation U.toPrestructure (pi univ sets) (parameter upper))
  apply formula.value_eq_of_compact_block_distance U.toPrestructure (pi univ sets)
    parameter d _ first second hfirst hsecond htuple
  intro left right hleft hright hbetween
  let joined : Fin (k + k) → ℕ := Fin.addCases left right
  have hjoined : StrictMono joined := strictMono_addCases_of_separated left right hleft hright hbetween
  let C (sort : L.SortType) := Base sort ⊕ (Fin (k + k) × Names sort)
  let source (sort : L.SortType) : C sort → U.Carrier sort :=
    Sum.elim (base sort) (fun name => copies (joined name.1) sort name.2)
  let target (sort : L.SortType) : C sort → U.Carrier sort :=
    Sum.elim (base sort) (fun name => copies (reference name.1) sort name.2)
  obtain ⟨σ, hσ⟩ := hhom C hsmall source target
    (hind (k + k) joined reference hjoined href)
  have hfix : σ.Fixes (fun sort => range (base sort)) := by
    rintro sort point ⟨name, rfl⟩
    exact hσ sort (.inl name)
  have hmoveLeft : ∀ sort name, σ sort (parameter left sort name) = parameter lower sort name := by
    intro sort name
    cases name with
    | inl name => exact hσ sort (.inl name)
    | inr name =>
      simpa only [source, target, joined, reference, parameter, Sum.elim_inr,
        Fin.addCases_left] using hσ sort (.inr (name.1.castAdd k, name.2))
  have hmoveRight : ∀ sort name, σ sort (parameter right sort name) = parameter upper sort name := by
    intro sort name
    cases name with
    | inl name => exact hσ sort (.inl name)
    | inr name =>
      simpa only [source, target, joined, reference, parameter, Sum.elim_inr,
        Fin.addCases_right] using hσ sort (.inr (name.1.natAdd k, name.2))
  exact formula.dist_compactEvaluation_pi_eq_of_fixes σ hfix sets
    hclosed hdef
    (parameter left) (parameter right) (parameter lower) (parameter upper) hmoveLeft hmoveRight

/-- In particular, evaluations of an indiscernible block agree at every
finite tuple algebraic over the base. This derives the block symmetry from
indiscernibility rather than assuming it separately. -/
theorem IsIndiscernibleOver.formula_value_eq_of_algebraicTuple
    {κ : Cardinal.{max u v w x}} (hhom : IsStronglyHomogeneous U κ)
    (base : ∀ sort, Base sort → U.Carrier sort)
    {copies : ℕ → ∀ sort, Names sort → U.Carrier sort}
    (hind : IsIndiscernibleOver base copies)
    {k arity : ℕ} {domain : Context L arity}
    (hsmall : Cardinal.mk (Σ sort, Base sort ⊕ (Fin (k + k) × Names sort)) < κ)
    (formula : ParameterizedFormula L (fun sort => Base sort ⊕ (Fin k × Names sort)) domain)
    (first second : Fin k → ℕ) (hfirst : StrictMono first) (hsecond : StrictMono second)
    (tuple : U.toPrestructure.Assignment domain)
    (halg : ∀ i, tuple i ∈ algebraicClosure U (fun sort => range (base sort)) (domain i)) :
    formula.value U.toPrestructure
        (fun sort => Sum.elim (base sort) (fun name => copies (first name.1) sort name.2)) tuple =
      formula.value U.toPrestructure
        (fun sort => Sum.elim (base sort) (fun name => copies (second name.1) sort name.2)) tuple := by
  choose sets hcompact hmem hdef using halg
  exact hind.formula_value_eq_on_compact_definable_pi hhom base hsmall formula sets hcompact hdef
    first second hfirst hsecond (fun i _ => hmem i)

end

end ContinuousLogic
