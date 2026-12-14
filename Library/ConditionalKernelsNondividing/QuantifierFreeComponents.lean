import ConditionalKernelsNondividing.SaturatedComponentDiagram
import ConditionalKernelsNondividing.AnchorComponentTransport
import Nakano.ContinuousLogic.DecompositionType

/-!
Positive-component defects are quantifier-free in the actual language.
They identify a saturated realization of the component diagram with a
measurable indicator component of the fixed target anchor.
-/

namespace ConditionalKernelsNondividing

open ContinuousLogic MeasureTheory Nakano.Analysis Nakano.ContinuousLogic
open BanachLatticeFormula
open scoped ENNReal Topology

universe u v

/-- Translating a reduct formula into the full Nakano language preserves
its quantifier-free syntax. -/
theorem isQuantifierFree_toNakano (parameters : LanguageParameters)
    {n : ℕ} {Γ : Context banachLatticeSignature n} {φ : Formula banachLatticeSignature Γ}
    (hφ : φ.IsQuantifierFree) : (BanachLatticeFormula.toNakano parameters φ).IsQuantifierFree := by
  induction hφ with
  | distance s t => exact .distance _ _
  | predicate symbol args =>
      cases symbol with
      | norm => exact .predicate _ _
  | @constant arity Δ value =>
      exact Formula.IsQuantifierFree.constant (L := nakanoSignature parameters) (Γ := Δ) value
  | connective gate children _ ih => exact .connective gate _ ih

/-- The existing positive-component defect is quantifier-free. -/
theorem positiveComponent_isQuantifierFree
    {n : ℕ} {Γ : Context banachLatticeSignature n} {r : BallRadius}
    (candidate whole : Term banachLatticeSignature Γ r) :
    (BanachLatticeFormula.positiveComponent candidate whole).IsQuantifierFree := by
  have hnorm {s} (t : Term banachLatticeSignature Γ s) :
      (BanachLatticeFormula.norm t).IsQuantifierFree := .predicate _ _
  have hsup {φ ψ : Formula banachLatticeSignature Γ}
      (hφ : φ.IsQuantifierFree) (hψ : ψ.IsQuantifierFree) :
      (BanachLatticeFormula.sup₂ φ ψ).IsQuantifierFree := by
    refine .connective _ _ ?_
    intro i
    fin_cases i
    · simpa using hφ
    · simpa using hψ
  unfold BanachLatticeFormula.positiveComponent BanachLatticeFormula.component
    BanachLatticeFormula.positivity
  exact hsup (hsup (hnorm _) (hnorm _)) (hsup (hnorm _) (hnorm _))

/-- The actual qf pair diagram preserves positive-component membership. -/
theorem positiveComponent_of_pair_quantifierFree_eq
    {Ω : Type u} {Y : Type v} [MeasurableSpace Ω] [MeasurableSpace Y]
    {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}
    {parameters : LanguageParameters} {r : BallRadius}
    (hp : parameters.Compatible p) (hq : parameters.Compatible q)
    (x : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ))
      (fun _ : Fin 2 => r))
    (y : Assignment (L := nakanoSignature parameters) (ClosedBall (q.Space ν))
      (fun _ : Fin 2 => r))
    (hxy : ∀ φ : Formula (nakanoSignature parameters) (fun _ : Fin 2 => r),
      φ.IsQuantifierFree →
      φ.realize (standardNakanoStructure parameters q ν hq).toPrestructure y =
        φ.realize (standardNakanoStructure parameters p μ hp).toPrestructure x)
    (hcomp : IsPositiveComponentOf (x 1).1 (x 0).1) :
    IsPositiveComponentOf (y 1).1 (y 0).1 := by
  let candidate : Term banachLatticeSignature (fun _ : Fin 2 => r) r :=
    .variable (.ofIndex 1)
  let whole : Term banachLatticeSignature (fun _ : Fin 2 => r) r :=
    .variable (.ofIndex 0)
  let φ := BanachLatticeFormula.positiveComponent candidate whole
  have hφ : φ.IsQuantifierFree := positiveComponent_isQuantifierFree candidate whole
  have hs : (BanachLatticeFormula.toNakano parameters φ).realize
      (standardNakanoStructure parameters p μ hp).toPrestructure x = trueValue := by
    rw [BanachLatticeFormula.realize_toNakano]
    change φ.realize (standardBanachLatticeStructure (E := p.Space μ)).toPrestructure x = trueValue
    exact (BanachLatticeFormula.positiveComponent_realize_eq_trueValue_iff
      x candidate whole).mpr hcomp
  have ht := (hxy (BanachLatticeFormula.toNakano parameters φ)
    (isQuantifierFree_toNakano parameters hφ)).trans hs
  rw [BanachLatticeFormula.realize_toNakano] at ht
  change φ.realize (standardBanachLatticeStructure (E := q.Space ν)).toPrestructure y =
    trueValue at ht
  exact (BanachLatticeFormula.positiveComponent_realize_eq_trueValue_iff
    y candidate whole).mp ht

/-- An indicator part of a positive vector is a positive component in
the existing semantic component predicate. -/
theorem isPositiveComponentOf_indicatorPart
    {Ω : Type*} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}
    (a : p.Space μ) (ha : 0 ≤ a) {s : Set Ω} (hs : MeasurableSet s) :
    IsPositiveComponentOf (Exponent.Space.indicatorPart p a s hs) a := by
  have hpos : 0 ≤ Exponent.Space.indicatorPart p a s hs :=
    Exponent.Space.indicatorPart_nonneg p ha s hs
  have hle : Exponent.Space.indicatorPart p a s hs ≤ a :=
    Exponent.Space.indicatorPart_le p ha s hs
  refine ⟨ha, hpos, hle, ?_⟩
  have hcompl : a - Exponent.Space.indicatorPart p a s hs =
      Exponent.Space.indicatorPart p a sᶜ hs.compl := by
    have hsum := Exponent.Space.indicatorPart_add_compl p a s hs
    calc
      _ = (Exponent.Space.indicatorPart p a s hs +
          Exponent.Space.indicatorPart p a sᶜ hs.compl) -
          Exponent.Space.indicatorPart p a s hs := by rw [hsum]
      _ = _ := by abel
  rw [hcompl]
  simpa only [abs_of_nonneg ha] using
    Exponent.Space.indicatorPart_abs_inf_compl_eq_zero p a s hs

/-- The exact qf component diagram in a saturated atomless target is
realized by an actual measurable indicator component of its fixed anchor.
The source and target remain in their original common ball. -/
theorem exists_indicatorPart_quantifierFree_eq_of_isSaturated
    {Ω : Type u} {Y : Type v} [MeasurableSpace Ω] [MeasurableSpace Y]
    {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}
    {parameters : LanguageParameters} {r : BallRadius} {κ : Cardinal.{v}}
    (hp : parameters.Compatible p) (hq : parameters.Compatible q)
    (hν : IsAtomlessMeasure ν)
    (hsat : IsSaturated (standardNakanoStructure parameters q ν hq).toPrestructure κ)
    (hκ : 1 < κ)
    (a : ClosedBall (p.Space μ) r) (b : ClosedBall (q.Space ν) r)
    (ha : 0 ≤ a.1) (hb : 0 ≤ b.1)
    (hlaw : (p.modularMeasure μ a.1 : Measure Ω).map p =
      (q.modularMeasure ν b.1 : Measure Y).map q)
    {s : Set Ω} (hs : MeasurableSet s) :
    ∃ t : Set Y, ∃ ht : MeasurableSet t,
      ∀ φ : Formula (nakanoSignature parameters) (fun _ : Fin 2 => r),
        φ.IsQuantifierFree →
        φ.realize (standardNakanoStructure parameters q ν hq).toPrestructure
            (anchorComponentAssignment b hb ht) =
          φ.realize (standardNakanoStructure parameters p μ hp).toPrestructure
            (anchorComponentAssignment a ha hs) := by
  obtain ⟨c, hc⟩ := exists_anchorComponent_quantifierFree_eq_of_isSaturated
    hp hq hν hsat hκ a b ha hb hlaw hs
  have hcomp : IsPositiveComponentOf c.1 b.1 :=
    positiveComponent_of_pair_quantifierFree_eq hp hq
      (anchorComponentAssignment a ha hs) ![b, c] hc
      (isPositiveComponentOf_indicatorPart a.1 ha hs)
  let t : Set Y := {y | 0 < c.1.1 y}
  have ht : MeasurableSet t := measurableSet_lt measurable_const c.1.1.measurable
  have hpart : Exponent.Space.indicatorPart q b.1 t ht = c.1 :=
    indicatorPart_posSupport_eq_of_component hcomp.2.1 hcomp.2.2.1 hcomp.2.2.2
  have hpair : anchorComponentAssignment (parameters := parameters) b hb ht = ![b, c] := by
    funext i
    fin_cases i
    · rfl
    · apply Subtype.ext
      exact hpart
  refine ⟨t, ht, fun φ hφ => ?_⟩
  rw [hpair]
  exact hc φ hφ

end ConditionalKernelsNondividing
