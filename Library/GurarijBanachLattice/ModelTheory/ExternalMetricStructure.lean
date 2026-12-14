import GurarijBanachLattice.ModelTheory.FiniteUniversalTheory

/-!
# Carrier-independent metric semantics

The bundled bounded-language `Structure` starts with a real Banach lattice,
so it cannot express arbitrary models of the proposed universal theory.  This
file introduces an independent complete metric sort with interpretations of
the five-symbol language, evaluates the existing rational syntax on it, and
proves compatibility with every bundled real Banach lattice.
-/

namespace GurarijBanachLattice

noncomputable section

universe u v

namespace BoundedUnitBall

/-- An arbitrary complete metric interpretation of the bounded Banach-lattice
signature, equipped with the signature's prescribed continuity moduli and
diameter bound.  No ambient vector or lattice structure is assumed. -/
structure ExternalStructure where
  Carrier : Type u
  [metricSpace : MetricSpace Carrier]
  [completeSpace : CompleteSpace Carrier]
  dist_le_one : ∀ left right : Carrier, dist left right ≤ 1
  zero : Carrier
  neg : Carrier → Carrier
  midpoint : Carrier → Carrier → Carrier
  latticeAbs : Carrier → Carrier
  normPredicate : Carrier → TruthValue
  neg_isometry : Isometry neg
  midpoint_dist_le : ∀ left₁ right₁ left₂ right₂,
    dist (midpoint left₁ right₁) (midpoint left₂ right₂) ≤
      (dist left₁ left₂ + dist right₁ right₂) / 2
  latticeAbs_lipschitz : LipschitzWith 1 latticeAbs
  normPredicate_dist_le : ∀ left right,
    |(normPredicate left : ℝ) - (normPredicate right : ℝ)| ≤
      2 * dist left right
  dist_eq_normPredicate_midpoint_neg : ∀ left right,
    dist left right =
      (normPredicate (midpoint left (neg right)) : ℝ)

namespace ExternalStructure

attribute [local instance] metricSpace completeSpace
attribute [local instance] Structure.normedAddCommGroup Structure.normedSpace
  Structure.lattice Structure.realBanachLattice

/-- Forget the ambient operations of a bundled real Banach lattice while
retaining exactly its bounded metric-language interpretation. -/
def ofBundled (model : Structure.{u}) : ExternalStructure.{u} where
  Carrier := model.Ball
  metricSpace := inferInstance
  completeSpace := inferInstance
  dist_le_one := ClosedUnitBall.dist_le_one
  zero := ClosedUnitBall.zero
  neg := ClosedUnitBall.neg
  midpoint := ClosedUnitBall.midpoint
  latticeAbs := ClosedUnitBall.latticeAbs
  normPredicate := normTruthValue
  neg_isometry := ClosedUnitBall.neg_isometry
  midpoint_dist_le := ClosedUnitBall.midpoint_dist_le
  latticeAbs_lipschitz := ClosedUnitBall.latticeAbs_lipschitz
  normPredicate_dist_le := ClosedUnitBall.normPredicate_dist_le
  dist_eq_normPredicate_midpoint_neg := fun left right => by
    rw [ClosedUnitBall.dist_eq_half_norm]
    simp only [normTruthValue_val, ClosedUnitBall.midpoint_val,
      ClosedUnitBall.neg_val, sub_eq_add_neg]

/-- Interpret a term using only the external metric structure's primitive
operations. -/
@[simp]
def evalTerm (model : ExternalStructure.{u}) {n : ℕ}
    (term : UnitBallTerm n) (assignment : Fin n → model.Carrier) :
    model.Carrier :=
  match term with
  | .variable coordinate => assignment coordinate
  | .zero => model.zero
  | .neg child => model.neg (model.evalTerm child assignment)
  | .midpoint left right =>
      model.midpoint (model.evalTerm left assignment)
        (model.evalTerm right assignment)
  | .latticeAbs child => model.latticeAbs (model.evalTerm child assignment)

/-- Interpret a rational quantifier-free formula on an external metric
structure. -/
@[simp]
def evalQF (model : ExternalStructure.{u}) {n : ℕ}
    (formula : RationalQFFormula n) (assignment : Fin n → model.Carrier) :
    TruthValue :=
  match formula with
  | .norm term => model.normPredicate (model.evalTerm term assignment)
  | .constant value => clampTruthValue value
  | .affine₂ bias first second left right =>
      clampTruthValue
        ((bias : ℝ) + (first : ℝ) * (model.evalQF left assignment : ℝ) +
          (second : ℝ) * (model.evalQF right assignment : ℝ))
  | .min left right =>
      minTruthValue (model.evalQF left assignment)
        (model.evalQF right assignment)
  | .max left right =>
      maxTruthValue (model.evalQF left assignment)
        (model.evalQF right assignment)

/-- Interpret the quantified rational syntax on an external metric
structure.  Quantifiers range over its entire bounded sort. -/
@[simp]
def evalFormula (model : ExternalStructure.{u}) {n : ℕ}
    (formula : RationalFormula n) (assignment : Fin n → model.Carrier) :
    TruthValue :=
  match formula with
  | .qf quantifierFree => model.evalQF quantifierFree assignment
  | .affine₂ bias first second left right =>
      clampTruthValue
        ((bias : ℝ) + (first : ℝ) * (model.evalFormula left assignment : ℝ) +
          (second : ℝ) * (model.evalFormula right assignment : ℝ))
  | .min left right =>
      minTruthValue (model.evalFormula left assignment)
        (model.evalFormula right assignment)
  | .max left right =>
      maxTruthValue (model.evalFormula left assignment)
        (model.evalFormula right assignment)
  | .iSup body =>
      ⨆ point : model.Carrier,
        model.evalFormula body (Fin.cons point assignment)
  | .iInf body =>
      ⨅ point : model.Carrier,
        model.evalFormula body (Fin.cons point assignment)

/-- The value of an externally interpreted sentence. -/
def sentenceValue (model : ExternalStructure.{u})
    (sentence : RationalFormula.Sentence) : TruthValue :=
  model.evalFormula sentence Fin.elim0

/-- Zero-set satisfaction of a rational theory in an external metric
structure. -/
def IsModel (model : ExternalStructure.{u}) (theory : Theory) : Prop :=
  ∀ sentence ∈ theory,
    model.sentenceValue sentence = clampTruthValue 0

/-- External term evaluation on a bundled structure agrees with the original
ambient evaluation. -/
theorem evalTerm_ofBundled (model : Structure.{u}) {n : ℕ}
    (term : UnitBallTerm n) (assignment : Fin n → model.Ball) :
    (ofBundled model).evalTerm term assignment =
      model.evalTerm term assignment := by
  change (ofBundled model).evalTerm term assignment = term.eval assignment
  induction term with
  | «variable» coordinate => rfl
  | zero => rfl
  | neg child induction =>
      simp only [evalTerm, UnitBallTerm.eval]
      rw [induction]
      rfl
  | midpoint left right leftInduction rightInduction =>
      simp only [evalTerm, UnitBallTerm.eval]
      rw [leftInduction, rightInduction]
      rfl
  | latticeAbs child induction =>
      simp only [evalTerm, UnitBallTerm.eval]
      rw [induction]
      rfl

/-- External quantifier-free evaluation on a bundled structure agrees with
the original evaluation. -/
theorem evalQF_ofBundled (model : Structure.{u}) {n : ℕ}
    (formula : RationalQFFormula n) (assignment : Fin n → model.Ball) :
    (ofBundled model).evalQF formula assignment =
      model.evalFormula formula assignment := by
  change (ofBundled model).evalQF formula assignment = formula.eval assignment
  induction formula with
  | norm term =>
      simp only [evalQF, RationalQFFormula.eval]
      rw [evalTerm_ofBundled]
      rfl
  | constant value => rfl
  | affine₂ bias first second left right leftInduction rightInduction =>
      simp only [evalQF, RationalQFFormula.eval]
      rw [leftInduction, rightInduction]
  | min left right leftInduction rightInduction =>
      simp only [evalQF, RationalQFFormula.eval]
      rw [leftInduction, rightInduction]
  | max left right leftInduction rightInduction =>
      simp only [evalQF, RationalQFFormula.eval]
      rw [leftInduction, rightInduction]

/-- All quantified rational evaluations agree after forgetting a bundled
real Banach lattice to its external metric-language structure. -/
theorem evalFormula_ofBundled (model : Structure.{u}) {n : ℕ}
    (formula : RationalFormula n) (assignment : Fin n → model.Ball) :
    (ofBundled model).evalFormula formula assignment =
      formula.eval model assignment := by
  induction formula with
  | qf quantifierFree => exact evalQF_ofBundled model quantifierFree assignment
  | affine₂ bias first second left right leftInduction rightInduction =>
      simp only [evalFormula, RationalFormula.eval]
      rw [leftInduction, rightInduction]
  | min left right leftInduction rightInduction =>
      simp only [evalFormula, RationalFormula.eval]
      rw [leftInduction, rightInduction]
  | max left right leftInduction rightInduction =>
      simp only [evalFormula, RationalFormula.eval]
      rw [leftInduction, rightInduction]
  | iSup body induction =>
      simp only [evalFormula, RationalFormula.eval]
      apply iSup_congr
      intro point
      exact induction (Fin.cons point assignment)
  | iInf body induction =>
      simp only [evalFormula, RationalFormula.eval]
      apply iInf_congr
      intro point
      exact induction (Fin.cons point assignment)

/-- Sentence values agree under the bundled-to-external interpretation. -/
theorem sentenceValue_ofBundled (model : Structure.{u})
    (sentence : RationalFormula.Sentence) :
    (ofBundled model).sentenceValue sentence =
      sentence.sentenceValue model :=
  evalFormula_ofBundled model sentence Fin.elim0

/-- Model membership in every rational theory agrees under the
bundled-to-external interpretation. -/
theorem isModel_ofBundled_iff (model : Structure.{u}) (theory : Theory) :
    (ofBundled model).IsModel theory ↔ model.IsModel theory := by
  constructor
  · intro externalModel sentence sentenceMem
    rw [← sentenceValue_ofBundled]
    exact externalModel sentence sentenceMem
  · intro bundledModel sentence sentenceMem
    rw [sentenceValue_ofBundled]
    exact bundledModel sentence sentenceMem

/-- Isomorphisms of external bounded-language structures.  The map preserves
the metric and every primitive symbol; no ambient algebra is involved. -/
structure Isomorphism (source : ExternalStructure.{u})
    (target : ExternalStructure.{v}) where
  toEquiv : source.Carrier ≃ target.Carrier
  dist_eq : ∀ left right,
    dist (toEquiv left) (toEquiv right) = dist left right
  map_zero : toEquiv source.zero = target.zero
  map_neg : ∀ point, toEquiv (source.neg point) = target.neg (toEquiv point)
  map_midpoint : ∀ left right,
    toEquiv (source.midpoint left right) =
      target.midpoint (toEquiv left) (toEquiv right)
  map_latticeAbs : ∀ point,
    toEquiv (source.latticeAbs point) = target.latticeAbs (toEquiv point)
  map_normPredicate : ∀ point,
    target.normPredicate (toEquiv point) = source.normPredicate point

namespace Isomorphism

variable {source : ExternalStructure.{u}} {target : ExternalStructure.{v}}

/-- Identity isomorphism of an external metric structure. -/
def refl (model : ExternalStructure.{u}) : Isomorphism model model where
  toEquiv := Equiv.refl model.Carrier
  dist_eq := fun _ _ => rfl
  map_zero := rfl
  map_neg := fun _ => rfl
  map_midpoint := fun _ _ => rfl
  map_latticeAbs := fun _ => rfl
  map_normPredicate := fun _ => rfl

/-- External term evaluation commutes with a structure isomorphism. -/
theorem evalTerm_map (isomorphism : Isomorphism source target) {n : ℕ}
    (term : UnitBallTerm n) (assignment : Fin n → source.Carrier) :
    isomorphism.toEquiv (source.evalTerm term assignment) =
      target.evalTerm term
        (fun coordinate => isomorphism.toEquiv (assignment coordinate)) := by
  induction term with
  | «variable» coordinate => rfl
  | zero => exact isomorphism.map_zero
  | neg child induction =>
      simp only [evalTerm]
      rw [isomorphism.map_neg, induction]
  | midpoint left right leftInduction rightInduction =>
      simp only [evalTerm]
      rw [isomorphism.map_midpoint, leftInduction, rightInduction]
  | latticeAbs child induction =>
      simp only [evalTerm]
      rw [isomorphism.map_latticeAbs, induction]

/-- External quantifier-free truth values are invariant under isomorphism. -/
theorem evalQF_map (isomorphism : Isomorphism source target) {n : ℕ}
    (formula : RationalQFFormula n)
    (assignment : Fin n → source.Carrier) :
    target.evalQF formula
        (fun coordinate => isomorphism.toEquiv (assignment coordinate)) =
      source.evalQF formula assignment := by
  induction formula with
  | norm term =>
      simp only [evalQF]
      rw [← isomorphism.evalTerm_map, isomorphism.map_normPredicate]
  | constant value => rfl
  | affine₂ bias first second left right leftInduction rightInduction =>
      simp only [evalQF]
      rw [leftInduction, rightInduction]
  | min left right leftInduction rightInduction =>
      simp only [evalQF]
      rw [leftInduction, rightInduction]
  | max left right leftInduction rightInduction =>
      simp only [evalQF]
      rw [leftInduction, rightInduction]

/-- Every quantified rational formula is invariant under an external
structure isomorphism. -/
theorem evalFormula_map (isomorphism : Isomorphism source target) {n : ℕ}
    (formula : RationalFormula n)
    (assignment : Fin n → source.Carrier) :
    target.evalFormula formula
        (fun coordinate => isomorphism.toEquiv (assignment coordinate)) =
      source.evalFormula formula assignment := by
  induction formula with
  | qf quantifierFree =>
      exact isomorphism.evalQF_map quantifierFree assignment
  | affine₂ bias first second left right leftInduction rightInduction =>
      simp only [evalFormula]
      rw [leftInduction, rightInduction]
  | min left right leftInduction rightInduction =>
      simp only [evalFormula]
      rw [leftInduction, rightInduction]
  | max left right leftInduction rightInduction =>
      simp only [evalFormula]
      rw [leftInduction, rightInduction]
  | iSup body induction =>
      simp only [evalFormula]
      rw [← isomorphism.toEquiv.surjective.iSup_comp
        (fun point : target.Carrier => target.evalFormula body
          (Fin.cons point
            (fun coordinate => isomorphism.toEquiv
              (assignment coordinate))))]
      apply iSup_congr
      intro point
      change target.evalFormula body _ = source.evalFormula body _
      have map_cons :
          (Fin.cons (α := fun _ => target.Carrier)
            (isomorphism.toEquiv point)
              (fun coordinate => isomorphism.toEquiv
                (assignment coordinate))) =
            (fun coordinate : Fin (_ + 1) => isomorphism.toEquiv
              (Fin.cons (α := fun _ => source.Carrier) point assignment
                coordinate)) := by
        funext coordinate
        exact Fin.cases rfl (fun _ => rfl) coordinate
      rw [map_cons]
      exact induction (Fin.cons point assignment)
  | iInf body induction =>
      simp only [evalFormula]
      rw [← isomorphism.toEquiv.surjective.iInf_comp
        (fun point : target.Carrier => target.evalFormula body
          (Fin.cons point
            (fun coordinate => isomorphism.toEquiv
              (assignment coordinate))))]
      apply iInf_congr
      intro point
      change target.evalFormula body _ = source.evalFormula body _
      have map_cons :
          (Fin.cons (α := fun _ => target.Carrier)
            (isomorphism.toEquiv point)
              (fun coordinate => isomorphism.toEquiv
                (assignment coordinate))) =
            (fun coordinate : Fin (_ + 1) => isomorphism.toEquiv
              (Fin.cons (α := fun _ => source.Carrier) point assignment
                coordinate)) := by
        funext coordinate
        exact Fin.cases rfl (fun _ => rfl) coordinate
      rw [map_cons]
      exact induction (Fin.cons point assignment)

/-- Sentence values are invariant under an external structure isomorphism. -/
theorem sentenceValue_eq (isomorphism : Isomorphism source target)
    (sentence : RationalFormula.Sentence) :
    target.sentenceValue sentence = source.sentenceValue sentence := by
  unfold sentenceValue
  convert isomorphism.evalFormula_map sentence Fin.elim0

/-- External model membership in every rational theory is invariant under
structure isomorphism. -/
theorem isModel_iff (isomorphism : Isomorphism source target)
    (theory : Theory) : target.IsModel theory ↔ source.IsModel theory := by
  constructor
  · intro targetModel sentence sentenceMem
    rw [← isomorphism.sentenceValue_eq sentence]
    exact targetModel sentence sentenceMem
  · intro sourceModel sentence sentenceMem
    rw [isomorphism.sentenceValue_eq sentence]
    exact sourceModel sentence sentenceMem

end Isomorphism

/-- An external structure is an intended real-Banach-lattice unit ball when
it is isomorphic, in the bounded metric language, to a bundled one. -/
def IsRealBanachLatticeUnitBall (model : ExternalStructure.{u}) : Prop :=
  ∃ bundled : Structure.{u},
    Nonempty (Isomorphism model (ofBundled bundled))

/-- Every bundled real Banach lattice gives an intended external model. -/
theorem isRealBanachLatticeUnitBall_ofBundled (model : Structure.{u}) :
    IsRealBanachLatticeUnitBall (ofBundled model) :=
  ⟨model, ⟨Isomorphism.refl (ofBundled model)⟩⟩

/-- Every intended external structure satisfies the explicit finite-universal
theory.  The genuinely open direction is reconstruction from an arbitrary
model of that theory. -/
theorem isModel_finiteUniversalRealBanachLatticeTheory_of_isRealBanachLatticeUnitBall
    {model : ExternalStructure.{u}}
    (intended : IsRealBanachLatticeUnitBall model) :
    model.IsModel finiteUniversalRealBanachLatticeTheory.{u} := by
  obtain ⟨bundled, ⟨isomorphism⟩⟩ := intended
  exact (isomorphism.isModel_iff
    finiteUniversalRealBanachLatticeTheory.{u}).mp
      ((isModel_ofBundled_iff bundled
        finiteUniversalRealBanachLatticeTheory.{u}).2
          bundled.isModel_finiteUniversalRealBanachLatticeTheory)

/-- The concrete carrier-independent semantics instantiates the abstract
compatibility interface from `FiniteUniversalTheory`. -/
def metricSemantics : ExternalMetricSemantics.{u, u + 1} where
  MetricStructure := ExternalStructure.{u}
  models := IsModel
  isRealBanachLatticeUnitBall := IsRealBanachLatticeUnitBall
  ofBundled := ofBundled
  models_ofBundled_iff := isModel_ofBundled_iff
  isRealBanachLatticeUnitBall_ofBundled :=
    isRealBanachLatticeUnitBall_ofBundled

/-- The candidate reconstruction direction for the finite-universal
fragment.  `ExternalRadialObstruction` proves that this proposition is false
at universe zero: the manuscript's universal-existential fullness axiom is
essential. -/
def ModelsReconstructAsRealBanachLattice : Prop :=
  ∀ model : ExternalStructure.{u},
    model.IsModel finiteUniversalRealBanachLatticeTheory.{u} →
      IsRealBanachLatticeUnitBall model

/-- Since every intended external unit ball already models the theory, the
abstract two-sided identification interface is equivalent to the single
reconstruction direction. -/
theorem identifies_metricSemantics_iff_reconstructs :
    IdentifiesFiniteUniversalRealBanachLatticeTheory metricSemantics.{u} ↔
      ModelsReconstructAsRealBanachLattice.{u} := by
  constructor
  · intro identification model modelTheory
    exact (identification.models_iff model).mp modelTheory
  · intro reconstructs
    constructor
    intro model
    constructor
    · exact reconstructs model
    · exact
        isModel_finiteUniversalRealBanachLatticeTheory_of_isRealBanachLatticeUnitBall

end ExternalStructure

end BoundedUnitBall

end

end GurarijBanachLattice
