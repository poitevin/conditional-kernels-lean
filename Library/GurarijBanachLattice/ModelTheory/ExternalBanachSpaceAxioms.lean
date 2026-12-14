import GurarijBanachLattice.ModelTheory.ExternalLatticeAxioms

/-!
# Explicit rational Banach-space unit-ball axioms

This file encodes the manuscript's complete-convex and symmetric unit-ball
conditions `(ID)`, `(PRM)`, `(HOM)`, `(SYM)`, `(NORM)`, and `(FULL)`.  It
then combines them with the explicit lattice conditions `(BL1)`--`(BL5)`.
-/

namespace GurarijBanachLattice

noncomputable section

universe u

namespace BoundedUnitBall

attribute [local instance] Structure.normedAddCommGroup Structure.normedSpace
  Structure.lattice Structure.realBanachLattice

/-- Multiply a truth-value formula by one half inside the rational syntax. -/
def halfQFFormula {arity : ℕ} (formula : RationalQFFormula arity) :
    RationalQFFormula arity :=
  .affine₂ 0 (1 / 2) 0 formula (.constant 0)

/-- Left side of `(ID)`. -/
def idLeftTerm : UnitBallTerm 1 :=
  .midpoint (.variable 0) (.variable 0)

/-- Right side of `(ID)`. -/
def idRightTerm : UnitBallTerm 1 :=
  .variable 0

/-- `(ID)`: midpoint is idempotent. -/
def idSentence : RationalFormula.Sentence :=
  termEqualitySentence idLeftTerm idRightTerm

/-- Left side of the midpoint medial law `(PRM)`. -/
def prmLeftTerm : UnitBallTerm 4 :=
  .midpoint (.midpoint (.variable 0) (.variable 1))
    (.midpoint (.variable 2) (.variable 3))

/-- Right side of the midpoint medial law `(PRM)`. -/
def prmRightTerm : UnitBallTerm 4 :=
  .midpoint (.midpoint (.variable 2) (.variable 0))
    (.midpoint (.variable 3) (.variable 1))

/-- `(PRM)`: the midpoint medial identity. -/
def prmSentence : RationalFormula.Sentence :=
  termEqualitySentence prmLeftTerm prmRightTerm

/-- The left metric formula in `(HOM)`. -/
def homLeftFormula : RationalQFFormula 3 :=
  termEqualityFormula
    (.midpoint (.variable 0) (.variable 2))
    (.midpoint (.variable 1) (.variable 2))

/-- The right metric formula in `(HOM)`. -/
def homRightFormula : RationalQFFormula 3 :=
  halfQFFormula (termEqualityFormula (.variable 0) (.variable 1))

/-- `(HOM)`: midpoint with a common endpoint halves distance. -/
def homSentence : RationalFormula.Sentence :=
  RationalFormula.universalQFSentence
    (qfEqualityFormula homLeftFormula homRightFormula)

/-- Left side of `(SYM)`. -/
def symLeftTerm : UnitBallTerm 1 :=
  .midpoint (.variable 0) (.neg (.variable 0))

/-- Right side of `(SYM)`. -/
def symRightTerm : UnitBallTerm 1 :=
  .zero

/-- `(SYM)`: every point has midpoint zero with its negation. -/
def symSentence : RationalFormula.Sentence :=
  termEqualitySentence symLeftTerm symRightTerm

/-- The distance-to-zero side of `(NORM)`. -/
def normDistanceFormula : RationalQFFormula 1 :=
  termEqualityFormula (.variable 0) .zero

/-- The half-norm side of `(NORM)`. -/
def normHalfFormula : RationalQFFormula 1 :=
  halfQFFormula (.norm (.variable 0))

/-- `(NORM)`: distance to zero is one half of the norm predicate. -/
def normSentence : RationalFormula.Sentence :=
  RationalFormula.universalQFSentence
    (qfEqualityFormula normDistanceFormula normHalfFormula)

namespace ExternalStructure

attribute [local instance] metricSpace completeSpace

/-- Exact evaluation of the half-formula constructor. -/
theorem evalQF_halfQFFormula_val (model : ExternalStructure.{u})
    {arity : ℕ} (formula : RationalQFFormula arity)
    (assignment : Fin arity → model.Carrier) :
    (model.evalQF (halfQFFormula formula) assignment : ℝ) =
      (1 / 2 : ℝ) * (model.evalQF formula assignment : ℝ) := by
  have valueNonnegative :
      0 ≤ (model.evalQF formula assignment : ℝ) :=
    (model.evalQF formula assignment).2.1
  have valueLeOne :
      (model.evalQF formula assignment : ℝ) ≤ 1 :=
    (model.evalQF formula assignment).2.2
  unfold halfQFFormula
  simp only [evalQF, Rat.cast_zero]
  rw [clampTruthValue_val]
  norm_num
  rw [min_eq_right (by linarith), max_eq_right (by positivity)]

end ExternalStructure

/-- `(ID)` is valid in every bundled unit ball. -/
theorem id_isBundledTermIdentity :
    IsBundledTermIdentity.{u} idLeftTerm idRightTerm := by
  intro model assignment
  apply Subtype.ext
  simp only [idLeftTerm, idRightTerm, Structure.evalTerm, UnitBallTerm.eval,
    ClosedUnitBall.midpoint_val]
  module

/-- `(PRM)` is valid in every bundled unit ball. -/
theorem prm_isBundledTermIdentity :
    IsBundledTermIdentity.{u} prmLeftTerm prmRightTerm := by
  intro model assignment
  apply Subtype.ext
  simp only [prmLeftTerm, prmRightTerm, Structure.evalTerm,
    UnitBallTerm.eval, ClosedUnitBall.midpoint_val]
  module

/-- `(SYM)` is valid in every bundled unit ball. -/
theorem sym_isBundledTermIdentity :
    IsBundledTermIdentity.{u} symLeftTerm symRightTerm := by
  intro model assignment
  apply Subtype.ext
  simp only [symLeftTerm, symRightTerm, Structure.evalTerm, UnitBallTerm.eval,
    ClosedUnitBall.midpoint_val, ClosedUnitBall.neg_val,
    ClosedUnitBall.zero_val]
  module

/-- Turn a bundled identity of quantifier-free values into the universally
zero discrepancy formula used by `(HOM)` and `(NORM)`. -/
theorem qfEqualityFormula_isBundledUniversalQFZero
    {arity : ℕ} {left right : RationalQFFormula arity}
    (valid : IsBundledQFIdentity.{u} left right) :
    IsBundledUniversalQFZero.{u} (qfEqualityFormula left right) := by
  intro model assignment
  have externalEquality :
      (ExternalStructure.ofBundled model).evalQF left assignment =
        (ExternalStructure.ofBundled model).evalQF right assignment := by
    rw [ExternalStructure.evalQF_ofBundled,
      ExternalStructure.evalQF_ofBundled]
    exact valid model assignment
  have externalZero :=
    (ExternalStructure.evalQF_qfEqualityFormula_eq_zero_iff
      (model := ExternalStructure.ofBundled model)
      left right assignment).2 externalEquality
  rwa [ExternalStructure.evalQF_ofBundled] at externalZero

/-- The two sides of `(HOM)` have equal value in every bundled unit ball. -/
theorem hom_isBundledQFIdentity :
    IsBundledQFIdentity.{u} homLeftFormula homRightFormula := by
  intro model assignment
  have distanceEquality :
      dist (ClosedUnitBall.midpoint (assignment 0) (assignment 2))
          (ClosedUnitBall.midpoint (assignment 1) (assignment 2)) =
        (1 / 2 : ℝ) * dist (assignment 0) (assignment 1) := by
    rw [ClosedUnitBall.dist_eq_half_norm,
      ClosedUnitBall.dist_eq_half_norm]
    simp only [ClosedUnitBall.midpoint_val]
    have difference_eq :
        (1 / 2 : ℝ) • ((assignment 0).1 + (assignment 2).1) -
            (1 / 2 : ℝ) • ((assignment 1).1 + (assignment 2).1) =
          (1 / 2 : ℝ) • ((assignment 0).1 - (assignment 1).1) := by
      module
    rw [difference_eq, smul_smul, norm_smul, norm_smul]
    norm_num [Real.norm_eq_abs]
    ring_nf
  rw [← ExternalStructure.evalQF_ofBundled,
    ← ExternalStructure.evalQF_ofBundled]
  apply Subtype.ext
  unfold homLeftFormula homRightFormula
  rw [ExternalStructure.evalQF_equalityFormula,
    ExternalStructure.evalQF_halfQFFormula_val,
    ExternalStructure.evalQF_equalityFormula]
  simp only [ExternalStructure.evalTerm, ExternalStructure.ofBundled]
  exact distanceEquality

/-- The two sides of `(NORM)` have equal value in every bundled unit ball. -/
theorem norm_isBundledQFIdentity :
    IsBundledQFIdentity.{u} normDistanceFormula normHalfFormula := by
  intro model assignment
  have distanceEquality :
      dist (assignment 0) (ClosedUnitBall.zero : model.Ball) =
        (1 / 2 : ℝ) * ‖(assignment 0).1‖ := by
    rw [ClosedUnitBall.dist_eq_half_norm]
    simp only [ClosedUnitBall.zero_val, sub_zero, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [← ExternalStructure.evalQF_ofBundled,
    ← ExternalStructure.evalQF_ofBundled]
  apply Subtype.ext
  unfold normDistanceFormula normHalfFormula
  rw [ExternalStructure.evalQF_equalityFormula,
    ExternalStructure.evalQF_halfQFFormula_val]
  simp only [ExternalStructure.evalQF, ExternalStructure.evalTerm,
    ExternalStructure.ofBundled, normTruthValue_val]
  exact distanceEquality

/-- `(ID)` belongs to the corrected finite-inductive semantic theory. -/
theorem idSentence_mem_finiteInductiveRealBanachLatticeTheory :
    idSentence ∈ finiteInductiveRealBanachLatticeTheory.{u} :=
  equalitySentence_mem_finiteInductiveRealBanachLatticeTheory
    id_isBundledTermIdentity

/-- `(PRM)` belongs to the corrected finite-inductive semantic theory. -/
theorem prmSentence_mem_finiteInductiveRealBanachLatticeTheory :
    prmSentence ∈ finiteInductiveRealBanachLatticeTheory.{u} :=
  equalitySentence_mem_finiteInductiveRealBanachLatticeTheory
    prm_isBundledTermIdentity

/-- `(HOM)` belongs to the corrected finite-inductive semantic theory. -/
theorem homSentence_mem_finiteInductiveRealBanachLatticeTheory :
    homSentence ∈ finiteInductiveRealBanachLatticeTheory.{u} :=
  universalQFSentence_mem_finiteInductiveRealBanachLatticeTheory
    (qfEqualityFormula_isBundledUniversalQFZero hom_isBundledQFIdentity)

/-- `(SYM)` belongs to the corrected finite-inductive semantic theory. -/
theorem symSentence_mem_finiteInductiveRealBanachLatticeTheory :
    symSentence ∈ finiteInductiveRealBanachLatticeTheory.{u} :=
  equalitySentence_mem_finiteInductiveRealBanachLatticeTheory
    sym_isBundledTermIdentity

/-- `(NORM)` belongs to the corrected finite-inductive semantic theory. -/
theorem normSentence_mem_finiteInductiveRealBanachLatticeTheory :
    normSentence ∈ finiteInductiveRealBanachLatticeTheory.{u} :=
  universalQFSentence_mem_finiteInductiveRealBanachLatticeTheory
    (qfEqualityFormula_isBundledUniversalQFZero norm_isBundledQFIdentity)

/-- The explicitly listed rational Banach-space unit-ball conditions.  The
first five are universal; fullness is the essential
universal--existential clause. -/
def rationalBanachSpaceAxiomTheory : Theory :=
  {sentence |
    sentence = idSentence ∨
      sentence = prmSentence ∨
      sentence = homSentence ∨
      sentence = symSentence ∨
      sentence = normSentence ∨
      sentence = fullnessSentence}

/-- Every explicit Banach-space unit-ball condition belongs to the corrected
finite-inductive semantic theory. -/
theorem rationalBanachSpaceAxiomTheory_subset_finiteInductive :
    rationalBanachSpaceAxiomTheory ⊆
      finiteInductiveRealBanachLatticeTheory.{u} := by
  intro sentence sentenceMem
  rcases sentenceMem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact idSentence_mem_finiteInductiveRealBanachLatticeTheory
  · exact prmSentence_mem_finiteInductiveRealBanachLatticeTheory
  · exact homSentence_mem_finiteInductiveRealBanachLatticeTheory
  · exact symSentence_mem_finiteInductiveRealBanachLatticeTheory
  · exact normSentence_mem_finiteInductiveRealBanachLatticeTheory
  · exact fullnessSentence_mem_finiteInductiveRealBanachLatticeTheory

/-- The explicit Banach-space conditions form a finite-inductive
quantifier-free theory. -/
theorem rationalBanachSpaceAxiomTheory_isFiniteInductiveQFTheory :
    IsFiniteInductiveQFTheory rationalBanachSpaceAxiomTheory := by
  intro sentence sentenceMem
  exact finiteInductiveRealBanachLatticeTheory_isFiniteInductiveQFTheory.{0}
    sentence
    (rationalBanachSpaceAxiomTheory_subset_finiteInductive.{0}
      sentenceMem)

/-- The explicit Banach-space conditions are preserved by the constructed
unit-ball directed colimits. -/
theorem rationalBanachSpaceAxiomTheory_closedUnderUnitBallDirectedColimits :
    IsClosedUnderUnitBallDirectedColimits.{u}
      rationalBanachSpaceAxiomTheory :=
  isClosedUnderUnitBallDirectedColimits_of_finiteInductiveQF
    rationalBanachSpaceAxiomTheory_isFiniteInductiveQFTheory

/-- Every bundled real Banach lattice models the explicit Banach-space
unit-ball conditions. -/
theorem Structure.isModel_rationalBanachSpaceAxiomTheory
    (model : Structure.{u}) :
    model.IsModel rationalBanachSpaceAxiomTheory := by
  intro sentence sentenceMem
  exact model.isModel_finiteInductiveRealBanachLatticeTheory sentence
    (rationalBanachSpaceAxiomTheory_subset_finiteInductive sentenceMem)

/-- The concrete rational theory comprising `(ID)`--`(FULL)` and
`(BL1)`--`(BL5)`. -/
def rationalRealBanachLatticeAxiomTheory : Theory :=
  rationalBanachSpaceAxiomTheory ∪ rationalLatticeAxiomTheory

/-- The concrete rational theory is a subtheory of the corrected semantic
finite-inductive theory. -/
theorem rationalRealBanachLatticeAxiomTheory_subset_finiteInductive :
    rationalRealBanachLatticeAxiomTheory ⊆
      finiteInductiveRealBanachLatticeTheory.{u} := by
  intro sentence sentenceMem
  rcases sentenceMem with sentenceMem | sentenceMem
  · exact rationalBanachSpaceAxiomTheory_subset_finiteInductive sentenceMem
  · exact rationalLatticeAxiomTheory_subset_finiteInductive sentenceMem

/-- The concrete rational theory is finite-inductive and quantifier-free. -/
theorem rationalRealBanachLatticeAxiomTheory_isFiniteInductiveQFTheory :
    IsFiniteInductiveQFTheory rationalRealBanachLatticeAxiomTheory := by
  intro sentence sentenceMem
  exact finiteInductiveRealBanachLatticeTheory_isFiniteInductiveQFTheory.{0}
    sentence
    (rationalRealBanachLatticeAxiomTheory_subset_finiteInductive.{0}
      sentenceMem)

/-- The concrete rational theory is preserved by the constructed unit-ball
directed colimits. -/
theorem rationalRealBanachLatticeAxiomTheory_closedUnderUnitBallDirectedColimits :
    IsClosedUnderUnitBallDirectedColimits.{u}
      rationalRealBanachLatticeAxiomTheory :=
  isClosedUnderUnitBallDirectedColimits_of_finiteInductiveQF
    rationalRealBanachLatticeAxiomTheory_isFiniteInductiveQFTheory

/-- Every bundled real Banach lattice models the concrete rational theory. -/
theorem Structure.isModel_rationalRealBanachLatticeAxiomTheory
    (model : Structure.{u}) :
    model.IsModel rationalRealBanachLatticeAxiomTheory := by
  intro sentence sentenceMem
  exact model.isModel_finiteInductiveRealBanachLatticeTheory sentence
    (rationalRealBanachLatticeAxiomTheory_subset_finiteInductive sentenceMem)

namespace ExternalStructure

attribute [local instance] metricSpace completeSpace

/-- A zero-valued universal sentence in an arbitrary theory gives its
pointwise quantifier-free zero law in every model of that theory. -/
theorem evalQF_eq_zero_of_universalQFSentence_mem
    {model : ExternalStructure.{u}} {theory : Theory}
    (modelTheory : model.IsModel theory)
    {arity : ℕ} {body : RationalQFFormula arity}
    (bodyMem : RationalFormula.universalQFSentence body ∈ theory)
    (assignment : Fin arity → model.Carrier) :
    model.evalQF body assignment = clampTruthValue 0 := by
  have sentenceZero := modelTheory
    (RationalFormula.universalQFSentence body) bodyMem
  rw [sentenceValue_universalQF] at sentenceZero
  have formulaLeZero :
      model.evalQF body assignment ≤ clampTruthValue 0 := by
    rw [← sentenceZero]
    exact le_iSup _ assignment
  have clampZero_eq_bot : clampTruthValue 0 = (⊥ : TruthValue) := by
    apply Subtype.ext
    simp [clampTruthValue]
  apply le_antisymm formulaLeZero
  rw [clampZero_eq_bot]
  exact bot_le

/-- Membership of a term-equality sentence in an arbitrary modeled theory
gives the corresponding pointwise term identity. -/
theorem evalTerm_eq_of_termEqualitySentence_mem
    {model : ExternalStructure.{u}} {theory : Theory}
    (modelTheory : model.IsModel theory)
    {arity : ℕ} {left right : UnitBallTerm arity}
    (sentenceMem : termEqualitySentence left right ∈ theory)
    (assignment : Fin arity → model.Carrier) :
    model.evalTerm left assignment = model.evalTerm right assignment := by
  apply (evalQF_equalityFormula_eq_zero_iff left right assignment).mp
  exact evalQF_eq_zero_of_universalQFSentence_mem modelTheory sentenceMem
    assignment

/-- Membership of a quantifier-free equality sentence in an arbitrary
modeled theory gives equality of its two pointwise values. -/
theorem evalQF_eq_of_qfEqualitySentence_mem
    {model : ExternalStructure.{u}} {theory : Theory}
    (modelTheory : model.IsModel theory)
    {arity : ℕ} {left right : RationalQFFormula arity}
    (sentenceMem :
      RationalFormula.universalQFSentence
        (qfEqualityFormula left right) ∈ theory)
    (assignment : Fin arity → model.Carrier) :
    model.evalQF left assignment = model.evalQF right assignment := by
  apply (evalQF_qfEqualityFormula_eq_zero_iff left right assignment).mp
  exact evalQF_eq_zero_of_universalQFSentence_mem modelTheory sentenceMem
    assignment

/-- Every model of the corrected semantic theory satisfies the concrete
rational axiom theory. -/
theorem isModel_rationalRealBanachLatticeAxiomTheory_of_isModel_finiteInductive
    {model : ExternalStructure.{u}}
    (modelTheory :
      model.IsModel finiteInductiveRealBanachLatticeTheory.{u}) :
    model.IsModel rationalRealBanachLatticeAxiomTheory := by
  intro sentence sentenceMem
  exact modelTheory sentence
    (rationalRealBanachLatticeAxiomTheory_subset_finiteInductive sentenceMem)

/-- Every intended external unit ball models the concrete rational theory. -/
theorem isModel_rationalRealBanachLatticeAxiomTheory_of_isRealBanachLatticeUnitBall
    {model : ExternalStructure.{u}}
    (intended : IsRealBanachLatticeUnitBall model) :
    model.IsModel rationalRealBanachLatticeAxiomTheory :=
  isModel_rationalRealBanachLatticeAxiomTheory_of_isModel_finiteInductive
    (isModel_finiteInductiveRealBanachLatticeTheory_of_isRealBanachLatticeUnitBall
      intended)

/-- Pointwise external form of `(ID)` for a model of the concrete theory. -/
theorem midpoint_self_of_isModel_rationalRealBanachLatticeAxiomTheory
    {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (point : model.Carrier) :
    model.midpoint point point = point := by
  simpa only [idLeftTerm, idRightTerm, evalTerm] using
    (evalTerm_eq_of_termEqualitySentence_mem modelTheory
      (show idSentence ∈ rationalRealBanachLatticeAxiomTheory from
        Or.inl (Or.inl rfl)) (fun _ => point))

/-- Pointwise external form of the medial law `(PRM)`. -/
theorem midpoint_medial_of_isModel_rationalRealBanachLatticeAxiomTheory
    {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (x y z t : model.Carrier) :
    model.midpoint (model.midpoint x y) (model.midpoint z t) =
      model.midpoint (model.midpoint z x) (model.midpoint t y) := by
  simpa only [prmLeftTerm, prmRightTerm, evalTerm] using
    (evalTerm_eq_of_termEqualitySentence_mem modelTheory
      (show prmSentence ∈ rationalRealBanachLatticeAxiomTheory from
        Or.inl (Or.inr (Or.inl rfl))) ![x, y, z, t])

/-- Pointwise external form of `(HOM)`. -/
theorem dist_midpoint_same_right_of_isModel_rationalRealBanachLatticeAxiomTheory
    {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (x y z : model.Carrier) :
    dist (model.midpoint x z) (model.midpoint y z) =
      (1 / 2 : ℝ) * dist x y := by
  have formulaEquality :=
    evalQF_eq_of_qfEqualitySentence_mem modelTheory
      (show homSentence ∈ rationalRealBanachLatticeAxiomTheory from
        Or.inl (Or.inr (Or.inr (Or.inl rfl)))) ![x, y, z]
  have realEquality := congrArg Subtype.val formulaEquality
  unfold homLeftFormula homRightFormula at realEquality
  rw [evalQF_equalityFormula, evalQF_halfQFFormula_val,
    evalQF_equalityFormula] at realEquality
  simpa only [evalTerm, Matrix.cons_val_zero, Matrix.cons_val_one] using
    realEquality

/-- Pointwise external form of `(SYM)`. -/
theorem midpoint_self_neg_of_isModel_rationalRealBanachLatticeAxiomTheory
    {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (point : model.Carrier) :
    model.midpoint point (model.neg point) = model.zero := by
  simpa only [symLeftTerm, symRightTerm, evalTerm] using
    (evalTerm_eq_of_termEqualitySentence_mem modelTheory
      (show symSentence ∈ rationalRealBanachLatticeAxiomTheory from
        Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      (fun _ => point))

/-- Pointwise external form of `(NORM)`. -/
theorem dist_zero_eq_half_normPredicate_of_isModel_rationalRealBanachLatticeAxiomTheory
    {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (point : model.Carrier) :
    dist point model.zero =
      (1 / 2 : ℝ) * (model.normPredicate point : ℝ) := by
  have formulaEquality :=
    evalQF_eq_of_qfEqualitySentence_mem modelTheory
      (show normSentence ∈ rationalRealBanachLatticeAxiomTheory from
        Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      (fun _ => point)
  have realEquality := congrArg Subtype.val formulaEquality
  unfold normDistanceFormula normHalfFormula at realEquality
  rw [evalQF_equalityFormula, evalQF_halfQFFormula_val] at realEquality
  simpa only [evalQF, evalTerm, normTruthValue_val] using realEquality

/-- A model of the concrete theory satisfies its universal--existential
fullness clause. -/
theorem sentenceValue_fullnessSentence_of_isModel_rationalRealBanachLatticeAxiomTheory
    {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory) :
    model.sentenceValue fullnessSentence = clampTruthValue 0 := by
  exact modelTheory fullnessSentence
    (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))

/-- The remaining mathematical boundary from the manuscript: Ben Yaacov's
reconstruction theorem should recover a real Banach-lattice unit ball from
the concrete rational axioms.  This declaration is a proposition, not an
assumption that it holds. -/
def ModelsReconstructFromRationalAxiomTheory : Prop :=
  ∀ model : ExternalStructure.{u},
    model.IsModel rationalRealBanachLatticeAxiomTheory →
      IsRealBanachLatticeUnitBall model

/-- Two-sided identification by the concrete rational theory. -/
def IdentifiesRationalRealBanachLatticeAxiomTheory : Prop :=
  ∀ model : ExternalStructure.{u},
    model.IsModel rationalRealBanachLatticeAxiomTheory ↔
      IsRealBanachLatticeUnitBall model

/-- Since every intended unit ball models the concrete rational theory,
two-sided identification is equivalent to the remaining reconstruction
direction. -/
theorem identifiesRationalRealBanachLatticeAxiomTheory_iff_reconstructs :
    IdentifiesRationalRealBanachLatticeAxiomTheory.{u} ↔
      ModelsReconstructFromRationalAxiomTheory.{u} := by
  constructor
  · intro identification model modelTheory
    exact (identification model).mp modelTheory
  · intro reconstructs model
    constructor
    · exact reconstructs model
    · exact
        isModel_rationalRealBanachLatticeAxiomTheory_of_isRealBanachLatticeUnitBall

/-- The concrete reconstruction theorem would imply reconstruction from the
larger corrected finite-inductive semantic theory. -/
theorem modelsReconstructFromFiniteInductiveTheory_of_rationalAxioms
    (reconstructs : ModelsReconstructFromRationalAxiomTheory.{u}) :
    ModelsReconstructFromFiniteInductiveTheory.{u} := by
  intro model modelTheory
  exact reconstructs model
    (isModel_rationalRealBanachLatticeAxiomTheory_of_isModel_finiteInductive
      modelTheory)

end ExternalStructure

end BoundedUnitBall

end


end GurarijBanachLattice
