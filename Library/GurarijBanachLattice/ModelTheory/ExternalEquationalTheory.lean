import GurarijBanachLattice.ModelTheory.ExternalMetricStructure

/-!
# Equational consequences of the finite-universal theory

Equality of two bounded-language terms is encoded by the norm predicate of
their half-difference.  The defining metric equation of `ExternalStructure`
turns zero evaluation of this formula back into literal equality.  This gives
a generic bridge from identities valid in all bundled real Banach lattices to
identities in every external model of the finite-universal theory.
-/

namespace GurarijBanachLattice

noncomputable section

universe u

namespace BoundedUnitBall

/-- The quantifier-free formula encoding equality of two terms through the
norm of their half-difference. -/
def termEqualityFormula {arity : ℕ} (left right : UnitBallTerm arity) :
    RationalQFFormula arity :=
  .norm (.midpoint left (.neg right))

/-- The finite universal closure of a term equality. -/
def termEqualitySentence {arity : ℕ} (left right : UnitBallTerm arity) :
    RationalFormula.Sentence :=
  RationalFormula.universalQFSentence (termEqualityFormula left right)

/-- A term identity holds in every bundled real Banach lattice in the chosen
universe. -/
def IsBundledTermIdentity {arity : ℕ}
    (left right : UnitBallTerm arity) : Prop :=
  ∀ (model : Structure.{u}) (assignment : Fin arity → model.Ball),
    model.evalTerm left assignment = model.evalTerm right assignment

namespace ExternalStructure

attribute [local instance] metricSpace completeSpace
attribute [local instance] Structure.normedAddCommGroup Structure.normedSpace
  Structure.lattice Structure.realBanachLattice

/-- Evaluation of the term-equality formula is exactly the logical metric
distance between the two term values. -/
theorem evalQF_equalityFormula {model : ExternalStructure.{u}} {arity : ℕ}
    (left right : UnitBallTerm arity)
    (assignment : Fin arity → model.Carrier) :
    (model.evalQF (termEqualityFormula left right) assignment : ℝ) =
      dist (model.evalTerm left assignment)
        (model.evalTerm right assignment) := by
  change
    (model.normPredicate
      (model.midpoint (model.evalTerm left assignment)
        (model.neg (model.evalTerm right assignment))) : ℝ) = _
  exact (model.dist_eq_normPredicate_midpoint_neg _ _).symm

/-- The equality formula has truth value zero exactly when its two terms have
equal values. -/
theorem evalQF_equalityFormula_eq_zero_iff
    {model : ExternalStructure.{u}} {arity : ℕ}
    (left right : UnitBallTerm arity)
    (assignment : Fin arity → model.Carrier) :
    model.evalQF (termEqualityFormula left right) assignment =
        clampTruthValue 0 ↔
      model.evalTerm left assignment = model.evalTerm right assignment := by
  constructor
  · intro formulaZero
    apply dist_eq_zero.mp
    have valuesEqual := congrArg Subtype.val formulaZero
    rw [evalQF_equalityFormula] at valuesEqual
    simpa [clampTruthValue] using valuesEqual
  · intro termsEqual
    apply Subtype.ext
    rw [evalQF_equalityFormula, termsEqual, dist_self]
    simp [clampTruthValue]

/-- External evaluation commutes with transport of a formula's finite
arity. -/
theorem evalFormula_eqMpr {model : ExternalStructure.{u}}
    {firstArity secondArity : ℕ}
    (arity_eq : firstArity = secondArity)
    (formula : RationalFormula secondArity)
    (assignment : Fin firstArity → model.Carrier) :
    model.evalFormula
        (Eq.mpr (congrArg RationalFormula arity_eq) formula) assignment =
      model.evalFormula formula (fun coordinate =>
        assignment (Fin.cast arity_eq.symm coordinate)) := by
  subst secondArity
  rfl

/-- External evaluation of a finite universal block is the supremum over its
finite assignments. -/
theorem evalFormula_iSupBlock (model : ExternalStructure.{u}) :
    ∀ (boundVariables : ℕ) {freeVariables : ℕ}
      (formula : RationalFormula (freeVariables + boundVariables))
      (assignment : Fin freeVariables → model.Carrier),
      model.evalFormula (RationalFormula.iSupBlock boundVariables formula)
          assignment =
        ⨆ block : Fin boundVariables → model.Carrier,
          model.evalFormula formula
            (RationalFormula.blockAssignment boundVariables block
              assignment) := by
  intro boundVariables
  induction boundVariables with
  | zero =>
      intro freeVariables formula assignment
      apply le_antisymm
      · exact le_iSup
          (fun block : Fin 0 → model.Carrier =>
            model.evalFormula formula
              (RationalFormula.blockAssignment 0 block assignment))
          Fin.elim0
      · apply iSup_le
        intro block
        have block_eq : block = Fin.elim0 := Subsingleton.elim _ _
        subst block
        exact le_rfl
  | succ boundVariables induction =>
      intro freeVariables formula assignment
      calc
        model.evalFormula
            (RationalFormula.iSupBlock (boundVariables + 1) formula)
            assignment =
            ⨆ outerBlock : Fin boundVariables → model.Carrier,
              model.evalFormula (RationalFormula.iSup formula)
                (RationalFormula.blockAssignment boundVariables outerBlock
                  assignment) := by
            change model.evalFormula
              (RationalFormula.iSupBlock boundVariables
                (RationalFormula.iSup formula)) assignment = _
            exact induction (RationalFormula.iSup formula) assignment
        _ = ⨆ outerBlock : Fin boundVariables → model.Carrier,
              ⨆ innerPoint : model.Carrier,
                model.evalFormula formula
                  (Fin.cons innerPoint
                    (RationalFormula.blockAssignment boundVariables
                      outerBlock assignment)) := rfl
        _ = ⨆ pair : (Fin boundVariables → model.Carrier) × model.Carrier,
              model.evalFormula formula
                (RationalFormula.blockAssignment (boundVariables + 1)
                  (Fin.snoc pair.1 pair.2) assignment) := by
            rw [iSup_prod]
            apply iSup_congr
            intro outerBlock
            apply iSup_congr
            intro innerPoint
            simp only [RationalFormula.blockAssignment, Fin.snoc_last,
              Fin.init_snoc]
        _ = ⨆ block : Fin (boundVariables + 1) → model.Carrier,
              model.evalFormula formula
                (RationalFormula.blockAssignment (boundVariables + 1)
                  block assignment) := by
            have snoc_surjective : Function.Surjective
                (fun pair : (Fin boundVariables → model.Carrier) ×
                    model.Carrier =>
                  (Fin.snoc pair.1 pair.2 :
                    Fin (boundVariables + 1) → model.Carrier)) := by
              intro block
              exact ⟨⟨Fin.init block, block (Fin.last boundVariables)⟩,
                Fin.snoc_init_self block⟩
            exact snoc_surjective.iSup_comp
              (fun block : Fin (boundVariables + 1) → model.Carrier =>
                model.evalFormula formula
                  (RationalFormula.blockAssignment (boundVariables + 1)
                    block assignment))

/-- External evaluation of a finite existential block is the infimum over
its finite assignments. -/
theorem evalFormula_iInfBlock (model : ExternalStructure.{u}) :
    ∀ (boundVariables : ℕ) {freeVariables : ℕ}
      (formula : RationalFormula (freeVariables + boundVariables))
      (assignment : Fin freeVariables → model.Carrier),
      model.evalFormula (RationalFormula.iInfBlock boundVariables formula)
          assignment =
        ⨅ block : Fin boundVariables → model.Carrier,
          model.evalFormula formula
            (RationalFormula.blockAssignment boundVariables block
              assignment) := by
  intro boundVariables
  induction boundVariables with
  | zero =>
      intro freeVariables formula assignment
      apply le_antisymm
      · apply le_iInf
        intro block
        have block_eq : block = Fin.elim0 := Subsingleton.elim _ _
        subst block
        exact le_rfl
      · exact iInf_le
          (fun block : Fin 0 → model.Carrier =>
            model.evalFormula formula
              (RationalFormula.blockAssignment 0 block assignment))
          Fin.elim0
  | succ boundVariables induction =>
      intro freeVariables formula assignment
      calc
        model.evalFormula
            (RationalFormula.iInfBlock (boundVariables + 1) formula)
            assignment =
            ⨅ outerBlock : Fin boundVariables → model.Carrier,
              model.evalFormula (RationalFormula.iInf formula)
                (RationalFormula.blockAssignment boundVariables outerBlock
                  assignment) := by
            change model.evalFormula
              (RationalFormula.iInfBlock boundVariables
                (RationalFormula.iInf formula)) assignment = _
            exact induction (RationalFormula.iInf formula) assignment
        _ = ⨅ outerBlock : Fin boundVariables → model.Carrier,
              ⨅ innerPoint : model.Carrier,
                model.evalFormula formula
                  (Fin.cons innerPoint
                    (RationalFormula.blockAssignment boundVariables
                      outerBlock assignment)) := rfl
        _ = ⨅ pair : (Fin boundVariables → model.Carrier) × model.Carrier,
              model.evalFormula formula
                (RationalFormula.blockAssignment (boundVariables + 1)
                  (Fin.snoc pair.1 pair.2) assignment) := by
            rw [iInf_prod]
            apply iInf_congr
            intro outerBlock
            apply iInf_congr
            intro innerPoint
            simp only [RationalFormula.blockAssignment, Fin.snoc_last,
              Fin.init_snoc]
        _ = ⨅ block : Fin (boundVariables + 1) → model.Carrier,
              model.evalFormula formula
                (RationalFormula.blockAssignment (boundVariables + 1)
                  block assignment) := by
            have snoc_surjective : Function.Surjective
                (fun pair : (Fin boundVariables → model.Carrier) ×
                    model.Carrier =>
                  (Fin.snoc pair.1 pair.2 :
                    Fin (boundVariables + 1) → model.Carrier)) := by
              intro block
              exact ⟨⟨Fin.init block, block (Fin.last boundVariables)⟩,
                Fin.snoc_init_self block⟩
            exact snoc_surjective.iInf_comp
              (fun block : Fin (boundVariables + 1) → model.Carrier =>
                model.evalFormula formula
                  (RationalFormula.blockAssignment (boundVariables + 1)
                    block assignment))

/-- An external universal quantifier-free sentence evaluates as the supremum
of its body over all finite assignments. -/
theorem sentenceValue_universalQF {model : ExternalStructure.{u}}
    {arity : ℕ} (body : RationalQFFormula arity) :
    model.sentenceValue (RationalFormula.universalQFSentence body) =
      ⨆ assignment : Fin arity → model.Carrier,
        model.evalQF body assignment := by
  unfold RationalFormula.universalQFSentence sentenceValue
  rw [evalFormula_iSupBlock]
  have reverse_surjective : Function.Surjective
      (fun assignment : Fin arity → model.Carrier =>
        assignment ∘ Fin.rev) := by
    intro assignment
    refine ⟨assignment ∘ Fin.rev, ?_⟩
    funext coordinate
    simp
  calc
    (⨆ assignment : Fin arity → model.Carrier,
        model.evalFormula
          (Eq.mpr (congrArg RationalFormula (Nat.zero_add arity)) (.qf body))
          (RationalFormula.blockAssignment arity assignment Fin.elim0)) =
      ⨆ assignment : Fin arity → model.Carrier,
        model.evalQF body (assignment ∘ Fin.rev) := by
          apply iSup_congr
          intro assignment
          have assignment_eq :
              (fun coordinate : Fin arity =>
                RationalFormula.blockAssignment arity assignment Fin.elim0
                  (Fin.cast (Nat.zero_add arity).symm coordinate)) =
                assignment ∘ Fin.rev := by
            funext coordinate
            exact RationalFormula.blockAssignment_empty_apply assignment
              coordinate
          rw [evalFormula_eqMpr (Nat.zero_add arity) (.qf body)]
          change model.evalQF body _ = model.evalQF body _
          exact congrArg (fun assigned => model.evalQF body assigned)
            assignment_eq
    _ = _ := reverse_surjective.iSup_comp
      (fun assignment : Fin arity → model.Carrier =>
        model.evalQF body assignment)

/-- An external finite universal-existential quantifier-free sentence
evaluates as a supremum over universal assignments followed by an infimum
over existential assignments. -/
theorem sentenceValue_inductiveQF {model : ExternalStructure.{u}}
    (universalVariables existentialVariables : ℕ)
    (body : RationalQFFormula
      (universalVariables + existentialVariables)) :
    model.sentenceValue
        (RationalFormula.inductiveQFSentence universalVariables
          existentialVariables body) =
      ⨆ universalAssignment : Fin universalVariables → model.Carrier,
        ⨅ existentialBlock : Fin existentialVariables → model.Carrier,
          model.evalQF body
            (RationalFormula.blockAssignment existentialVariables
              existentialBlock universalAssignment) := by
  unfold RationalFormula.inductiveQFSentence sentenceValue
  rw [evalFormula_iSupBlock]
  have reverse_surjective : Function.Surjective
      (fun assignment : Fin universalVariables → model.Carrier ↦
        assignment ∘ Fin.rev) := by
    intro assignment
    refine ⟨assignment ∘ Fin.rev, ?_⟩
    funext coordinate
    simp
  calc
    (⨆ universalBlock : Fin universalVariables → model.Carrier,
        model.evalFormula
          (Eq.mpr (congrArg RationalFormula
            (Nat.zero_add universalVariables))
            (RationalFormula.iInfBlock existentialVariables (.qf body)))
          (RationalFormula.blockAssignment universalVariables
            universalBlock Fin.elim0)) =
      ⨆ universalBlock : Fin universalVariables → model.Carrier,
        model.evalFormula
          (RationalFormula.iInfBlock existentialVariables (.qf body))
          (universalBlock ∘ Fin.rev) := by
      apply iSup_congr
      intro universalBlock
      rw [evalFormula_eqMpr (Nat.zero_add universalVariables)
        (RationalFormula.iInfBlock existentialVariables (.qf body))]
      congr 1
      funext coordinate
      exact RationalFormula.blockAssignment_empty_apply universalBlock
        coordinate
    _ = ⨆ universalBlock : Fin universalVariables → model.Carrier,
        ⨅ existentialBlock : Fin existentialVariables → model.Carrier,
          model.evalQF body
            (RationalFormula.blockAssignment existentialVariables
              existentialBlock (universalBlock ∘ Fin.rev)) := by
      apply iSup_congr
      intro universalBlock
      rw [evalFormula_iInfBlock]
      apply iInf_congr
      intro existentialBlock
      rfl
    _ = _ := reverse_surjective.iSup_comp
      (fun universalAssignment : Fin universalVariables → model.Carrier ↦
        ⨅ existentialBlock : Fin existentialVariables → model.Carrier,
          model.evalQF body
            (RationalFormula.blockAssignment existentialVariables
              existentialBlock universalAssignment))

/-- Every bundled-valid term identity yields an axiom of the explicit
finite-universal theory. -/
theorem equalitySentence_mem_finiteUniversalRealBanachLatticeTheory
    {arity : ℕ} {left right : UnitBallTerm arity}
    (valid : IsBundledTermIdentity.{u} left right) :
    termEqualitySentence left right ∈
      finiteUniversalRealBanachLatticeTheory.{u} := by
  refine ⟨arity, termEqualityFormula left right, rfl, ?_⟩
  intro bundled
  unfold termEqualitySentence
  rw [RationalFormula.sentenceValue_universalQF]
  have assignmentZero : ∀ assignment : Fin arity → bundled.Ball,
      bundled.evalFormula (termEqualityFormula left right) assignment =
        clampTruthValue 0 := by
    intro assignment
    have externalZero :
        (ofBundled bundled).evalQF (termEqualityFormula left right) assignment =
          clampTruthValue 0 :=
      (evalQF_equalityFormula_eq_zero_iff left right assignment).2 (by
        rw [evalTerm_ofBundled, evalTerm_ofBundled]
        exact valid bundled assignment)
    rwa [evalQF_ofBundled] at externalZero
  apply le_antisymm
  · exact iSup_le fun assignment => (assignmentZero assignment).le
  · let zeroAssignment : Fin arity → bundled.Ball :=
      fun _ => ClosedUnitBall.zero
    rw [← assignmentZero zeroAssignment]
    exact le_iSup _ zeroAssignment

/-- Every external model of the finite-universal theory satisfies every term
identity valid in all bundled real Banach lattices. -/
theorem evalTerm_eq_of_isBundledIdentity
    {model : ExternalStructure.{u}}
    (modelTheory :
      model.IsModel finiteUniversalRealBanachLatticeTheory.{u})
    {arity : ℕ} {left right : UnitBallTerm arity}
    (valid : IsBundledTermIdentity.{u} left right)
    (assignment : Fin arity → model.Carrier) :
    model.evalTerm left assignment = model.evalTerm right assignment := by
  have sentenceZero := modelTheory (termEqualitySentence left right)
    (equalitySentence_mem_finiteUniversalRealBanachLatticeTheory valid)
  unfold termEqualitySentence at sentenceZero
  rw [sentenceValue_universalQF] at sentenceZero
  have formulaLeZero :
      model.evalQF (termEqualityFormula left right) assignment ≤
        clampTruthValue 0 := by
    rw [← sentenceZero]
    exact le_iSup _ assignment
  have clampZero_eq_bot : clampTruthValue 0 = (⊥ : TruthValue) := by
    apply Subtype.ext
    simp [clampTruthValue]
  have formulaZero :
      model.evalQF (termEqualityFormula left right) assignment =
        clampTruthValue 0 := by
    apply le_antisymm formulaLeZero
    rw [clampZero_eq_bot]
    exact bot_le
  exact (evalQF_equalityFormula_eq_zero_iff left right assignment).mp
    formulaZero

section PrimitiveLaws

variable {model : ExternalStructure.{u}}
  (modelTheory :
    model.IsModel finiteUniversalRealBanachLatticeTheory.{u})

include modelTheory

/-- Negation fixes zero in every external model. -/
theorem neg_zero : model.neg model.zero = model.zero := by
  simpa only [evalTerm] using
    (evalTerm_eq_of_isBundledIdentity modelTheory
      (left := UnitBallTerm.neg UnitBallTerm.zero)
      (right := UnitBallTerm.zero) (arity := 0) (by
        intro bundled assignment
        apply Subtype.ext
        simp only [Structure.evalTerm, UnitBallTerm.eval,
          ClosedUnitBall.neg_val, ClosedUnitBall.zero_val]
        module)
      Fin.elim0)

/-- Negation is involutive in every external model. -/
theorem neg_neg (point : model.Carrier) :
    model.neg (model.neg point) = point := by
  simpa only [evalTerm] using
    (evalTerm_eq_of_isBundledIdentity modelTheory
      (left := UnitBallTerm.neg (UnitBallTerm.neg (.variable 0)))
      (right := UnitBallTerm.variable 0) (arity := 1) (by
        intro bundled assignment
        apply Subtype.ext
        simp only [Structure.evalTerm, UnitBallTerm.eval,
          ClosedUnitBall.neg_val]
        module) (fun _ => point))

/-- A point and its negation have zero midpoint. -/
theorem midpoint_self_neg (point : model.Carrier) :
    model.midpoint point (model.neg point) = model.zero := by
  simpa only [evalTerm] using
    (evalTerm_eq_of_isBundledIdentity modelTheory
      (left := UnitBallTerm.midpoint (.variable 0)
        (UnitBallTerm.neg (.variable 0)))
      (right := UnitBallTerm.zero) (arity := 1) (by
        intro bundled assignment
        apply Subtype.ext
        simp only [Structure.evalTerm, UnitBallTerm.eval,
          ClosedUnitBall.midpoint_val, ClosedUnitBall.neg_val,
          ClosedUnitBall.zero_val]
        module) (fun _ => point))

/-- Midpoint is idempotent in every external model. -/
theorem midpoint_self (point : model.Carrier) :
    model.midpoint point point = point := by
  simpa only [evalTerm] using
    (evalTerm_eq_of_isBundledIdentity modelTheory
      (left := UnitBallTerm.midpoint (.variable 0) (.variable 0))
      (right := UnitBallTerm.variable 0) (arity := 1) (by
        intro bundled assignment
        apply Subtype.ext
        simp only [Structure.evalTerm, UnitBallTerm.eval,
          ClosedUnitBall.midpoint_val]
        module) (fun _ => point))

/-- Midpoint is commutative in every external model. -/
theorem midpoint_comm (left right : model.Carrier) :
    model.midpoint left right = model.midpoint right left := by
  simpa only [evalTerm] using
    (evalTerm_eq_of_isBundledIdentity modelTheory
      (left := UnitBallTerm.midpoint (.variable 0) (.variable 1))
      (right := UnitBallTerm.midpoint (.variable 1) (.variable 0)) (by
        intro bundled assignment
        apply Subtype.ext
        simp only [Structure.evalTerm, UnitBallTerm.eval,
          ClosedUnitBall.midpoint_val]
        rw [add_comm]) ![left, right])

/-- Lattice absolute value fixes zero in every external model. -/
theorem latticeAbs_zero : model.latticeAbs model.zero = model.zero := by
  simpa only [evalTerm] using
    (evalTerm_eq_of_isBundledIdentity modelTheory
      (left := UnitBallTerm.latticeAbs UnitBallTerm.zero)
      (right := UnitBallTerm.zero) (arity := 0) (by
        intro bundled assignment
        apply Subtype.ext
        simp only [Structure.evalTerm, UnitBallTerm.eval,
          ClosedUnitBall.latticeAbs_val, ClosedUnitBall.zero_val, abs_zero])
      Fin.elim0)

/-- Lattice absolute value ignores negation in every external model. -/
theorem latticeAbs_neg (point : model.Carrier) :
    model.latticeAbs (model.neg point) = model.latticeAbs point := by
  simpa only [evalTerm] using
    (evalTerm_eq_of_isBundledIdentity modelTheory
      (left := UnitBallTerm.latticeAbs
        (UnitBallTerm.neg (.variable 0)))
      (right := UnitBallTerm.latticeAbs (.variable 0)) (arity := 1) (by
        intro bundled assignment
        apply Subtype.ext
        simp only [Structure.evalTerm, UnitBallTerm.eval,
          ClosedUnitBall.latticeAbs_val, ClosedUnitBall.neg_val, abs_neg])
      (fun _ => point))

/-- Lattice absolute value is idempotent in every external model. -/
theorem latticeAbs_latticeAbs (point : model.Carrier) :
    model.latticeAbs (model.latticeAbs point) = model.latticeAbs point := by
  simpa only [evalTerm] using
    (evalTerm_eq_of_isBundledIdentity modelTheory
      (left := UnitBallTerm.latticeAbs
        (UnitBallTerm.latticeAbs (.variable 0)))
      (right := UnitBallTerm.latticeAbs (.variable 0)) (arity := 1) (by
        intro bundled assignment
        apply Subtype.ext
        simp only [Structure.evalTerm, UnitBallTerm.eval,
          ClosedUnitBall.latticeAbs_val, abs_abs]) (fun _ => point))

end PrimitiveLaws

end ExternalStructure

end BoundedUnitBall

end

end GurarijBanachLattice
