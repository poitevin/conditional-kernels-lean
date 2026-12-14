import GurarijBanachLattice.ContinuousLogic.FiniteQuantifierBlock
import GurarijBanachLattice.ModelTheory.DirectedFormulaSemantics

/-!
# Finite quantifier blocks on directed colimits

Finite tuples whose coordinates come from possibly different component unit
balls can be moved to one common later stage.  Combined with density and the
finite-block evaluation laws, this extends directed-colimit preservation from
the one-variable formulas to finite universal and universal-existential
quantifier-free blocks.
-/

namespace GurarijBanachLattice

noncomputable section

universe u v

namespace DirectedLatticeLimit.UnitBallDirectedColimit

variable {ι : Type u} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
  (G : ι → Type v)
  [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)]
  [∀ i, Lattice (G i)] [∀ i, RealBanachLattice (G i)]
  (transition : ∀ i j, i ≤ j → LatticeLinearIsometry (G i) (G j))
  [DirectedSystem G (fun i j h => (transition i j h).toLinearIsometry)]

attribute [local instance] normedAddCommGroupCarrier normedSpaceCarrier
  latticeCarrier realBanachLatticeCarrier
attribute [local instance] BoundedUnitBall.Structure.normedAddCommGroup
  BoundedUnitBall.Structure.normedSpace BoundedUnitBall.Structure.lattice
  BoundedUnitBall.Structure.realBanachLattice

/-- Map a finite tuple from one component unit ball into the target. -/
def singleStageTupleMap (colimit : UnitBallDirectedColimit G transition)
    (arity : ℕ) :
    (Σ i, Fin arity → (stageStructure G i).Ball) →
      (Fin arity → (targetStructure G transition colimit).Ball) :=
  fun tuple coordinate =>
    componentEmbedding G transition colimit tuple.1 (tuple.2 coordinate)

omit [DirectedSystem G
  (fun i j h => (transition i j h).toLinearIsometry)] in
/-- A finite tuple assembled coordinatewise from arbitrary components has
the same target image as a tuple in one common later component. -/
theorem exists_commonStage_componentBallTuple
    (colimit : UnitBallDirectedColimit G transition) {arity : ℕ}
    (tuple : Fin arity → Σ i, (stageStructure G i).Ball) :
    ∃ (stage : ι) (stageTuple : Fin arity →
        (stageStructure G stage).Ball),
      singleStageTupleMap G transition colimit arity ⟨stage, stageTuple⟩ =
        fun coordinate => componentBallMap G transition colimit
          (tuple coordinate) := by
  obtain ⟨stage, stage_ge⟩ :=
    Finite.exists_le (fun coordinate : Fin arity => (tuple coordinate).1)
  let stageTuple : Fin arity → (stageStructure G stage).Ball :=
    fun coordinate => transitionEmbedding G transition (stage_ge coordinate)
      (tuple coordinate).2
  refine ⟨stage, stageTuple, ?_⟩
  funext coordinate
  exact componentEmbedding_transition G transition colimit
    (stage_ge coordinate) (tuple coordinate).2

omit [DirectedSystem G
  (fun i j h => (transition i j h).toLinearIsometry)] in
/-- Single-stage component tuples are jointly dense in every finite target
assignment space. -/
theorem denseRange_singleStageTupleMap
    (colimit : UnitBallDirectedColimit G transition) (arity : ℕ) :
    DenseRange (singleStageTupleMap G transition colimit arity) := by
  have coordinatewiseDense : DenseRange
      (fun tuple : Fin arity → Σ i, (stageStructure G i).Ball =>
        fun coordinate => componentBallMap G transition colimit
          (tuple coordinate)) :=
    DenseRange.piMap fun _ => denseRange_componentBallMap G transition colimit
  rw [Metric.denseRange_iff] at coordinatewiseDense ⊢
  intro targetTuple radius radiusPositive
  obtain ⟨tuple, close⟩ := coordinatewiseDense targetTuple radius
    radiusPositive
  obtain ⟨stage, stageTuple, stageTuple_eq⟩ :=
    exists_commonStage_componentBallTuple G transition colimit tuple
  refine ⟨⟨stage, stageTuple⟩, ?_⟩
  rw [stageTuple_eq]
  exact close

omit [DirectedSystem G
  (fun i j h => (transition i j h).toLinearIsometry)] in
/-- A continuous truth-valued function on finite target assignments has the
same supremum on the jointly dense single-stage tuples. -/
theorem iSup_eq_iSup_singleStageTuples
    (colimit : UnitBallDirectedColimit G transition) (arity : ℕ)
    (values : (Fin arity →
      (targetStructure G transition colimit).Ball) → TruthValue)
    (continuous : Continuous values) :
    (⨆ assignment, values assignment) =
      ⨆ i, ⨆ assignment : Fin arity → (stageStructure G i).Ball,
        values (fun coordinate => componentEmbedding G transition colimit i
          (assignment coordinate)) := by
  calc
    _ = ⨆ tuple : Σ i, Fin arity → (stageStructure G i).Ball,
        values (singleStageTupleMap G transition colimit arity tuple) :=
      BoundedUnitBall.iSup_eq_iSup_comp_of_denseRange
        (singleStageTupleMap G transition colimit arity)
        (denseRange_singleStageTupleMap G transition colimit arity)
        values continuous
    _ = _ := iSup_sigma

omit [DirectedSystem G
  (fun i j h => (transition i j h).toLinearIsometry)] in
/-- A continuous truth-valued function on finite target assignments has the
same infimum on the jointly dense single-stage tuples. -/
theorem iInf_eq_iInf_singleStageTuples
    (colimit : UnitBallDirectedColimit G transition) (arity : ℕ)
    (values : (Fin arity →
      (targetStructure G transition colimit).Ball) → TruthValue)
    (continuous : Continuous values) :
    (⨅ assignment, values assignment) =
      ⨅ i, ⨅ assignment : Fin arity → (stageStructure G i).Ball,
        values (fun coordinate => componentEmbedding G transition colimit i
          (assignment coordinate)) := by
  calc
    _ = ⨅ tuple : Σ i, Fin arity → (stageStructure G i).Ball,
        values (singleStageTupleMap G transition colimit arity tuple) :=
      BoundedUnitBall.iInf_eq_iInf_comp_of_denseRange
        (singleStageTupleMap G transition colimit arity)
        (denseRange_singleStageTupleMap G transition colimit arity)
        values continuous
    _ = _ := iInf_sigma

omit [IsDirectedOrder ι] [Nonempty ι]
  [DirectedSystem G
    (fun i j h => (transition i j h).toLinearIsometry)] in
/-- A finite infimum block over a quantifier-free body can only decrease
under a component embedding into the colimit target. -/
theorem eval_iInfBlock_qf_componentEmbedding_le
    (colimit : UnitBallDirectedColimit G transition) (i : ι)
    (universalVariables existentialVariables : ℕ)
    (body : RationalQFFormula
      (universalVariables + existentialVariables))
    (assignment : Fin universalVariables → (stageStructure G i).Ball) :
    (BoundedUnitBall.RationalFormula.iInfBlock existentialVariables
      (.qf body)).eval (targetStructure G transition colimit)
        (fun coordinate => componentEmbedding G transition colimit i
          (assignment coordinate)) ≤
      (BoundedUnitBall.RationalFormula.iInfBlock existentialVariables
        (.qf body)).eval (stageStructure G i) assignment := by
  rw [BoundedUnitBall.RationalFormula.eval_iInfBlock,
    BoundedUnitBall.RationalFormula.eval_iInfBlock]
  apply le_iInf
  intro existentialAssignment
  calc
    _ ≤ (targetStructure G transition colimit).evalFormula body
          (BoundedUnitBall.RationalFormula.blockAssignment
            existentialVariables
            (fun coordinate => componentEmbedding G transition colimit i
              (existentialAssignment coordinate))
            (fun coordinate => componentEmbedding G transition colimit i
              (assignment coordinate))) :=
      iInf_le _ (fun coordinate => componentEmbedding G transition colimit i
        (existentialAssignment coordinate))
    _ = (stageStructure G i).evalFormula body
          (BoundedUnitBall.RationalFormula.blockAssignment
            existentialVariables existentialAssignment assignment) := by
      rw [← BoundedUnitBall.RationalFormula.blockAssignment_map
        (componentEmbedding G transition colimit i)
        existentialVariables existentialAssignment assignment]
      exact evalFormula_componentEmbedding G transition colimit i body _

omit [DirectedSystem G
  (fun i j h => (transition i j h).toLinearIsometry)] in
/-- The target value of a finite universal quantifier-free sentence is the
supremum of its stage values. -/
theorem sentenceValue_universalQF_eq_iSup_stageSentenceValues
    (colimit : UnitBallDirectedColimit G transition) {arity : ℕ}
    (body : RationalQFFormula arity) :
    (BoundedUnitBall.RationalFormula.universalQFSentence body).sentenceValue
        (targetStructure G transition colimit) =
      ⨆ i,
        (BoundedUnitBall.RationalFormula.universalQFSentence body).sentenceValue
          (stageStructure G i) := by
  rw [BoundedUnitBall.RationalFormula.sentenceValue_universalQF]
  calc
    _ = ⨆ i, ⨆ assignment : Fin arity → (stageStructure G i).Ball,
        (targetStructure G transition colimit).evalFormula body
          (fun coordinate => componentEmbedding G transition colimit i
            (assignment coordinate)) :=
      iSup_eq_iSup_singleStageTuples G transition colimit arity _
        ((BoundedUnitBall.RationalFormula.qf body).eval_continuous
          (targetStructure G transition colimit))
    _ = _ := by
      apply iSup_congr
      intro i
      rw [BoundedUnitBall.RationalFormula.sentenceValue_universalQF]
      apply iSup_congr
      intro assignment
      exact evalFormula_componentEmbedding G transition colimit i body
        assignment

omit [DirectedSystem G
  (fun i j h => (transition i j h).toLinearIsometry)] in
/-- A finite universal quantifier-free sentence that has value zero in every
stage has value zero in the colimit target. -/
theorem sentenceValue_universalQF_eq_zero_of_stages
    (colimit : UnitBallDirectedColimit G transition) {arity : ℕ}
    (body : RationalQFFormula arity)
    (stageZero : ∀ i,
      (BoundedUnitBall.RationalFormula.universalQFSentence body).sentenceValue
        (stageStructure G i) = clampTruthValue 0) :
    (BoundedUnitBall.RationalFormula.universalQFSentence body).sentenceValue
        (targetStructure G transition colimit) = clampTruthValue 0 := by
  rw [sentenceValue_universalQF_eq_iSup_stageSentenceValues
    G transition colimit body]
  simp only [stageZero]
  apply le_antisymm
  · exact iSup_le fun _ => le_rfl
  · let i : ι := Classical.choice (inferInstance : Nonempty ι)
    exact le_iSup (fun _ : ι => clampTruthValue 0) i

omit [DirectedSystem G
  (fun i j h => (transition i j h).toLinearIsometry)] in
/-- A finite universal-existential quantifier-free sentence that has value
zero in every stage has value zero in the colimit target. -/
theorem sentenceValue_inductiveQF_eq_zero_of_stages
    (colimit : UnitBallDirectedColimit G transition)
    (universalVariables existentialVariables : ℕ)
    (body : RationalQFFormula
      (universalVariables + existentialVariables))
    (stageZero : ∀ i,
      (BoundedUnitBall.RationalFormula.inductiveQFSentence
        universalVariables existentialVariables body).sentenceValue
          (stageStructure G i) = clampTruthValue 0) :
    (BoundedUnitBall.RationalFormula.inductiveQFSentence
      universalVariables existentialVariables body).sentenceValue
        (targetStructure G transition colimit) = clampTruthValue 0 := by
  let innerFormula :=
    BoundedUnitBall.RationalFormula.iInfBlock existentialVariables (.qf body)
  calc
    (BoundedUnitBall.RationalFormula.inductiveQFSentence
        universalVariables existentialVariables body).sentenceValue
          (targetStructure G transition colimit) =
      ⨆ assignment : Fin universalVariables →
          (targetStructure G transition colimit).Ball,
        innerFormula.eval (targetStructure G transition colimit)
          assignment := by
      rw [BoundedUnitBall.RationalFormula.sentenceValue_inductiveQF]
      apply iSup_congr
      intro assignment
      exact (BoundedUnitBall.RationalFormula.eval_iInfBlock
        (targetStructure G transition colimit) existentialVariables
        (.qf body) assignment).symm
    _ = ⨆ i, ⨆ assignment : Fin universalVariables →
          (stageStructure G i).Ball,
        innerFormula.eval (targetStructure G transition colimit)
          (fun coordinate => componentEmbedding G transition colimit i
            (assignment coordinate)) :=
      iSup_eq_iSup_singleStageTuples G transition colimit
        universalVariables _
        (innerFormula.eval_continuous
          (targetStructure G transition colimit))
    _ = clampTruthValue 0 := by
      apply le_antisymm
      · apply iSup_le
        intro i
        apply iSup_le
        intro assignment
        calc
          innerFormula.eval (targetStructure G transition colimit)
              (fun coordinate => componentEmbedding G transition colimit i
                (assignment coordinate)) ≤
            innerFormula.eval (stageStructure G i) assignment :=
            eval_iInfBlock_qf_componentEmbedding_le G transition colimit i
              universalVariables existentialVariables body assignment
          _ ≤ (BoundedUnitBall.RationalFormula.inductiveQFSentence
              universalVariables existentialVariables body).sentenceValue
                (stageStructure G i) := by
            calc
              innerFormula.eval (stageStructure G i) assignment =
                  ⨅ existentialBlock : Fin existentialVariables →
                      (stageStructure G i).Ball,
                    (stageStructure G i).evalFormula body
                      (BoundedUnitBall.RationalFormula.blockAssignment
                        existentialVariables existentialBlock assignment) :=
                BoundedUnitBall.RationalFormula.eval_iInfBlock
                  (stageStructure G i) existentialVariables (.qf body)
                    assignment
              _ ≤ ⨆ universalAssignment : Fin universalVariables →
                    (stageStructure G i).Ball,
                  ⨅ existentialBlock : Fin existentialVariables →
                      (stageStructure G i).Ball,
                    (stageStructure G i).evalFormula body
                      (BoundedUnitBall.RationalFormula.blockAssignment
                        existentialVariables existentialBlock
                          universalAssignment) := le_iSup
                (fun universalAssignment : Fin universalVariables →
                    (stageStructure G i).Ball =>
                  ⨅ existentialBlock : Fin existentialVariables →
                      (stageStructure G i).Ball,
                    (stageStructure G i).evalFormula body
                      (BoundedUnitBall.RationalFormula.blockAssignment
                        existentialVariables existentialBlock
                          universalAssignment)) assignment
              _ = _ :=
                (BoundedUnitBall.RationalFormula.sentenceValue_inductiveQF
                  universalVariables existentialVariables body
                    (stageStructure G i)).symm
          _ = clampTruthValue 0 := stageZero i
      · have clampZero_eq_bot : clampTruthValue 0 = (⊥ : TruthValue) := by
          apply Subtype.ext
          simp [clampTruthValue]
        rw [clampZero_eq_bot]
        exact bot_le

end DirectedLatticeLimit.UnitBallDirectedColimit

namespace BoundedUnitBall

open DirectedLatticeLimit.UnitBallDirectedColimit

/-- A rational theory whose axioms are finite universal closures of
quantifier-free formulas. -/
def IsFiniteUniversalQFTheory (theory : Theory) : Prop :=
  ∀ sentence ∈ theory, ∃ (arity : ℕ) (body : RationalQFFormula arity),
    sentence = RationalFormula.universalQFSentence body

/-- A rational theory whose axioms are finite universal-existential closures
of quantifier-free formulas. -/
def IsFiniteInductiveQFTheory (theory : Theory) : Prop :=
  ∀ sentence ∈ theory,
    ∃ (universalVariables existentialVariables : ℕ)
      (body : RationalQFFormula
        (universalVariables + existentialVariables)),
      sentence = RationalFormula.inductiveQFSentence
        universalVariables existentialVariables body

/-- Finite universal quantifier-free theories are closed under all
constructed unit-ball directed colimits. -/
theorem isClosedUnderUnitBallDirectedColimits_of_finiteUniversalQF
    {theory : Theory} (fragment : IsFiniteUniversalQFTheory theory) :
    IsClosedUnderUnitBallDirectedColimits.{u} theory := by
  intro ι _ _ _ G _ _ _ _ transition _ colimit stageModels sentence
    sentenceMem
  obtain ⟨arity, body, sentence_eq⟩ := fragment sentence sentenceMem
  subst sentence
  exact sentenceValue_universalQF_eq_zero_of_stages G transition colimit body
    (fun i => stageModels i _ sentenceMem)

/-- Finite universal-existential quantifier-free theories are closed under
all constructed unit-ball directed colimits. -/
theorem isClosedUnderUnitBallDirectedColimits_of_finiteInductiveQF
    {theory : Theory} (fragment : IsFiniteInductiveQFTheory theory) :
    IsClosedUnderUnitBallDirectedColimits.{u} theory := by
  intro ι _ _ _ G _ _ _ _ transition _ colimit stageModels sentence
    sentenceMem
  obtain ⟨universalVariables, existentialVariables, body, sentence_eq⟩ :=
    fragment sentence sentenceMem
  subst sentence
  exact sentenceValue_inductiveQF_eq_zero_of_stages G transition colimit
    universalVariables existentialVariables body
      (fun i => stageModels i _ sentenceMem)

end BoundedUnitBall

end

end GurarijBanachLattice
