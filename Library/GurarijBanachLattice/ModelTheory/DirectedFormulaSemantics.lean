import GurarijBanachLattice.ModelTheory.DirectedInductivity
import GurarijBanachLattice.ContinuousLogic.FormulaContinuity

/-!
# Rational formula semantics on directed Banach-lattice colimits

The component unit balls in a completed directed colimit are jointly dense.
Continuity therefore identifies a supremum or infimum over the target ball
with the corresponding iterated extremum over all component balls.  The
result is then specialized to one-variable universal formulas and to the
universal-existential quantifier pattern used by inductive axioms.

No component embedding is claimed to preserve arbitrary quantified formulas:
the proved colimit laws use quantifier-free naturality exactly where it is
available.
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

/-- The single map whose range is the union of all component unit-ball
images. -/
def componentBallMap (colimit : UnitBallDirectedColimit G transition) :
    (Σ i, (stageStructure G i).Ball) →
      (targetStructure G transition colimit).Ball :=
  fun point => componentEmbedding G transition colimit point.1 point.2

omit [IsDirectedOrder ι] [Nonempty ι]
  [DirectedSystem G
    (fun i j h => (transition i j h).toLinearIsometry)] in
/-- The union of the component unit-ball images is a dense range in the
target unit ball. -/
theorem denseRange_componentBallMap
    (colimit : UnitBallDirectedColimit G transition) :
    DenseRange (componentBallMap G transition colimit) := by
  rw [Metric.denseRange_iff]
  intro point radius radiusPositive
  obtain ⟨i, componentPoint, close⟩ :=
    dense_componentEmbeddingBalls G transition colimit point radius
      radiusPositive
  refine ⟨⟨i, componentPoint⟩, ?_⟩
  simpa only [componentBallMap, dist_comm] using close

omit [IsDirectedOrder ι] [Nonempty ι]
  [DirectedSystem G
    (fun i j h => (transition i j h).toLinearIsometry)] in
/-- A continuous truth-valued function has the same supremum on the target
ball as on the union of all component balls. -/
theorem iSup_eq_iSup_componentEmbeddingBalls
    (colimit : UnitBallDirectedColimit G transition)
    (values : (targetStructure G transition colimit).Ball →
      TruthValue)
    (continuous : Continuous values) :
    (⨆ point : (targetStructure G transition colimit).Ball,
        values point) =
      ⨆ i, ⨆ point : (stageStructure G i).Ball,
        values (componentEmbedding G transition colimit i point) := by
  calc
    _ = ⨆ point : Σ i, (stageStructure G i).Ball,
        values (componentBallMap G transition colimit point) :=
      BoundedUnitBall.iSup_eq_iSup_comp_of_denseRange
        (componentBallMap G transition colimit)
        (denseRange_componentBallMap G transition colimit) values continuous
    _ = _ := iSup_sigma

omit [IsDirectedOrder ι] [Nonempty ι]
  [DirectedSystem G
    (fun i j h => (transition i j h).toLinearIsometry)] in
/-- A continuous truth-valued function has the same infimum on the target
ball as on the union of all component balls. -/
theorem iInf_eq_iInf_componentEmbeddingBalls
    (colimit : UnitBallDirectedColimit G transition)
    (values : (targetStructure G transition colimit).Ball →
      TruthValue)
    (continuous : Continuous values) :
    (⨅ point : (targetStructure G transition colimit).Ball,
        values point) =
      ⨅ i, ⨅ point : (stageStructure G i).Ball,
        values (componentEmbedding G transition colimit i point) := by
  calc
    _ = ⨅ point : Σ i, (stageStructure G i).Ball,
        values (componentBallMap G transition colimit point) :=
      BoundedUnitBall.iInf_eq_iInf_comp_of_denseRange
        (componentBallMap G transition colimit)
        (denseRange_componentBallMap G transition colimit) values continuous
    _ = _ := iInf_sigma

omit [IsDirectedOrder ι] [Nonempty ι]
  [DirectedSystem G
    (fun i j h => (transition i j h).toLinearIsometry)] in
/-- Supremum quantification in the target can be computed over the jointly
dense component unit balls. -/
theorem eval_iSup_eq_iSup_componentEmbeddingBalls
    (colimit : UnitBallDirectedColimit G transition) {n : ℕ}
    (body : BoundedUnitBall.RationalFormula (n + 1))
    (assignment : Fin n →
      (targetStructure G transition colimit).Ball) :
    (BoundedUnitBall.RationalFormula.iSup body).eval
        (targetStructure G transition colimit) assignment =
      ⨆ i, ⨆ point : (stageStructure G i).Ball,
        body.eval (targetStructure G transition colimit)
          (Fin.cons (componentEmbedding G transition colimit i point)
            assignment) := by
  exact iSup_eq_iSup_componentEmbeddingBalls G transition colimit _
    (body.eval_finCons_continuous
      (targetStructure G transition colimit) assignment)

omit [IsDirectedOrder ι] [Nonempty ι]
  [DirectedSystem G
    (fun i j h => (transition i j h).toLinearIsometry)] in
/-- Infimum quantification in the target can be computed over the jointly
dense component unit balls. -/
theorem eval_iInf_eq_iInf_componentEmbeddingBalls
    (colimit : UnitBallDirectedColimit G transition) {n : ℕ}
    (body : BoundedUnitBall.RationalFormula (n + 1))
    (assignment : Fin n →
      (targetStructure G transition colimit).Ball) :
    (BoundedUnitBall.RationalFormula.iInf body).eval
        (targetStructure G transition colimit) assignment =
      ⨅ i, ⨅ point : (stageStructure G i).Ball,
        body.eval (targetStructure G transition colimit)
          (Fin.cons (componentEmbedding G transition colimit i point)
            assignment) := by
  exact iInf_eq_iInf_componentEmbeddingBalls G transition colimit _
    (body.eval_finCons_continuous
      (targetStructure G transition colimit) assignment)

omit [IsDirectedOrder ι] [Nonempty ι]
  [DirectedSystem G
    (fun i j h => (transition i j h).toLinearIsometry)] in
/-- For a quantifier-free child, infimum quantification can only decrease
when a component is embedded into the colimit target. -/
theorem eval_iInf_qf_componentEmbedding_le
    (colimit : UnitBallDirectedColimit G transition) (i : ι) {n : ℕ}
    (body : RationalQFFormula (n + 1))
    (assignment : Fin n → (stageStructure G i).Ball) :
    (BoundedUnitBall.RationalFormula.iInf
        (.qf body)).eval (targetStructure G transition colimit)
          (fun coordinate =>
            componentEmbedding G transition colimit i
              (assignment coordinate)) ≤
      (BoundedUnitBall.RationalFormula.iInf
        (.qf body)).eval (stageStructure G i) assignment := by
  simp only [BoundedUnitBall.RationalFormula.eval]
  apply le_iInf
  intro point
  calc
    _ ≤ (targetStructure G transition colimit).evalFormula body
          (Fin.cons (componentEmbedding G transition colimit i point)
            (fun coordinate =>
              componentEmbedding G transition colimit i
                (assignment coordinate))) :=
      iInf_le _ (componentEmbedding G transition colimit i point)
    _ = (stageStructure G i).evalFormula body
          (Fin.cons point assignment) := by
      rw [← (componentEmbedding G transition colimit i).map_finCons]
      exact evalFormula_componentEmbedding G transition colimit i body
        (Fin.cons point assignment)

omit [IsDirectedOrder ι] [Nonempty ι]
  [DirectedSystem G
    (fun i j h => (transition i j h).toLinearIsometry)] in
/-- For a quantifier-free child, supremum quantification can only increase
when a component is embedded into the colimit target. -/
theorem eval_iSup_qf_componentEmbedding_le
    (colimit : UnitBallDirectedColimit G transition) (i : ι) {n : ℕ}
    (body : RationalQFFormula (n + 1))
    (assignment : Fin n → (stageStructure G i).Ball) :
    (BoundedUnitBall.RationalFormula.iSup
        (.qf body)).eval (stageStructure G i) assignment ≤
      (BoundedUnitBall.RationalFormula.iSup
        (.qf body)).eval (targetStructure G transition colimit)
          (fun coordinate =>
            componentEmbedding G transition colimit i
              (assignment coordinate)) := by
  simp only [BoundedUnitBall.RationalFormula.eval]
  apply iSup_le
  intro point
  calc
    (stageStructure G i).evalFormula body (Fin.cons point assignment) =
        (targetStructure G transition colimit).evalFormula body
          (Fin.cons (componentEmbedding G transition colimit i point)
            (fun coordinate =>
              componentEmbedding G transition colimit i
                (assignment coordinate))) := by
      rw [← (componentEmbedding G transition colimit i).map_finCons]
      exact (evalFormula_componentEmbedding G transition colimit i body
        (Fin.cons point assignment)).symm
    _ ≤ _ := le_iSup
      (fun targetPoint : (targetStructure G transition colimit).Ball =>
        (targetStructure G transition colimit).evalFormula body
          (Fin.cons targetPoint (fun coordinate =>
            componentEmbedding G transition colimit i
              (assignment coordinate))))
      (componentEmbedding G transition colimit i point)

omit [IsDirectedOrder ι] [Nonempty ι]
  [DirectedSystem G
    (fun i j h => (transition i j h).toLinearIsometry)] in
/-- The value of a one-variable universal quantifier-free sentence in the
colimit target is the supremum of its stage values. -/
theorem sentenceValue_iSup_qf_eq_iSup_stageSentenceValues
    (colimit : UnitBallDirectedColimit G transition)
    (body : RationalQFFormula 1) :
    (BoundedUnitBall.RationalFormula.iSup
        (.qf body)).sentenceValue
          (targetStructure G transition colimit) =
      ⨆ i, (BoundedUnitBall.RationalFormula.iSup
        (.qf body)).sentenceValue (stageStructure G i) := by
  change (BoundedUnitBall.RationalFormula.iSup (.qf body)).eval
      (targetStructure G transition colimit) Fin.elim0 =
    ⨆ i, (BoundedUnitBall.RationalFormula.iSup (.qf body)).eval
      (stageStructure G i) Fin.elim0
  rw [eval_iSup_eq_iSup_componentEmbeddingBalls G transition colimit
    (.qf body) Fin.elim0]
  apply iSup_congr
  intro i
  simp only [BoundedUnitBall.RationalFormula.eval]
  apply iSup_congr
  intro point
  have preserved := evalFormula_componentEmbedding G transition colimit i
    body (Fin.cons point Fin.elim0)
  rw [(componentEmbedding G transition colimit i).map_finCons] at preserved
  have mappedEmpty :
      (fun coordinate : Fin 0 =>
        componentEmbedding G transition colimit i (Fin.elim0 coordinate)) =
        (Fin.elim0 : Fin 0 →
          (targetStructure G transition colimit).Ball) := by
    funext coordinate
    exact Fin.elim0 coordinate
  simpa only [mappedEmpty] using preserved

omit [IsDirectedOrder ι] [Nonempty ι]
  [DirectedSystem G
    (fun i j h => (transition i j h).toLinearIsometry)] in
/-- The value of a one-variable existential quantifier-free sentence in the
colimit target is the infimum of its stage values. -/
theorem sentenceValue_iInf_qf_eq_iInf_stageSentenceValues
    (colimit : UnitBallDirectedColimit G transition)
    (body : RationalQFFormula 1) :
    (BoundedUnitBall.RationalFormula.iInf
        (.qf body)).sentenceValue
          (targetStructure G transition colimit) =
      ⨅ i, (BoundedUnitBall.RationalFormula.iInf
        (.qf body)).sentenceValue (stageStructure G i) := by
  change (BoundedUnitBall.RationalFormula.iInf (.qf body)).eval
      (targetStructure G transition colimit) Fin.elim0 =
    ⨅ i, (BoundedUnitBall.RationalFormula.iInf (.qf body)).eval
      (stageStructure G i) Fin.elim0
  rw [eval_iInf_eq_iInf_componentEmbeddingBalls G transition colimit
    (.qf body) Fin.elim0]
  apply iInf_congr
  intro i
  simp only [BoundedUnitBall.RationalFormula.eval]
  apply iInf_congr
  intro point
  have preserved := evalFormula_componentEmbedding G transition colimit i
    body (Fin.cons point Fin.elim0)
  rw [(componentEmbedding G transition colimit i).map_finCons] at preserved
  have mappedEmpty :
      (fun coordinate : Fin 0 =>
        componentEmbedding G transition colimit i (Fin.elim0 coordinate)) =
        (Fin.elim0 : Fin 0 →
          (targetStructure G transition colimit).Ball) := by
    funext coordinate
    exact Fin.elim0 coordinate
  simpa only [mappedEmpty] using preserved

omit [IsDirectedOrder ι] [Nonempty ι]
  [DirectedSystem G
    (fun i j h => (transition i j h).toLinearIsometry)] in
/-- A universal-existential quantifier-free sentence that has value zero in
every stage also has value zero in the directed-colimit target.  This is the
basic inductive-sentence pattern; it does not assert elementarity of the
component embeddings. -/
theorem sentenceValue_iSup_iInf_qf_eq_zero_of_stages
    (colimit : UnitBallDirectedColimit G transition)
    (body : RationalQFFormula 2)
    (stageZero : ∀ i,
      (BoundedUnitBall.RationalFormula.iSup
        (.iInf (.qf body))).sentenceValue (stageStructure G i) =
          clampTruthValue 0) :
    (BoundedUnitBall.RationalFormula.iSup
      (.iInf (.qf body))).sentenceValue
        (targetStructure G transition colimit) = clampTruthValue 0 := by
  change (BoundedUnitBall.RationalFormula.iSup
      (.iInf (.qf body))).eval
        (targetStructure G transition colimit) Fin.elim0 =
    clampTruthValue 0
  rw [eval_iSup_eq_iSup_componentEmbeddingBalls G transition colimit
    (.iInf (.qf body)) Fin.elim0]
  apply le_antisymm
  · apply iSup_le
    intro i
    apply iSup_le
    intro point
    have mappedAssignment :
        (fun coordinate : Fin 1 =>
          componentEmbedding G transition colimit i
            (Fin.cons
              (α := fun _ => (stageStructure G i).Ball)
              point Fin.elim0 coordinate)) =
          Fin.cons
            (α := fun _ =>
              (targetStructure G transition colimit).Ball)
            (componentEmbedding G transition colimit i point) Fin.elim0 := by
      funext coordinate
      refine Fin.cases rfl (fun tail => ?_) coordinate
      exact Fin.elim0 tail
    calc
      (BoundedUnitBall.RationalFormula.iInf (.qf body)).eval
          (targetStructure G transition colimit)
            (Fin.cons (componentEmbedding G transition colimit i point)
              Fin.elim0) ≤
        (BoundedUnitBall.RationalFormula.iInf (.qf body)).eval
          (stageStructure G i) (Fin.cons point Fin.elim0) := by
        rw [← mappedAssignment]
        exact eval_iInf_qf_componentEmbedding_le G transition colimit i body
          (Fin.cons point Fin.elim0)
      _ ≤ (BoundedUnitBall.RationalFormula.iSup
            (.iInf (.qf body))).eval
          (stageStructure G i) Fin.elim0 := by
        change _ ≤ ⨆ stagePoint : (stageStructure G i).Ball,
          (BoundedUnitBall.RationalFormula.iInf (.qf body)).eval
            (stageStructure G i) (Fin.cons stagePoint Fin.elim0)
        exact le_iSup
          (fun stagePoint : (stageStructure G i).Ball =>
            (BoundedUnitBall.RationalFormula.iInf (.qf body)).eval
              (stageStructure G i) (Fin.cons stagePoint Fin.elim0)) point
      _ = clampTruthValue 0 := stageZero i
  · have clampZero_eq_bot : clampTruthValue 0 = (⊥ : TruthValue) := by
      apply Subtype.ext
      simp [clampTruthValue]
    rw [clampZero_eq_bot]
    exact bot_le

end DirectedLatticeLimit.UnitBallDirectedColimit

namespace BoundedUnitBall

open DirectedLatticeLimit.UnitBallDirectedColimit

/-- A rational theory presented entirely by one-variable universal
quantifier-free sentences. -/
def IsOneVariableUniversalQFTheory (theory : Theory) : Prop :=
  ∀ sentence ∈ theory, ∃ body : RationalQFFormula 1,
    sentence = RationalFormula.iSup (.qf body)

/-- A rational theory presented entirely by the one-variable
universal-existential quantifier-free pattern `sup x, inf y, φ(y, x)`.
This is the first concrete inductive fragment supported by the bounded
syntax. -/
def IsOneVariableInductiveQFTheory (theory : Theory) : Prop :=
  ∀ sentence ∈ theory, ∃ body : RationalQFFormula 2,
    sentence = RationalFormula.iSup (.iInf (.qf body))

/-- One-variable universal quantifier-free theories are closed under the
constructed unit-ball directed colimits. -/
theorem isClosedUnderUnitBallDirectedColimits_of_universalQF
    {theory : Theory} (fragment : IsOneVariableUniversalQFTheory theory) :
    IsClosedUnderUnitBallDirectedColimits.{u} theory := by
  intro ι _ _ _ G _ _ _ _ transition _ colimit stageModels sentence
    sentenceMem
  obtain ⟨body, sentence_eq⟩ := fragment sentence sentenceMem
  subst sentence
  rw [sentenceValue_iSup_qf_eq_iSup_stageSentenceValues
    G transition colimit body]
  have stageZero : ∀ i,
      (RationalFormula.iSup (.qf body)).sentenceValue
        (DirectedLatticeLimit.UnitBallDirectedColimit.stageStructure G i) =
          clampTruthValue 0 := by
    intro i
    exact stageModels i _ sentenceMem
  simp only [stageZero]
  apply le_antisymm
  · exact iSup_le fun _ => le_rfl
  · let i : ι := Classical.choice (inferInstance : Nonempty ι)
    exact le_iSup (fun _ : ι => clampTruthValue 0) i

/-- One-variable universal-existential quantifier-free theories are closed
under the constructed unit-ball directed colimits.  The proof uses density
for the outer universal variable and only the sound infimum inequality for
the inner existential variable. -/
theorem isClosedUnderUnitBallDirectedColimits_of_inductiveQF
    {theory : Theory} (fragment : IsOneVariableInductiveQFTheory theory) :
    IsClosedUnderUnitBallDirectedColimits.{u} theory := by
  intro ι _ _ _ G _ _ _ _ transition _ colimit stageModels sentence
    sentenceMem
  obtain ⟨body, sentence_eq⟩ := fragment sentence sentenceMem
  subst sentence
  exact sentenceValue_iSup_iInf_qf_eq_zero_of_stages G transition colimit
    body (fun i => stageModels i _ sentenceMem)

end BoundedUnitBall

end

end GurarijBanachLattice
