import GurarijBanachLattice.ModelTheory.ExternalRadialObstruction

/-!
# The fullness axiom and finite-inductive theory

The manuscript's fullness axiom is the universal-existential condition that
distinguishes whole closed unit balls from proper symmetric convex
substructures.  This file encodes its rational quantifier-free body, proves
it in every bundled real Banach lattice, and verifies that the proper-radius
counterexample fails it.
-/

namespace GurarijBanachLattice

noncomputable section

universe u

namespace BoundedUnitBall

/-- The clipped positive part `(1/2 - ‖x‖)\_+` in two variables.  Coordinate
zero is reserved for the existential witness and coordinate one for the
universal point. -/
def fullnessShortfallFormula : RationalQFFormula 2 :=
  .affine₂ (1 / 2) (-1) 0 (.norm (.variable 1)) (.constant 0)

/-- The quantifier-free body
`min ((1/2 - ‖x‖)\_+) (d(midpoint y 0, x))` of the fullness axiom. -/
def fullnessBody : RationalQFFormula 2 :=
  .min fullnessShortfallFormula
    (termEqualityFormula (.midpoint (.variable 0) .zero) (.variable 1))

/-- The rational universal-existential fullness sentence. -/
def fullnessSentence : RationalFormula.Sentence :=
  RationalFormula.inductiveQFSentence 1 1 fullnessBody

namespace ExternalStructure

attribute [local instance] metricSpace completeSpace
attribute [local instance] Structure.normedAddCommGroup Structure.normedSpace
  Structure.lattice Structure.realBanachLattice

private theorem coe_minTruthValue (left right : TruthValue) :
    (minTruthValue left right : ℝ) = min (left : ℝ) (right : ℝ) := by
  rfl

/-- Exact external evaluation of the fullness body. -/
theorem evalQF_fullnessBody_val (model : ExternalStructure.{u})
    (assignment : Fin 2 → model.Carrier) :
    (model.evalQF fullnessBody assignment : ℝ) =
      min
        (max 0
          ((1 / 2 : ℝ) -
            (model.normPredicate (assignment 1) : ℝ)))
        (dist (model.midpoint (assignment 0) model.zero) (assignment 1)) := by
  have shortfallLeOne :
      (1 / 2 : ℝ) - (model.normPredicate (assignment 1) : ℝ) ≤ 1 := by
    linarith [(model.normPredicate (assignment 1)).2.1]
  unfold fullnessBody fullnessShortfallFormula
  simp only [evalQF, evalTerm]
  rw [coe_minTruthValue, clampTruthValue_val]
  change
    min
      (max 0
        (min 1
          (((1 / 2 : ℚ) : ℝ) + ((-1 : ℚ) : ℝ) *
            (model.normPredicate (assignment 1) : ℝ) +
            ((0 : ℚ) : ℝ) *
              (clampTruthValue ((0 : ℚ) : ℝ) : ℝ))))
      (model.evalQF
        (termEqualityFormula (.midpoint (.variable 0) .zero) (.variable 1))
        assignment : ℝ) = _
  rw [evalQF_equalityFormula]
  norm_num
  have h : min 1
      ((1 / 2 : ℝ) + -(model.normPredicate (assignment 1) : ℝ)) =
      (1 / 2 : ℝ) + -(model.normPredicate (assignment 1) : ℝ) :=
    min_eq_right (by linarith)
  rw [h]
  ring_nf

/-- In a genuine closed unit ball, every point has an exact witness for the
fullness body: double the point when its norm is at most one half, and use
zero otherwise. -/
theorem exists_fullness_witness_ofBundled (bundled : Structure.{u})
    (point : bundled.Ball) :
    ∃ witness : bundled.Ball,
      (ofBundled bundled).evalQF fullnessBody ![witness, point] =
        clampTruthValue 0 := by
  by_cases pointSmall : ‖point.1‖ ≤ (1 / 2 : ℝ)
  · let witness : bundled.Ball :=
      ⟨(2 : ℝ) • point.1, by
        rw [norm_smul]
        norm_num
        linarith⟩
    refine ⟨witness, ?_⟩
    have midpoint_eq :
        (ofBundled bundled).midpoint witness (ofBundled bundled).zero =
          point := by
      apply Subtype.ext
      simp only [ofBundled, ClosedUnitBall.midpoint_val,
        ClosedUnitBall.zero_val, witness, add_zero, smul_smul]
      norm_num
    apply Subtype.ext
    rw [evalQF_fullnessBody_val]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, midpoint_eq,
      dist_self]
    simp [clampTruthValue]
  · refine ⟨ClosedUnitBall.zero, ?_⟩
    have shortfall_nonpos : (1 / 2 : ℝ) - ‖point.1‖ ≤ 0 := by
      linarith
    apply Subtype.ext
    rw [evalQF_fullnessBody_val]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ofBundled,
      normTruthValue_val]
    rw [max_eq_left shortfall_nonpos]
    simp [clampTruthValue]
    positivity

/-- The fullness sentence belongs to the semantic rational theory of all
bundled real Banach lattices. -/
theorem fullnessSentence_mem_realBanachLatticeTheory :
    fullnessSentence ∈ realBanachLatticeTheory.{u} := by
  intro bundled
  rw [← sentenceValue_ofBundled]
  unfold fullnessSentence
  rw [sentenceValue_inductiveQF]
  apply le_antisymm
  · apply iSup_le
    intro universalAssignment
    obtain ⟨witness, witnessZero⟩ :=
      exists_fullness_witness_ofBundled bundled (universalAssignment 0)
    calc
      (⨅ existentialBlock : Fin 1 → (ofBundled bundled).Carrier,
          (ofBundled bundled).evalQF fullnessBody
            (RationalFormula.blockAssignment 1 existentialBlock
              universalAssignment)) ≤
          (ofBundled bundled).evalQF fullnessBody
            (RationalFormula.blockAssignment 1 (fun _ => witness)
              universalAssignment) := iInf_le _ (fun _ => witness)
      _ = (ofBundled bundled).evalQF fullnessBody
          ![witness, universalAssignment 0] := by
            congr 1
            funext coordinate
            fin_cases coordinate <;>
              rfl
      _ = clampTruthValue 0 := witnessZero
  · have clampZero_eq_bot : clampTruthValue 0 = (⊥ : TruthValue) := by
      apply Subtype.ext
      simp [clampTruthValue]
    rw [clampZero_eq_bot]
    exact bot_le

namespace ProperRadiusCounterexample

/-- An interior point of ambient norm `3/8`, used to put a positive lower
bound on the fullness sentence in the proper-radius model. -/
def fullnessTestPoint : properModel.Carrier := by
  let point : ambient.Carrier :=
    ⟨(3 / 8 : ℝ), by
      change ‖(3 / 8 : ℝ)‖ ≤ 1
      norm_num [Real.norm_eq_abs]⟩
  refine ⟨point, ?_⟩
  rw [Metric.mem_closedBall]
  have normDistance :=
    normPredicate_eq_two_mul_dist_zero ambient_isModel point
  have normValue : (ambient.normPredicate point : ℝ) = 3 / 8 := by
    change ‖(3 / 8 : ℝ)‖ = 3 / 8
    norm_num [Real.norm_eq_abs]
  rw [normValue] at normDistance
  unfold radius
  linarith

/-- The fullness test point has norm predicate `3/8`. -/
theorem normPredicate_fullnessTestPoint :
    (properModel.normPredicate fullnessTestPoint : ℝ) = 3 / 8 := by
  change ‖(3 / 8 : ℝ)‖ = 3 / 8
  norm_num [Real.norm_eq_abs]

/-- No midpoint-with-zero of a point in the proper-radius model comes
closer than `1/16` to the fullness test point in the scaled metric. -/
theorem one_sixteenth_le_dist_midpoint_zero_fullnessTestPoint
    (witness : properModel.Carrier) :
    (1 / 16 : ℝ) ≤
      dist (properModel.midpoint witness properModel.zero)
        fullnessTestPoint := by
  have witnessNormLe := normPredicate_le_half witness
  have midpointNorm :=
    normPredicate_midpoint_zero properModel_isModel witness
  have midpointNormLe :
      (properModel.normPredicate
        (properModel.midpoint witness properModel.zero) : ℝ) ≤ 1 / 4 := by
    rw [midpointNorm]
    linarith
  have differenceNonpos :
      (properModel.normPredicate
          (properModel.midpoint witness properModel.zero) : ℝ) -
        (properModel.normPredicate fullnessTestPoint : ℝ) ≤ 0 := by
    rw [normPredicate_fullnessTestPoint]
    linarith
  have predicateDistance := properModel.normPredicate_dist_le
    (properModel.midpoint witness properModel.zero) fullnessTestPoint
  rw [abs_of_nonpos differenceNonpos,
    normPredicate_fullnessTestPoint] at predicateDistance
  linarith

/-- Every proposed witness leaves the fullness body at least `1/16` at the
test point. -/
theorem clamp_one_sixteenth_le_evalQF_fullnessBody
    (witness : properModel.Carrier) :
    clampTruthValue (1 / 16 : ℝ) ≤
      properModel.evalQF fullnessBody ![witness, fullnessTestPoint] := by
  change (clampTruthValue (1 / 16 : ℝ) : ℝ) ≤
    (properModel.evalQF fullnessBody ![witness, fullnessTestPoint] : ℝ)
  rw [evalQF_fullnessBody_val]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    normPredicate_fullnessTestPoint]
  norm_num [clampTruthValue]
  exact one_sixteenth_le_dist_midpoint_zero_fullnessTestPoint witness

/-- The proper-radius model assigns a strictly positive value to the
fullness sentence. -/
theorem clamp_one_sixteenth_le_sentenceValue_fullnessSentence :
    clampTruthValue (1 / 16 : ℝ) ≤
      properModel.sentenceValue fullnessSentence := by
  unfold fullnessSentence
  rw [sentenceValue_inductiveQF]
  calc
    clampTruthValue (1 / 16 : ℝ) ≤
        ⨅ existentialBlock : Fin 1 → properModel.Carrier,
          properModel.evalQF fullnessBody
            (RationalFormula.blockAssignment 1 existentialBlock
              (fun _ => fullnessTestPoint)) := by
      apply le_iInf
      intro existentialBlock
      have assignment_eq :
          RationalFormula.blockAssignment 1 existentialBlock
              (fun _ => fullnessTestPoint) =
            ![existentialBlock 0, fullnessTestPoint] := by
        funext coordinate
        fin_cases coordinate <;>
          rfl
      rw [assignment_eq]
      exact clamp_one_sixteenth_le_evalQF_fullnessBody
        (existentialBlock 0)
    _ ≤ ⨆ universalAssignment : Fin 1 → properModel.Carrier,
        ⨅ existentialBlock : Fin 1 → properModel.Carrier,
          properModel.evalQF fullnessBody
            (RationalFormula.blockAssignment 1 existentialBlock
              universalAssignment) := by
      exact le_iSup
        (fun universalAssignment : Fin 1 → properModel.Carrier =>
          ⨅ existentialBlock : Fin 1 → properModel.Carrier,
            properModel.evalQF fullnessBody
              (RationalFormula.blockAssignment 1 existentialBlock
                universalAssignment))
        (fun _ => fullnessTestPoint)

/-- Quantitative separation from zero witnesses failure of the fullness
sentence. -/
theorem sentenceValue_fullnessSentence_ne_zero :
    properModel.sentenceValue fullnessSentence ≠ clampTruthValue 0 := by
  intro sentenceZero
  have positiveLeZero :=
    clamp_one_sixteenth_le_sentenceValue_fullnessSentence
  rw [sentenceZero] at positiveLeZero
  change (max 0 (min 1 (1 / 16 : ℝ)) ≤
    max 0 (min 1 (0 : ℝ))) at positiveLeZero
  norm_num at positiveLeZero

/-- The proper-radius universal counterexample is excluded by the semantic
theory once the fullness sentence is retained. -/
theorem not_isModel_realBanachLatticeTheory :
    ¬ properModel.IsModel realBanachLatticeTheory.{0} := by
  intro modelTheory
  exact sentenceValue_fullnessSentence_ne_zero
    (modelTheory fullnessSentence
      fullnessSentence_mem_realBanachLatticeTheory)

end ProperRadiusCounterexample

end ExternalStructure

/-- The finite-inductive rational subtheory consists of all bundled-valid
universal-existential closures of rational quantifier-free formulas.  Unlike
the finite-universal fragment, it contains the manuscript's fullness axiom. -/
def finiteInductiveRealBanachLatticeTheory : Theory :=
  {sentence | ∃ (universalVariables existentialVariables : ℕ)
      (body : RationalQFFormula
        (universalVariables + existentialVariables)),
    sentence = RationalFormula.inductiveQFSentence
      universalVariables existentialVariables body ∧
      sentence ∈ realBanachLatticeTheory.{u}}

/-- Membership records a finite universal-existential presentation together
with validity in every bundled real Banach lattice. -/
theorem mem_finiteInductiveRealBanachLatticeTheory_iff
    {sentence : RationalFormula.Sentence} :
    sentence ∈ finiteInductiveRealBanachLatticeTheory.{u} ↔
      ∃ (universalVariables existentialVariables : ℕ)
        (body : RationalQFFormula
          (universalVariables + existentialVariables)),
        sentence = RationalFormula.inductiveQFSentence
          universalVariables existentialVariables body ∧
          sentence ∈ realBanachLatticeTheory.{u} :=
  Iff.rfl

/-- The finite-inductive theory is a subtheory of the full semantic rational
theory. -/
theorem finiteInductiveRealBanachLatticeTheory_subset_realBanachLatticeTheory :
    finiteInductiveRealBanachLatticeTheory.{u} ⊆
      realBanachLatticeTheory.{u} := by
  intro sentence sentenceMem
  obtain ⟨_, _, _, _, sentenceValid⟩ := sentenceMem
  exact sentenceValid

/-- Every axiom of the finite-inductive theory has the required finite
universal-existential quantifier-free form. -/
theorem finiteInductiveRealBanachLatticeTheory_isFiniteInductiveQFTheory :
    IsFiniteInductiveQFTheory
      finiteInductiveRealBanachLatticeTheory.{u} := by
  intro sentence sentenceMem
  obtain ⟨universalVariables, existentialVariables, body, sentence_eq, _⟩ :=
    sentenceMem
  exact ⟨universalVariables, existentialVariables, body, sentence_eq⟩

/-- Every bundled real Banach lattice models the finite-inductive semantic
subtheory. -/
theorem Structure.isModel_finiteInductiveRealBanachLatticeTheory
    (model : Structure.{u}) :
    model.IsModel finiteInductiveRealBanachLatticeTheory.{u} := by
  intro sentence sentenceMem
  exact
    (finiteInductiveRealBanachLatticeTheory_subset_realBanachLatticeTheory
      sentenceMem) model

/-- Finite-inductive rational theories are preserved by the constructed
unit-ball directed colimits. -/
theorem finiteInductiveRealBanachLatticeTheory_closedUnderUnitBallDirectedColimits :
    IsClosedUnderUnitBallDirectedColimits.{u}
      finiteInductiveRealBanachLatticeTheory.{u} :=
  isClosedUnderUnitBallDirectedColimits_of_finiteInductiveQF
    finiteInductiveRealBanachLatticeTheory_isFiniteInductiveQFTheory

/-- The fullness sentence is an explicit axiom of the finite-inductive
subtheory. -/
theorem fullnessSentence_mem_finiteInductiveRealBanachLatticeTheory :
    fullnessSentence ∈ finiteInductiveRealBanachLatticeTheory.{u} :=
  ⟨1, 1, fullnessBody, rfl,
    ExternalStructure.fullnessSentence_mem_realBanachLatticeTheory⟩

namespace ExternalStructure

/-- Every intended external unit ball models the finite-inductive theory. -/
theorem isModel_finiteInductiveRealBanachLatticeTheory_of_isRealBanachLatticeUnitBall
    {model : ExternalStructure.{u}}
    (intended : IsRealBanachLatticeUnitBall model) :
    model.IsModel finiteInductiveRealBanachLatticeTheory.{u} := by
  obtain ⟨bundled, ⟨isomorphism⟩⟩ := intended
  exact (isomorphism.isModel_iff
    finiteInductiveRealBanachLatticeTheory.{u}).mp
      ((isModel_ofBundled_iff bundled
        finiteInductiveRealBanachLatticeTheory.{u}).2
          bundled.isModel_finiteInductiveRealBanachLatticeTheory)

/-- The corrected reconstruction problem: recover an intended real Banach
lattice unit ball from the finite-inductive rational theory that includes
fullness.  No value is asserted here. -/
def ModelsReconstructFromFiniteInductiveTheory : Prop :=
  ∀ model : ExternalStructure.{u},
    model.IsModel finiteInductiveRealBanachLatticeTheory.{u} →
      IsRealBanachLatticeUnitBall model

/-- Two-sided identification by the corrected finite-inductive theory. -/
def IdentifiesFiniteInductiveRealBanachLatticeTheory : Prop :=
  ∀ model : ExternalStructure.{u},
    model.IsModel finiteInductiveRealBanachLatticeTheory.{u} ↔
      IsRealBanachLatticeUnitBall model

/-- Since intended unit balls model the finite-inductive theory, two-sided
identification is equivalent to its reconstruction direction. -/
theorem identifiesFiniteInductive_iff_reconstructs :
    IdentifiesFiniteInductiveRealBanachLatticeTheory.{u} ↔
      ModelsReconstructFromFiniteInductiveTheory.{u} := by
  constructor
  · intro identification model modelTheory
    exact (identification model).mp modelTheory
  · intro reconstructs model
    constructor
    · exact reconstructs model
    · exact
        isModel_finiteInductiveRealBanachLatticeTheory_of_isRealBanachLatticeUnitBall

namespace ProperRadiusCounterexample

/-- The proper-radius structure is not a model of the corrected theory,
because that theory contains fullness. -/
theorem not_isModel_finiteInductiveRealBanachLatticeTheory :
    ¬ properModel.IsModel finiteInductiveRealBanachLatticeTheory.{0} := by
  intro modelTheory
  exact sentenceValue_fullnessSentence_ne_zero
    (modelTheory fullnessSentence
      fullnessSentence_mem_finiteInductiveRealBanachLatticeTheory)

/-- Every whole unit ball satisfies fullness, which fails in the proper subball. -/
theorem not_isRealBanachLatticeUnitBall : ¬ IsRealBanachLatticeUnitBall properModel :=
  fun intended => not_isModel_finiteInductiveRealBanachLatticeTheory
    (isModel_finiteInductiveRealBanachLatticeTheory_of_isRealBanachLatticeUnitBall intended)

theorem not_modelsReconstructAsRealBanachLattice :
    ¬ ModelsReconstructAsRealBanachLattice.{0} :=
  fun h => not_isRealBanachLatticeUnitBall (h properModel properModel_isModel)

theorem not_identifies_metricSemantics :
    ¬ IdentifiesFiniteUniversalRealBanachLatticeTheory metricSemantics.{0} := by
  rw [identifies_metricSemantics_iff_reconstructs]
  exact not_modelsReconstructAsRealBanachLattice

end ProperRadiusCounterexample

end ExternalStructure

end BoundedUnitBall

end


end GurarijBanachLattice
