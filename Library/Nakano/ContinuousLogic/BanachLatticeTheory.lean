import Nakano.ContinuousLogic.ComponentTerms
import ContinuousLogic.UniversalTheory
import ContinuousLogic.Theory
import Mathlib.Data.Rat.Encodable
import Mathlib.Tactic.DeriveCountable

/-!
# First recursive closed-ball Banach-lattice axioms

This begins the manuscript's recursive `Sigma_BL` list with explicit indexed
codes for inclusion coherence, the additive group laws, and rational-scalar
coherence.  Every code compiles to a literal closed continuous-logic
condition, and canonical many-ball Banach lattices satisfy each fragment.
-/

namespace Nakano.ContinuousLogic

noncomputable section

open _root_.ContinuousLogic

namespace BanachLatticeTheory

/-- The one-variable context at ball radius `n`. -/
def unaryContext (n : BallRadius) : Context banachLatticeSignature 1 :=
  fun _ ↦ n

/-- The two-variable constant-radius context at `n`. -/
def binaryContext (n : BallRadius) : Context banachLatticeSignature 2 :=
  fun _ ↦ n

/-- The three-variable constant-radius context at `n`. -/
def ternaryContext (n : BallRadius) : Context banachLatticeSignature 3 :=
  fun _ ↦ n

/-- Codes for the inclusion/zero coherence part of the recursive closed-ball
Banach-lattice theory. -/
inductive InclusionCoherenceAxiom : Type
  | zero {n m : BallRadius} (h : n ≤ m)
  | identity (n : BallRadius)
  | composition {n m k : BallRadius} (hnm : n ≤ m) (hmk : m ≤ k)
  deriving Countable


/-- Compile one inclusion-coherence code into a literal universally closed
exact condition. -/
def InclusionCoherenceAxiom.condition :
    InclusionCoherenceAxiom → ClosedCondition banachLatticeSignature
  | .zero (n := n) (m := m) h =>
      universalTermEquationCondition
        (BanachLatticeTerm.inclusion h
          (BanachLatticeTerm.zero
            (Γ := Context.empty banachLatticeSignature) n))
        (BanachLatticeTerm.zero
          (Γ := Context.empty banachLatticeSignature) m)
  | .identity n =>
      let term : Term banachLatticeSignature (unaryContext n) n :=
        .variable (.ofIndex 0)
      universalTermEquationCondition
        (BanachLatticeTerm.inclusion (le_refl n) term) term
  | .composition (n := n) hnm hmk =>
      let term : Term banachLatticeSignature (unaryContext n) n :=
        .variable (.ofIndex 0)
      universalTermEquationCondition
        (BanachLatticeTerm.inclusion hmk
          (BanachLatticeTerm.inclusion hnm term))
        (BanachLatticeTerm.inclusion (hnm.trans hmk) term)

/-- The first literal recursive subtheory of `Sigma_BL`: zero preservation,
identity inclusions, and composition of inclusions. -/
def inclusionCoherenceTheory : Theory banachLatticeSignature :=
  Set.range InclusionCoherenceAxiom.condition

@[simp]
theorem mem_inclusionCoherenceTheory (condition : ClosedCondition banachLatticeSignature) :
    condition ∈ inclusionCoherenceTheory ↔
      ∃ code, InclusionCoherenceAxiom.condition code = condition :=
  Iff.rfl

/-- Every canonical many-ball presentation of a complete real Banach lattice
satisfies the literal inclusion-coherence subtheory. -/
theorem standard_models_inclusionCoherenceTheory
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Lattice E] [IsOrderedAddMonoid E]
    [IsOrderedModule ℝ E] [HasSolidNorm E] :
    Theory.Models inclusionCoherenceTheory
      (standardBanachLatticeStructure (E := E)).toPrestructure := by
  intro condition hcondition
  rcases hcondition with ⟨code, rfl⟩
  cases code with
  | zero h =>
      rw [InclusionCoherenceAxiom.condition,
        universalTermEquationCondition_satisfiedBy_iff]
      intro assignment
      apply nndist_eq_zero.mpr
      rfl
  | identity n =>
      rw [InclusionCoherenceAxiom.condition,
        universalTermEquationCondition_satisfiedBy_iff]
      intro assignment
      apply nndist_eq_zero.mpr
      rfl
  | composition hnm hmk =>
      rw [InclusionCoherenceAxiom.condition,
        universalTermEquationCondition_satisfiedBy_iff]
      intro assignment
      apply nndist_eq_zero.mpr
      rfl

/-- Codes for the additive commutative-group part of the recursive closed-ball
theory.  Each identity compares terms only after both sides have been placed
in the same literal output ball. -/
inductive AdditiveAxiom : Type
  | leftZero (n : BallRadius)
  | commutativity (n : BallRadius)
  | associativity (n : BallRadius)
  | inverse (n : BallRadius)
  deriving Countable


/-- Compile one additive-group code into a universally closed exact
condition. -/
def AdditiveAxiom.condition :
    AdditiveAxiom → ClosedCondition banachLatticeSignature
  | .leftZero n =>
      let term : Term banachLatticeSignature (unaryContext n) n :=
        .variable (.ofIndex 0)
      universalTermEquationCondition
        (BanachLatticeTerm.add (BanachLatticeTerm.zero n) term)
        (BanachLatticeTerm.inclusion (PNat.lt_add_right n n).le term)
  | .commutativity n =>
      let left : Term banachLatticeSignature (binaryContext n) n :=
        .variable (.ofIndex 0)
      let right : Term banachLatticeSignature (binaryContext n) n :=
        .variable (.ofIndex 1)
      universalTermEquationCondition
        (BanachLatticeTerm.add left right)
        (BanachLatticeTerm.add right left)
  | .associativity n =>
      let first : Term banachLatticeSignature (ternaryContext n) n :=
        .variable (.ofIndex 0)
      let second : Term banachLatticeSignature (ternaryContext n) n :=
        .variable (.ofIndex 1)
      let third : Term banachLatticeSignature (ternaryContext n) n :=
        .variable (.ofIndex 2)
      let h : n ≤ n + n := (PNat.lt_add_right n n).le
      universalTermEquationCondition
        (BanachLatticeTerm.add
          (BanachLatticeTerm.add first second)
          (BanachLatticeTerm.inclusion h third))
        (BanachLatticeTerm.add
          (BanachLatticeTerm.inclusion h first)
          (BanachLatticeTerm.add second third))
  | .inverse n =>
      let term : Term banachLatticeSignature (unaryContext n) n :=
        .variable (.ofIndex 0)
      universalTermEquationCondition
        (BanachLatticeTerm.add term (BanachLatticeTerm.neg term))
        (BanachLatticeTerm.zero (n + n))

/-- The additive commutative-group fragment of the recursive theory. -/
def additiveTheory : Theory banachLatticeSignature :=
  Set.range AdditiveAxiom.condition

@[simp]
theorem mem_additiveTheory (condition : ClosedCondition banachLatticeSignature) :
    condition ∈ additiveTheory ↔
      ∃ code, AdditiveAxiom.condition code = condition :=
  Iff.rfl

/-- Canonical many-ball presentations satisfy the literal additive fragment. -/
theorem standard_models_additiveTheory
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Lattice E] [IsOrderedAddMonoid E]
    [IsOrderedModule ℝ E] [HasSolidNorm E] :
    Theory.Models additiveTheory
      (standardBanachLatticeStructure (E := E)).toPrestructure := by
  intro condition hcondition
  rcases hcondition with ⟨code, rfl⟩
  cases code with
  | leftZero n =>
      rw [AdditiveAxiom.condition,
        universalTermEquationCondition_satisfiedBy_iff]
      intro assignment
      apply nndist_eq_zero.mpr
      simp
  | commutativity n =>
      rw [AdditiveAxiom.condition,
        universalTermEquationCondition_satisfiedBy_iff]
      intro assignment
      apply nndist_eq_zero.mpr
      simp [add_comm]
  | associativity n =>
      rw [AdditiveAxiom.condition,
        universalTermEquationCondition_satisfiedBy_iff]
      intro assignment
      apply nndist_eq_zero.mpr
      simp [add_assoc]
  | inverse n =>
      rw [AdditiveAxiom.condition,
        universalTermEquationCondition_satisfiedBy_iff]
      intro assignment
      apply nndist_eq_zero.mpr
      simp

/-- Codes for the first rational-scalar coherence identities. -/
inductive ScalarCoherenceAxiom : Type
  | zero (n : BallRadius)
  | one (n : BallRadius)
  | targetInclusion (q : ℚ) {n m k : BallRadius}
      (hq : q.nnabs * ((n : ℕ) : ℚ≥0) ≤ ((m : ℕ) : ℚ≥0))
      (hmk : m ≤ k)
  | composition (q p : ℚ) {n m k : BallRadius}
      (hq : q.nnabs * ((n : ℕ) : ℚ≥0) ≤ ((m : ℕ) : ℚ≥0))
      (hp : p.nnabs * ((m : ℕ) : ℚ≥0) ≤ ((k : ℕ) : ℚ≥0))
      (hproduct : (p * q).nnabs * ((n : ℕ) : ℚ≥0) ≤ ((k : ℕ) : ℚ≥0))
  | distributesAdd (q : ℚ) {n m : BallRadius}
      (hq : q.nnabs * ((n : ℕ) : ℚ≥0) ≤ ((m : ℕ) : ℚ≥0))
      (hsum : q.nnabs * (((n + n : BallRadius) : ℕ) : ℚ≥0) ≤
        (((m + m : BallRadius) : ℕ) : ℚ≥0))
  | addScalars (p q : ℚ) {n m : BallRadius}
      (hp : p.nnabs * ((n : ℕ) : ℚ≥0) ≤ ((m : ℕ) : ℚ≥0))
      (hq : q.nnabs * ((n : ℕ) : ℚ≥0) ≤ ((m : ℕ) : ℚ≥0))
      (hsum : (p + q).nnabs * ((n : ℕ) : ℚ≥0) ≤
        (((m + m : BallRadius) : ℕ) : ℚ≥0))
  deriving Countable


/-- Compile rational-scalar zero, identity, and target-ball coherence into
literal universal conditions. -/
def ScalarCoherenceAxiom.condition :
    ScalarCoherenceAxiom → ClosedCondition banachLatticeSignature
  | .zero n =>
      let term : Term banachLatticeSignature (unaryContext n) n :=
        .variable (.ofIndex 0)
      universalTermEquationCondition
        (BanachLatticeTerm.smul 0 n n (by
          have hzero : (0 : ℚ).nnabs = 0 := by
            apply Subtype.ext
            norm_num [Rat.coe_nnabs]
          simp [hzero]) term)
        (BanachLatticeTerm.zero n)
  | .one n =>
      let term : Term banachLatticeSignature (unaryContext n) n :=
        .variable (.ofIndex 0)
      universalTermEquationCondition
        (BanachLatticeTerm.smul 1 n n (by
          have hone : (1 : ℚ).nnabs = 1 := by
            apply Subtype.ext
            norm_num [Rat.coe_nnabs]
          simp [hone]) term) term
  | .targetInclusion q (n := n) (m := m) (k := k) hq hmk =>
      let term : Term banachLatticeSignature (unaryContext n) n :=
        .variable (.ofIndex 0)
      let hqk : q.nnabs * ((n : ℕ) : ℚ≥0) ≤ ((k : ℕ) : ℚ≥0) :=
        hq.trans (by exact_mod_cast hmk)
      universalTermEquationCondition
        (BanachLatticeTerm.inclusion hmk
          (BanachLatticeTerm.smul q n m hq term))
        (BanachLatticeTerm.smul q n k hqk term)
  | .composition q p (n := n) (m := m) (k := k) hq hp hproduct =>
      let term : Term banachLatticeSignature (unaryContext n) n :=
        .variable (.ofIndex 0)
      universalTermEquationCondition
        (BanachLatticeTerm.smul p m k hp
          (BanachLatticeTerm.smul q n m hq term))
        (BanachLatticeTerm.smul (p * q) n k hproduct term)
  | .distributesAdd q (n := n) (m := m) hq hsum =>
      let left : Term banachLatticeSignature (binaryContext n) n :=
        .variable (.ofIndex 0)
      let right : Term banachLatticeSignature (binaryContext n) n :=
        .variable (.ofIndex 1)
      universalTermEquationCondition
        (BanachLatticeTerm.add
          (BanachLatticeTerm.smul q n m hq left)
          (BanachLatticeTerm.smul q n m hq right))
        (BanachLatticeTerm.smul q (n + n) (m + m) hsum
          (BanachLatticeTerm.add left right))
  | .addScalars p q (n := n) (m := m) hp hq hsum =>
      let term : Term banachLatticeSignature (unaryContext n) n :=
        .variable (.ofIndex 0)
      universalTermEquationCondition
        (BanachLatticeTerm.add
          (BanachLatticeTerm.smul p n m hp term)
          (BanachLatticeTerm.smul q n m hq term))
        (BanachLatticeTerm.smul (p + q) n (m + m) hsum term)

/-- The first rational-scalar coherence fragment. -/
def scalarCoherenceTheory : Theory banachLatticeSignature :=
  Set.range ScalarCoherenceAxiom.condition

@[simp]
theorem mem_scalarCoherenceTheory (condition : ClosedCondition banachLatticeSignature) :
    condition ∈ scalarCoherenceTheory ↔
      ∃ code, ScalarCoherenceAxiom.condition code = condition :=
  Iff.rfl

/-- Canonical many-ball presentations satisfy scalar zero, identity, and
target-ball coherence. -/
theorem standard_models_scalarCoherenceTheory
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Lattice E] [IsOrderedAddMonoid E]
    [IsOrderedModule ℝ E] [HasSolidNorm E] :
    Theory.Models scalarCoherenceTheory
      (standardBanachLatticeStructure (E := E)).toPrestructure := by
  intro condition hcondition
  rcases hcondition with ⟨code, rfl⟩
  cases code with
  | zero n =>
      rw [ScalarCoherenceAxiom.condition,
        universalTermEquationCondition_satisfiedBy_iff]
      intro assignment
      apply nndist_eq_zero.mpr
      simp
  | one n =>
      rw [ScalarCoherenceAxiom.condition,
        universalTermEquationCondition_satisfiedBy_iff]
      intro assignment
      apply nndist_eq_zero.mpr
      simp
  | targetInclusion q hq hmk =>
      rw [ScalarCoherenceAxiom.condition,
        universalTermEquationCondition_satisfiedBy_iff]
      intro assignment
      apply nndist_eq_zero.mpr
      rfl
  | composition q p hq hp hproduct =>
      rw [ScalarCoherenceAxiom.condition,
        universalTermEquationCondition_satisfiedBy_iff]
      intro assignment
      apply nndist_eq_zero.mpr
      simp [mul_smul]
  | distributesAdd q hq hsum =>
      rw [ScalarCoherenceAxiom.condition,
        universalTermEquationCondition_satisfiedBy_iff]
      intro assignment
      apply nndist_eq_zero.mpr
      simp [smul_add]
  | addScalars p q hp hq hsum =>
      rw [ScalarCoherenceAxiom.condition,
        universalTermEquationCondition_satisfiedBy_iff]
      intro assignment
      apply nndist_eq_zero.mpr
      simp [add_smul]

/-- The ratio `n / m` as a truth value whenever `B_n` includes into `B_m`.
This is the exact factor relating the normalized metric and norm predicates
on the two sorts. -/
def radiusRatio {n m : BallRadius} (h : n ≤ m) : TruthValue :=
  ⟨radiusNNReal n / radiusNNReal m, by
    constructor
    · positivity
    · apply (div_le_one (radiusNNReal_pos m)).2
      have hnat : (n : ℕ) ≤ (m : ℕ) := h
      change ((n : ℕ) : NNReal) ≤ ((m : ℕ) : NNReal)
      exact_mod_cast hnat⟩

@[simp]
theorem radiusRatio_coe {n m : BallRadius} (h : n ≤ m) :
    (radiusRatio h : ℝ) =
      (radiusNNReal n : ℝ) / (radiusNNReal m : ℝ) :=
  rfl

/-- Codes for the cross-sort normalization clauses. -/
inductive CrossSortAxiom : Type
  | inclusionIsometry (n m : BallRadius) (h : n ≤ m)
  | normCoherence (n m : BallRadius) (h : n ≤ m)
  deriving Countable

/-- Compile raw inclusion isometry and norm coherence using the exact
`n / m` factor forced by the normalized predicates. -/
def CrossSortAxiom.condition :
    CrossSortAxiom → ClosedCondition banachLatticeSignature
  | .inclusionIsometry n m h =>
      let left : Term banachLatticeSignature (binaryContext n) n :=
        .variable (.ofIndex 0)
      let right : Term banachLatticeSignature (binaryContext n) n :=
        .variable (.ofIndex 1)
      universalFormulaEquationCondition
        (.distance (BanachLatticeTerm.inclusion h left)
          (BanachLatticeTerm.inclusion h right))
        (Formula.scale (radiusRatio (n := n) (m := m) h)
          (.distance left right))
  | .normCoherence n m h =>
      let term : Term banachLatticeSignature (unaryContext n) n :=
        .variable (.ofIndex 0)
      universalFormulaEquationCondition
        (BanachLatticeFormula.norm (BanachLatticeTerm.inclusion h term))
        (Formula.scale (radiusRatio (n := n) (m := m) h)
          (BanachLatticeFormula.norm term))

/-- The cross-sort inclusion-isometry and norm-coherence fragment. -/
def crossSortTheory : Theory banachLatticeSignature :=
  Set.range CrossSortAxiom.condition

@[simp]
theorem mem_crossSortTheory (condition : ClosedCondition banachLatticeSignature) :
    condition ∈ crossSortTheory ↔
      ∃ code, CrossSortAxiom.condition code = condition :=
  Iff.rfl

/-- Every canonical many-ball presentation satisfies each normalized
cross-sort clause. -/
theorem standard_satisfies_crossSortCondition
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Lattice E] [IsOrderedAddMonoid E]
    [IsOrderedModule ℝ E] [HasSolidNorm E]
    (code : CrossSortAxiom) :
    code.condition.SatisfiedBy
      (standardBanachLatticeStructure (E := E)).toPrestructure := by
  cases code with
  | inclusionIsometry n m h =>
      rw [CrossSortAxiom.condition,
        universalFormulaEquationCondition_satisfiedBy_iff]
      intro assignment
      change (i : Fin 2) → ClosedBall E n at assignment
      apply Subtype.ext
      simp only [Formula.realize, Formula.realize_scale,
        TruthValue.coe_product, normalizedDistance_coe]
      change nndist (assignment 0 : E) (assignment 1 : E) /
          ballMetricBound m =
        (↑(radiusNNReal n / radiusNNReal m) : ℝ) *
          (nndist (assignment 0 : E) (assignment 1 : E) /
            ballMetricBound n)
      simp only [ballMetricBound, NNReal.coe_mul, NNReal.coe_div]
      have hn : (radiusNNReal n : ℝ) ≠ 0 := by
        exact_mod_cast (ne_of_gt (radiusNNReal_pos n))
      have hm : (radiusNNReal m : ℝ) ≠ 0 := by
        exact_mod_cast (ne_of_gt (radiusNNReal_pos m))
      field_simp [hn, hm]
  | normCoherence n m h =>
      rw [CrossSortAxiom.condition,
        universalFormulaEquationCondition_satisfiedBy_iff]
      intro assignment
      change (i : Fin 1) → ClosedBall E n at assignment
      apply Subtype.ext
      simp only [BanachLatticeFormula.norm, Formula.realize,
        Formula.realize_scale, TruthValue.coe_product]
      change ‖(assignment 0 : E)‖ / (m : ℕ) =
        (↑(radiusNNReal n / radiusNNReal m) : ℝ) *
          (‖(assignment 0 : E)‖ / (n : ℕ))
      simp only [radiusNNReal, NNReal.coe_div, NNReal.coe_natCast]
      field_simp

/-- Canonical presentations model the cross-sort fragment. -/
theorem standard_models_crossSortTheory
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Lattice E] [IsOrderedAddMonoid E]
    [IsOrderedModule ℝ E] [HasSolidNorm E] :
    Theory.Models crossSortTheory
      (standardBanachLatticeStructure (E := E)).toPrestructure := by
  intro condition hcondition
  rcases hcondition with ⟨code, rfl⟩
  exact standard_satisfies_crossSortCondition code

/-- Codes for the first norm/metric clauses whose truth-value normalizations
already agree exactly. -/
inductive NormMetricAxiom : Type
  | zero (n : BallRadius)
  | metricCompatibility (n : BallRadius)
  deriving Countable

/-- Compile norm-zero and `d(x,y) = ‖x-y‖` into universal formula-value
equations.  The subtraction term lies in `B_{2n}`, so both displayed values
are normalized by `2n`. -/
def NormMetricAxiom.condition :
    NormMetricAxiom → ClosedCondition banachLatticeSignature
  | .zero n =>
      universalFormulaEquationCondition
        (BanachLatticeFormula.norm
          (BanachLatticeTerm.zero
            (Γ := Context.empty banachLatticeSignature) n))
        (.constant trueValue)
  | .metricCompatibility n =>
      let left : Term banachLatticeSignature (binaryContext n) n :=
        .variable (.ofIndex 0)
      let right : Term banachLatticeSignature (binaryContext n) n :=
        .variable (.ofIndex 1)
      universalFormulaEquationCondition
        (.distance left right)
        (BanachLatticeFormula.norm (BanachLatticeTerm.sub left right))

/-- The first norm/metric compatibility fragment. -/
def normMetricTheory : Theory banachLatticeSignature :=
  Set.range NormMetricAxiom.condition

@[simp]
theorem mem_normMetricTheory (condition : ClosedCondition banachLatticeSignature) :
    condition ∈ normMetricTheory ↔
      ∃ code, NormMetricAxiom.condition code = condition :=
  Iff.rfl

/-- Every canonical many-ball presentation satisfies norm-zero and the exact
metric/norm compatibility clause. -/
theorem standard_satisfies_normMetricCondition
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Lattice E] [IsOrderedAddMonoid E]
    [IsOrderedModule ℝ E] [HasSolidNorm E]
    (code : NormMetricAxiom) :
    code.condition.SatisfiedBy
      (standardBanachLatticeStructure (E := E)).toPrestructure := by
  cases code with
  | zero n =>
      rw [NormMetricAxiom.condition,
        universalFormulaEquationCondition_satisfiedBy_iff]
      intro assignment
      change normalizedNormPredicate n (ballZero (E := E) n) = trueValue
      apply Subtype.ext
      simp [normalizedNormPredicate, ballZero]
  | metricCompatibility n =>
      rw [NormMetricAxiom.condition,
        universalFormulaEquationCondition_satisfiedBy_iff]
      intro assignment
      change (i : Fin 2) → ClosedBall E n at assignment
      change normalizedDistance
          (standardBanachLatticeStructure (E := E)).toPrestructure n
          (assignment 0) (assignment 1) =
        normalizedNormPredicate (n + n)
          ((BanachLatticeTerm.sub
            (Term.variable (.ofIndex 0))
            (Term.variable (.ofIndex 1))).realize
              (standardBanachLatticeStructure (E := E)).toPrestructure
              assignment)
      apply Subtype.ext
      simp only [normalizedDistance_coe, normalizedNormPredicate_val,
        BanachLatticeTerm.realize_sub]
      change (nndist (assignment 0 : E) (assignment 1 : E) /
          ballMetricBound n : NNReal) =
        ‖(assignment 0 : E) - (assignment 1 : E)‖ / ((n + n : BallRadius) : ℕ)
      rw [nndist_dist, dist_eq_norm]
      simp [ballMetricBound, radiusNNReal]
      ring

/-- Canonical presentations model the first norm/metric fragment. -/
theorem standard_models_normMetricTheory
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Lattice E] [IsOrderedAddMonoid E]
    [IsOrderedModule ℝ E] [HasSolidNorm E] :
    Theory.Models normMetricTheory
      (standardBanachLatticeStructure (E := E)).toPrestructure := by
  intro condition hcondition
  rcases hcondition with ⟨code, rfl⟩
  exact standard_satisfies_normMetricCondition code

/-- The factor `|q| n / m` relating normalized norms before and after a
rational scalar symbol `B_n → B_m`. -/
def scalarNormRatio (q : ℚ) (n m : BallRadius)
    (h : q.nnabs * ((n : ℕ) : ℚ≥0) ≤ ((m : ℕ) : ℚ≥0)) :
    TruthValue :=
  ⟨((q.nnabs : ℚ≥0) : ℝ) * (n : ℕ) / (m : ℕ), by
    constructor
    · positivity
    · apply (div_le_one (by exact_mod_cast m.pos)).2
      exact_mod_cast h⟩

@[simp]
theorem scalarNormRatio_coe (q : ℚ) (n m : BallRadius)
    (h : q.nnabs * ((n : ℕ) : ℚ≥0) ≤ ((m : ℕ) : ℚ≥0)) :
    (scalarNormRatio q n m h : ℝ) =
      ((q.nnabs : ℚ≥0) : ℝ) * (n : ℕ) / (m : ℕ) :=
  rfl

/-- Codes for the triangle and rational norm-homogeneity schemes. -/
inductive NormAxiom : Type
  | triangle (n : BallRadius)
  | scalarHomogeneity (q : ℚ) (n m : BallRadius)
      (h : q.nnabs * ((n : ℕ) : ℚ≥0) ≤ ((m : ℕ) : ℚ≥0))
  deriving Countable

/-- Compile the remaining norm schemes.  The normalized triangle compares
`‖x+y‖/(2n)` with the average of `‖x‖/n` and `‖y‖/n`; scalar homogeneity uses
the exact bounded factor `|q|n/m`. -/
def NormAxiom.condition : NormAxiom → ClosedCondition banachLatticeSignature
  | .triangle n =>
      let left : Term banachLatticeSignature (binaryContext n) n :=
        .variable (.ofIndex 0)
      let right : Term banachLatticeSignature (binaryContext n) n :=
        .variable (.ofIndex 1)
      universalFormulaLeCondition
        (BanachLatticeFormula.norm (BanachLatticeTerm.add left right))
        (Formula.average (BanachLatticeFormula.norm left)
          (BanachLatticeFormula.norm right))
  | .scalarHomogeneity q n m h =>
      let term : Term banachLatticeSignature (unaryContext n) n :=
        .variable (.ofIndex 0)
      universalFormulaEquationCondition
        (BanachLatticeFormula.norm (BanachLatticeTerm.smul q n m h term))
        (Formula.scale (scalarNormRatio q n m h)
          (BanachLatticeFormula.norm term))

/-- The triangle and rational norm-homogeneity fragment. -/
def normAxiomTheory : Theory banachLatticeSignature :=
  Set.range NormAxiom.condition

@[simp]
theorem mem_normAxiomTheory (condition : ClosedCondition banachLatticeSignature) :
    condition ∈ normAxiomTheory ↔
      ∃ code, NormAxiom.condition code = condition :=
  Iff.rfl

/-- Every canonical many-ball presentation satisfies the remaining norm
schemes. -/
theorem standard_satisfies_normCondition
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Lattice E] [IsOrderedAddMonoid E]
    [IsOrderedModule ℝ E] [HasSolidNorm E]
    (code : NormAxiom) :
    code.condition.SatisfiedBy
      (standardBanachLatticeStructure (E := E)).toPrestructure := by
  cases code with
  | triangle n =>
      rw [NormAxiom.condition,
        universalFormulaLeCondition_satisfiedBy_iff]
      intro assignment
      change (i : Fin 2) → ClosedBall E n at assignment
      change normalizedNormPredicate (n + n)
          ((BanachLatticeTerm.add
            (Term.variable (.ofIndex 0))
            (Term.variable (.ofIndex 1))).realize
              (standardBanachLatticeStructure (E := E)).toPrestructure
              assignment) ≤
        TruthValue.average (normalizedNormPredicate n (assignment 0))
          (normalizedNormPredicate n (assignment 1))
      change (normalizedNormPredicate (n + n)
          ((BanachLatticeTerm.add
            (Term.variable (.ofIndex 0))
            (Term.variable (.ofIndex 1))).realize
              (standardBanachLatticeStructure (E := E)).toPrestructure
              assignment) : ℝ) ≤
        (TruthValue.average (normalizedNormPredicate n (assignment 0))
          (normalizedNormPredicate n (assignment 1)) : ℝ)
      simp only [normalizedNormPredicate_val, BanachLatticeTerm.realize_add,
        TruthValue.average_coe]
      change ‖(assignment 0 : E) + (assignment 1 : E)‖ /
          ((n + n : BallRadius) : ℕ) ≤
        (‖(assignment 0 : E)‖ / (n : ℕ) +
          ‖(assignment 1 : E)‖ / (n : ℕ)) / 2
      calc
        _ ≤ (‖(assignment 0 : E)‖ + ‖(assignment 1 : E)‖) /
            ((n + n : BallRadius) : ℕ) := by
          gcongr
          exact norm_add_le _ _
        _ = _ := by
          have hn : ((n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast n.ne_zero
          simp only [PNat.add_coe, Nat.cast_add]
          field_simp [hn]
          ring
  | scalarHomogeneity q n m h =>
      rw [NormAxiom.condition,
        universalFormulaEquationCondition_satisfiedBy_iff]
      intro assignment
      change (i : Fin 1) → ClosedBall E n at assignment
      apply Subtype.ext
      simp only [BanachLatticeFormula.norm, Formula.realize,
        Formula.realize_scale, TruthValue.coe_product]
      change ‖(q : ℝ) • (assignment 0 : E)‖ / (m : ℕ) =
        (((q.nnabs : ℚ≥0) : ℝ) * (n : ℕ) / (m : ℕ)) *
          (‖(assignment 0 : E)‖ / (n : ℕ))
      rw [norm_smul, Real.norm_eq_abs]
      have hq : |(q : ℝ)| = ((q.nnabs : ℚ≥0) : ℝ) := by norm_cast
      rw [hq]
      field_simp

/-- Canonical presentations model the remaining norm schemes. -/
theorem standard_models_normAxiomTheory
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Lattice E] [IsOrderedAddMonoid E]
    [IsOrderedModule ℝ E] [HasSolidNorm E] :
    Theory.Models normAxiomTheory
      (standardBanachLatticeStructure (E := E)).toPrestructure := by
  intro condition hcondition
  rcases hcondition with ⟨code, rfl⟩
  exact standard_satisfies_normCondition code

/-- The rational absolute value has the same nonnegative-rational magnitude
as the original rational. -/
theorem nnabs_abs (q : ℚ) : (|q| : ℚ).nnabs = q.nnabs := by
  apply Subtype.ext
  simp [Rat.coe_nnabs]

/-- The constant truth value one half, used to reconcile the normalizations
of `B_n` and `B_(2n)` norm predicates. -/
def halfTruthValue : TruthValue :=
  ⟨1 / 2, by norm_num⟩

@[simp]
theorem halfTruthValue_coe : (halfTruthValue : ℝ) = 1 / 2 :=
  rfl

/-- Codes for the source's `(BL1)`--`(BL5)` lattice clauses, together with
the exact identities relating the signature's primitive infimum and supremum
symbols to the source's absolute-value presentation. -/
inductive LatticeAxiom : Type
  | absScalar (q : ℚ) (n m : BallRadius)
      (h : q.nnabs * ((n : ℕ) : ℚ≥0) ≤ ((m : ℕ) : ℚ≥0))
  | absSumPositive (n : BallRadius)
  | normAbs (n : BallRadius)
  | normAbsLeSum (n : BallRadius)
  | positivePartAbs (n : BallRadius)
  | guardPositive (n : BallRadius)
  | supDefinition (n : BallRadius)
  | infDefinition (n : BallRadius)
  deriving Countable

/-- Compile the Banach-lattice clauses into literal universal exact
conditions.  The source's omitted halves are restored explicitly by typed
terms; `normAbsLeSum` includes the factor `1/2` forced by normalization. -/
def LatticeAxiom.condition :
    LatticeAxiom → ClosedCondition banachLatticeSignature
  | .absScalar q n m h =>
      let term : Term banachLatticeSignature (unaryContext n) n :=
        .variable (.ofIndex 0)
      let habs : (|q| : ℚ).nnabs * ((n : ℕ) : ℚ≥0) ≤
          ((m : ℕ) : ℚ≥0) := by simpa [nnabs_abs] using h
      universalTermEquationCondition
        (BanachLatticeTerm.abs (BanachLatticeTerm.smul q n m h term))
        (BanachLatticeTerm.smul |q| n m habs (BanachLatticeTerm.abs term))
  | .absSumPositive n =>
      let left : Term banachLatticeSignature (binaryContext n) n :=
        .variable (.ofIndex 0)
      let right : Term banachLatticeSignature (binaryContext n) n :=
        .variable (.ofIndex 1)
      let sum := BanachLatticeTerm.half
        (BanachLatticeTerm.add (BanachLatticeTerm.abs left)
          (BanachLatticeTerm.abs right))
      universalTermEquationCondition (BanachLatticeTerm.abs sum) sum
  | .normAbs n =>
      let term : Term banachLatticeSignature (unaryContext n) n :=
        .variable (.ofIndex 0)
      universalFormulaEquationCondition
        (BanachLatticeFormula.norm term)
        (BanachLatticeFormula.norm (BanachLatticeTerm.abs term))
  | .normAbsLeSum n =>
      let left : Term banachLatticeSignature (binaryContext n) n :=
        .variable (.ofIndex 0)
      let right : Term banachLatticeSignature (binaryContext n) n :=
        .variable (.ofIndex 1)
      universalFormulaLeCondition
        (Formula.scale halfTruthValue
          (BanachLatticeFormula.norm (BanachLatticeTerm.abs left)))
        (BanachLatticeFormula.norm
          (BanachLatticeTerm.add (BanachLatticeTerm.abs left)
            (BanachLatticeTerm.abs right)))
  | .positivePartAbs n =>
      let term : Term banachLatticeSignature (unaryContext n) n :=
        .variable (.ofIndex 0)
      let positive := BanachLatticeTerm.positivePart term
      universalTermEquationCondition (BanachLatticeTerm.abs positive) positive
  | .guardPositive n =>
      let left : Term banachLatticeSignature (ternaryContext n) n :=
        .variable (.ofIndex 0)
      let right : Term banachLatticeSignature (ternaryContext n) n :=
        .variable (.ofIndex 1)
      let upper : Term banachLatticeSignature (ternaryContext n) n :=
        .variable (.ofIndex 2)
      let guard := BanachLatticeTerm.latticeGuard left right upper
      universalTermEquationCondition (BanachLatticeTerm.abs guard) guard
  | .supDefinition n =>
      let left : Term banachLatticeSignature (binaryContext n) n :=
        .variable (.ofIndex 0)
      let right : Term banachLatticeSignature (binaryContext n) n :=
        .variable (.ofIndex 1)
      universalTermEquationCondition (BanachLatticeTerm.sup left right)
        (BanachLatticeTerm.derivedSup left right)
  | .infDefinition n =>
      let left : Term banachLatticeSignature (binaryContext n) n :=
        .variable (.ofIndex 0)
      let right : Term banachLatticeSignature (binaryContext n) n :=
        .variable (.ofIndex 1)
      universalTermEquationCondition (BanachLatticeTerm.inf left right)
        (BanachLatticeTerm.derivedInf left right)

/-- The literal lattice-order fragment of the recursive many-ball theory. -/
def latticeTheory : Theory banachLatticeSignature :=
  Set.range LatticeAxiom.condition

@[simp]
theorem mem_latticeTheory (condition : ClosedCondition banachLatticeSignature) :
    condition ∈ latticeTheory ↔
      ∃ code, LatticeAxiom.condition code = condition :=
  Iff.rfl

private theorem abs_smul_of_pos
    {E : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E]
    [IsOrderedAddMonoid E] [IsOrderedModule ℝ E]
    (q : ℝ) (hq : 0 < q) (x : E) : |q • x| = q • |x| := by
  rw [abs, abs]
  change q • x ⊔ -(q • x) = (OrderIso.smulRight hq) (x ⊔ -x)
  rw [(OrderIso.smulRight hq).map_sup]
  simp

private theorem abs_real_smul
    {E : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E]
    [IsOrderedAddMonoid E] [IsOrderedModule ℝ E]
    (q : ℝ) (x : E) : |q • x| = |q| • |x| := by
  rcases lt_trichotomy q 0 with hq | rfl | hq
  · calc
      |q • x| = |(-q) • (-x)| := by congr 1; module
      _ = (-q) • |-x| := abs_smul_of_pos (-q) (neg_pos.mpr hq) (-x)
      _ = |q| • |x| := by rw [abs_neg, abs_of_neg hq]
  · simp
  · rw [abs_of_pos hq]
    exact abs_smul_of_pos q hq x

private theorem latticeGuard_nonneg
    {E : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E]
    [IsOrderedAddMonoid E] [IsOrderedModule ℝ E]
    (x y z : E) :
    0 ≤ (2 : ℝ)⁻¹ • z - (2 : ℝ)⁻¹ • (x ⊔ y) +
        (((2 : ℝ)⁻¹ • (z - x))⁻) + (((2 : ℝ)⁻¹ • (z - y))⁻) := by
  have hx : (2 : ℝ)⁻¹ • x ≤
      (2 : ℝ)⁻¹ • z + (((2 : ℝ)⁻¹ • (z - x))⁻) := by
    calc
      _ = (2 : ℝ)⁻¹ • z - (2 : ℝ)⁻¹ • (z - x) := by module
      _ ≤ (2 : ℝ)⁻¹ • z + (((2 : ℝ)⁻¹ • (z - x))⁻) := by
        simpa [sub_eq_add_neg, add_comm] using
          add_le_add_left (neg_le_negPart ((2 : ℝ)⁻¹ • (z - x)))
            ((2 : ℝ)⁻¹ • z)
  have hy : (2 : ℝ)⁻¹ • y ≤
      (2 : ℝ)⁻¹ • z + (((2 : ℝ)⁻¹ • (z - y))⁻) := by
    calc
      _ = (2 : ℝ)⁻¹ • z - (2 : ℝ)⁻¹ • (z - y) := by module
      _ ≤ (2 : ℝ)⁻¹ • z + (((2 : ℝ)⁻¹ • (z - y))⁻) := by
        simpa [sub_eq_add_neg, add_comm] using
          add_le_add_left (neg_le_negPart ((2 : ℝ)⁻¹ • (z - y)))
            ((2 : ℝ)⁻¹ • z)
  have hsup : (2 : ℝ)⁻¹ • (x ⊔ y) ≤
      (2 : ℝ)⁻¹ • z + (((2 : ℝ)⁻¹ • (z - x))⁻) +
        (((2 : ℝ)⁻¹ • (z - y))⁻) := by
    rw [show (2 : ℝ)⁻¹ • (x ⊔ y) =
        (2 : ℝ)⁻¹ • x ⊔ (2 : ℝ)⁻¹ • y by
      exact (OrderIso.smulRight
        (show (0 : ℝ) < 2⁻¹ by positivity)).map_sup x y]
    apply sup_le
    · exact hx.trans (le_add_of_nonneg_right
        (negPart_nonneg ((2 : ℝ)⁻¹ • (z - y))))
    · refine hy.trans ?_
      simpa [add_assoc, add_left_comm, add_comm] using
        add_le_add_left (negPart_nonneg ((2 : ℝ)⁻¹ • (z - x)))
          ((2 : ℝ)⁻¹ • z + (((2 : ℝ)⁻¹ • (z - y))⁻))
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
    sub_nonneg.mpr hsup

/-- Every canonical many-ball Banach lattice satisfies `(BL1)`--`(BL5)` and
the primitive lattice-operation definitions. -/
theorem standard_satisfies_latticeCondition
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Lattice E] [IsOrderedAddMonoid E]
    [IsOrderedModule ℝ E] [HasSolidNorm E]
    (code : LatticeAxiom) :
    code.condition.SatisfiedBy
      (standardBanachLatticeStructure (E := E)).toPrestructure := by
  cases code with
  | absScalar q n m h =>
      rw [LatticeAxiom.condition,
        universalTermEquationCondition_satisfiedBy_iff]
      intro assignment
      apply nndist_eq_zero.mpr
      simp only [BanachLatticeTerm.realize_abs,
        BanachLatticeTerm.realize_smul]
      simpa only [Rat.cast_abs] using
        abs_real_smul (q : ℝ)
          ((Term.variable (.ofIndex 0)).realize
            (standardBanachLatticeStructure (E := E)).toPrestructure
            assignment).1
  | absSumPositive n =>
      rw [LatticeAxiom.condition,
        universalTermEquationCondition_satisfiedBy_iff]
      intro assignment
      apply nndist_eq_zero.mpr
      simp only [BanachLatticeTerm.realize_abs, BanachLatticeTerm.realize_half,
        BanachLatticeTerm.realize_add]
      apply abs_of_nonneg
      exact smul_nonneg (by positivity)
        (add_nonneg (abs_nonneg _) (abs_nonneg _))
  | normAbs n =>
      rw [LatticeAxiom.condition,
        universalFormulaEquationCondition_satisfiedBy_iff]
      intro assignment
      change (i : Fin 1) → ClosedBall E n at assignment
      change normalizedNormPredicate n (assignment 0) =
        normalizedNormPredicate n
          ((BanachLatticeTerm.abs (Term.variable (.ofIndex 0))).realize
            (standardBanachLatticeStructure (E := E)).toPrestructure
            assignment)
      apply Subtype.ext
      change ‖(assignment 0 : E)‖ / (n : ℕ) =
        ‖|(assignment 0 : E)|‖ / (n : ℕ)
      rw [norm_abs_eq_norm]
  | normAbsLeSum n =>
      rw [LatticeAxiom.condition,
        universalFormulaLeCondition_satisfiedBy_iff]
      intro assignment
      change (i : Fin 2) → ClosedBall E n at assignment
      change TruthValue.product halfTruthValue
          (normalizedNormPredicate n
            ((BanachLatticeTerm.abs (Term.variable (.ofIndex 0))).realize
              (standardBanachLatticeStructure (E := E)).toPrestructure
              assignment)) ≤
        normalizedNormPredicate (n + n)
          ((BanachLatticeTerm.add
            (BanachLatticeTerm.abs (Term.variable (.ofIndex 0)))
            (BanachLatticeTerm.abs (Term.variable (.ofIndex 1)))).realize
              (standardBanachLatticeStructure (E := E)).toPrestructure
              assignment)
      change (TruthValue.product halfTruthValue
          (normalizedNormPredicate n
            ((BanachLatticeTerm.abs (Term.variable (.ofIndex 0))).realize
              (standardBanachLatticeStructure (E := E)).toPrestructure
              assignment)) : ℝ) ≤
        (normalizedNormPredicate (n + n)
          ((BanachLatticeTerm.add
            (BanachLatticeTerm.abs (Term.variable (.ofIndex 0)))
            (BanachLatticeTerm.abs (Term.variable (.ofIndex 1)))).realize
              (standardBanachLatticeStructure (E := E)).toPrestructure
              assignment) : ℝ)
      simp only [TruthValue.coe_product, halfTruthValue_coe,
        normalizedNormPredicate_val, BanachLatticeTerm.realize_abs,
        BanachLatticeTerm.realize_add, Term.realize_variable]
      change (1 / 2 : ℝ) * (‖|(assignment 0 : E)|‖ / (n : ℕ)) ≤
        ‖|(assignment 0 : E)| + |(assignment 1 : E)|‖ /
          ((n + n : BallRadius) : ℕ)
      have hnorm : ‖|(assignment 0 : E)|‖ ≤
          ‖|(assignment 0 : E)| + |(assignment 1 : E)|‖ := by
        apply norm_le_norm_of_abs_le_abs
        calc
          abs |(assignment 0 : E)| = |(assignment 0 : E)| := abs_abs _
          _ ≤ |(assignment 0 : E)| + |(assignment 1 : E)| :=
            le_add_of_nonneg_right (abs_nonneg _)
          _ = abs (|(assignment 0 : E)| + |(assignment 1 : E)|) :=
            (abs_of_nonneg
              (add_nonneg (abs_nonneg _) (abs_nonneg _))).symm
      have hn : ((n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast n.ne_zero
      calc
        (1 / 2 : ℝ) * (‖|(assignment 0 : E)|‖ / (n : ℕ)) =
            ‖|(assignment 0 : E)|‖ / ((n + n : BallRadius) : ℕ) := by
          simp only [PNat.add_coe, Nat.cast_add]
          field_simp [hn]
          ring
        _ ≤ ‖|(assignment 0 : E)| + |(assignment 1 : E)|‖ /
            ((n + n : BallRadius) : ℕ) := by gcongr
  | positivePartAbs n =>
      rw [LatticeAxiom.condition,
        universalTermEquationCondition_satisfiedBy_iff]
      intro assignment
      apply nndist_eq_zero.mpr
      simp only [BanachLatticeTerm.realize_abs,
        BanachLatticeTerm.realize_positivePart]
      exact abs_of_nonneg (posPart_nonneg _)
  | guardPositive n =>
      rw [LatticeAxiom.condition,
        universalTermEquationCondition_satisfiedBy_iff]
      intro assignment
      apply nndist_eq_zero.mpr
      simp only [BanachLatticeTerm.realize_abs,
        BanachLatticeTerm.realize_latticeGuard]
      exact abs_of_nonneg (latticeGuard_nonneg _ _ _)
  | supDefinition n =>
      rw [LatticeAxiom.condition,
        universalTermEquationCondition_satisfiedBy_iff]
      intro assignment
      apply nndist_eq_zero.mpr
      simp
  | infDefinition n =>
      rw [LatticeAxiom.condition,
        universalTermEquationCondition_satisfiedBy_iff]
      intro assignment
      apply nndist_eq_zero.mpr
      simp

/-- Canonical presentations model the source's lattice fragment. -/
theorem standard_models_latticeTheory
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Lattice E] [IsOrderedAddMonoid E]
    [IsOrderedModule ℝ E] [HasSolidNorm E] :
    Theory.Models latticeTheory
      (standardBanachLatticeStructure (E := E)).toPrestructure := by
  intro condition hcondition
  rcases hcondition with ⟨code, rfl⟩
  exact standard_satisfies_latticeCondition code

/-- Codes saying that the named algebraic and lattice operations are
independent of the closed ball in which their arguments are viewed. -/
inductive OperationCoherenceAxiom : Type
  | neg (n m : BallRadius) (h : n ≤ m)
  | add (n m : BallRadius) (h : n ≤ m)
  | abs (n m : BallRadius) (h : n ≤ m)
  | inf (n m : BallRadius) (h : n ≤ m)
  | sup (n m : BallRadius) (h : n ≤ m)
  | scalarSource (q : ℚ) (n m k : BallRadius) (hnm : n ≤ m)
      (hn : q.nnabs * ((n : ℕ) : ℚ≥0) ≤ ((k : ℕ) : ℚ≥0))
      (hm : q.nnabs * ((m : ℕ) : ℚ≥0) ≤ ((k : ℕ) : ℚ≥0))
  deriving Countable

/-- Compile operation/inclusion coherence into same-sort term equations. -/
def OperationCoherenceAxiom.condition :
    OperationCoherenceAxiom → ClosedCondition banachLatticeSignature
  | .neg n _ h =>
      let term : Term banachLatticeSignature (unaryContext n) n :=
        .variable (.ofIndex 0)
      universalTermEquationCondition
        (BanachLatticeTerm.inclusion h (BanachLatticeTerm.neg term))
        (BanachLatticeTerm.neg (BanachLatticeTerm.inclusion h term))
  | .add n _ h =>
      let left : Term banachLatticeSignature (binaryContext n) n :=
        .variable (.ofIndex 0)
      let right : Term banachLatticeSignature (binaryContext n) n :=
        .variable (.ofIndex 1)
      universalTermEquationCondition
        (BanachLatticeTerm.inclusion (add_le_add h h)
          (BanachLatticeTerm.add left right))
        (BanachLatticeTerm.add (BanachLatticeTerm.inclusion h left)
          (BanachLatticeTerm.inclusion h right))
  | .abs n _ h =>
      let term : Term banachLatticeSignature (unaryContext n) n :=
        .variable (.ofIndex 0)
      universalTermEquationCondition
        (BanachLatticeTerm.inclusion h (BanachLatticeTerm.abs term))
        (BanachLatticeTerm.abs (BanachLatticeTerm.inclusion h term))
  | .inf n _ h =>
      let left : Term banachLatticeSignature (binaryContext n) n :=
        .variable (.ofIndex 0)
      let right : Term banachLatticeSignature (binaryContext n) n :=
        .variable (.ofIndex 1)
      universalTermEquationCondition
        (BanachLatticeTerm.inclusion (add_le_add h h)
          (BanachLatticeTerm.inf left right))
        (BanachLatticeTerm.inf (BanachLatticeTerm.inclusion h left)
          (BanachLatticeTerm.inclusion h right))
  | .sup n _ h =>
      let left : Term banachLatticeSignature (binaryContext n) n :=
        .variable (.ofIndex 0)
      let right : Term banachLatticeSignature (binaryContext n) n :=
        .variable (.ofIndex 1)
      universalTermEquationCondition
        (BanachLatticeTerm.inclusion (add_le_add h h)
          (BanachLatticeTerm.sup left right))
        (BanachLatticeTerm.sup (BanachLatticeTerm.inclusion h left)
          (BanachLatticeTerm.inclusion h right))
  | .scalarSource q n m k hnm hn hm =>
      let term : Term banachLatticeSignature (unaryContext n) n :=
        .variable (.ofIndex 0)
      universalTermEquationCondition
        (BanachLatticeTerm.smul q m k hm
          (BanachLatticeTerm.inclusion hnm term))
        (BanachLatticeTerm.smul q n k hn term)

/-- The operation/inclusion coherence fragment. -/
def operationCoherenceTheory : Theory banachLatticeSignature :=
  Set.range OperationCoherenceAxiom.condition

@[simp]
theorem mem_operationCoherenceTheory
    (condition : ClosedCondition banachLatticeSignature) :
    condition ∈ operationCoherenceTheory ↔
      ∃ code, OperationCoherenceAxiom.condition code = condition :=
  Iff.rfl

/-- Canonical presentations satisfy every operation/inclusion coherence
scheme. -/
theorem standard_models_operationCoherenceTheory
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Lattice E] [IsOrderedAddMonoid E]
    [IsOrderedModule ℝ E] [HasSolidNorm E] :
    Theory.Models operationCoherenceTheory
      (standardBanachLatticeStructure (E := E)).toPrestructure := by
  intro condition hcondition
  rcases hcondition with ⟨code, rfl⟩
  cases code with
  | neg n m h =>
      rw [OperationCoherenceAxiom.condition,
        universalTermEquationCondition_satisfiedBy_iff]
      intro assignment
      apply nndist_eq_zero.mpr
      simp
  | add n m h =>
      rw [OperationCoherenceAxiom.condition,
        universalTermEquationCondition_satisfiedBy_iff]
      intro assignment
      apply nndist_eq_zero.mpr
      simp
  | abs n m h =>
      rw [OperationCoherenceAxiom.condition,
        universalTermEquationCondition_satisfiedBy_iff]
      intro assignment
      apply nndist_eq_zero.mpr
      simp
  | inf n m h =>
      rw [OperationCoherenceAxiom.condition,
        universalTermEquationCondition_satisfiedBy_iff]
      intro assignment
      apply nndist_eq_zero.mpr
      simp
  | sup n m h =>
      rw [OperationCoherenceAxiom.condition,
        universalTermEquationCondition_satisfiedBy_iff]
      intro assignment
      apply nndist_eq_zero.mpr
      simp
  | scalarSource q n m k hnm hn hm =>
      rw [OperationCoherenceAxiom.condition,
        universalTermEquationCondition_satisfiedBy_iff]
      intro assignment
      apply nndist_eq_zero.mpr
      rfl

/-- Distance from a target-sort point (variable one) to an included
source-sort point (the newly bound variable zero). -/
def ballApproximationBody {n m : BallRadius} (h : n ≤ m) :
    Formula banachLatticeSignature (Context.cons n (unaryContext m)) :=
  .distance
    (BanachLatticeTerm.inclusion h (.variable (.ofIndex 0)))
    (.variable (.ofIndex 1))

/-- Infimal normalized distance from a point of `B_m` to the included
`B_n`. -/
def ballApproximationDistance {n m : BallRadius} (h : n ≤ m) :
    Formula banachLatticeSignature (unaryContext m) :=
  .iInf n (ballApproximationBody h)

/-- Half the positive normalized norm excess above radius `n`.  The half
reconciles norm normalization by `m` with metric normalization by `2m`. -/
def ballNormExcess {n m : BallRadius} (h : n ≤ m) :
    Formula banachLatticeSignature (unaryContext m) :=
  let term : Term banachLatticeSignature (unaryContext m) m :=
    .variable (.ofIndex 0)
  Formula.scale halfTruthValue
    (Formula.leDefect (BanachLatticeFormula.norm term)
      (.constant (radiusRatio h)))

/-- Codes for the closed-ball fullness/exhaustion scheme. -/
inductive FullnessAxiom : Type
  | inclusion (n m : BallRadius) (h : n ≤ m)
  deriving Countable

/-- Compile the assertion that the included `B_n` has distance at most the
radial norm excess inside `B_m`. -/
def FullnessAxiom.condition :
    FullnessAxiom → ClosedCondition banachLatticeSignature
  | .inclusion _ _ h =>
      universalFormulaLeCondition (ballApproximationDistance h)
        (ballNormExcess h)

/-- The continuous closed-ball fullness/exhaustion fragment. -/
def fullnessTheory : Theory banachLatticeSignature :=
  Set.range FullnessAxiom.condition

@[simp]
theorem mem_fullnessTheory (condition : ClosedCondition banachLatticeSignature) :
    condition ∈ fullnessTheory ↔
      ∃ code, FullnessAxiom.condition code = condition :=
  Iff.rfl

/-- A canonical closed-ball presentation satisfies the exact radial
approximation bound. -/
theorem standard_satisfies_fullnessCondition
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Lattice E] [IsOrderedAddMonoid E]
    [IsOrderedModule ℝ E] [HasSolidNorm E]
    {n m : BallRadius} (h : n ≤ m) :
    (FullnessAxiom.condition (.inclusion n m h)).SatisfiedBy
      (standardBanachLatticeStructure (E := E)).toPrestructure := by
  rw [FullnessAxiom.condition,
    universalFormulaLeCondition_satisfiedBy_iff]
  intro assignment
  change (i : Fin 1) → ClosedBall E m at assignment
  change (⨅ y : ClosedBall E n,
      normalizedDistance
        (standardBanachLatticeStructure (E := E)).toPrestructure m
        (ballInclusion h y) (assignment 0)) ≤
    TruthValue.product halfTruthValue
      (TruthValue.positiveDifference
        (normalizedNormPredicate m (assignment 0)) (radiusRatio h))
  by_cases hx : ‖(assignment 0 : E)‖ ≤ (n : ℕ)
  · let y : ClosedBall E n := ⟨assignment 0, hx⟩
    calc
      (⨅ y : ClosedBall E n,
          normalizedDistance
            (standardBanachLatticeStructure (E := E)).toPrestructure m
            (ballInclusion h y) (assignment 0)) ≤
          normalizedDistance
            (standardBanachLatticeStructure (E := E)).toPrestructure m
            (ballInclusion h y) (assignment 0) :=
        iInf_le _ y
      _ = trueValue := by
        apply Subtype.ext
        simp [normalizedDistance_coe, y, ballInclusion]
      _ ≤ _ := bot_le
  · have hxlt : ((n : ℕ) : ℝ) < ‖(assignment 0 : E)‖ :=
      lt_of_not_ge hx
    have hxnorm : 0 < ‖(assignment 0 : E)‖ :=
      (show (0 : ℝ) < (n : ℕ) by exact_mod_cast n.pos).trans hxlt
    let coefficient : ℝ := (n : ℕ) / ‖(assignment 0 : E)‖
    have hcoefficient_nonneg : 0 ≤ coefficient := by
      exact div_nonneg (by positivity) hxnorm.le
    have hcoefficient_le_one : coefficient ≤ 1 := by
      exact (div_le_one hxnorm).2 hxlt.le
    let y : ClosedBall E n :=
      ⟨coefficient • (assignment 0 : E), by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoefficient_nonneg]
        apply le_of_eq
        dsimp [coefficient]
        field_simp [ne_of_gt hxnorm]⟩
    apply le_trans (iInf_le (fun y : ClosedBall E n ↦
      normalizedDistance
        (standardBanachLatticeStructure (E := E)).toPrestructure m
        (ballInclusion h y) (assignment 0)) y)
    apply Subtype.coe_le_coe.mp
    simp only [normalizedDistance_coe, TruthValue.coe_product,
      halfTruthValue_coe, TruthValue.positiveDifference_coe,
      normalizedNormPredicate_val, radiusRatio_coe]
    change (nndist (coefficient • (assignment 0 : E)) (assignment 0 : E) /
        ballMetricBound m : NNReal) ≤
      (1 / 2 : ℝ) *
        max (‖(assignment 0 : E)‖ / (m : ℕ) -
          (radiusNNReal n : ℝ) / (radiusNNReal m : ℝ)) 0
    rw [nndist_dist, dist_eq_norm]
    have hdistance :
        ‖coefficient • (assignment 0 : E) - (assignment 0 : E)‖ =
          ‖(assignment 0 : E)‖ - (n : ℕ) := by
      calc
        _ = ‖(coefficient - 1) • (assignment 0 : E)‖ := by
          congr 1
          module
        _ = |coefficient - 1| * ‖(assignment 0 : E)‖ := by
          rw [norm_smul, Real.norm_eq_abs]
        _ = (1 - coefficient) * ‖(assignment 0 : E)‖ := by
          rw [abs_of_nonpos (sub_nonpos.mpr hcoefficient_le_one)]
          ring
        _ = ‖(assignment 0 : E)‖ - (n : ℕ) := by
          dsimp [coefficient]
          field_simp [ne_of_gt hxnorm]
    rw [hdistance]
    have hm : ((m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast m.ne_zero
    have hexcess : 0 < ‖(assignment 0 : E)‖ / (m : ℕ) -
        (radiusNNReal n : ℝ) / (radiusNNReal m : ℝ) := by
      simp only [radiusNNReal, NNReal.coe_natCast]
      exact sub_pos.mpr (div_lt_div_iff_of_pos_right
        (show (0 : ℝ) < (m : ℕ) by exact_mod_cast m.pos) |>.2 hxlt)
    rw [max_eq_left hexcess.le]
    norm_num [ballMetricBound, radiusNNReal,
      Real.coe_toNNReal, sub_nonneg.mpr hxlt.le]
    field_simp [hm]
    exact le_rfl

/-- Canonical presentations model the fullness/exhaustion fragment. -/
theorem standard_models_fullnessTheory
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Lattice E] [IsOrderedAddMonoid E]
    [IsOrderedModule ℝ E] [HasSolidNorm E] :
    Theory.Models fullnessTheory
      (standardBanachLatticeStructure (E := E)).toPrestructure := by
  intro condition hcondition
  rcases hcondition with ⟨code, rfl⟩
  cases code with
  | inclusion n m h => exact standard_satisfies_fullnessCondition h

/-- The currently formalized first recursive slice of `Sigma_BL`.  Further
reconstruction families will be adjoined in dependency order. -/
def closedBallCoreTheory : Theory banachLatticeSignature :=
  inclusionCoherenceTheory ∪ additiveTheory ∪ scalarCoherenceTheory ∪
    crossSortTheory ∪ normMetricTheory ∪ normAxiomTheory ∪ latticeTheory ∪
    operationCoherenceTheory ∪ fullnessTheory

/-- Canonical many-ball presentations satisfy the current recursive core. -/
theorem standard_models_closedBallCoreTheory
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Lattice E] [IsOrderedAddMonoid E]
    [IsOrderedModule ℝ E] [HasSolidNorm E] :
    Theory.Models closedBallCoreTheory
      (standardBanachLatticeStructure (E := E)).toPrestructure := by
  intro condition hcondition
  rcases hcondition with
    (((((((hcondition | hcondition) | hcondition) | hcondition) | hcondition) |
      hcondition) | hcondition) | hcondition) | hcondition
  · exact standard_models_inclusionCoherenceTheory condition hcondition
  · exact standard_models_additiveTheory condition hcondition
  · exact standard_models_scalarCoherenceTheory condition hcondition
  · exact standard_models_crossSortTheory condition hcondition
  · exact standard_models_normMetricTheory condition hcondition
  · exact standard_models_normAxiomTheory condition hcondition
  · exact standard_models_latticeTheory condition hcondition
  · exact standard_models_operationCoherenceTheory condition hcondition
  · exact standard_models_fullnessTheory condition hcondition

/-- The current literal closed-ball core is a countable theory. -/
theorem closedBallCoreTheory_countable : Set.Countable closedBallCoreTheory := by
  unfold closedBallCoreTheory
  apply Set.Countable.union
  · apply Set.Countable.union
    · apply Set.Countable.union
      · apply Set.Countable.union
        · apply Set.Countable.union
          · apply Set.Countable.union
            · apply Set.Countable.union
              · apply Set.Countable.union
                · exact Set.countable_range _
                · exact Set.countable_range _
              · exact Set.countable_range _
            · exact Set.countable_range _
          · exact Set.countable_range _
        · exact Set.countable_range _
      · exact Set.countable_range _
    · exact Set.countable_range _
  · exact Set.countable_range _

end BanachLatticeTheory

end


end Nakano.ContinuousLogic
