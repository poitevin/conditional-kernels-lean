import GurarijBanachLattice.Foundations.LatticeBand
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.TransferInstance

/-!
# The native bidual embedding and a copied ordered bidual

Mathlib supplies the canonical real-linear isometry from a normed space into
its double strong dual, but does not equip that carrier with the lattice order
or conditional completeness used by the manuscript's carrier-band argument.
This file constructs a copied Riesz--Kantorovich ordered dual, proves its
Banach-lattice and conditional-completeness structure, and iterates it to
obtain a canonical lattice-linear isometric bidual embedding.
-/

namespace GurarijBanachLattice

noncomputable section

universe u

/-- The ordinary normed-space bidual used by Mathlib.  No lattice structure is
included in this abbreviation. -/
abbrev BanachBidual (E : Type u) [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] :=
  StrongDual ℝ (StrongDual ℝ E)

/-- The strongest unconditional bidual embedding presently supplied by
Mathlib: the canonical evaluation map is a real-linear isometry. -/
def canonicalBidualLinearIsometry (E : Type u)
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    E →ₗᵢ[ℝ] BanachBidual E :=
  NormedSpace.inclusionInDoubleDualLi ℝ

/-- The canonical bidual embedding acts by evaluation. -/
@[simp]
theorem canonicalBidualLinearIsometry_apply_apply
    {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (point : E) (functional : StrongDual ℝ E) :
    canonicalBidualLinearIsometry E point functional = functional point :=
  rfl

section PositiveDual

variable {E : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [RealBanachLattice E]

/-- A continuous real functional is positive when it is nonnegative on the
positive cone.  This predicate records the order without installing an order
instance on `StrongDual ℝ E`. -/
def IsPositiveContinuousLinearFunctional
    (functional : StrongDual ℝ E) : Prop :=
  ∀ point : E, 0 ≤ point → 0 ≤ functional point

omit [RealBanachLattice E] in
/-- The zero continuous functional is positive. -/
theorem isPositiveContinuousLinearFunctional_zero :
    IsPositiveContinuousLinearFunctional
      (0 : StrongDual ℝ E) := by
  intro point pointNonnegative
  simp only [ContinuousLinearMap.zero_apply, le_refl]

omit [RealBanachLattice E] in
/-- A sum of positive continuous functionals is positive. -/
theorem IsPositiveContinuousLinearFunctional.add
    {first second : StrongDual ℝ E}
    (firstPositive : IsPositiveContinuousLinearFunctional first)
    (secondPositive : IsPositiveContinuousLinearFunctional second) :
    IsPositiveContinuousLinearFunctional (first + second) := by
  intro point pointNonnegative
  simpa only [ContinuousLinearMap.add_apply] using
    add_nonneg (firstPositive point pointNonnegative)
      (secondPositive point pointNonnegative)

omit [RealBanachLattice E] in
/-- A nonnegative scalar multiple of a positive continuous functional is
positive. -/
theorem IsPositiveContinuousLinearFunctional.smul_of_nonnegative
    {functional : StrongDual ℝ E}
    (functionalPositive : IsPositiveContinuousLinearFunctional functional)
    (scalar : ℝ) (scalarNonnegative : 0 ≤ scalar) :
    IsPositiveContinuousLinearFunctional (scalar • functional) := by
  intro point pointNonnegative
  simpa only [ContinuousLinearMap.smul_apply, smul_eq_mul] using
    mul_nonneg scalarNonnegative
      (functionalPositive point pointNonnegative)

/-- Positivity for a bidual functional, defined relative to the positive
continuous functionals above and without an order instance on the dual. -/
def IsPositiveBidualFunctional (functional : BanachBidual E) : Prop :=
  ∀ dual : StrongDual ℝ E,
    IsPositiveContinuousLinearFunctional dual → 0 ≤ functional dual

omit [RealBanachLattice E] in
/-- The zero bidual functional is positive. -/
theorem isPositiveBidualFunctional_zero :
    IsPositiveBidualFunctional (0 : BanachBidual E) := by
  intro dual dualPositive
  simp only [ContinuousLinearMap.zero_apply, le_refl]

omit [RealBanachLattice E] in
/-- A sum of positive bidual functionals is positive. -/
theorem IsPositiveBidualFunctional.add
    {first second : BanachBidual E}
    (firstPositive : IsPositiveBidualFunctional first)
    (secondPositive : IsPositiveBidualFunctional second) :
    IsPositiveBidualFunctional (first + second) := by
  intro dual dualPositive
  simpa only [ContinuousLinearMap.add_apply] using
    add_nonneg (firstPositive dual dualPositive)
      (secondPositive dual dualPositive)

omit [RealBanachLattice E] in
/-- A nonnegative scalar multiple of a positive bidual functional is
positive. -/
theorem IsPositiveBidualFunctional.smul_of_nonnegative
    {functional : BanachBidual E}
    (functionalPositive : IsPositiveBidualFunctional functional)
    (scalar : ℝ) (scalarNonnegative : 0 ≤ scalar) :
    IsPositiveBidualFunctional (scalar • functional) := by
  intro dual dualPositive
  simpa only [ContinuousLinearMap.smul_apply, smul_eq_mul] using
    mul_nonneg scalarNonnegative
      (functionalPositive dual dualPositive)

omit [RealBanachLattice E] in
/-- The canonical evaluation embedding is positive with respect to the
explicit dual and bidual cones. -/
theorem canonicalBidualLinearIsometry_isPositive
    {point : E} (pointNonnegative : 0 ≤ point) :
    IsPositiveBidualFunctional
      (canonicalBidualLinearIsometry E point) := by
  intro functional functionalPositive
  rw [canonicalBidualLinearIsometry_apply_apply]
  exact functionalPositive point pointNonnegative

/-- Pointwise comparison of continuous functionals on the positive cone.
This is the order relation used by the ordered dual, kept explicit so this
file does not prematurely install a `PartialOrder` instance. -/
def ContinuousLinearFunctionalLE
    (first second : StrongDual ℝ E) : Prop :=
  ∀ point : E, 0 ≤ point → first point ≤ second point

omit [RealBanachLattice E] in
/-- Positive-cone comparison is equivalently positivity of the difference. -/
theorem continuousLinearFunctionalLE_iff_sub_positive
    {first second : StrongDual ℝ E} :
    ContinuousLinearFunctionalLE first second ↔
      IsPositiveContinuousLinearFunctional (second - first) := by
  constructor
  · intro firstLeSecond point pointNonnegative
    simpa only [ContinuousLinearMap.sub_apply, sub_nonneg] using
      firstLeSecond point pointNonnegative
  · intro differencePositive point pointNonnegative
    simpa only [ContinuousLinearMap.sub_apply, sub_nonneg] using
      differencePositive point pointNonnegative

omit [RealBanachLattice E] in
theorem continuousLinearFunctionalLE_refl
    (functional : StrongDual ℝ E) :
    ContinuousLinearFunctionalLE functional functional := by
  intro point pointNonnegative
  exact le_rfl

omit [RealBanachLattice E] in
theorem continuousLinearFunctionalLE_trans
    {first second third : StrongDual ℝ E}
    (firstLeSecond : ContinuousLinearFunctionalLE first second)
    (secondLeThird : ContinuousLinearFunctionalLE second third) :
    ContinuousLinearFunctionalLE first third := by
  intro point pointNonnegative
  exact (firstLeSecond point pointNonnegative).trans
    (secondLeThird point pointNonnegative)

omit [RealBanachLattice E] in
/-- Negation reverses positive-cone comparison. -/
theorem continuousLinearFunctionalLE_neg_neg
    {first second : StrongDual ℝ E} :
    ContinuousLinearFunctionalLE (-first) (-second) ↔
      ContinuousLinearFunctionalLE second first := by
  constructor
  · intro negLe point pointNonnegative
    simpa only [ContinuousLinearMap.neg_apply, neg_le_neg_iff] using
      negLe point pointNonnegative
  · intro le point pointNonnegative
    simpa only [ContinuousLinearMap.neg_apply, neg_le_neg_iff] using
      le point pointNonnegative

/-- Positive-cone comparison is antisymmetric because every lattice vector
is the difference of its positive and negative parts. -/
theorem continuousLinearFunctionalLE_antisymm
    {first second : StrongDual ℝ E}
    (firstLeSecond : ContinuousLinearFunctionalLE first second)
    (secondLeFirst : ContinuousLinearFunctionalLE second first) :
    first = second := by
  apply ContinuousLinearMap.ext
  intro point
  have positivePartEq : first point⁺ = second point⁺ :=
    le_antisymm
      (firstLeSecond point⁺ (posPart_nonneg point))
      (secondLeFirst point⁺ (posPart_nonneg point))
  have negativePartEq : first point⁻ = second point⁻ :=
    le_antisymm
      (firstLeSecond point⁻ (negPart_nonneg point))
      (secondLeFirst point⁻ (negPart_nonneg point))
  rw [← posPart_sub_negPart point, first.map_sub, second.map_sub,
    positivePartEq, negativePartEq]

/-- Values in the Riesz--Kantorovich formula for the supremum of two
continuous functionals at a nonnegative vector. -/
def rieszKantorovichSupremumCandidateValues
    (first second : StrongDual ℝ E) (point : E) : Set ℝ :=
  { value | ∃ left right : E,
      0 ≤ left ∧ 0 ≤ right ∧ left + right = point ∧
        value = first left + second right }

omit [RealBanachLattice E] in
/-- The Riesz--Kantorovich candidate set is nonempty at every nonnegative
vector. -/
theorem rieszKantorovichSupremumCandidateValues_nonempty
    (first second : StrongDual ℝ E) {point : E}
    (pointNonnegative : 0 ≤ point) :
    (rieszKantorovichSupremumCandidateValues first second point).Nonempty :=
  ⟨first point, point, 0, pointNonnegative, le_rfl, add_zero point, by simp⟩

/-- Continuity of the two functionals and solidity of the Banach-lattice norm
bound the Riesz--Kantorovich candidate values. -/
theorem rieszKantorovichSupremumCandidateValues_bddAbove
    (first second : StrongDual ℝ E) {point : E}
    (pointNonnegative : 0 ≤ point) :
    BddAbove
      (rieszKantorovichSupremumCandidateValues first second point) := by
  refine ⟨(‖first‖ + ‖second‖) * ‖point‖, ?_⟩
  rintro value ⟨left, right, leftNonnegative, rightNonnegative,
    decomposition, rfl⟩
  have leftLePoint : left ≤ point := by
    rw [← decomposition]
    exact le_add_of_nonneg_right rightNonnegative
  have rightLePoint : right ≤ point := by
    rw [← decomposition]
    exact le_add_of_nonneg_left leftNonnegative
  have leftNormLe : ‖left‖ ≤ ‖point‖ := by
    apply HasSolidNorm.solid
    rw [abs_of_nonneg leftNonnegative,
      abs_of_nonneg pointNonnegative]
    exact leftLePoint
  have rightNormLe : ‖right‖ ≤ ‖point‖ := by
    apply HasSolidNorm.solid
    rw [abs_of_nonneg rightNonnegative,
      abs_of_nonneg pointNonnegative]
    exact rightLePoint
  have firstBound : first left ≤ ‖first‖ * ‖point‖ := by
    calc
      first left ≤ |first left| := le_abs_self _
      _ = ‖first left‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖first‖ * ‖left‖ := first.le_opNorm left
      _ ≤ ‖first‖ * ‖point‖ :=
        mul_le_mul_of_nonneg_left leftNormLe (norm_nonneg first)
  have secondBound : second right ≤ ‖second‖ * ‖point‖ := by
    calc
      second right ≤ |second right| := le_abs_self _
      _ = ‖second right‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖second‖ * ‖right‖ := second.le_opNorm right
      _ ≤ ‖second‖ * ‖point‖ :=
        mul_le_mul_of_nonneg_left rightNormLe (norm_nonneg second)
  calc
    first left + second right ≤
        ‖first‖ * ‖point‖ + ‖second‖ * ‖point‖ :=
      add_le_add firstBound secondBound
    _ = (‖first‖ + ‖second‖) * ‖point‖ := by ring

/-- The Riesz--Kantorovich supremum formula, initially defined on the
positive cone.  The definition is total; its algebraic properties below
assume that the arguments are nonnegative. -/
noncomputable def rieszKantorovichSupremumOnPositive
    (first second : StrongDual ℝ E) (point : E) : ℝ :=
  sSup (rieszKantorovichSupremumCandidateValues first second point)

/-- The Riesz--Kantorovich formula is additive on the positive cone. -/
theorem rieszKantorovichSupremumOnPositive_add
    (first second : StrongDual ℝ E)
    {leftPoint rightPoint : E}
    (leftPointNonnegative : 0 ≤ leftPoint)
    (rightPointNonnegative : 0 ≤ rightPoint) :
    rieszKantorovichSupremumOnPositive first second
        (leftPoint + rightPoint) =
      rieszKantorovichSupremumOnPositive first second leftPoint +
        rieszKantorovichSupremumOnPositive first second rightPoint := by
  have sumNonnegative : 0 ≤ leftPoint + rightPoint :=
    add_nonneg leftPointNonnegative rightPointNonnegative
  have valuesNonemptyLeft :=
    rieszKantorovichSupremumCandidateValues_nonempty first second
      leftPointNonnegative
  have valuesNonemptyRight :=
    rieszKantorovichSupremumCandidateValues_nonempty first second
      rightPointNonnegative
  have valuesNonemptySum :=
    rieszKantorovichSupremumCandidateValues_nonempty first second
      sumNonnegative
  have valuesBoundedLeft :=
    rieszKantorovichSupremumCandidateValues_bddAbove first second
      leftPointNonnegative
  have valuesBoundedRight :=
    rieszKantorovichSupremumCandidateValues_bddAbove first second
      rightPointNonnegative
  have valuesBoundedSum :=
    rieszKantorovichSupremumCandidateValues_bddAbove first second
      sumNonnegative
  apply le_antisymm
  · apply csSup_le valuesNonemptySum
    rintro value ⟨left, right, leftNonnegative, rightNonnegative,
      decomposition, rfl⟩
    have leftLeSum : left ≤ leftPoint + rightPoint := by
      calc
        left ≤ left + right := le_add_of_nonneg_right rightNonnegative
        _ = leftPoint + rightPoint := decomposition
    obtain ⟨leftPart, rightPart, leftPartNonnegative, leftPartLe,
      rightPartNonnegative, rightPartLe, partsDecomposition⟩ :=
      exists_riesz_decomposition leftNonnegative leftPointNonnegative
        rightPointNonnegative leftLeSum
    let leftRemainder := leftPoint - leftPart
    let rightRemainder := rightPoint - rightPart
    have leftRemainderNonnegative : 0 ≤ leftRemainder :=
      sub_nonneg.mpr leftPartLe
    have rightRemainderNonnegative : 0 ≤ rightRemainder :=
      sub_nonneg.mpr rightPartLe
    have remaindersDecomposition : leftRemainder + rightRemainder = right := by
      calc
        leftRemainder + rightRemainder =
            (leftPoint + rightPoint) - (leftPart + rightPart) := by
          dsimp only [leftRemainder, rightRemainder]
          abel
        _ = (left + right) - left := by
          rw [← decomposition, partsDecomposition]
        _ = right := by abel
    have leftCandidate :
        first leftPart + second leftRemainder ∈
          rieszKantorovichSupremumCandidateValues first second
            leftPoint := by
      refine ⟨leftPart, leftRemainder, leftPartNonnegative,
        leftRemainderNonnegative, ?_, rfl⟩
      dsimp only [leftRemainder]
      abel
    have rightCandidate :
        first rightPart + second rightRemainder ∈
          rieszKantorovichSupremumCandidateValues first second
            rightPoint := by
      refine ⟨rightPart, rightRemainder, rightPartNonnegative,
        rightRemainderNonnegative, ?_, rfl⟩
      dsimp only [rightRemainder]
      abel
    calc
      first left + second right =
          (first leftPart + second leftRemainder) +
            (first rightPart + second rightRemainder) := by
        rw [← partsDecomposition, ← remaindersDecomposition,
          first.map_add, second.map_add]
        ring
      _ ≤ rieszKantorovichSupremumOnPositive first second leftPoint +
          rieszKantorovichSupremumOnPositive first second rightPoint :=
        add_le_add (le_csSup valuesBoundedLeft leftCandidate)
          (le_csSup valuesBoundedRight rightCandidate)
  · have sumCandidateLe
        {leftValue rightValue : ℝ}
        (leftMem : leftValue ∈
          rieszKantorovichSupremumCandidateValues first second leftPoint)
        (rightMem : rightValue ∈
          rieszKantorovichSupremumCandidateValues first second rightPoint) :
        leftValue + rightValue ≤
          rieszKantorovichSupremumOnPositive first second
            (leftPoint + rightPoint) := by
      obtain ⟨left₁, right₁, left₁Nonnegative, right₁Nonnegative,
        firstDecomposition, rfl⟩ := leftMem
      obtain ⟨left₂, right₂, left₂Nonnegative, right₂Nonnegative,
        secondDecomposition, rfl⟩ := rightMem
      apply le_csSup valuesBoundedSum
      refine ⟨left₁ + left₂, right₁ + right₂,
        add_nonneg left₁Nonnegative left₂Nonnegative,
        add_nonneg right₁Nonnegative right₂Nonnegative, ?_, ?_⟩
      · rw [← firstDecomposition, ← secondDecomposition]
        abel
      · rw [first.map_add, second.map_add]
        ring
    have leftValueLe (leftValue : ℝ)
        (leftMem : leftValue ∈
          rieszKantorovichSupremumCandidateValues first second leftPoint) :
        leftValue +
            rieszKantorovichSupremumOnPositive first second rightPoint ≤
          rieszKantorovichSupremumOnPositive first second
            (leftPoint + rightPoint) := by
      have rightSupLe :
          rieszKantorovichSupremumOnPositive first second rightPoint ≤
            rieszKantorovichSupremumOnPositive first second
                (leftPoint + rightPoint) - leftValue := by
        apply csSup_le valuesNonemptyRight
        intro rightValue rightMem
        linarith [sumCandidateLe leftMem rightMem]
      linarith
    have leftSupLe :
        rieszKantorovichSupremumOnPositive first second leftPoint ≤
          rieszKantorovichSupremumOnPositive first second
              (leftPoint + rightPoint) -
            rieszKantorovichSupremumOnPositive first second rightPoint := by
      apply csSup_le valuesNonemptyLeft
      intro leftValue leftMem
      linarith [leftValueLe leftValue leftMem]
    linarith

/-- The positive-cone supremum formula vanishes at zero. -/
theorem rieszKantorovichSupremumOnPositive_zero
    (first second : StrongDual ℝ E) :
    rieszKantorovichSupremumOnPositive first second 0 = 0 := by
  have additivity := rieszKantorovichSupremumOnPositive_add first second
    (leftPoint := (0 : E)) (rightPoint := 0) le_rfl le_rfl
  simp only [zero_add] at additivity
  linarith

/-- The positive-cone supremum formula is homogeneous for nonnegative real
scalars. -/
theorem rieszKantorovichSupremumOnPositive_smul_of_nonnegative
    (first second : StrongDual ℝ E) {point : E}
    (pointNonnegative : 0 ≤ point) {scalar : ℝ}
    (scalarNonnegative : 0 ≤ scalar) :
    rieszKantorovichSupremumOnPositive first second (scalar • point) =
      scalar * rieszKantorovichSupremumOnPositive first second point := by
  rcases scalarNonnegative.eq_or_lt with rfl | scalarPositive
  · simp only [zero_smul, zero_mul,
      rieszKantorovichSupremumOnPositive_zero]
  have scaledPointNonnegative : 0 ≤ scalar • point :=
    smul_nonneg scalarPositive.le pointNonnegative
  have valuesNonemptyPoint :=
    rieszKantorovichSupremumCandidateValues_nonempty first second
      pointNonnegative
  have valuesNonemptyScaled :=
    rieszKantorovichSupremumCandidateValues_nonempty first second
      scaledPointNonnegative
  have valuesBoundedPoint :=
    rieszKantorovichSupremumCandidateValues_bddAbove first second
      pointNonnegative
  have valuesBoundedScaled :=
    rieszKantorovichSupremumCandidateValues_bddAbove first second
      scaledPointNonnegative
  apply le_antisymm
  · apply csSup_le valuesNonemptyScaled
    rintro value ⟨left, right, leftNonnegative, rightNonnegative,
      decomposition, rfl⟩
    let rescaledLeft := scalar⁻¹ • left
    let rescaledRight := scalar⁻¹ • right
    have rescaledLeftNonnegative : 0 ≤ rescaledLeft :=
      smul_nonneg (inv_nonneg.mpr scalarPositive.le) leftNonnegative
    have rescaledRightNonnegative : 0 ≤ rescaledRight :=
      smul_nonneg (inv_nonneg.mpr scalarPositive.le) rightNonnegative
    have rescaledDecomposition : rescaledLeft + rescaledRight = point := by
      calc
        rescaledLeft + rescaledRight = scalar⁻¹ • (left + right) := by
          dsimp only [rescaledLeft, rescaledRight]
          rw [smul_add]
        _ = scalar⁻¹ • (scalar • point) := by rw [decomposition]
        _ = point := inv_smul_smul₀ scalarPositive.ne' point
    have rescaledCandidate :
        first rescaledLeft + second rescaledRight ∈
          rieszKantorovichSupremumCandidateValues first second point :=
      ⟨rescaledLeft, rescaledRight, rescaledLeftNonnegative,
        rescaledRightNonnegative, rescaledDecomposition, rfl⟩
    have rescaledLe :
        first rescaledLeft + second rescaledRight ≤
          rieszKantorovichSupremumOnPositive first second point :=
      le_csSup valuesBoundedPoint rescaledCandidate
    have scaleRescaledLeft : scalar • rescaledLeft = left := by
      exact smul_inv_smul₀ scalarPositive.ne' left
    have scaleRescaledRight : scalar • rescaledRight = right := by
      exact smul_inv_smul₀ scalarPositive.ne' right
    calc
      first left + second right =
          first (scalar • rescaledLeft) +
            second (scalar • rescaledRight) := by
        rw [scaleRescaledLeft, scaleRescaledRight]
      _ = scalar * (first rescaledLeft + second rescaledRight) := by
        simp only [map_smul, smul_eq_mul]
        ring
      _ ≤ scalar * rieszKantorovichSupremumOnPositive first second point :=
        mul_le_mul_of_nonneg_left rescaledLe scalarPositive.le
  · have scaledCandidateLe {value : ℝ}
        (valueMem : value ∈
          rieszKantorovichSupremumCandidateValues first second point) :
        scalar * value ≤
          rieszKantorovichSupremumOnPositive first second
            (scalar • point) := by
      obtain ⟨left, right, leftNonnegative, rightNonnegative,
        decomposition, rfl⟩ := valueMem
      apply le_csSup valuesBoundedScaled
      refine ⟨scalar • left, scalar • right,
        smul_nonneg scalarPositive.le leftNonnegative,
        smul_nonneg scalarPositive.le rightNonnegative, ?_, ?_⟩
      · rw [← smul_add, decomposition]
      · simp only [map_smul, smul_eq_mul]
        ring
    have supremumLe :
        rieszKantorovichSupremumOnPositive first second point ≤
          scalar⁻¹ * rieszKantorovichSupremumOnPositive first second
            (scalar • point) := by
      apply csSup_le valuesNonemptyPoint
      intro value valueMem
      rw [inv_mul_eq_div]
      exact (le_div_iff₀ scalarPositive).mpr (by
        simpa only [mul_comm] using scaledCandidateLe valueMem)
    calc
      scalar * rieszKantorovichSupremumOnPositive first second point ≤
          scalar * (scalar⁻¹ *
            rieszKantorovichSupremumOnPositive first second
              (scalar • point)) :=
        mul_le_mul_of_nonneg_left supremumLe scalarPositive.le
      _ = rieszKantorovichSupremumOnPositive first second
          (scalar • point) := by field_simp

/-- Extend the positive-cone supremum formula to the whole vector lattice by
positive and negative parts. -/
noncomputable def rieszKantorovichSupremumExtension
    (first second : StrongDual ℝ E) (point : E) : ℝ :=
  rieszKantorovichSupremumOnPositive first second point⁺ -
    rieszKantorovichSupremumOnPositive first second point⁻

/-- The whole-space Riesz--Kantorovich extension is additive. -/
theorem rieszKantorovichSupremumExtension_add
    (first second : StrongDual ℝ E) (left right : E) :
    rieszKantorovichSupremumExtension first second (left + right) =
      rieszKantorovichSupremumExtension first second left +
        rieszKantorovichSupremumExtension first second right := by
  have decomposition :
      (left + right)⁺ - (left + right)⁻ =
        (left⁺ + right⁺) - (left⁻ + right⁻) := by
    calc
      (left + right)⁺ - (left + right)⁻ = left + right :=
        posPart_sub_negPart (left + right)
      _ = (left⁺ - left⁻) + (right⁺ - right⁻) := by
        rw [posPart_sub_negPart left, posPart_sub_negPart right]
      _ = (left⁺ + right⁺) - (left⁻ + right⁻) := by abel
  have balance :
      (left + right)⁺ + (left⁻ + right⁻) =
        (left⁺ + right⁺) + (left + right)⁻ :=
    sub_eq_sub_iff_add_eq_add.mp decomposition
  have mappedBalance := congrArg
    (rieszKantorovichSupremumOnPositive first second) balance
  rw [rieszKantorovichSupremumOnPositive_add first second
      (posPart_nonneg (left + right))
      (add_nonneg (negPart_nonneg left) (negPart_nonneg right)),
    rieszKantorovichSupremumOnPositive_add first second
      (negPart_nonneg left) (negPart_nonneg right),
    rieszKantorovichSupremumOnPositive_add first second
      (add_nonneg (posPart_nonneg left) (posPart_nonneg right))
      (negPart_nonneg (left + right)),
    rieszKantorovichSupremumOnPositive_add first second
      (posPart_nonneg left) (posPart_nonneg right)] at mappedBalance
  calc
    rieszKantorovichSupremumExtension first second (left + right) =
        rieszKantorovichSupremumOnPositive first second (left + right)⁺ -
          rieszKantorovichSupremumOnPositive first second
            (left + right)⁻ := rfl
    _ = (rieszKantorovichSupremumOnPositive first second left⁺ +
          rieszKantorovichSupremumOnPositive first second right⁺) -
        (rieszKantorovichSupremumOnPositive first second left⁻ +
          rieszKantorovichSupremumOnPositive first second right⁻) :=
      sub_eq_sub_iff_add_eq_add.mpr mappedBalance
    _ = rieszKantorovichSupremumExtension first second left +
        rieszKantorovichSupremumExtension first second right := by
      unfold rieszKantorovichSupremumExtension
      ring

/-- The additive homomorphism underlying the Riesz--Kantorovich extension. -/
noncomputable def rieszKantorovichSupremumAddHom
    (first second : StrongDual ℝ E) : E →+ ℝ where
  toFun := rieszKantorovichSupremumExtension first second
  map_zero' := by
    simp only [rieszKantorovichSupremumExtension, posPart_zero, negPart_zero,
      rieszKantorovichSupremumOnPositive_zero, sub_zero]
  map_add' := rieszKantorovichSupremumExtension_add first second

@[simp]
theorem rieszKantorovichSupremumAddHom_apply
    (first second : StrongDual ℝ E) (point : E) :
    rieszKantorovichSupremumAddHom first second point =
      rieszKantorovichSupremumExtension first second point :=
  rfl

/-- Every individual Riesz--Kantorovich decomposition value has the common
operator-norm bound. -/
theorem abs_rieszKantorovichSupremumCandidateValue_le
    (first second : StrongDual ℝ E) {point : E}
    (pointNonnegative : 0 ≤ point) {value : ℝ}
    (valueMem : value ∈
      rieszKantorovichSupremumCandidateValues first second point) :
    |value| ≤ (‖first‖ + ‖second‖) * ‖point‖ := by
  obtain ⟨left, right, leftNonnegative, rightNonnegative,
    decomposition, rfl⟩ := valueMem
  have leftLePoint : left ≤ point := by
    calc
      left ≤ left + right := le_add_of_nonneg_right rightNonnegative
      _ = point := decomposition
  have rightLePoint : right ≤ point := by
    calc
      right ≤ left + right := le_add_of_nonneg_left leftNonnegative
      _ = point := decomposition
  have leftNormLe : ‖left‖ ≤ ‖point‖ := by
    apply HasSolidNorm.solid
    rw [abs_of_nonneg leftNonnegative, abs_of_nonneg pointNonnegative]
    exact leftLePoint
  have rightNormLe : ‖right‖ ≤ ‖point‖ := by
    apply HasSolidNorm.solid
    rw [abs_of_nonneg rightNonnegative, abs_of_nonneg pointNonnegative]
    exact rightLePoint
  have firstBound : |first left| ≤ ‖first‖ * ‖point‖ := by
    calc
      |first left| = ‖first left‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖first‖ * ‖left‖ := first.le_opNorm left
      _ ≤ ‖first‖ * ‖point‖ :=
        mul_le_mul_of_nonneg_left leftNormLe (norm_nonneg first)
  have secondBound : |second right| ≤ ‖second‖ * ‖point‖ := by
    calc
      |second right| = ‖second right‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖second‖ * ‖right‖ := second.le_opNorm right
      _ ≤ ‖second‖ * ‖point‖ :=
        mul_le_mul_of_nonneg_left rightNormLe (norm_nonneg second)
  calc
    |first left + second right| ≤ |first left| + |second right| :=
      abs_add_le _ _
    _ ≤ ‖first‖ * ‖point‖ + ‖second‖ * ‖point‖ :=
      add_le_add firstBound secondBound
    _ = (‖first‖ + ‖second‖) * ‖point‖ := by ring

/-- The positive-cone supremum itself obeys the common operator-norm bound. -/
theorem abs_rieszKantorovichSupremumOnPositive_le
    (first second : StrongDual ℝ E) {point : E}
    (pointNonnegative : 0 ≤ point) :
    |rieszKantorovichSupremumOnPositive first second point| ≤
      (‖first‖ + ‖second‖) * ‖point‖ := by
  let bound := (‖first‖ + ‖second‖) * ‖point‖
  have valuesNonempty :=
    rieszKantorovichSupremumCandidateValues_nonempty first second
      pointNonnegative
  have valuesBounded :=
    rieszKantorovichSupremumCandidateValues_bddAbove first second
      pointNonnegative
  have upper :
      rieszKantorovichSupremumOnPositive first second point ≤ bound := by
    apply csSup_le valuesNonempty
    intro value valueMem
    exact (le_abs_self value).trans
      (abs_rieszKantorovichSupremumCandidateValue_le first second
        pointNonnegative valueMem)
  have pointCandidate : first point ∈
      rieszKantorovichSupremumCandidateValues first second point :=
    ⟨point, 0, pointNonnegative, le_rfl, add_zero point, by simp⟩
  have candidateLower : -bound ≤ first point :=
    (abs_le.mp
      (abs_rieszKantorovichSupremumCandidateValue_le first second
        pointNonnegative pointCandidate)).1
  have lower : -bound ≤
      rieszKantorovichSupremumOnPositive first second point :=
    candidateLower.trans (le_csSup valuesBounded pointCandidate)
  exact abs_le.mpr ⟨lower, upper⟩

/-- The whole-space additive extension has a uniform operator-norm bound. -/
theorem norm_rieszKantorovichSupremumExtension_le
    (first second : StrongDual ℝ E) (point : E) :
    ‖rieszKantorovichSupremumExtension first second point‖ ≤
      (2 * (‖first‖ + ‖second‖)) * ‖point‖ := by
  let bound := ‖first‖ + ‖second‖
  have boundNonnegative : 0 ≤ bound :=
    add_nonneg (norm_nonneg first) (norm_nonneg second)
  have positivePartNormLe : ‖point⁺‖ ≤ ‖point‖ :=
    HasSolidNorm.solid (LatticeDisjoint.abs_posPart_le point)
  have negativePartNormLe : ‖point⁻‖ ≤ ‖point‖ :=
    HasSolidNorm.solid (LatticeDisjoint.abs_negPart_le point)
  rw [Real.norm_eq_abs]
  calc
    |rieszKantorovichSupremumExtension first second point| =
        |rieszKantorovichSupremumOnPositive first second point⁺ -
          rieszKantorovichSupremumOnPositive first second point⁻| := rfl
    _ ≤ |rieszKantorovichSupremumOnPositive first second point⁺| +
        |rieszKantorovichSupremumOnPositive first second point⁻| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le
          (rieszKantorovichSupremumOnPositive first second point⁺)
          (-rieszKantorovichSupremumOnPositive first second point⁻)
    _ ≤ bound * ‖point⁺‖ + bound * ‖point⁻‖ :=
      add_le_add
        (abs_rieszKantorovichSupremumOnPositive_le first second
          (posPart_nonneg point))
        (abs_rieszKantorovichSupremumOnPositive_le first second
          (negPart_nonneg point))
    _ ≤ bound * ‖point‖ + bound * ‖point‖ :=
      add_le_add
        (mul_le_mul_of_nonneg_left positivePartNormLe boundNonnegative)
        (mul_le_mul_of_nonneg_left negativePartNormLe boundNonnegative)
    _ = (2 * (‖first‖ + ‖second‖)) * ‖point‖ := by
      dsimp only [bound]
      ring

/-- The operator-norm bound makes the additive extension continuous. -/
theorem rieszKantorovichSupremumAddHom_continuous
    (first second : StrongDual ℝ E) :
    Continuous (rieszKantorovichSupremumAddHom first second) := by
  apply AddMonoidHomClass.continuous_of_bound _
    (2 * (‖first‖ + ‖second‖))
  intro point
  exact norm_rieszKantorovichSupremumExtension_le first second point

/-- The whole-space extension commutes with arbitrary real scalar
multiplication. -/
theorem rieszKantorovichSupremumExtension_smul
    (first second : StrongDual ℝ E) (scalar : ℝ) (point : E) :
    rieszKantorovichSupremumExtension first second (scalar • point) =
      scalar * rieszKantorovichSupremumExtension first second point := by
  simpa only [rieszKantorovichSupremumAddHom_apply, smul_eq_mul] using
    map_real_smul (rieszKantorovichSupremumAddHom first second)
      (rieszKantorovichSupremumAddHom_continuous first second) scalar point

/-- The continuous functional supplied by the Riesz--Kantorovich formula. -/
noncomputable def rieszKantorovichSupremum
    (first second : StrongDual ℝ E) : StrongDual ℝ E :=
  AddMonoidHom.toRealLinearMap
    (rieszKantorovichSupremumAddHom first second)
    (rieszKantorovichSupremumAddHom_continuous first second)

@[simp]
theorem rieszKantorovichSupremum_apply
    (first second : StrongDual ℝ E) (point : E) :
    rieszKantorovichSupremum first second point =
      rieszKantorovichSupremumExtension first second point :=
  rfl

/-- On the positive cone, the continuous extension agrees with its defining
supremum formula. -/
theorem rieszKantorovichSupremum_apply_of_nonnegative
    (first second : StrongDual ℝ E) {point : E}
    (pointNonnegative : 0 ≤ point) :
    rieszKantorovichSupremum first second point =
      rieszKantorovichSupremumOnPositive first second point := by
  rw [rieszKantorovichSupremum_apply,
    rieszKantorovichSupremumExtension,
    posPart_eq_self.mpr pointNonnegative,
    negPart_eq_zero.mpr pointNonnegative,
    rieszKantorovichSupremumOnPositive_zero, sub_zero]

/-- A continuous functional realizes the Riesz--Kantorovich supremum formula
when its value on every nonnegative vector is the indicated supremum. -/
def SatisfiesRieszKantorovichSupremumFormula
    (first second supremum : StrongDual ℝ E) : Prop :=
  ∀ point : E, 0 ≤ point →
    supremum point = sSup
      (rieszKantorovichSupremumCandidateValues first second point)

/-- The ordered-dual theorem packaged as a proposition: the
Riesz--Kantorovich formula produces a continuous linear functional for every
pair of continuous functionals. -/
def HasRieszKantorovichSuprema (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [RealBanachLattice E] : Prop :=
  ∀ first second : StrongDual ℝ E,
    ∃ supremum : StrongDual ℝ E,
      SatisfiesRieszKantorovichSupremumFormula first second supremum

/-- The constructed continuous functional satisfies the
Riesz--Kantorovich formula. -/
theorem rieszKantorovichSupremum_satisfiesFormula
    (first second : StrongDual ℝ E) :
    SatisfiesRieszKantorovichSupremumFormula first second
      (rieszKantorovichSupremum first second) := by
  intro point pointNonnegative
  rw [rieszKantorovichSupremum_apply_of_nonnegative first second
    pointNonnegative]
  rfl

/-- Every real Banach lattice has Riesz--Kantorovich binary suprema in its
continuous dual, without yet installing the resulting lattice instance. -/
theorem hasRieszKantorovichSuprema : HasRieszKantorovichSuprema E := by
  intro first second
  exact ⟨rieszKantorovichSupremum first second,
    rieszKantorovichSupremum_satisfiesFormula first second⟩

/-- A functional satisfying the Riesz--Kantorovich formula is an upper bound
of both input functionals in the positive-cone order. -/
theorem satisfiesRieszKantorovichSupremumFormula_upperBounds
    {first second supremum : StrongDual ℝ E}
    (formula :
      SatisfiesRieszKantorovichSupremumFormula first second supremum) :
    ContinuousLinearFunctionalLE first supremum ∧
      ContinuousLinearFunctionalLE second supremum := by
  constructor
  · intro point pointNonnegative
    rw [formula point pointNonnegative]
    apply le_csSup
      (rieszKantorovichSupremumCandidateValues_bddAbove first second
        pointNonnegative)
    exact ⟨point, 0, pointNonnegative, le_rfl, add_zero point, by simp⟩
  · intro point pointNonnegative
    rw [formula point pointNonnegative]
    apply le_csSup
      (rieszKantorovichSupremumCandidateValues_bddAbove first second
        pointNonnegative)
    exact ⟨0, point, le_rfl, pointNonnegative, zero_add point, by simp⟩

omit [RealBanachLattice E] in
/-- The functional supplied by the Riesz--Kantorovich formula is below every
common upper bound in the positive-cone order. -/
theorem satisfiesRieszKantorovichSupremumFormula_least
    {first second supremum upper : StrongDual ℝ E}
    (formula :
      SatisfiesRieszKantorovichSupremumFormula first second supremum)
    (firstLeUpper : ContinuousLinearFunctionalLE first upper)
    (secondLeUpper : ContinuousLinearFunctionalLE second upper) :
    ContinuousLinearFunctionalLE supremum upper := by
  intro point pointNonnegative
  rw [formula point pointNonnegative]
  apply csSup_le
    (rieszKantorovichSupremumCandidateValues_nonempty first second
      pointNonnegative)
  rintro value ⟨left, right, leftNonnegative, rightNonnegative,
    decomposition, rfl⟩
  calc
    first left + second right ≤ upper left + upper right :=
      add_le_add (firstLeUpper left leftNonnegative)
        (secondLeUpper right rightNonnegative)
    _ = upper (left + right) := (upper.map_add left right).symm
    _ = upper point := congrArg upper decomposition

end PositiveDual

/-! ## The ordered continuous dual -/

/-- A copied continuous-dual carrier on which the Riesz--Kantorovich order
can be installed without creating instances on Mathlib's native
`StrongDual`. -/
@[ext]
structure OrderedStrongDual (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toStrongDual : StrongDual ℝ E

namespace OrderedStrongDual

variable {E : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [RealBanachLattice E]

/-- Forget the ordered-dual wrapper. -/
def equiv : OrderedStrongDual E ≃ StrongDual ℝ E where
  toFun := toStrongDual
  invFun := fun functional ↦ ⟨functional⟩
  left_inv := fun _ ↦ rfl
  right_inv := fun _ ↦ rfl

instance instNormedAddCommGroup : NormedAddCommGroup (OrderedStrongDual E) :=
  Equiv.normedAddCommGroup equiv

instance instModule : Module ℝ (OrderedStrongDual E) :=
  Equiv.module ℝ equiv

instance instNormedSpace : NormedSpace ℝ (OrderedStrongDual E) :=
  Equiv.normedSpace ℝ equiv

omit [Lattice E] [RealBanachLattice E] in
@[simp]
theorem toStrongDual_zero :
    (0 : OrderedStrongDual E).toStrongDual = 0 :=
  rfl

omit [Lattice E] [RealBanachLattice E] in
@[simp]
theorem toStrongDual_add (first second : OrderedStrongDual E) :
    (first + second).toStrongDual =
      first.toStrongDual + second.toStrongDual :=
  rfl

omit [Lattice E] [RealBanachLattice E] in
@[simp]
theorem toStrongDual_neg (functional : OrderedStrongDual E) :
    (-functional).toStrongDual = -functional.toStrongDual :=
  rfl

omit [Lattice E] [RealBanachLattice E] in
@[simp]
theorem toStrongDual_smul (scalar : ℝ)
    (functional : OrderedStrongDual E) :
    (scalar • functional).toStrongDual =
      scalar • functional.toStrongDual :=
  rfl

omit [Lattice E] [RealBanachLattice E] in
@[simp]
theorem norm_eq (functional : OrderedStrongDual E) :
    ‖functional‖ = ‖functional.toStrongDual‖ :=
  rfl

/-- Forgetting the wrapper is a real-linear isometric equivalence. -/
def linearIsometryEquiv :
    OrderedStrongDual E ≃ₗᵢ[ℝ] StrongDual ℝ E where
  toLinearEquiv := Equiv.linearEquiv ℝ equiv
  norm_map' := norm_eq

omit [Lattice E] [RealBanachLattice E] in
@[simp]
theorem linearIsometryEquiv_apply (functional : OrderedStrongDual E) :
    linearIsometryEquiv functional = functional.toStrongDual :=
  rfl

/-- Completeness transports from the native continuous dual. -/
instance instCompleteSpace : CompleteSpace (OrderedStrongDual E) :=
  (completeSpace_congr
    (linearIsometryEquiv (E := E)).isometry.isUniformEmbedding).mpr
      inferInstance

/-- The positive-cone order transported to the copied dual carrier. -/
instance instLE : LE (OrderedStrongDual E) :=
  ⟨fun first second ↦
    ContinuousLinearFunctionalLE first.toStrongDual second.toStrongDual⟩

omit [RealBanachLattice E] in
theorem le_iff {first second : OrderedStrongDual E} :
    first ≤ second ↔
      ContinuousLinearFunctionalLE first.toStrongDual second.toStrongDual :=
  Iff.rfl

/-- Positive-cone comparison gives a partial order on the copied dual. -/
instance instPartialOrder : PartialOrder (OrderedStrongDual E) where
  le_refl functional :=
    continuousLinearFunctionalLE_refl functional.toStrongDual
  le_trans _ _ _ firstLeSecond secondLeThird :=
    continuousLinearFunctionalLE_trans firstLeSecond secondLeThird
  le_antisymm first second firstLeSecond secondLeFirst := by
    apply OrderedStrongDual.ext
    exact continuousLinearFunctionalLE_antisymm
      firstLeSecond secondLeFirst

omit [RealBanachLattice E] in
/-- Nonnegativity in the copied order is exactly positivity of the
underlying continuous functional. -/
theorem zero_le_iff {functional : OrderedStrongDual E} :
    0 ≤ functional ↔
      IsPositiveContinuousLinearFunctional functional.toStrongDual := by
  constructor
  · intro functionalNonnegative point pointNonnegative
    simpa only [toStrongDual_zero, ContinuousLinearMap.zero_apply] using
      functionalNonnegative point pointNonnegative
  · intro functionalPositive point pointNonnegative
    simpa only [toStrongDual_zero, ContinuousLinearMap.zero_apply] using
      functionalPositive point pointNonnegative

/-- The Riesz--Kantorovich binary supremum on the copied dual carrier. -/
noncomputable def supremum
    (first second : OrderedStrongDual E) : OrderedStrongDual E :=
  ⟨rieszKantorovichSupremum first.toStrongDual second.toStrongDual⟩

/-- The constructed Riesz--Kantorovich supremum makes the copied dual a
join-semilattice. -/
noncomputable instance instSemilatticeSup :
    SemilatticeSup (OrderedStrongDual E) where
  sup := supremum
  le_sup_left first second :=
    (satisfiesRieszKantorovichSupremumFormula_upperBounds
      (rieszKantorovichSupremum_satisfiesFormula first.toStrongDual
        second.toStrongDual)).1
  le_sup_right first second :=
    (satisfiesRieszKantorovichSupremumFormula_upperBounds
      (rieszKantorovichSupremum_satisfiesFormula first.toStrongDual
        second.toStrongDual)).2
  sup_le first second _upper firstLeUpper secondLeUpper :=
    satisfiesRieszKantorovichSupremumFormula_least
      (rieszKantorovichSupremum_satisfiesFormula first.toStrongDual
        second.toStrongDual) firstLeUpper secondLeUpper

@[simp]
theorem toStrongDual_sup (first second : OrderedStrongDual E) :
    (first ⊔ second).toStrongDual =
      rieszKantorovichSupremum first.toStrongDual second.toStrongDual :=
  rfl

omit [RealBanachLattice E] in
/-- Negation reverses the ordered-dual comparison. -/
theorem neg_le_neg_iff {first second : OrderedStrongDual E} :
    -first ≤ -second ↔ second ≤ first := by
  exact continuousLinearFunctionalLE_neg_neg

/-- Infimum is obtained from the Riesz--Kantorovich supremum by negation. -/
noncomputable def infimum
    (first second : OrderedStrongDual E) : OrderedStrongDual E :=
  -((-first) ⊔ (-second))

/-- Negated suprema give binary infima on the copied dual. -/
noncomputable instance instSemilatticeInf :
    SemilatticeInf (OrderedStrongDual E) where
  inf := infimum
  inf_le_left first second := by
    apply (neg_le_neg_iff
      (first := first) (second := infimum first second)).mp
    simp only [infimum, neg_neg]
    exact le_sup_left
  inf_le_right first second := by
    apply (neg_le_neg_iff
      (first := second) (second := infimum first second)).mp
    simp only [infimum, neg_neg]
    exact le_sup_right
  le_inf lower first second lowerLeFirst lowerLeSecond := by
    apply (neg_le_neg_iff
      (first := infimum first second) (second := lower)).mp
    simp only [infimum, neg_neg]
    apply sup_le
    · exact (neg_le_neg_iff.mpr lowerLeFirst)
    · exact (neg_le_neg_iff.mpr lowerLeSecond)

/-- The copied continuous dual with its Riesz--Kantorovich lattice
operations. -/
noncomputable instance instLattice : Lattice (OrderedStrongDual E) :=
  { instSemilatticeInf, instSemilatticeSup with }

@[simp]
theorem toStrongDual_inf (first second : OrderedStrongDual E) :
    (first ⊓ second).toStrongDual =
      -rieszKantorovichSupremum (-first.toStrongDual)
        (-second.toStrongDual) :=
  rfl

/-- Translation preserves the ordered-dual comparison. -/
instance instIsOrderedAddMonoid : IsOrderedAddMonoid (OrderedStrongDual E) :=
  { add_le_add_left := by
      intro first second firstLeSecond translate point pointNonnegative
      change first.toStrongDual point + translate.toStrongDual point ≤
        second.toStrongDual point + translate.toStrongDual point
      exact add_le_add (firstLeSecond point pointNonnegative) le_rfl }

/-- Nonnegative scalar multiplication is monotone in both the scalar and the
ordered-dual functional. -/
instance instIsOrderedModule : IsOrderedModule ℝ (OrderedStrongDual E) :=
  { toPosSMulMono :=
      { smul_le_smul_of_nonneg_left := by
          intro scalar scalarNonnegative first second firstLeSecond point
            pointNonnegative
          simpa only [toStrongDual_smul, ContinuousLinearMap.smul_apply,
            smul_eq_mul] using
              mul_le_mul_of_nonneg_left
                (firstLeSecond point pointNonnegative) scalarNonnegative }
    toSMulPosMono :=
      { smul_le_smul_of_nonneg_right := by
          intro functional functionalNonnegative first second firstLeSecond
            point pointNonnegative
          have valueNonnegative : 0 ≤ functional.toStrongDual point :=
            functionalNonnegative point pointNonnegative
          simpa only [toStrongDual_smul, ContinuousLinearMap.smul_apply,
            smul_eq_mul] using
              mul_le_mul_of_nonneg_right firstLeSecond valueNonnegative } }

@[simp]
theorem toStrongDual_abs (functional : OrderedStrongDual E) :
    (|functional|).toStrongDual =
      rieszKantorovichSupremum functional.toStrongDual
        (-functional.toStrongDual) := by
  rw [abs, toStrongDual_sup, toStrongDual_neg]

/-- A functional is bounded above by its lattice modulus evaluated at the
lattice modulus of the input. -/
theorem apply_le_latticeAbs_apply_latticeAbs
    (functional : OrderedStrongDual E) (point : E) :
    functional.toStrongDual point ≤
      (|functional|).toStrongDual |point| := by
  have positivePartBound :=
    (le_abs_self functional) point⁺ (posPart_nonneg point)
  have negativePartBound :=
    (neg_le_abs functional) point⁻ (negPart_nonneg point)
  calc
    functional.toStrongDual point =
        functional.toStrongDual point⁺ -
          functional.toStrongDual point⁻ := by
      rw [← functional.toStrongDual.map_sub,
        posPart_sub_negPart]
    _ ≤ (|functional|).toStrongDual point⁺ +
        (|functional|).toStrongDual point⁻ := by
      simpa only [sub_eq_add_neg, ContinuousLinearMap.neg_apply] using
        add_le_add positivePartBound negativePartBound
    _ = (|functional|).toStrongDual |point| := by
      rw [← (|functional|).toStrongDual.map_add,
        posPart_add_negPart]

/-- The scalar modulus of a value is bounded by the dual lattice modulus
evaluated at the lattice modulus of the input. -/
theorem abs_apply_le_latticeAbs_apply_latticeAbs
    (functional : OrderedStrongDual E) (point : E) :
    |functional.toStrongDual point| ≤
      (|functional|).toStrongDual |point| := by
  apply abs_le.mpr
  constructor
  · have upperAtNeg :=
      apply_le_latticeAbs_apply_latticeAbs functional (-point)
    apply neg_le.mp
    simpa only [ContinuousLinearMap.map_neg, neg_neg, abs_neg] using
      upperAtNeg
  · exact apply_le_latticeAbs_apply_latticeAbs functional point

/-- On a nonnegative vector, the dual lattice modulus has the sharp
operator-norm bound inherited from the original functional. -/
theorem latticeAbs_apply_le_norm_mul_norm
    (functional : OrderedStrongDual E) {point : E}
    (pointNonnegative : 0 ≤ point) :
    (|functional|).toStrongDual point ≤
      ‖functional‖ * ‖point‖ := by
  rw [toStrongDual_abs,
    rieszKantorovichSupremum_apply_of_nonnegative _ _
      pointNonnegative]
  apply csSup_le
    (rieszKantorovichSupremumCandidateValues_nonempty _ _
      pointNonnegative)
  rintro value ⟨left, right, leftNonnegative, rightNonnegative,
    decomposition, rfl⟩
  have absDifferenceLe : |left - right| ≤ |point| := by
    rw [abs_of_nonneg pointNonnegative, ← decomposition]
    apply abs_le'.mpr
    constructor
    · have negRightLeRight : -right ≤ right :=
        (neg_nonpos.mpr rightNonnegative).trans rightNonnegative
      simpa only [sub_eq_add_neg, add_comm] using
        add_le_add_left negRightLeRight left
    · have negLeftLeLeft : -left ≤ left :=
        (neg_nonpos.mpr leftNonnegative).trans leftNonnegative
      calc
        -(left - right) = right - left := by abel
        _ ≤ left + right := by
          simpa only [sub_eq_add_neg, add_comm] using
            add_le_add_left negLeftLeLeft right
  have differenceNormLe : ‖left - right‖ ≤ ‖point‖ :=
    HasSolidNorm.solid absDifferenceLe
  calc
    functional.toStrongDual left +
        (-functional.toStrongDual) right =
        functional.toStrongDual (left - right) := by
      rw [ContinuousLinearMap.neg_apply,
        functional.toStrongDual.map_sub]
      rfl
    _ ≤ |functional.toStrongDual (left - right)| :=
      le_abs_self _
    _ = ‖functional.toStrongDual (left - right)‖ :=
      (Real.norm_eq_abs _).symm
    _ ≤ ‖functional.toStrongDual‖ * ‖left - right‖ :=
      functional.toStrongDual.le_opNorm _
    _ ≤ ‖functional.toStrongDual‖ * ‖point‖ :=
      mul_le_mul_of_nonneg_left differenceNormLe
        (norm_nonneg functional.toStrongDual)
    _ = ‖functional‖ * ‖point‖ := by rw [norm_eq]

/-- The transported operator norm is solid for the Riesz--Kantorovich
lattice order. -/
noncomputable instance instHasSolidNorm :
    HasSolidNorm (OrderedStrongDual E) where
  solid {first second} absFirstLeAbsSecond := by
    rw [norm_eq, norm_eq]
    apply first.toStrongDual.opNorm_le_bound
      (norm_nonneg second.toStrongDual)
    intro point
    rw [Real.norm_eq_abs]
    calc
      |first.toStrongDual point| ≤
          (|first|).toStrongDual |point| :=
        abs_apply_le_latticeAbs_apply_latticeAbs first point
      _ ≤ (|second|).toStrongDual |point| :=
        absFirstLeAbsSecond |point| (abs_nonneg point)
      _ ≤ ‖second‖ * ‖|point|‖ :=
        latticeAbs_apply_le_norm_mul_norm second (abs_nonneg point)
      _ = ‖second.toStrongDual‖ * ‖point‖ := by
        rw [norm_eq, norm_abs_eq_norm]

/-- The ordered copied continuous dual is a real Banach lattice. -/
noncomputable instance instRealBanachLattice :
    RealBanachLattice (OrderedStrongDual E) where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

/-! ## Conditional completeness of the ordered continuous dual -/

/-- The nonempty finite-supremum closure of a family of ordered continuous
functionals.  Its upward directedness is what makes the pointwise supremum
formula additive on the positive cone. -/
inductive IsFiniteSupremumOf
    (family : Set (OrderedStrongDual E)) : OrderedStrongDual E → Prop
  | of_mem {functional} : functional ∈ family →
      IsFiniteSupremumOf family functional
  | sup {first second} : IsFiniteSupremumOf family first →
      IsFiniteSupremumOf family second →
      IsFiniteSupremumOf family (first ⊔ second)

/-- Every finite supremum of members of a family lies below each common
upper bound of the family. -/
theorem IsFiniteSupremumOf.le_of_forall_le
    {family : Set (OrderedStrongDual E)}
    {functional upper : OrderedStrongDual E}
    (functionalFinite : IsFiniteSupremumOf family functional)
    (familyLe : ∀ member ∈ family, member ≤ upper) :
    functional ≤ upper := by
  induction functionalFinite with
  | of_mem memberMem => exact familyLe _ memberMem
  | sup _ _ firstLe secondLe => exact sup_le firstLe secondLe

/-- Values at a point of finite suprema drawn from a family. -/
def familySupremumCandidateValues
    (family : Set (OrderedStrongDual E)) (point : E) : Set ℝ :=
  { value | ∃ functional : OrderedStrongDual E,
      IsFiniteSupremumOf family functional ∧
        value = functional.toStrongDual point }

/-- A nonempty functional family has a candidate value at every point. -/
theorem familySupremumCandidateValues_nonempty
    {family : Set (OrderedStrongDual E)} (familyNonempty : family.Nonempty)
    (point : E) :
    (familySupremumCandidateValues family point).Nonempty := by
  obtain ⟨functional, functionalMem⟩ := familyNonempty
  exact ⟨functional.toStrongDual point, functional,
    IsFiniteSupremumOf.of_mem functionalMem, rfl⟩

/-- A common upper bound for the functional family bounds all finite-
supremum candidate values at a nonnegative point. -/
theorem familySupremumCandidateValues_bddAbove
    {family : Set (OrderedStrongDual E)} (familyBounded : BddAbove family)
    {point : E} (pointNonnegative : 0 ≤ point) :
    BddAbove (familySupremumCandidateValues family point) := by
  obtain ⟨upper, familyLe⟩ := familyBounded
  refine ⟨upper.toStrongDual point, ?_⟩
  rintro value ⟨functional, functionalFinite, rfl⟩
  exact (functionalFinite.le_of_forall_le familyLe) point pointNonnegative

/-- The supremum of all finite-supremum candidate values, initially on the
positive cone. -/
noncomputable def familySupremumOnPositive
    (family : Set (OrderedStrongDual E)) (point : E) : ℝ :=
  sSup (familySupremumCandidateValues family point)

/-- Directedness under binary supremum makes the family supremum formula
additive on the positive cone. -/
theorem familySupremumOnPositive_add
    {family : Set (OrderedStrongDual E)}
    (familyNonempty : family.Nonempty) (familyBounded : BddAbove family)
    {leftPoint rightPoint : E}
    (leftPointNonnegative : 0 ≤ leftPoint)
    (rightPointNonnegative : 0 ≤ rightPoint) :
    familySupremumOnPositive family (leftPoint + rightPoint) =
      familySupremumOnPositive family leftPoint +
        familySupremumOnPositive family rightPoint := by
  have sumNonnegative : 0 ≤ leftPoint + rightPoint :=
    add_nonneg leftPointNonnegative rightPointNonnegative
  have valuesNonemptyLeft :=
    familySupremumCandidateValues_nonempty familyNonempty leftPoint
  have valuesNonemptyRight :=
    familySupremumCandidateValues_nonempty familyNonempty rightPoint
  have valuesNonemptySum :=
    familySupremumCandidateValues_nonempty familyNonempty
      (leftPoint + rightPoint)
  have valuesBoundedLeft :=
    familySupremumCandidateValues_bddAbove familyBounded
      leftPointNonnegative
  have valuesBoundedRight :=
    familySupremumCandidateValues_bddAbove familyBounded
      rightPointNonnegative
  have valuesBoundedSum :=
    familySupremumCandidateValues_bddAbove familyBounded
      sumNonnegative
  apply le_antisymm
  · apply csSup_le valuesNonemptySum
    rintro value ⟨functional, functionalFinite, rfl⟩
    rw [functional.toStrongDual.map_add]
    exact add_le_add
      (le_csSup valuesBoundedLeft ⟨functional, functionalFinite, rfl⟩)
      (le_csSup valuesBoundedRight ⟨functional, functionalFinite, rfl⟩)
  · have pairSumLe
        {leftFunctional rightFunctional : OrderedStrongDual E}
        (leftFinite : IsFiniteSupremumOf family leftFunctional)
        (rightFinite : IsFiniteSupremumOf family rightFunctional) :
        leftFunctional.toStrongDual leftPoint +
            rightFunctional.toStrongDual rightPoint ≤
          familySupremumOnPositive family
            (leftPoint + rightPoint) := by
      let common := leftFunctional ⊔ rightFunctional
      have commonFinite : IsFiniteSupremumOf family common :=
        IsFiniteSupremumOf.sup leftFinite rightFinite
      have leftLeCommon : leftFunctional ≤ common := le_sup_left
      have rightLeCommon : rightFunctional ≤ common := le_sup_right
      calc
        leftFunctional.toStrongDual leftPoint +
            rightFunctional.toStrongDual rightPoint ≤
            common.toStrongDual leftPoint +
              common.toStrongDual rightPoint :=
          add_le_add
            (leftLeCommon leftPoint leftPointNonnegative)
            (rightLeCommon rightPoint rightPointNonnegative)
        _ = common.toStrongDual (leftPoint + rightPoint) :=
          (common.toStrongDual.map_add leftPoint rightPoint).symm
        _ ≤ familySupremumOnPositive family
            (leftPoint + rightPoint) :=
          le_csSup valuesBoundedSum ⟨common, commonFinite, rfl⟩
    have leftValueLe (leftFunctional : OrderedStrongDual E)
        (leftFinite : IsFiniteSupremumOf family leftFunctional) :
        leftFunctional.toStrongDual leftPoint +
            familySupremumOnPositive family rightPoint ≤
          familySupremumOnPositive family
            (leftPoint + rightPoint) := by
      have rightSupLe :
          familySupremumOnPositive family rightPoint ≤
            familySupremumOnPositive family
                (leftPoint + rightPoint) -
              leftFunctional.toStrongDual leftPoint := by
        apply csSup_le valuesNonemptyRight
        rintro value ⟨rightFunctional, rightFinite, rfl⟩
        linarith [pairSumLe leftFinite rightFinite]
      linarith
    have leftSupLe :
        familySupremumOnPositive family leftPoint ≤
          familySupremumOnPositive family
              (leftPoint + rightPoint) -
            familySupremumOnPositive family rightPoint := by
      apply csSup_le valuesNonemptyLeft
      rintro value ⟨leftFunctional, leftFinite, rfl⟩
      linarith [leftValueLe leftFunctional leftFinite]
    linarith

/-- The positive-cone family supremum vanishes at zero. -/
theorem familySupremumOnPositive_zero
    {family : Set (OrderedStrongDual E)}
    (familyNonempty : family.Nonempty) (familyBounded : BddAbove family) :
    familySupremumOnPositive family 0 = 0 := by
  have additivity := familySupremumOnPositive_add
    familyNonempty familyBounded
    (leftPoint := (0 : E)) (rightPoint := 0) le_rfl le_rfl
  simp only [zero_add] at additivity
  linarith

/-- The positive-cone family supremum is homogeneous for nonnegative real
scalars. -/
theorem familySupremumOnPositive_smul_of_nonnegative
    {family : Set (OrderedStrongDual E)}
    (familyNonempty : family.Nonempty) (familyBounded : BddAbove family)
    {point : E} (pointNonnegative : 0 ≤ point)
    {scalar : ℝ} (scalarNonnegative : 0 ≤ scalar) :
    familySupremumOnPositive family (scalar • point) =
      scalar * familySupremumOnPositive family point := by
  rcases scalarNonnegative.eq_or_lt with rfl | scalarPositive
  · simp only [zero_smul, zero_mul,
      familySupremumOnPositive_zero familyNonempty familyBounded]
  have scaledPointNonnegative : 0 ≤ scalar • point :=
    smul_nonneg scalarPositive.le pointNonnegative
  have valuesNonemptyPoint :=
    familySupremumCandidateValues_nonempty familyNonempty point
  have valuesNonemptyScaled :=
    familySupremumCandidateValues_nonempty familyNonempty
      (scalar • point)
  have valuesBoundedPoint :=
    familySupremumCandidateValues_bddAbove familyBounded
      pointNonnegative
  have valuesBoundedScaled :=
    familySupremumCandidateValues_bddAbove familyBounded
      scaledPointNonnegative
  apply le_antisymm
  · apply csSup_le valuesNonemptyScaled
    rintro value ⟨functional, functionalFinite, rfl⟩
    rw [map_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left
      (le_csSup valuesBoundedPoint
        ⟨functional, functionalFinite, rfl⟩)
      scalarPositive.le
  · have scaledCandidateLe
        (functional : OrderedStrongDual E)
        (functionalFinite : IsFiniteSupremumOf family functional) :
        scalar * functional.toStrongDual point ≤
          familySupremumOnPositive family (scalar • point) := by
      apply le_csSup valuesBoundedScaled
      refine ⟨functional, functionalFinite, ?_⟩
      rw [map_smul, smul_eq_mul]
    have supremumLe :
        familySupremumOnPositive family point ≤
          scalar⁻¹ * familySupremumOnPositive family
            (scalar • point) := by
      apply csSup_le valuesNonemptyPoint
      rintro value ⟨functional, functionalFinite, rfl⟩
      rw [inv_mul_eq_div]
      exact (le_div_iff₀ scalarPositive).mpr (by
        simpa only [mul_comm] using
          scaledCandidateLe functional functionalFinite)
    calc
      scalar * familySupremumOnPositive family point ≤
          scalar * (scalar⁻¹ *
            familySupremumOnPositive family (scalar • point)) :=
        mul_le_mul_of_nonneg_left supremumLe scalarPositive.le
      _ = familySupremumOnPositive family (scalar • point) := by
        field_simp

/-- Extend the family supremum formula to the whole source lattice through
positive and negative parts. -/
noncomputable def familySupremumExtension
    (family : Set (OrderedStrongDual E)) (point : E) : ℝ :=
  familySupremumOnPositive family point⁺ -
    familySupremumOnPositive family point⁻

/-- The whole-space extension of the family supremum is additive. -/
theorem familySupremumExtension_add
    {family : Set (OrderedStrongDual E)}
    (familyNonempty : family.Nonempty) (familyBounded : BddAbove family)
    (left right : E) :
    familySupremumExtension family (left + right) =
      familySupremumExtension family left +
        familySupremumExtension family right := by
  have decomposition :
      (left + right)⁺ - (left + right)⁻ =
        (left⁺ + right⁺) - (left⁻ + right⁻) := by
    calc
      (left + right)⁺ - (left + right)⁻ = left + right :=
        posPart_sub_negPart (left + right)
      _ = (left⁺ - left⁻) + (right⁺ - right⁻) := by
        rw [posPart_sub_negPart left, posPart_sub_negPart right]
      _ = (left⁺ + right⁺) - (left⁻ + right⁻) := by abel
  have balance :
      (left + right)⁺ + (left⁻ + right⁻) =
        (left⁺ + right⁺) + (left + right)⁻ :=
    sub_eq_sub_iff_add_eq_add.mp decomposition
  have mappedBalance := congrArg
    (familySupremumOnPositive family) balance
  rw [familySupremumOnPositive_add familyNonempty familyBounded
      (posPart_nonneg (left + right))
      (add_nonneg (negPart_nonneg left) (negPart_nonneg right)),
    familySupremumOnPositive_add familyNonempty familyBounded
      (negPart_nonneg left) (negPart_nonneg right),
    familySupremumOnPositive_add familyNonempty familyBounded
      (add_nonneg (posPart_nonneg left) (posPart_nonneg right))
      (negPart_nonneg (left + right)),
    familySupremumOnPositive_add familyNonempty familyBounded
      (posPart_nonneg left) (posPart_nonneg right)] at mappedBalance
  calc
    familySupremumExtension family (left + right) =
        familySupremumOnPositive family (left + right)⁺ -
          familySupremumOnPositive family (left + right)⁻ := rfl
    _ = (familySupremumOnPositive family left⁺ +
          familySupremumOnPositive family right⁺) -
        (familySupremumOnPositive family left⁻ +
          familySupremumOnPositive family right⁻) :=
      sub_eq_sub_iff_add_eq_add.mpr mappedBalance
    _ = familySupremumExtension family left +
        familySupremumExtension family right := by
      unfold familySupremumExtension
      ring

/-- The additive homomorphism underlying the family supremum. -/
noncomputable def familySupremumAddHom
    (family : Set (OrderedStrongDual E))
    (familyNonempty : family.Nonempty) (familyBounded : BddAbove family) :
    E →+ ℝ where
  toFun := familySupremumExtension family
  map_zero' := by
    simp only [familySupremumExtension, posPart_zero, negPart_zero,
      familySupremumOnPositive_zero familyNonempty familyBounded,
      sub_zero]
  map_add' := familySupremumExtension_add familyNonempty familyBounded

/-- Evaluation of the additive family-supremum extension. -/
@[simp]
theorem familySupremumAddHom_apply
    (family : Set (OrderedStrongDual E))
    (familyNonempty : family.Nonempty) (familyBounded : BddAbove family)
    (point : E) :
    familySupremumAddHom family familyNonempty familyBounded point =
      familySupremumExtension family point := rfl

/-- An explicit common operator-norm bound for the positive-cone formula,
using one family member for the lower bound and one common upper bound. -/
theorem abs_familySupremumOnPositive_le
    {family : Set (OrderedStrongDual E)}
    {base upper : OrderedStrongDual E}
    (baseMem : base ∈ family)
    (familyLe : ∀ functional ∈ family, functional ≤ upper)
    {point : E} (pointNonnegative : 0 ≤ point) :
    |familySupremumOnPositive family point| ≤
      (‖base‖ + ‖upper‖) * ‖point‖ := by
  have familyNonempty : family.Nonempty := ⟨base, baseMem⟩
  have familyBounded : BddAbove family := ⟨upper, familyLe⟩
  have valuesNonempty :=
    familySupremumCandidateValues_nonempty familyNonempty point
  have valuesBounded :=
    familySupremumCandidateValues_bddAbove familyBounded
      pointNonnegative
  have baseCandidate : base.toStrongDual point ∈
      familySupremumCandidateValues family point :=
    ⟨base, IsFiniteSupremumOf.of_mem baseMem, rfl⟩
  have upperBound :
      familySupremumOnPositive family point ≤
        (‖base‖ + ‖upper‖) * ‖point‖ := by
    calc
      familySupremumOnPositive family point ≤
          upper.toStrongDual point := by
        apply csSup_le valuesNonempty
        rintro value ⟨functional, functionalFinite, rfl⟩
        exact (functionalFinite.le_of_forall_le familyLe)
          point pointNonnegative
      _ ≤ |upper.toStrongDual point| := le_abs_self _
      _ = ‖upper.toStrongDual point‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖upper‖ * ‖point‖ := by
        rw [norm_eq]
        exact upper.toStrongDual.le_opNorm point
      _ ≤ (‖base‖ + ‖upper‖) * ‖point‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg point)
        exact le_add_of_nonneg_left (norm_nonneg base)
  have lowerBound :
      -((‖base‖ + ‖upper‖) * ‖point‖) ≤
        familySupremumOnPositive family point := by
    calc
      -((‖base‖ + ‖upper‖) * ‖point‖) ≤
          -(‖base‖ * ‖point‖) := by
        apply neg_le_neg
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg point)
        exact le_add_of_nonneg_right (norm_nonneg upper)
      _ ≤ base.toStrongDual point := by
        apply (abs_le.mp ?_).1
        rw [← Real.norm_eq_abs, norm_eq]
        exact base.toStrongDual.le_opNorm point
      _ ≤ familySupremumOnPositive family point :=
        le_csSup valuesBounded baseCandidate
  exact abs_le.mpr ⟨lowerBound, upperBound⟩

/-- The positive/negative-part extension inherits an explicit global
operator-norm bound. -/
theorem norm_familySupremumExtension_le
    {family : Set (OrderedStrongDual E)}
    {base upper : OrderedStrongDual E}
    (baseMem : base ∈ family)
    (familyLe : ∀ functional ∈ family, functional ≤ upper)
    (point : E) :
    ‖familySupremumExtension family point‖ ≤
      (2 * (‖base‖ + ‖upper‖)) * ‖point‖ := by
  let bound := ‖base‖ + ‖upper‖
  have boundNonnegative : 0 ≤ bound :=
    add_nonneg (norm_nonneg base) (norm_nonneg upper)
  have positivePartNormLe : ‖point⁺‖ ≤ ‖point‖ :=
    HasSolidNorm.solid (LatticeDisjoint.abs_posPart_le point)
  have negativePartNormLe : ‖point⁻‖ ≤ ‖point‖ :=
    HasSolidNorm.solid (LatticeDisjoint.abs_negPart_le point)
  rw [Real.norm_eq_abs]
  calc
    |familySupremumExtension family point| =
        |familySupremumOnPositive family point⁺ -
          familySupremumOnPositive family point⁻| := rfl
    _ ≤ |familySupremumOnPositive family point⁺| +
        |familySupremumOnPositive family point⁻| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le
          (familySupremumOnPositive family point⁺)
          (-familySupremumOnPositive family point⁻)
    _ ≤ bound * ‖point⁺‖ + bound * ‖point⁻‖ :=
      add_le_add
        (abs_familySupremumOnPositive_le baseMem familyLe
          (posPart_nonneg point))
        (abs_familySupremumOnPositive_le baseMem familyLe
          (negPart_nonneg point))
    _ ≤ bound * ‖point‖ + bound * ‖point‖ :=
      add_le_add
        (mul_le_mul_of_nonneg_left positivePartNormLe boundNonnegative)
        (mul_le_mul_of_nonneg_left negativePartNormLe boundNonnegative)
    _ = (2 * (‖base‖ + ‖upper‖)) * ‖point‖ := by
      dsimp only [bound]
      ring

/-- The global norm bound makes the additive family-supremum extension
continuous. -/
theorem familySupremumAddHom_continuous
    {family : Set (OrderedStrongDual E)}
    (familyNonempty : family.Nonempty) (familyBounded : BddAbove family) :
    Continuous (familySupremumAddHom family familyNonempty
      familyBounded) := by
  obtain ⟨base, baseMem⟩ := familyNonempty
  obtain ⟨upper, familyLe⟩ := familyBounded
  apply AddMonoidHomClass.continuous_of_bound _
    (2 * (‖base‖ + ‖upper‖))
  intro point
  exact norm_familySupremumExtension_le baseMem familyLe point

/-- The continuous additive extension commutes with all real scalars. -/
theorem familySupremumExtension_smul
    {family : Set (OrderedStrongDual E)}
    (familyNonempty : family.Nonempty) (familyBounded : BddAbove family)
    (scalar : ℝ) (point : E) :
    familySupremumExtension family (scalar • point) =
      scalar * familySupremumExtension family point := by
  simpa only [familySupremumAddHom_apply, smul_eq_mul] using
    map_real_smul
      (familySupremumAddHom family familyNonempty familyBounded)
      (familySupremumAddHom_continuous familyNonempty familyBounded)
      scalar point

/-- The continuous ordered-dual functional which is the supremum of a
nonempty order-bounded family. -/
noncomputable def familySupremum
    (family : Set (OrderedStrongDual E))
    (familyNonempty : family.Nonempty) (familyBounded : BddAbove family) :
    OrderedStrongDual E :=
  ⟨AddMonoidHom.toRealLinearMap
    (familySupremumAddHom family familyNonempty familyBounded)
    (familySupremumAddHom_continuous familyNonempty familyBounded)⟩

/-- Evaluation of the bundled family-supremum functional. -/
@[simp]
theorem familySupremum_apply
    (family : Set (OrderedStrongDual E))
    (familyNonempty : family.Nonempty) (familyBounded : BddAbove family)
    (point : E) :
    (familySupremum family familyNonempty familyBounded).toStrongDual
        point =
      familySupremumExtension family point := rfl

/-- On nonnegative vectors, the bundled functional agrees with its defining
finite-supremum formula. -/
theorem familySupremum_apply_of_nonnegative
    (family : Set (OrderedStrongDual E))
    (familyNonempty : family.Nonempty) (familyBounded : BddAbove family)
    {point : E} (pointNonnegative : 0 ≤ point) :
    (familySupremum family familyNonempty familyBounded).toStrongDual
        point =
    familySupremumOnPositive family point := by
  rw [familySupremum_apply, familySupremumExtension,
    posPart_eq_self.mpr pointNonnegative,
    negPart_eq_zero.mpr pointNonnegative,
    familySupremumOnPositive_zero familyNonempty familyBounded,
    sub_zero]

/-- The constructed family supremum is the least upper bound in the
positive-cone order. -/
theorem familySupremum_isLUB
    (family : Set (OrderedStrongDual E))
    (familyNonempty : family.Nonempty) (familyBounded : BddAbove family) :
    IsLUB family (familySupremum family familyNonempty familyBounded) := by
  constructor
  · intro functional functionalMem point pointNonnegative
    rw [familySupremum_apply_of_nonnegative family familyNonempty
      familyBounded pointNonnegative]
    apply le_csSup
      (familySupremumCandidateValues_bddAbove familyBounded
        pointNonnegative)
    exact ⟨functional, IsFiniteSupremumOf.of_mem functionalMem, rfl⟩
  · intro upper familyLe point pointNonnegative
    rw [familySupremum_apply_of_nonnegative family familyNonempty
      familyBounded pointNonnegative]
    apply csSup_le
      (familySupremumCandidateValues_nonempty familyNonempty point)
    rintro value ⟨functional, functionalFinite, rfl⟩
    exact (functionalFinite.le_of_forall_le familyLe)
      point pointNonnegative

/-- A total `sSup` operation, using the constructed supremum on admissible
families and zero outside the conditionally complete specification. -/
noncomputable def setSupremum
    (family : Set (OrderedStrongDual E)) : OrderedStrongDual E := by
  classical
  exact if admissible : family.Nonempty ∧ BddAbove family then
      familySupremum family admissible.1 admissible.2
    else 0

/-- Set supremum on the copied ordered dual. -/
noncomputable instance instSupSet : SupSet (OrderedStrongDual E) :=
  ⟨setSupremum⟩

/-- Every nonempty order-bounded family has the declared set supremum as its
least upper bound. -/
theorem isLUB_sSup (family : Set (OrderedStrongDual E))
    (familyBounded : BddAbove family) (familyNonempty : family.Nonempty) :
    IsLUB family (sSup family) := by
  classical
  change IsLUB family (setSupremum family)
  rw [setSupremum, dif_pos ⟨familyNonempty, familyBounded⟩]
  exact familySupremum_isLUB family familyNonempty familyBounded

/-- The Riesz--Kantorovich ordered continuous dual is conditionally
complete. -/
noncomputable instance instConditionallyCompleteLattice :
    ConditionallyCompleteLattice (OrderedStrongDual E) :=
  conditionallyCompleteLatticeOfLatticeOfsSup (OrderedStrongDual E)
    isLUB_sSup

end OrderedStrongDual

/-! ## The canonical map into the copied ordered bidual -/

/-- The bidual obtained by iterating the copied Riesz--Kantorovich
continuous dual.  It inherits both a real Banach-lattice structure and a
conditionally complete lattice structure. -/
abbrev OrderedBanachBidual (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [RealBanachLattice E] :=
  OrderedStrongDual (OrderedStrongDual E)

section CanonicalOrderedBidual

variable {E : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [RealBanachLattice E]

/-- Evaluation at a source vector, regarded as a continuous functional on
the copied ordered dual. -/
def orderedBidualEvaluation (point : E) :
    StrongDual ℝ (OrderedStrongDual E) :=
  (canonicalBidualLinearIsometry E point).comp
    (ContinuousLinearEquiv.toContinuousLinearMap
      (OrderedStrongDual.linearIsometryEquiv
        (E := E)).toContinuousLinearEquiv)

omit [Lattice E] [RealBanachLattice E] in
/-- Evaluation through the copied-dual wrapper agrees with ordinary
functional evaluation. -/
@[simp]
theorem orderedBidualEvaluation_apply (point : E)
    (functional : OrderedStrongDual E) :
    orderedBidualEvaluation point functional =
      functional.toStrongDual point := by
  rfl

/-- The pointwise canonical embedding into the copied ordered bidual. -/
def orderedBidualEmbedding (point : E) : OrderedBanachBidual E :=
  ⟨orderedBidualEvaluation point⟩

/-- Evaluation of the pointwise canonical embedding. -/
@[simp]
theorem orderedBidualEmbedding_apply_apply (point : E)
    (functional : OrderedStrongDual E) :
    (orderedBidualEmbedding point).toStrongDual functional =
      functional.toStrongDual point :=
  orderedBidualEvaluation_apply point functional

/-- The copied ordered-bidual evaluation embedding preserves the norm. -/
theorem orderedBidualEmbedding_norm (point : E) :
    ‖orderedBidualEmbedding point‖ = ‖point‖ := by
  apply le_antisymm
  · rw [OrderedStrongDual.norm_eq]
    apply (orderedBidualEvaluation point).opNorm_le_bound
      (norm_nonneg point)
    intro functional
    rw [Real.norm_eq_abs, orderedBidualEvaluation_apply]
    calc
      |functional.toStrongDual point| =
          ‖functional.toStrongDual point‖ :=
        (Real.norm_eq_abs _).symm
      _ ≤ ‖functional.toStrongDual‖ * ‖point‖ :=
        functional.toStrongDual.le_opNorm point
      _ = ‖point‖ * ‖functional‖ := by
        rw [OrderedStrongDual.norm_eq, mul_comm]
  · rw [← (canonicalBidualLinearIsometry E).norm_map point]
    apply (canonicalBidualLinearIsometry E point).opNorm_le_bound
      (norm_nonneg (orderedBidualEmbedding point))
    intro functional
    let orderedFunctional : OrderedStrongDual E := ⟨functional⟩
    calc
      ‖canonicalBidualLinearIsometry E point functional‖ =
          ‖orderedBidualEvaluation point orderedFunctional‖ := by rfl
      _ ≤ ‖orderedBidualEvaluation point‖ *
          ‖orderedFunctional‖ :=
        (orderedBidualEvaluation point).le_opNorm orderedFunctional
      _ = ‖orderedBidualEmbedding point‖ * ‖functional‖ := by
        rw [OrderedStrongDual.norm_eq]
        rfl

/-- The canonical evaluation map into the copied ordered bidual, bundled as
a real-linear isometry. -/
def canonicalOrderedBidualLinearIsometry :
    E →ₗᵢ[ℝ] OrderedBanachBidual E where
  toLinearMap :=
    { toFun := orderedBidualEmbedding
      map_add' := by
        intro first second
        apply OrderedStrongDual.ext
        apply ContinuousLinearMap.ext
        intro functional
        simp only [orderedBidualEmbedding_apply_apply,
          OrderedStrongDual.toStrongDual_add,
          ContinuousLinearMap.add_apply, map_add]
      map_smul' := by
        intro scalar point
        apply OrderedStrongDual.ext
        apply ContinuousLinearMap.ext
        intro functional
        simp only [orderedBidualEmbedding_apply_apply,
          OrderedStrongDual.toStrongDual_smul,
          ContinuousLinearMap.smul_apply, map_smul, RingHom.id_apply] }
  norm_map' := orderedBidualEmbedding_norm

/-- The bundled canonical map acts by evaluation. -/
@[simp]
theorem canonicalOrderedBidualLinearIsometry_apply_apply
    (point : E) (functional : OrderedStrongDual E) :
    (canonicalOrderedBidualLinearIsometry point).toStrongDual
        functional = functional.toStrongDual point := by
  rfl

/-- The canonical ordered-bidual embedding is positive. -/
theorem canonicalOrderedBidualLinearIsometry_isPositive
    {point : E} (pointNonnegative : 0 ≤ point) :
    0 ≤ canonicalOrderedBidualLinearIsometry point := by
  rw [OrderedStrongDual.zero_le_iff]
  intro functional functionalNonnegative
  rw [canonicalOrderedBidualLinearIsometry_apply_apply]
  exact (OrderedStrongDual.zero_le_iff.mp functionalNonnegative)
    point pointNonnegative

/-- The easy half of lattice-absolute-value preservation: the image of the
source modulus is a common upper bound of the image and its negation. -/
theorem abs_canonicalOrderedBidualLinearIsometry_le
    (point : E) :
    |canonicalOrderedBidualLinearIsometry point| ≤
      canonicalOrderedBidualLinearIsometry |point| := by
  rw [abs]
  apply sup_le
  · intro functional functionalNonnegative
    have functionalPositive :=
      OrderedStrongDual.zero_le_iff.mp functionalNonnegative
    have differenceNonnegative : 0 ≤ |point| - point :=
      sub_nonneg.mpr (le_abs_self point)
    have := functionalPositive (|point| - point)
      differenceNonnegative
    simpa only [canonicalOrderedBidualLinearIsometry_apply_apply,
      map_sub, sub_nonneg] using this
  · intro functional functionalNonnegative
    have functionalPositive :=
      OrderedStrongDual.zero_le_iff.mp functionalNonnegative
    have differenceNonnegative : 0 ≤ |point| - (-point) :=
      sub_nonneg.mpr (neg_le_abs point)
    have := functionalPositive (|point| - (-point))
      differenceNonnegative
    simpa only [OrderedStrongDual.toStrongDual_neg,
      ContinuousLinearMap.neg_apply,
      canonicalOrderedBidualLinearIsometry_apply_apply,
      map_sub, map_neg, sub_nonneg] using this

/-- Hahn--Banach supplies a continuous functional attaining the positive
functional's value on the modulus of a prescribed vector, while remaining
dominated by that positive functional on every modulus. -/
theorem exists_dominated_dual_functional
    (functional : OrderedStrongDual E) (functionalNonnegative : 0 ≤ functional)
    (point : E) :
    ∃ dominated : StrongDual ℝ E,
      dominated point = functional.toStrongDual |point| ∧
        ∀ y : E, |dominated y| ≤ functional.toStrongDual |y| := by
  by_cases pointZero : point = 0
  · subst point
    refine ⟨0, ?_, ?_⟩
    · simp only [abs_zero, map_zero]
    · intro y
      rw [ContinuousLinearMap.zero_apply, abs_zero]
      exact (OrderedStrongDual.zero_le_iff.mp functionalNonnegative)
        |y| (abs_nonneg y)
  · let coordinate : ℝ ∙ point →ₗ[ℝ] ℝ :=
      LinearEquiv.coord ℝ E point pointZero
    let initial : ℝ ∙ point →ₗ[ℝ] ℝ :=
      (functional.toStrongDual |point|) • coordinate
    let partialMap : E →ₗ.[ℝ] ℝ := ⟨ℝ ∙ point, initial⟩
    let majorant : E → ℝ := fun y ↦ functional.toStrongDual |y|
    have functionalPositive :=
      OrderedStrongDual.zero_le_iff.mp functionalNonnegative
    have majorantHomogeneous : ∀ c : ℝ, 0 < c → ∀ y,
        majorant (c • y) = c * majorant y := by
      intro c cPositive y
      dsimp only [majorant]
      rw [latticeAbs_smul_real, abs_of_pos cPositive,
        map_smul, smul_eq_mul]
    have majorantSubadditive : ∀ y z,
        majorant (y + z) ≤ majorant y + majorant z := by
      intro y z
      dsimp only [majorant]
      have differenceNonnegative :
          0 ≤ |y| + |z| - |y + z| :=
        sub_nonneg.mpr (abs_add_le y z)
      have := functionalPositive
        (|y| + |z| - |y + z|) differenceNonnegative
      simpa only [map_sub, map_add, sub_nonneg] using this
    have initialLe : ∀ y : partialMap.domain,
        partialMap y ≤ majorant y := by
      intro y
      let c : ℝ := coordinate y
      have yEq : (y : E) = c • point := by
        exact (LinearEquiv.coord_apply_smul ℝ E point pointZero y).symm
      have baseNonnegative : 0 ≤ functional.toStrongDual |point| :=
        functionalPositive |point| (abs_nonneg point)
      change (functional.toStrongDual |point|) * coordinate y ≤
        functional.toStrongDual |(y : E)|
      rw [yEq, latticeAbs_smul_real, map_smul, smul_eq_mul]
      simpa only [mul_comm] using
        mul_le_mul_of_nonneg_right (le_abs_self c) baseNonnegative
    obtain ⟨extension, extensionEq, extensionLe⟩ :=
      _root_.exists_extension_of_le_sublinear partialMap majorant
        majorantHomogeneous majorantSubadditive initialLe
    have extensionAbsLe (y : E) :
        |extension y| ≤ functional.toStrongDual |y| := by
      apply abs_le.mpr
      constructor
      · have atNeg := extensionLe (-y)
        apply _root_.neg_le.mp
        simpa only [majorant, map_neg, abs_neg] using atNeg
      · exact extensionLe y
    have extensionNormLe (y : E) :
        ‖extension y‖ ≤ ‖functional‖ * ‖y‖ := by
      rw [Real.norm_eq_abs]
      calc
        |extension y| ≤ functional.toStrongDual |y| :=
          extensionAbsLe y
        _ ≤ |functional.toStrongDual (|y|)| := le_abs_self _
        _ = ‖functional.toStrongDual |y|‖ :=
          (Real.norm_eq_abs _).symm
        _ ≤ ‖functional.toStrongDual‖ * ‖|y|‖ :=
          functional.toStrongDual.le_opNorm |y|
        _ = ‖functional‖ * ‖y‖ := by
          rw [OrderedStrongDual.norm_eq, norm_abs_eq_norm]
    let dominated : StrongDual ℝ E :=
      extension.mkContinuous ‖functional‖ extensionNormLe
    refine ⟨dominated, ?_, ?_⟩
    · let pointInSpan : partialMap.domain :=
        ⟨point, Submodule.mem_span_singleton_self point⟩
      have coordinatePoint : coordinate pointInSpan = 1 := by
        dsimp only [coordinate, pointInSpan, partialMap]
        exact LinearEquiv.coord_self ℝ E point pointZero
      calc
        dominated point = extension point := rfl
        _ = partialMap pointInSpan := by
          simpa only [pointInSpan] using extensionEq pointInSpan
        _ = functional.toStrongDual |point| := by
          change (functional.toStrongDual |point|) * coordinate pointInSpan = _
          rw [coordinatePoint, mul_one]
    · intro y
      exact extensionAbsLe y

/-- The dominated Hahn--Banach functional, transported into the ordered-dual
wrapper, has lattice modulus below the original positive functional. -/
theorem exists_ordered_dual_functional_with_abs_le
    (functional : OrderedStrongDual E) (functionalNonnegative : 0 ≤ functional)
    (point : E) :
    ∃ dominated : OrderedStrongDual E,
      dominated.toStrongDual point = functional.toStrongDual |point| ∧
        |dominated| ≤ functional := by
  obtain ⟨dominated, valueAtPoint, dominatedAbsLe⟩ :=
    exists_dominated_dual_functional functional
      functionalNonnegative point
  let orderedDominated : OrderedStrongDual E := ⟨dominated⟩
  refine ⟨orderedDominated, valueAtPoint, ?_⟩
  rw [abs]
  apply sup_le
  · intro y yNonnegative
    calc
      orderedDominated.toStrongDual y ≤
          |orderedDominated.toStrongDual y| := le_abs_self _
      _ ≤ functional.toStrongDual |y| := dominatedAbsLe y
      _ = functional.toStrongDual y := by
        rw [abs_of_nonneg yNonnegative]
  · intro y yNonnegative
    calc
      (-orderedDominated).toStrongDual y =
          -orderedDominated.toStrongDual y :=
        congrArg (fun map : StrongDual ℝ E ↦ map y)
          (OrderedStrongDual.toStrongDual_neg orderedDominated)
      _ ≤ |orderedDominated.toStrongDual y| := neg_le_abs _
      _ ≤ functional.toStrongDual |y| := dominatedAbsLe y
      _ = functional.toStrongDual y := by
        rw [abs_of_nonneg yNonnegative]

/-- The dominated Hahn--Banach functional gives the hard inequality in
lattice-absolute-value preservation by the canonical ordered-bidual map. -/
theorem canonicalOrderedBidualLinearIsometry_abs_le
    (point : E) :
    canonicalOrderedBidualLinearIsometry |point| ≤
      |canonicalOrderedBidualLinearIsometry point| := by
  intro functional functionalNonnegative
  obtain ⟨dominated, valueAtPoint, dominatedAbsLe⟩ :=
    exists_ordered_dual_functional_with_abs_le functional
      functionalNonnegative point
  have dominatedLe : dominated ≤ functional :=
    (le_abs_self dominated).trans dominatedAbsLe
  have negDominatedLe : -dominated ≤ functional :=
    (neg_le_abs dominated).trans dominatedAbsLe
  let left : OrderedStrongDual E :=
    (2 : ℝ)⁻¹ • (functional + dominated)
  let right : OrderedStrongDual E :=
    (2 : ℝ)⁻¹ • (functional - dominated)
  have leftNonnegative : 0 ≤ left := by
    apply smul_nonneg (by positivity)
    exact _root_.neg_le_iff_add_nonneg.mp negDominatedLe
  have rightNonnegative : 0 ≤ right := by
    apply smul_nonneg (by positivity)
    exact sub_nonneg.mpr dominatedLe
  have decomposition : left + right = functional := by
    dsimp only [left, right]
    module
  have candidateValue :
      (canonicalOrderedBidualLinearIsometry point).toStrongDual left +
          (-(canonicalOrderedBidualLinearIsometry point).toStrongDual) right =
        dominated.toStrongDual point := by
    dsimp only [left, right]
    simp only [sub_eq_add_neg, OrderedStrongDual.toStrongDual_smul,
      OrderedStrongDual.toStrongDual_add,
      OrderedStrongDual.toStrongDual_neg,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.neg_apply,
      canonicalOrderedBidualLinearIsometry_apply_apply, smul_eq_mul]
    ring
  rw [canonicalOrderedBidualLinearIsometry_apply_apply,
    OrderedStrongDual.toStrongDual_abs,
    rieszKantorovichSupremum_apply_of_nonnegative _ _
      functionalNonnegative]
  apply le_csSup
    (rieszKantorovichSupremumCandidateValues_bddAbove _ _
      functionalNonnegative)
  exact ⟨left, right, leftNonnegative, rightNonnegative,
    decomposition, valueAtPoint.symm.trans candidateValue.symm⟩

/-- The canonical evaluation map into the copied ordered bidual preserves
lattice absolute value. -/
theorem canonicalOrderedBidualLinearIsometry_map_abs
    (point : E) :
    canonicalOrderedBidualLinearIsometry |point| =
      |canonicalOrderedBidualLinearIsometry point| :=
  le_antisymm
    (canonicalOrderedBidualLinearIsometry_abs_le point)
    (abs_canonicalOrderedBidualLinearIsometry_le point)

/-- For reference, lattice-absolute-value preservation by the canonical
embedding is equivalent to the hard reverse inequality. -/
theorem canonicalOrderedBidualLinearIsometry_map_abs_iff
    (point : E) :
    canonicalOrderedBidualLinearIsometry |point| =
        |canonicalOrderedBidualLinearIsometry point| ↔
      canonicalOrderedBidualLinearIsometry |point| ≤
        |canonicalOrderedBidualLinearIsometry point| := by
  constructor
  · intro equality
    rw [equality]
  · intro reverseInequality
    exact le_antisymm reverseInequality
      (abs_canonicalOrderedBidualLinearIsometry_le point)

/-- The canonical evaluation embedding into the copied ordered bidual,
bundled as a lattice-linear isometry. -/
def canonicalOrderedBidualLatticeLinearIsometry :
    LatticeLinearIsometry E (OrderedBanachBidual E) where
  toLinearIsometry := canonicalOrderedBidualLinearIsometry
  map_latticeAbs' := canonicalOrderedBidualLinearIsometry_map_abs

end CanonicalOrderedBidual

/-- An abstract ordered-bidual realization interface at a fixed carrier.

The ambient assumptions say that `D` is a conditionally complete real Banach
lattice; the proposition asks only for a lattice-linear isometric embedding
of the original Banach lattice.  In the manuscript, `D` is the appropriate
principal-band carrier in a Dedekind-complete bidual.  We deliberately do not
identify `D` with `BanachBidual E`: the pinned Mathlib bidual has the normed
linear structure above but no compatible lattice structure or conditional-
completeness instance.  The copied `OrderedBanachBidual E` below satisfies
this interface concretely. -/
def HasOrderedBidualPrincipalBandRealization
    (E D : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [RealBanachLattice E]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [ConditionallyCompleteLattice D] [RealBanachLattice D] : Prop :=
  Nonempty (LatticeLinearIsometry E D)

/-- A supplied lattice-linear isometry gives the proposition-valued ordered-
bidual realization input. -/
theorem hasOrderedBidualPrincipalBandRealization_of_embedding
    {E D : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [RealBanachLattice E]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [ConditionallyCompleteLattice D] [RealBanachLattice D]
    (embedding : LatticeLinearIsometry E D) :
    HasOrderedBidualPrincipalBandRealization E D :=
  ⟨embedding⟩

/-- The copied Riesz--Kantorovich bidual provides the concrete ordered-bidual
realization required by the carrier-band interface. -/
theorem hasOrderedBidualPrincipalBandRealization_orderedBanachBidual
    {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [RealBanachLattice E] :
    HasOrderedBidualPrincipalBandRealization E (OrderedBanachBidual E) :=
  ⟨canonicalOrderedBidualLatticeLinearIsometry⟩

end

end GurarijBanachLattice
