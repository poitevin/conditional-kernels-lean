import GurarijBanachLattice.ModelTheory.ExternalFullnessConsequences

/-!
# Dyadic radial expansion of external unit balls

The canonical double supplied by fullness iterates on successively smaller
norm balls.  This file packages the always-defined contractions by powers of
two, their partial inverse expansions, and compatibility under a change of
dyadic scale.  These are the transition laws needed for the algebraic
balanced hull in the Banach-space reconstruction.
-/

namespace GurarijBanachLattice

noncomputable section

universe u

namespace BoundedUnitBall.ExternalStructure

attribute [local instance] metricSpace completeSpace

/-- Contraction toward zero by one factor of two. -/
def radialContraction (model : ExternalStructure.{u})
    (point : model.Carrier) : model.Carrier :=
  model.midpoint point model.zero

/-- Iterated contraction toward zero by a power of two. -/
def radialContractionPow (model : ExternalStructure.{u})
    (exponent : ℕ) (point : model.Carrier) : model.Carrier :=
  (radialContraction model)^[exponent] point

@[simp]
theorem radialContractionPow_zero (model : ExternalStructure.{u})
    (point : model.Carrier) :
    radialContractionPow model 0 point = point :=
  rfl

@[simp]
theorem radialContractionPow_succ (model : ExternalStructure.{u})
    (exponent : ℕ) (point : model.Carrier) :
    radialContractionPow model exponent.succ point =
      radialContraction model (radialContractionPow model exponent point) := by
  exact Function.iterate_succ_apply' (radialContraction model) exponent point

/-- Iterated contractions compose by adding their exponents. -/
theorem radialContractionPow_add (model : ExternalStructure.{u})
    (first second : ℕ) (point : model.Carrier) :
    radialContractionPow model (first + second) point =
      radialContractionPow model first
        (radialContractionPow model second point) := by
  exact Function.iterate_add_apply (radialContraction model) first second point

/-- A power-of-two contraction scales the norm predicate by the corresponding
power of one half. -/
theorem normPredicate_radialContractionPow
    {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (exponent : ℕ) (point : model.Carrier) :
    (model.normPredicate (radialContractionPow model exponent point) : ℝ) =
      (1 / 2 : ℝ) ^ exponent * (model.normPredicate point : ℝ) := by
  induction exponent with
  | zero => simp only [radialContractionPow_zero, pow_zero, one_mul]
  | succ exponent induction =>
      rw [radialContractionPow_succ]
      unfold radialContraction
      rw [normPredicate_midpoint_zero_of_isModel_rationalRealBanachLatticeAxiomTheory
          modelTheory,
        induction, pow_succ]
      ring

/-- A power-of-two contraction scales all distances by the corresponding
power of one half. -/
theorem dist_radialContractionPow
    {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (exponent : ℕ) (first second : model.Carrier) :
    dist (radialContractionPow model exponent first)
        (radialContractionPow model exponent second) =
      (1 / 2 : ℝ) ^ exponent * dist first second := by
  induction exponent with
  | zero => simp only [radialContractionPow_zero, pow_zero, one_mul]
  | succ exponent induction =>
      rw [radialContractionPow_succ, radialContractionPow_succ]
      unfold radialContraction
      rw [dist_midpoint_same_right_of_isModel_rationalRealBanachLatticeAxiomTheory
          modelTheory,
        induction, pow_succ]
      ring

/-- Every power-of-two radial contraction is injective. -/
theorem radialContractionPow_injective
    {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (exponent : ℕ) :
    Function.Injective (radialContractionPow model exponent) := by
  intro first second equality
  apply dist_eq_zero.mp
  have scaledDistance := dist_radialContractionPow modelTheory exponent first second
  rw [equality, dist_self] at scaledDistance
  have scalePositive : 0 < (1 / 2 : ℝ) ^ exponent := by positivity
  nlinarith [show 0 ≤ dist first second from dist_nonneg]

/-- Canonically expand a point by `2^exponent`, provided the expanded point
will still have norm at most one.  The recursive step doubles once and then
expands at the remaining exponent. -/
def radialExpansionPow
    {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory) :
    (exponent : ℕ) → (point : model.Carrier) →
      (model.normPredicate point : ℝ) ≤ (1 / 2 : ℝ) ^ exponent →
      model.Carrier
  | 0, point, _ => point
  | exponent + 1, point, pointSmall =>
      have pointHalf : (model.normPredicate point : ℝ) ≤ 1 / 2 := by
        calc
          (model.normPredicate point : ℝ) ≤ (1 / 2 : ℝ) ^ (exponent + 1) :=
            pointSmall
          _ ≤ 1 / 2 := by
            rw [pow_succ]
            have powerLeOne : (1 / 2 : ℝ) ^ exponent ≤ 1 := by
              exact pow_le_one₀ (by norm_num) (by norm_num)
            nlinarith [show 0 ≤ (1 / 2 : ℝ) ^ exponent from by positivity]
      have doubledSmall :
          (model.normPredicate
              (radialDouble modelTheory point pointHalf) : ℝ) ≤
            (1 / 2 : ℝ) ^ exponent := by
        rw [normPredicate_radialDouble]
        rw [pow_succ] at pointSmall
        nlinarith
      radialExpansionPow modelTheory exponent
        (radialDouble modelTheory point pointHalf) doubledSmall

/-- Contracting a canonical power-of-two expansion by the same exponent
recovers the original point. -/
@[simp]
theorem radialContractionPow_radialExpansionPow
    {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (exponent : ℕ) (point : model.Carrier)
    (pointSmall :
      (model.normPredicate point : ℝ) ≤ (1 / 2 : ℝ) ^ exponent) :
    radialContractionPow model exponent
        (radialExpansionPow modelTheory exponent point pointSmall) =
      point := by
  induction exponent generalizing point with
  | zero => rfl
  | succ exponent induction =>
      rw [radialContractionPow_succ]
      simp only [radialExpansionPow]
      rw [induction]
      exact midpoint_radialDouble_zero modelTheory point _

/-- Canonical power-of-two expansion multiplies the norm predicate by the
corresponding power of two. -/
theorem normPredicate_radialExpansionPow
    {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (exponent : ℕ) (point : model.Carrier)
    (pointSmall :
      (model.normPredicate point : ℝ) ≤ (1 / 2 : ℝ) ^ exponent) :
    (model.normPredicate
        (radialExpansionPow modelTheory exponent point pointSmall) : ℝ) =
      (2 : ℝ) ^ exponent * (model.normPredicate point : ℝ) := by
  induction exponent generalizing point with
  | zero => simp only [radialExpansionPow, pow_zero, one_mul]
  | succ exponent induction =>
      simp only [radialExpansionPow]
      rw [induction, normPredicate_radialDouble, pow_succ]
      ring

/-- Canonical power-of-two expansion multiplies pairwise distances by the
corresponding power of two. -/
theorem dist_radialExpansionPow
    {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (exponent : ℕ) (first second : model.Carrier)
    (firstSmall :
      (model.normPredicate first : ℝ) ≤ (1 / 2 : ℝ) ^ exponent)
    (secondSmall :
      (model.normPredicate second : ℝ) ≤ (1 / 2 : ℝ) ^ exponent) :
    dist (radialExpansionPow modelTheory exponent first firstSmall)
        (radialExpansionPow modelTheory exponent second secondSmall) =
      (2 : ℝ) ^ exponent * dist first second := by
  induction exponent generalizing first second with
  | zero => simp only [radialExpansionPow, pow_zero, one_mul]
  | succ exponent induction =>
      simp only [radialExpansionPow]
      rw [induction, dist_radialDouble, pow_succ]
      ring

/-- Contracting any carrier point by `2^exponent` puts it in the natural
domain of the inverse expansion. -/
theorem normPredicate_radialContractionPow_le_pow
    {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (exponent : ℕ) (point : model.Carrier) :
    (model.normPredicate (radialContractionPow model exponent point) : ℝ) ≤
      (1 / 2 : ℝ) ^ exponent := by
  rw [normPredicate_radialContractionPow modelTheory]
  exact mul_le_of_le_one_right (by positivity) (model.normPredicate point).2.2

/-- Canonical expansion is also a left inverse to contraction on the whole
carrier. -/
@[simp]
theorem radialExpansionPow_radialContractionPow
    {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (exponent : ℕ) (point : model.Carrier) :
    radialExpansionPow modelTheory exponent
        (radialContractionPow model exponent point)
        (normPredicate_radialContractionPow_le_pow modelTheory exponent
          point) =
      point := by
  apply radialContractionPow_injective modelTheory exponent
  rw [radialContractionPow_radialExpansionPow]

/-- After contracting by an additional scale, a point small enough for an
`exponent`-fold expansion is small enough for the combined expansion. -/
theorem normPredicate_radialContractionPow_le_pow_add
    {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (exponent shift : ℕ) (point : model.Carrier)
    (pointSmall :
      (model.normPredicate point : ℝ) ≤ (1 / 2 : ℝ) ^ exponent) :
    (model.normPredicate (radialContractionPow model shift point) : ℝ) ≤
      (1 / 2 : ℝ) ^ (exponent + shift) := by
  rw [normPredicate_radialContractionPow modelTheory]
  calc
    (1 / 2 : ℝ) ^ shift * (model.normPredicate point : ℝ) ≤
        (1 / 2 : ℝ) ^ shift * (1 / 2 : ℝ) ^ exponent :=
      mul_le_mul_of_nonneg_left pointSmall (by positivity)
    _ = (1 / 2 : ℝ) ^ (exponent + shift) := by
      rw [pow_add]
      ring

/-- Expansion is compatible with changing the dyadic scale: first contract
by `2^shift` and then expand by `2^(exponent+shift)` gives the same point as
the original `2^exponent` expansion. -/
theorem radialExpansionPow_scale_compatibility
    {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (exponent shift : ℕ) (point : model.Carrier)
    (pointSmall :
      (model.normPredicate point : ℝ) ≤ (1 / 2 : ℝ) ^ exponent) :
    radialExpansionPow modelTheory (exponent + shift)
        (radialContractionPow model shift point)
        (normPredicate_radialContractionPow_le_pow_add modelTheory exponent
          shift point pointSmall) =
      radialExpansionPow modelTheory exponent point pointSmall := by
  apply radialContractionPow_injective modelTheory (exponent + shift)
  rw [radialContractionPow_radialExpansionPow]
  rw [← Nat.add_comm, radialContractionPow_add,
    radialContractionPow_radialExpansionPow]

/-- The closed subball on which expansion by `2^exponent` remains inside the
bounded carrier. -/
def RadialSmallBall (model : ExternalStructure.{u}) (exponent : ℕ) :=
  {point : model.Carrier |
    (model.normPredicate point : ℝ) ≤ (1 / 2 : ℝ) ^ exponent}

/-- Contraction by a power of two is an equivalence from the whole carrier
onto the corresponding closed small ball, with inverse supplied by fullness. -/
def radialContractionPowEquiv
    {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (exponent : ℕ) :
    model.Carrier ≃ RadialSmallBall model exponent where
  toFun point :=
    ⟨radialContractionPow model exponent point,
      normPredicate_radialContractionPow_le_pow modelTheory exponent point⟩
  invFun point :=
    radialExpansionPow modelTheory exponent point.1 point.2
  left_inv point :=
    radialExpansionPow_radialContractionPow modelTheory exponent point
  right_inv point := by
    apply Subtype.ext
    exact radialContractionPow_radialExpansionPow modelTheory exponent
      point.1 point.2

/-- The forward small-ball equivalence has the exact contraction factor. -/
theorem dist_radialContractionPowEquiv
    {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (exponent : ℕ) (first second : model.Carrier) :
    dist (radialContractionPowEquiv modelTheory exponent first)
        (radialContractionPowEquiv modelTheory exponent second) =
      (1 / 2 : ℝ) ^ exponent * dist first second :=
  dist_radialContractionPow modelTheory exponent first second

/-- The inverse small-ball equivalence has the exact expansion factor. -/
theorem dist_radialContractionPowEquiv_symm
    {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (exponent : ℕ) (first second : RadialSmallBall model exponent) :
    dist ((radialContractionPowEquiv modelTheory exponent).symm first)
        ((radialContractionPowEquiv modelTheory exponent).symm second) =
      (2 : ℝ) ^ exponent * dist first second :=
  dist_radialExpansionPow modelTheory exponent first.1 second.1 first.2 second.2

end BoundedUnitBall.ExternalStructure

end

end GurarijBanachLattice
