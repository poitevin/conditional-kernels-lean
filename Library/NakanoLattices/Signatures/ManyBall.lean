import NakanoLattices.MeasureAlgebras.BanachLattice
import NakanoLattices.Signatures.ModularBallBounds
import Nakano.ContinuousLogic.StandardModel
import ContinuousLogic.Syntax.Formula

/-! Chapter 2's ball bounds on the original Boolean-algebra Nakano lattice. -/

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace Nakano.ContinuousLogic

/-- The normalizing factor for radius `2n` is `k₀` times that for radius `n`. -/
theorem modularBound_add_self (L : LanguageParameters) (n : BallRadius) :
    modularBound L (n + n) = (L.k₀ : ℝ≥0) * modularBound L n := by
  have hclog : Nat.clog 2 ((n : ℕ) + (n : ℕ)) = Nat.clog 2 n + 1 := by
    rw [Nat.clog_of_two_le (by decide : 1 < 2) (by have := n.pos; omega)]
    congr 2
    omega
  change (L.k₀ : ℝ≥0) ^ Nat.clog 2 ((n : ℕ) + (n : ℕ)) = _
  rw [hclog, pow_succ, mul_comm]
  rfl

section ModularLatticeStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (L : LanguageParameters) (Θ : E → ℝ≥0∞)
  (hbound : ∀ n (x : ClosedBall E n), (Θ x.1).toReal ≤ modularBound L n)

/-- The normalized modular associated to an extended nonnegative modular on
a normed space with the stated bounds on its balls. -/
def normalizedBallModular (n : BallRadius) (x : ClosedBall E n) :
    _root_.ContinuousLogic.TruthValue :=
  ⟨(Θ x.1).toReal / modularBound L n, div_nonneg ENNReal.toReal_nonneg (by positivity),
    (div_le_one (show (0 : ℝ) < modularBound L n by exact_mod_cast modularBound_pos L n)).mpr
      (hbound n x)⟩

variable [CompleteSpace E] [Lattice E] [IsOrderedAddMonoid E] [IsOrderedModule ℝ E] [HasSolidNorm E]
  (hdiff : ∀ n (x y : ClosedBall E n), |(Θ x.1).toReal - (Θ y.1).toReal| ≤
    ((modularBound L (n + n) : ℝ) / (n : ℕ)) * ‖x.1 - y.1‖)

/-- The many-ball structure built from the lattice operations and modular of
the given space. Its carriers are the actual closed balls. -/
def modularLatticeStructure : _root_.ContinuousLogic.Structure (nakanoSignature L) where
  Carrier := ClosedBall E
  carrierNonempty := fun n => ⟨ballZero (E := E) n⟩
  carrierPseudoMetric := fun _ => inferInstance
  diameter_le := (standardBanachLatticeStructure (E := E)).diameter_le
  functionInterpretation := standardFunctionInterpretation
  predicateInterpretation := by
    intro arity domain symbol
    change (Fin arity → BallRadius) at domain
    cases symbol with
    | norm n => exact fun a => normalizedNormPredicate n (a 0)
    | modular n => exact fun a => normalizedBallModular L Θ hbound n (a 0)
  function_control := by
    intro arity domain codomain symbol a b
    exact (standardBanachLatticeStructure (E := E)).function_control symbol a b
  predicate_control := by
    intro arity domain symbol a b
    change (Fin arity → BallRadius) at domain
    cases symbol with
    | norm n =>
      exact (standardBanachLatticeStructure (E := E)).predicate_control (.norm n) a b
    | modular n =>
      rw [← NNReal.coe_le_coe]
      change |(Θ (a 0).1).toReal / (modularBound L n : ℝ) -
          (Θ (b 0).1).toReal / (modularBound L n : ℝ)| ≤
        ((modularBound L (n + n) / (radiusNNReal n * modularBound L n) : ℝ≥0) : ℝ) *
          (_root_.ContinuousLogic.tupleNNDist (L := nakanoSignature L) (ClosedBall E) a b : ℝ)
      have hcoordinate := _root_.ContinuousLogic.nndist_le_tupleNNDist
        (L := nakanoSignature L) (ClosedBall E) a b 0
      have hdist' : dist (a 0) (b 0) ≤
          (_root_.ContinuousLogic.tupleNNDist (L := nakanoSignature L) (ClosedBall E) a b : ℝ) := by
        exact_mod_cast hcoordinate
      have hdist : ‖(a 0).1 - (b 0).1‖ ≤
          (_root_.ContinuousLogic.tupleNNDist (L := nakanoSignature L) (ClosedBall E) a b : ℝ) := by
        simpa only [Subtype.dist_eq, dist_eq_norm] using hdist'
      have hn : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
      have hMn : 0 < (modularBound L n : ℝ) := by exact_mod_cast modularBound_pos L n
      rw [← sub_div, abs_div, abs_of_pos hMn]
      calc
        |(Θ (a 0).1).toReal - (Θ (b 0).1).toReal| / (modularBound L n : ℝ) ≤
            (((modularBound L (n + n) : ℝ) / (n : ℕ)) * ‖(a 0).1 - (b 0).1‖) /
              (modularBound L n : ℝ) :=
          div_le_div_of_nonneg_right (hdiff n (a 0) (b 0)) hMn.le
        _ ≤ (((modularBound L (n + n) : ℝ) / (n : ℕ)) *
            (_root_.ContinuousLogic.tupleNNDist (L := nakanoSignature L) (ClosedBall E) a b : ℝ)) /
              (modularBound L n : ℝ) := by gcongr
        _ = _ := by
          simp only [NNReal.coe_div, NNReal.coe_mul, radiusNNReal]
          norm_cast
          field_simp
  eq_of_nndist_eq_zero := (standardBanachLatticeStructure (E := E)).eq_of_nndist_eq_zero

end ModularLatticeStructure

/-- The raw metric on `Bₙ` is the norm distance. Its distance atom divides by `2n`. -/
theorem standardNakanoStructure_distance {Ω : Type*} [MeasurableSpace Ω]
    (L : LanguageParameters) (p : Nakano.Analysis.Exponent Ω) (μ : Measure Ω)
    (hL : L.Compatible p) (n : BallRadius) (f g : ClosedBall (p.Space μ) n) :
    (_root_.ContinuousLogic.normalizedDistance (standardNakanoStructure L p μ hL).toPrestructure
      n f g : ℝ) = ‖f.1 - g.1‖ / (2 * (n : ℕ)) := by
  rw [_root_.ContinuousLogic.normalizedDistance_coe, NNReal.coe_div]
  change dist f.1 g.1 / (2 * (n : ℕ)) = _
  rw [dist_eq_norm]

end Nakano.ContinuousLogic

namespace NakanoLattices.BooleanNakanoData

open Nakano.ContinuousLogic

variable {K : CompactNakanoRange} (B : BooleanNakanoData K)

/-- The finite value of the modular on a vector of the original lattice. -/
abbrev realModular (f : B.Space) : ℝ := (B.modular f.1 B.exponent).toReal

theorem realModular_eq_rep (f : B.Space) :
    B.realModular f = B.representedExponent.realModular B.stoneMeasure (B.linearIsometryEquiv f) :=
  congrArg ENNReal.toReal (B.modular_rep f.1)

private theorem exponentRange_subset_Icc : K.values ⊆ Set.Icc 1 K.upper :=
  fun _ h => ⟨K.one_le h, K.isGreatest_upper.2 h⟩

private theorem cut_modular_finite (f : B.Space) :
    booleanNakanoModular B.countableSup B.isLUB_countableSup B.measure f.1 B.exponent < ∞ := by
  rw [B.booleanNakanoModular_eq]
  exact f.2

private theorem cut_modular_le_one (f : B.Space) (hf : ‖f‖ ≤ 1) :
    booleanNakanoModular B.countableSup B.isLUB_countableSup B.measure f.1 B.exponent ≤ 1 := by
  rw [B.booleanNakanoModular_eq]
  exact (B.norm_le_one_iff_modular_le_one f).mp hf

/-- The chosen language parameter bounds doubling of the original modular. -/
theorem modular_deltaTwo (L : LanguageParameters) (hL : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    (f : B.Space) :
    B.modular ((2 : ℝ) • f).1 B.exponent ≤ L.k₀ * B.modular f.1 B.exponent := by
  have h := booleanNakanoModular_deltaTwo B.countableSup B.isLUB_countableSup B.measure
    f.1 B.exponent K.compact.isClosed.measurableSet exponentRange_subset_Icc B.exponent_value_top
  rw [← B.val_smul_eq_boolean, B.booleanNakanoModular_eq, B.booleanNakanoModular_eq] at h
  exact h.trans (mul_le_mul_of_nonneg_right hL (zero_le _))

/-- The real modular is convex on the original vector space. -/
theorem convexOn_realModular : ConvexOn ℝ Set.univ B.realModular := by
  simpa only [realModular, B.booleanNakanoModular_eq] using
    convexOn_booleanNakanoModular_toReal B.measure (fun x : B.Space => x.1) B.exponent
      B.val_smul_eq_boolean B.val_add_eq_boolean B.cut_modular_finite

/-- The original modular is nonnegative and at most `Mₙ` on the ball of radius `n`. -/
theorem realModular_bounds_on_ball (L : LanguageParameters) (hL : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    (n : BallRadius) (f : B.Space) (hf : ‖f‖ ≤ (n : ℕ)) :
    0 ≤ B.realModular f ∧ B.realModular f ≤ modularBound L n := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  have h := booleanNakanoModular_le_modularBound B.measure (fun x : B.Space => x.1)
    B.exponent B.val_smul_eq_boolean K.compact.isClosed.measurableSet exponentRange_subset_Icc
    B.exponent_value_top L hL B.cut_modular_le_one n hf
  simpa only [realModular, B.booleanNakanoModular_eq, ENNReal.coe_toReal] using
    ENNReal.toReal_mono ENNReal.coe_ne_top h

/-- The difference of original modular values on `Bₙ` is bounded by `M₂ₙ/n` times the distance. -/
theorem abs_realModular_sub_le_on_ball (L : LanguageParameters) (hL : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    (n : BallRadius) (f g : B.Space) (hf : ‖f‖ ≤ (n : ℕ)) (hg : ‖g‖ ≤ (n : ℕ)) :
    |B.realModular f - B.realModular g| ≤
      ((modularBound L (n + n) : ℝ) / (n : ℕ)) * ‖f - g‖ := by
  simpa only [realModular, B.booleanNakanoModular_eq] using
    abs_booleanNakanoModular_toReal_sub_le_on_ball B.measure (fun x : B.Space => x.1)
      B.exponent B.val_smul_eq_boolean K.compact.isClosed.measurableSet exponentRange_subset_Icc
      B.exponent_value_top L hL B.cut_modular_le_one B.val_add_eq_boolean n hf hg

/-- The chapter's normalized modular predicate on the original ball. -/
def ballModularPredicate (L : LanguageParameters) (hL : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    (n : BallRadius) (f : ClosedBall B.Space n) : _root_.ContinuousLogic.TruthValue :=
  normalizedBallModular L (fun x : B.Space => B.modular x.1 B.exponent)
    (fun n x => (B.realModular_bounds_on_ball L hL n x.1 x.2).2) n f

theorem ballModularPredicate_val (L : LanguageParameters) (hL : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    (n : BallRadius) (f : ClosedBall B.Space n) :
    (B.ballModularPredicate L hL n f : ℝ) = B.realModular f.1 / modularBound L n :=
  rfl

/-- On the original ball, the normalized predicate has Lipschitz constant `k₀/n`. -/
theorem abs_ballModularPredicate_sub_le (L : LanguageParameters) (hL : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    (n : BallRadius) (f g : ClosedBall B.Space n) :
    |(B.ballModularPredicate L hL n f : ℝ) - B.ballModularPredicate L hL n g| ≤
      ((L.k₀ : ℝ) / (n : ℕ)) * ‖f.1 - g.1‖ := by
  have hM : 0 < (modularBound L n : ℝ) := by exact_mod_cast modularBound_pos L n
  rw [B.ballModularPredicate_val, B.ballModularPredicate_val, ← sub_div, abs_div, abs_of_pos hM]
  apply (div_le_iff₀ hM).2
  have h := B.abs_realModular_sub_le_on_ball L hL n f.1 g.1 f.2 g.2
  rw [show (modularBound L (n + n) : ℝ) = (L.k₀ : ℝ) * modularBound L n by
    exact_mod_cast modularBound_add_self L n] at h
  convert h using 1
  ring

/-- The modular of an original vector, evaluated by its Boolean cuts. -/
abbrev cutModular (x : B.Space) : ℝ≥0∞ :=
  booleanNakanoModular B.countableSup B.isLUB_countableSup B.measure x.1 B.exponent

/-- The cut evaluation agrees with the modular of the bundled vector space. -/
theorem cutModular_eq (x : B.Space) : B.cutModular x = B.modular x.1 B.exponent :=
  B.booleanNakanoModular_eq x.1 B.exponent

theorem cutModular_toReal_le_modularBound (L : LanguageParameters)
    (hL : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀) (n : BallRadius) (x : ClosedBall B.Space n) :
    (B.cutModular x.1).toReal ≤ modularBound L n := by
  simpa only [B.cutModular_eq] using (B.realModular_bounds_on_ball L hL n x.1 x.2).2

theorem abs_cutModular_toReal_sub_le_on_ball (L : LanguageParameters)
    (hL : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀) (n : BallRadius) (x y : ClosedBall B.Space n) :
    |(B.cutModular x.1).toReal - (B.cutModular y.1).toReal| ≤
      ((modularBound L (n + n) : ℝ) / (n : ℕ)) * ‖x.1 - y.1‖ := by
  simpa only [B.cutModular_eq] using B.abs_realModular_sub_le_on_ball L hL n x.1 y.1 x.2 y.2

/-- Interpret the signature directly on the closed balls of the original lattice. -/
def originalBallStructure (L : LanguageParameters) (hL : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀) :
    _root_.ContinuousLogic.Structure (nakanoSignature L) :=
  modularLatticeStructure L B.cutModular (B.cutModular_toReal_le_modularBound L hL)
    (B.abs_cutModular_toReal_sub_le_on_ball L hL)

end NakanoLattices.BooleanNakanoData
