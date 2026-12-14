import ContinuousLogic.Morphisms
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Data.Nat.Log
import Mathlib.Data.PNat.Basic

/-!
# The literal many-ball Banach-lattice language

This module supplies the application-side representation required by
`axioms/axioms.tex`.  The manuscript's real-valued predicates are normalized
to the kernel's truth-value interval: on `B_n`, norm is divided by `n` and a
future modular predicate is divided by `M_n`.

The Banach-lattice reduct is interpreted below.  The modular expansion is
developed by later application modules.  The recursive Banach-lattice theory
begins in `BanachLatticeTheory.lean`; its full converse reconstruction theorem
remains a separate proof boundary.
-/

namespace Nakano.ContinuousLogic

open scoped NNReal

noncomputable section

/-- Positive-integer ball radii, matching the sorts `B_n` in `axioms`. -/
abbrev BallRadius := ℕ+

/-- The radius as a nonnegative real. -/
def radiusNNReal (n : BallRadius) : ℝ≥0 := ((n : ℕ) : ℝ≥0)

theorem radiusNNReal_pos (n : BallRadius) : 0 < radiusNNReal n := by
  simp [radiusNNReal, n.pos]

/-- The diameter bound of `B_n` for the unscaled norm metric. -/
def ballMetricBound (n : BallRadius) : ℝ≥0 := 2 * radiusNNReal n

theorem ballMetricBound_pos (n : BallRadius) : 0 < ballMetricBound n := by
  exact mul_pos (by norm_num) (radiusNNReal_pos n)

/-- Parameters for the language `L_{k₀}`.  The manuscript assumes the
stronger bound `k₀ ≥ 2^s`; only `2 ≤ k₀` is intrinsic to the language. -/
structure LanguageParameters where
  k₀ : ℕ
  two_le_k₀ : 2 ≤ k₀

/-- `M_n = k₀ ^ ceil(log₂ n)`, expressed using `Nat.clog`. -/
def modularBound (parameters : LanguageParameters) (n : BallRadius) : ℝ≥0 :=
  (parameters.k₀ : ℝ≥0) ^ Nat.clog 2 n

theorem modularBound_pos (parameters : LanguageParameters) (n : BallRadius) :
    0 < modularBound parameters n := by
  apply pow_pos
  exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) parameters.two_le_k₀)

/-- Function symbols of the literal positive-integer many-ball language. -/
inductive BanachLatticeFunction :
    {arity : ℕ} → (Fin arity → BallRadius) → BallRadius → Type
  | zero (n : BallRadius) :
      BanachLatticeFunction (fun i : Fin 0 ↦ Fin.elim0 i) n
  | inclusion {n m : BallRadius} (h : n ≤ m) :
      BanachLatticeFunction (fun _ : Fin 1 ↦ n) m
  | smul (q : ℚ) (n m : BallRadius)
      (h : q.nnabs * ((n : ℕ) : ℚ≥0) ≤ ((m : ℕ) : ℚ≥0)) :
      BanachLatticeFunction (fun _ : Fin 1 ↦ n) m
  | add (n : BallRadius) :
      BanachLatticeFunction ![n, n] (n + n)
  | inf (n : BallRadius) :
      BanachLatticeFunction ![n, n] (n + n)
  | sup (n : BallRadius) :
      BanachLatticeFunction ![n, n] (n + n)
  | abs (n : BallRadius) :
      BanachLatticeFunction (fun _ : Fin 1 ↦ n) n

/-- The norm predicate of the Banach-lattice reduct. -/
inductive BanachLatticePredicate :
    {arity : ℕ} → (Fin arity → BallRadius) → Type
  | norm (n : BallRadius) :
      BanachLatticePredicate (fun _ : Fin 1 ↦ n)

/-- Predicates of the expanded language `L_{k₀}`. -/
inductive NakanoPredicate :
    {arity : ℕ} → (Fin arity → BallRadius) → Type
  | norm (n : BallRadius) :
      NakanoPredicate (fun _ : Fin 1 ↦ n)
  | modular (n : BallRadius) :
      NakanoPredicate (fun _ : Fin 1 ↦ n)

/-- The normalized norm predicate has Lipschitz constant `1/n`. -/
def normPredicateControl (n : BallRadius) : _root_.ContinuousLogic.DistanceControl :=
  _root_.ContinuousLogic.DistanceControl.lipschitz (1 / radiusNNReal n)

/-- After normalizing the modular by `M_n`, the manuscript's raw bound
`M_{2n}/n` becomes `M_{2n}/(n M_n)`. -/
def modularPredicateControl (parameters : LanguageParameters) (n : BallRadius) :
    _root_.ContinuousLogic.DistanceControl :=
  _root_.ContinuousLogic.DistanceControl.lipschitz
    (modularBound parameters (n + n) /
      (radiusNNReal n * modularBound parameters n))

/-- The literal Banach-lattice reduct, with the raw norm divided by the ball
radius so that it lands in the kernel's truth-value interval. -/
def banachLatticeSignature : _root_.ContinuousLogic.Signature where
  SortType := BallRadius
  Function := BanachLatticeFunction
  Predicate := BanachLatticePredicate
  metricBound := ballMetricBound
  metricBound_pos := ballMetricBound_pos
  functionModulus := fun symbol ↦ by
    cases symbol with
    | zero => exact _root_.ContinuousLogic.DistanceControl.zero
    | inclusion => exact _root_.ContinuousLogic.DistanceControl.id
    | smul q => exact _root_.ContinuousLogic.DistanceControl.lipschitz (q.nnabs : ℝ≥0)
    | add => exact _root_.ContinuousLogic.DistanceControl.lipschitz 2
    | inf => exact _root_.ContinuousLogic.DistanceControl.lipschitz 2
    | sup => exact _root_.ContinuousLogic.DistanceControl.lipschitz 2
    | abs => exact _root_.ContinuousLogic.DistanceControl.id
  predicateModulus := fun symbol ↦ by
    cases symbol with
    | norm n => exact normPredicateControl n
  functionModulus_continuous := fun symbol ↦ by
    cases symbol with
    | zero => exact _root_.ContinuousLogic.DistanceControl.continuous_zero
    | inclusion => exact _root_.ContinuousLogic.DistanceControl.continuous_id
    | smul q => exact _root_.ContinuousLogic.DistanceControl.continuous_lipschitz (q.nnabs : ℝ≥0)
    | add => exact _root_.ContinuousLogic.DistanceControl.continuous_lipschitz 2
    | inf => exact _root_.ContinuousLogic.DistanceControl.continuous_lipschitz 2
    | sup => exact _root_.ContinuousLogic.DistanceControl.continuous_lipschitz 2
    | abs => exact _root_.ContinuousLogic.DistanceControl.continuous_id
  predicateModulus_continuous := fun symbol ↦ by
    cases symbol with
    | norm n => exact _root_.ContinuousLogic.DistanceControl.continuous_lipschitz _

/-- The full `L_{k₀}` signature.  Its predicate values are the normalized
quantities `‖x‖/n` and `Θ(x)/M_n`. -/
def nakanoSignature (parameters : LanguageParameters) :
    _root_.ContinuousLogic.Signature where
  SortType := BallRadius
  Function := BanachLatticeFunction
  Predicate := NakanoPredicate
  metricBound := ballMetricBound
  metricBound_pos := ballMetricBound_pos
  functionModulus := banachLatticeSignature.functionModulus
  predicateModulus := fun symbol ↦ by
    cases symbol with
    | norm n => exact normPredicateControl n
    | modular n => exact modularPredicateControl parameters n
  functionModulus_continuous := banachLatticeSignature.functionModulus_continuous
  predicateModulus_continuous := fun symbol ↦ by
    cases symbol with
    | norm n => exact _root_.ContinuousLogic.DistanceControl.continuous_lipschitz _
    | modular n => exact _root_.ContinuousLogic.DistanceControl.continuous_lipschitz _

/-- The closed ball of positive integral radius `n`. -/
abbrev ClosedBall (E : Type*) [Norm E] (n : BallRadius) :=
  {x : E // ‖x‖ ≤ (n : ℕ)}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def ballZero (n : BallRadius) : ClosedBall E n :=
  ⟨0, by simp⟩

omit [NormedSpace ℝ E] in
@[simp]
theorem ballZero_val (n : BallRadius) : (ballZero (E := E) n : E) = 0 :=
  rfl

def ballInclusion {n m : BallRadius} (h : n ≤ m) :
    ClosedBall E n → ClosedBall E m :=
  fun x ↦ ⟨x, x.2.trans (by exact_mod_cast h)⟩

omit [NormedSpace ℝ E] in
@[simp]
theorem ballInclusion_val {n m : BallRadius} (h : n ≤ m)
    (x : ClosedBall E n) : (ballInclusion h x : E) = x :=
  rfl

def ballSmul (q : ℚ) (n m : BallRadius)
    (h : q.nnabs * ((n : ℕ) : ℚ≥0) ≤ ((m : ℕ) : ℚ≥0)) :
    ClosedBall E n → ClosedBall E m :=
  fun x ↦ ⟨(q : ℝ) • x.1, by
    rw [norm_smul, Real.norm_eq_abs]
    have hq : |(q : ℝ)| = ((q.nnabs : ℚ≥0) : ℝ) := by norm_cast
    rw [hq]
    calc
      ((q.nnabs : ℚ≥0) : ℝ) * ‖x.1‖ ≤
          ((q.nnabs : ℚ≥0) : ℝ) * (n : ℕ) :=
        mul_le_mul_of_nonneg_left x.2 (by positivity)
      _ ≤ (m : ℕ) := by exact_mod_cast h⟩

@[simp]
theorem ballSmul_val (q : ℚ) (n m : BallRadius)
    (h : q.nnabs * ((n : ℕ) : ℚ≥0) ≤ ((m : ℕ) : ℚ≥0))
    (x : ClosedBall E n) : (ballSmul q n m h x : E) = (q : ℝ) • x :=
  rfl

def ballAdd (n : BallRadius)
    (a : _root_.ContinuousLogic.Assignment (ClosedBall E)
      (![n, n] : _root_.ContinuousLogic.Context banachLatticeSignature 2)) :
    ClosedBall E (n + n) :=
  ⟨a 0 + a 1, by
    calc
      ‖(a 0 : E) + (a 1 : E)‖ ≤ ‖(a 0 : E)‖ + ‖(a 1 : E)‖ := norm_add_le _ _
      _ ≤ (n : ℕ) + (n : ℕ) := add_le_add (a 0).2 (a 1).2
      _ = ((n + n : BallRadius) : ℕ) := by norm_cast⟩

omit [NormedSpace ℝ E] in
@[simp]
theorem ballAdd_val (n : BallRadius)
    (a : _root_.ContinuousLogic.Assignment (ClosedBall E)
      (![n, n] : _root_.ContinuousLogic.Context banachLatticeSignature 2)) :
    (ballAdd n a : E) = (a 0 : E) + (a 1 : E) :=
  rfl

section Lattice

variable [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]

def ballInf (n : BallRadius)
    (a : _root_.ContinuousLogic.Assignment (ClosedBall E)
      (![n, n] : _root_.ContinuousLogic.Context banachLatticeSignature 2)) :
    ClosedBall E (n + n) :=
  ⟨(a 0 : E) ⊓ (a 1 : E), by
    calc
      ‖(a 0 : E) ⊓ (a 1 : E)‖ ≤ ‖(a 0 : E)‖ + ‖(a 1 : E)‖ :=
        norm_inf_le_add _ _
      _ ≤ (n : ℕ) + (n : ℕ) := add_le_add (a 0).2 (a 1).2
      _ = ((n + n : BallRadius) : ℕ) := by norm_cast⟩

omit [NormedSpace ℝ E] in
@[simp]
theorem ballInf_val (n : BallRadius)
    (a : _root_.ContinuousLogic.Assignment (ClosedBall E)
      (![n, n] : _root_.ContinuousLogic.Context banachLatticeSignature 2)) :
    (ballInf n a : E) = (a 0 : E) ⊓ (a 1 : E) :=
  rfl

def ballSup (n : BallRadius)
    (a : _root_.ContinuousLogic.Assignment (ClosedBall E)
      (![n, n] : _root_.ContinuousLogic.Context banachLatticeSignature 2)) :
    ClosedBall E (n + n) :=
  ⟨(a 0 : E) ⊔ (a 1 : E), by
    calc
      ‖(a 0 : E) ⊔ (a 1 : E)‖ ≤ ‖(a 0 : E)‖ + ‖(a 1 : E)‖ :=
        norm_sup_le_add _ _
      _ ≤ (n : ℕ) + (n : ℕ) := add_le_add (a 0).2 (a 1).2
      _ = ((n + n : BallRadius) : ℕ) := by norm_cast⟩

omit [NormedSpace ℝ E] in
@[simp]
theorem ballSup_val (n : BallRadius)
    (a : _root_.ContinuousLogic.Assignment (ClosedBall E)
      (![n, n] : _root_.ContinuousLogic.Context banachLatticeSignature 2)) :
    (ballSup n a : E) = (a 0 : E) ⊔ (a 1 : E) :=
  rfl

def ballAbs (n : BallRadius) : ClosedBall E n → ClosedBall E n :=
  fun x ↦ ⟨|x.1|, by simpa [norm_abs_eq_norm] using x.2⟩

omit [NormedSpace ℝ E] in
@[simp]
theorem ballAbs_val (n : BallRadius) (x : ClosedBall E n) :
    (ballAbs n x : E) = |(x : E)| :=
  rfl

end Lattice

/-- The normalized norm on `B_n`. -/
def normalizedNormPredicate (n : BallRadius) (x : ClosedBall E n) :
    _root_.ContinuousLogic.TruthValue :=
  ⟨‖x.1‖ / (n : ℕ), by
    constructor
    · positivity
    · have hn : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
      exact (div_le_one hn).2 x.2⟩

omit [NormedSpace ℝ E] in
@[simp]
theorem normalizedNormPredicate_val (n : BallRadius) (x : ClosedBall E n) :
    (normalizedNormPredicate n x : ℝ) = ‖(x : E)‖ / (n : ℕ) :=
  rfl

/-- Canonical interpretation of every many-ball function symbol.  This uses
the dependent recursor explicitly so the radius-bound proof carried by a
scalar symbol remains available to the closure proof. -/
def standardFunctionInterpretation
    [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
    {arity : ℕ} {domain : Fin arity → BallRadius} {codomain : BallRadius}
    (symbol : BanachLatticeFunction domain codomain) :
    _root_.ContinuousLogic.Assignment (L := banachLatticeSignature)
      (ClosedBall E) domain →
      ClosedBall E codomain :=
  BanachLatticeFunction.rec
    (motive := fun {_} domain codomain _ ↦
      _root_.ContinuousLogic.Assignment (L := banachLatticeSignature)
        (ClosedBall E) domain →
        ClosedBall E codomain)
    (fun n _ ↦ ballZero n)
    (fun h a ↦ ballInclusion h (a 0))
    (fun q n m h a ↦ ballSmul q n m h (a 0))
    (fun n ↦ ballAdd n)
    (fun n ↦ ballInf n)
    (fun n ↦ ballSup n)
    (fun n a ↦ ballAbs n (a 0))
    symbol

/-- A complete real normed vector lattice gives the intended literal
many-ball structure for the Banach-lattice reduct. -/
noncomputable def standardBanachLatticeStructure
    [CompleteSpace E] [Lattice E] [IsOrderedAddMonoid E]
    [IsOrderedModule ℝ E] [HasSolidNorm E] :
    _root_.ContinuousLogic.Structure banachLatticeSignature where
  Carrier := ClosedBall E
  carrierNonempty := fun n ↦ ⟨ballZero (E := E) n⟩
  carrierPseudoMetric := fun _ ↦ inferInstance
  diameter_le := by
    intro n x y
    change BallRadius at n
    rw [← NNReal.coe_le_coe]
    change dist (x : E) (y : E) ≤ 2 * (n : ℕ)
    rw [dist_eq_norm]
    calc
      ‖(x : E) - (y : E)‖ ≤ ‖(x : E)‖ + ‖(y : E)‖ := norm_sub_le _ _
      _ ≤ (n : ℕ) + (n : ℕ) := add_le_add x.2 y.2
      _ = 2 * (n : ℕ) := by ring
  functionInterpretation := standardFunctionInterpretation
  predicateInterpretation := by
    intro arity domain symbol
    change (Fin arity → BallRadius) at domain
    cases symbol with
    | norm n => exact fun a ↦ normalizedNormPredicate n (a 0)
  function_control := by
    intro arity domain codomain symbol a b
    change (Fin arity → BallRadius) at domain
    change BallRadius at codomain
    cases symbol with
    | zero =>
        change nndist (ballZero (E := E) codomain)
          (ballZero (E := E) codomain) ≤ 0
        simp
    | inclusion h =>
        simpa [banachLatticeSignature, ballInclusion,
          _root_.ContinuousLogic.DistanceControl.id] using
          (_root_.ContinuousLogic.nndist_le_tupleNNDist
            (L := banachLatticeSignature) (ClosedBall E) a b 0)
    | smul q n =>
        rw [← NNReal.coe_le_coe]
        change dist ((q : ℝ) • ((a 0 : ClosedBall E n) : E))
            ((q : ℝ) • ((b 0 : ClosedBall E n) : E)) ≤
          ((q.nnabs : ℚ≥0) : ℝ) *
            (_root_.ContinuousLogic.tupleNNDist
              (L := banachLatticeSignature) (ClosedBall E) a b : ℝ)
        rw [dist_smul₀, Real.norm_eq_abs]
        have hq : |(q : ℝ)| = ((q.nnabs : ℚ≥0) : ℝ) := by norm_cast
        rw [hq]
        gcongr
        exact_mod_cast _root_.ContinuousLogic.nndist_le_tupleNNDist
          (L := banachLatticeSignature) (ClosedBall E) a b 0
    | add n =>
        rw [← NNReal.coe_le_coe]
        change dist (((a 0 : ClosedBall E n) : E) + ((a 1 : ClosedBall E n) : E))
            (((b 0 : ClosedBall E n) : E) + ((b 1 : ClosedBall E n) : E)) ≤
          2 * (_root_.ContinuousLogic.tupleNNDist
            (L := banachLatticeSignature) (ClosedBall E) a b : ℝ)
        calc
          _ ≤ dist (a 0) (b 0) + dist (a 1) (b 1) := dist_add_add_le _ _ _ _
          _ ≤ (_root_.ContinuousLogic.tupleNNDist
                (L := banachLatticeSignature) (ClosedBall E) a b : ℝ) +
              (_root_.ContinuousLogic.tupleNNDist
                (L := banachLatticeSignature) (ClosedBall E) a b : ℝ) := by
            have h₀ := _root_.ContinuousLogic.nndist_le_tupleNNDist
              (L := banachLatticeSignature) (ClosedBall E) a b 0
            have h₁ := _root_.ContinuousLogic.nndist_le_tupleNNDist
              (L := banachLatticeSignature) (ClosedBall E) a b 1
            exact_mod_cast add_le_add h₀ h₁
          _ = _ := by ring
    | inf n =>
        rw [← NNReal.coe_le_coe]
        change dist (((a 0 : ClosedBall E n) : E) ⊓ ((a 1 : ClosedBall E n) : E))
            (((b 0 : ClosedBall E n) : E) ⊓ ((b 1 : ClosedBall E n) : E)) ≤
          2 * (_root_.ContinuousLogic.tupleNNDist
            (L := banachLatticeSignature) (ClosedBall E) a b : ℝ)
        calc
          _ ≤ dist ((a 0 : ClosedBall E n) : E) ((b 0 : ClosedBall E n) : E) +
              dist ((a 1 : ClosedBall E n) : E) ((b 1 : ClosedBall E n) : E) := by
            simpa only [dist_eq_norm] using
              norm_inf_sub_inf_le_add_norm (a 0 : E) (a 1 : E) (b 0 : E) (b 1 : E)
          _ ≤ (_root_.ContinuousLogic.tupleNNDist
                (L := banachLatticeSignature) (ClosedBall E) a b : ℝ) +
              (_root_.ContinuousLogic.tupleNNDist
                (L := banachLatticeSignature) (ClosedBall E) a b : ℝ) := by
            have h₀ := _root_.ContinuousLogic.nndist_le_tupleNNDist
              (L := banachLatticeSignature) (ClosedBall E) a b 0
            have h₁ := _root_.ContinuousLogic.nndist_le_tupleNNDist
              (L := banachLatticeSignature) (ClosedBall E) a b 1
            exact_mod_cast add_le_add h₀ h₁
          _ = _ := by ring
    | sup n =>
        rw [← NNReal.coe_le_coe]
        change dist (((a 0 : ClosedBall E n) : E) ⊔ ((a 1 : ClosedBall E n) : E))
            (((b 0 : ClosedBall E n) : E) ⊔ ((b 1 : ClosedBall E n) : E)) ≤
          2 * (_root_.ContinuousLogic.tupleNNDist
            (L := banachLatticeSignature) (ClosedBall E) a b : ℝ)
        calc
          _ ≤ dist ((a 0 : ClosedBall E n) : E) ((b 0 : ClosedBall E n) : E) +
              dist ((a 1 : ClosedBall E n) : E) ((b 1 : ClosedBall E n) : E) := by
            simpa only [dist_eq_norm] using
              norm_sup_sub_sup_le_add_norm (a 0 : E) (a 1 : E) (b 0 : E) (b 1 : E)
          _ ≤ (_root_.ContinuousLogic.tupleNNDist
                (L := banachLatticeSignature) (ClosedBall E) a b : ℝ) +
              (_root_.ContinuousLogic.tupleNNDist
                (L := banachLatticeSignature) (ClosedBall E) a b : ℝ) := by
            have h₀ := _root_.ContinuousLogic.nndist_le_tupleNNDist
              (L := banachLatticeSignature) (ClosedBall E) a b 0
            have h₁ := _root_.ContinuousLogic.nndist_le_tupleNNDist
              (L := banachLatticeSignature) (ClosedBall E) a b 1
            exact_mod_cast add_le_add h₀ h₁
          _ = _ := by ring
    | abs =>
        rw [← NNReal.coe_le_coe]
        change dist |((a 0 : ClosedBall E codomain) : E)|
            |((b 0 : ClosedBall E codomain) : E)| ≤
          (_root_.ContinuousLogic.tupleNNDist
            (L := banachLatticeSignature) (ClosedBall E) a b : ℝ)
        rw [dist_eq_norm]
        apply (norm_abs_sub_abs (a 0 : E) (b 0 : E)).trans
        have hcoordinate := _root_.ContinuousLogic.nndist_le_tupleNNDist
          (L := banachLatticeSignature) (ClosedBall E) a b 0
        have hcoordinateReal : dist (a 0) (b 0) ≤
            (_root_.ContinuousLogic.tupleNNDist
              (L := banachLatticeSignature) (ClosedBall E) a b : ℝ) := by
          exact_mod_cast hcoordinate
        simpa only [Subtype.dist_eq, dist_eq_norm] using hcoordinateReal
  predicate_control := by
    intro arity domain symbol a b
    change (Fin arity → BallRadius) at domain
    cases symbol with
    | norm n =>
        rw [← NNReal.coe_le_coe]
        change |‖(a 0 : ClosedBall E n).1‖ / ((n : ℕ) : ℝ) -
            ‖(b 0 : ClosedBall E n).1‖ / ((n : ℕ) : ℝ)| ≤
          (1 / ((n : ℕ) : ℝ)) *
            (_root_.ContinuousLogic.tupleNNDist
              (L := banachLatticeSignature) (ClosedBall E) a b : ℝ)
        have hn : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
        have habsn : |((n : ℕ) : ℝ)| = ((n : ℕ) : ℝ) := abs_of_pos hn
        rw [← sub_div, abs_div, habsn]
        calc
          |‖(a 0 : ClosedBall E n).1‖ - ‖(b 0 : ClosedBall E n).1‖| /
              ((n : ℕ) : ℝ) ≤
              ‖(a 0 : ClosedBall E n).1 - (b 0 : ClosedBall E n).1‖ /
                ((n : ℕ) : ℝ) := by
            gcongr
            exact abs_norm_sub_norm_le _ _
          _ ≤ (_root_.ContinuousLogic.tupleNNDist
                (L := banachLatticeSignature) (ClosedBall E) a b : ℝ) /
              ((n : ℕ) : ℝ) := by
            gcongr
            have hcoordinate := _root_.ContinuousLogic.nndist_le_tupleNNDist
              (L := banachLatticeSignature) (ClosedBall E) a b 0
            have hcoordinateReal : dist (a 0) (b 0) ≤
                (_root_.ContinuousLogic.tupleNNDist
                  (L := banachLatticeSignature) (ClosedBall E) a b : ℝ) := by
              exact_mod_cast hcoordinate
            simpa only [Subtype.dist_eq, dist_eq_norm] using hcoordinateReal
          _ = _ := by ring
  eq_of_nndist_eq_zero := by
    intro n x y h
    exact nndist_eq_zero.mp h

/-- Exact reconstruction target: an abstract structure presents `E` when it
is isomorphic to the canonical many-ball presentation of `E`. -/
def PresentsBanachLattice
    [CompleteSpace E] [Lattice E] [IsOrderedAddMonoid E]
    [IsOrderedModule ℝ E] [HasSolidNorm E]
    (M : _root_.ContinuousLogic.Structure banachLatticeSignature) : Prop :=
  Nonempty (_root_.ContinuousLogic.Isomorphism M.toPrestructure
    (standardBanachLatticeStructure (E := E)).toPrestructure)

/-- The canonical presentation presents its own ambient Banach lattice. -/
theorem standard_presentsBanachLattice
    [CompleteSpace E] [Lattice E] [IsOrderedAddMonoid E]
    [IsOrderedModule ℝ E] [HasSolidNorm E] :
    PresentsBanachLattice (E := E) (standardBanachLatticeStructure (E := E)) :=
  ⟨_root_.ContinuousLogic.Isomorphism.id
    (standardBanachLatticeStructure (E := E)).toPrestructure⟩

end

end Nakano.ContinuousLogic
