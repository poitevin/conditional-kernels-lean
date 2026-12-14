import NakanoLattices.ParameterBands.DisjointBooleanSum
import NakanoLattices.QuantifierElimination.CompactCompleteness
import NakanoLattices.Signatures.BooleanNakanoFragmentation
import NakanoLattices.Signatures.BooleanNakanoGuards
import NakanoLattices.Signatures.BooleanNakanoRange

/-! The disjoint sum model for the fresh tuple construction in Lemma 7.11. -/

namespace NakanoLattices.BooleanNakanoSpace

open Axioms2 ConditionalKernelsNondividing ContinuousLogic GurarijBanachLattice MeasureTheory Set
  Nakano.ContinuousLogic Nakano.ContinuousLogic.NakanoTheory
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

variable {ι : Type} [Nonempty ι] {C : ι → Type*} [∀ i, CompleteBooleanAlgebra (C i)]
  (μ : ∀ i, BooleanSigmaMeasureData (C i) (fun f : ℕ → C i => ⨆ n, f n))
  (p : ∀ i, BooleanNakanoExponent (fun f : ℕ → C i => ⨆ n, f n) (fun _ => isLUB_iSup))
  (L : LanguageParameters) (K : CompactNakanoRange) (hL : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)

local notation "eval" => booleanScalarEvaluation (fun f : ℕ → _ => ⨆ n, f n) (fun _ => isLUB_iSup)

variable (hfull : ∀ i, (eval (p i).scalar).value K.values K.compact.measurableSet = ⊤)

omit [Nonempty ι] in
include hfull in
theorem disjointSumExponent_enclosingInterval_full (i : ι) :
    (eval (p i).scalar).value (Icc K.lower K.upper) measurableSet_Icc = ⊤ := by
  apply top_unique
  rw [← hfull i]
  rw [← inf_eq_left, ← (eval (p i).scalar).map_inter (fun _ => isLUB_iSup) _ _
    K.compact.measurableSet measurableSet_Icc]
  simp only [inter_eq_left.mpr K.subset_enclosingInterval]

local notation "hr" => K.enclosingInterval.one_le_lower
local notation "hrs" => K.enclosingInterval.lower_le_upper
local notation "hIcc" => disjointSumExponent_enclosingInterval_full p K hfull
local notation "q" => disjointSumExponent p hr hrs hIcc
local notation "mass" => booleanProductMeasure μ
local notation "hLtarget" => (show (2 : ℝ≥0∞) ^ (q).upper ≤ L.k₀ from hL)

local notation "T" => (originalBallStructure (m := mass) (p := q) L hLtarget).toPrestructure
local notation "Θ" => cutModular (m := mass) (p := q)

/-- The Boolean sum of localizable atomless lattices of shared exact range
models the compact atomless theory. -/
theorem disjointSum_models
    (hrange : ∀ i, K.values ⊆ sigmaBooleanEssentialRange (eval (p i).scalar) K.values)
    (hsemi : ∀ i (b : C i), b ≠ ⊥ → ∃ c, c ≤ b ∧ c ≠ ⊥ ∧ (μ i).mass c < ∞)
    (hsplit : ∀ i (b : C i), b ≠ ⊥ → ∃ c, ⊥ < c ∧ c < b) :
    Theory.Models (atomlessCompactRangeTheory L K) T := by
  have hcore : Theory.Models (reconstructionTheory L K.enclosingInterval) T :=
    models_reconstructionTheory_iff.mpr
      ⟨originalBallStructure_models_orliczCore L hLtarget,
        originalBallStructure_models_logConvexityTheory L hLtarget,
        originalBallStructure_models_partitionTheory L hLtarget⟩
  have hcontain := originalBallStructure_models_compactContainmentTheory (m := mass) L hLtarget
    (disjointSumExponent_value_top p hr hrs hIcc K.compact.measurableSet hfull)
    (CompactContainmentPolynomials.choose K)
  have hwindow := originalBallStructure_models_compactWindowTheory (m := mass) L hLtarget K
    (disjointSum_semifinite μ hsemi)
    (disjointSumExponent_essentialRange p hr hrs hIcc K.values hrange).symm.le
  have hfrag := originalBallStructure_models_fragmentationTheory (m := mass) L hLtarget
    (disjointSum_atomless hsplit)
  rintro φ (((hφ | hφ) | hφ) | hφ)
  · exact hcore _ hφ
  · exact hcontain _ hφ
  · exact hwindow _ hφ
  · exact hfrag _ hφ

variable [DecidableEq ι] (i : ι) (hi : (2 : ℝ≥0∞) ^ (p i).upper ≤ L.k₀)

local notation "P" => (originalBallStructure (m := μ i) L hi).toPrestructure

/-- The coordinate inclusion preserves the actual many-ball structure. -/
def disjointSumBallEmbedding : Embedding P T :=
  modularBallEmbedding (cutModular (m := μ i) (p := p i)) Θ
    (cutModular_toReal_le_modularBound (m := μ i) L hi)
    (cutModular_toReal_le_modularBound (m := mass) L hLtarget)
    (abs_cutModular_toReal_sub_le_on_ball (m := μ i) L hi)
    (abs_cutModular_toReal_sub_le_on_ball (m := mass) L hLtarget)
    (disjointSumEmbedding μ p hr hrs hIcc i)
    (disjointSumVector_modular μ p hr hrs hIcc i)

omit [Nonempty ι] in
/-- Balls in different summands map to disjoint vectors. -/
theorem disjointSumBallEmbedding_disjoint {j : ι} (hj : (2 : ℝ≥0∞) ^ (p j).upper ≤ L.k₀)
    (hij : i ≠ j) (a b : BallRadius)
    (x : ClosedBall (BooleanNakanoSpace (μ i) (p i)) a)
    (y : ClosedBall (BooleanNakanoSpace (μ j) (p j)) b) :
    LatticeDisjoint (disjointSumBallEmbedding μ p L K hL hfull i hi a x).1
      (disjointSumBallEmbedding μ p L K hL hfull j hj b y).1 :=
  disjointSumVector_disjoint μ p hr hrs hIcc hij x.1 y.1

/-- Model-completeness makes the coordinate inclusions elementary. -/
theorem disjointSumBallEmbedding_isElementary
    (hsource : Theory.Models (atomlessCompactRangeTheory L K) P)
    (hrange : ∀ j, K.values ⊆ sigmaBooleanEssentialRange (eval (p j).scalar) K.values)
    (hsemi : ∀ j (b : C j), b ≠ ⊥ → ∃ c, c ≤ b ∧ c ≠ ⊥ ∧ (μ j).mass c < ∞)
    (hsplit : ∀ j (b : C j), b ≠ ⊥ → ∃ c, ⊥ < c ∧ c < b) :
    (disjointSumBallEmbedding μ p L K hL hfull i hi).IsElementary :=
  atomlessCompact_embedding_isElementary hsource
    (disjointSum_models μ p L K hL hfull hrange hsemi hsplit) _

end
end NakanoLattices.BooleanNakanoSpace
