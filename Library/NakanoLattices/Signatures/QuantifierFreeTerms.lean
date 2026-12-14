import ConditionalKernelsNondividing.DyadicModularTypes
import ConditionalKernelsNondividing.QuantifierFreeModularLaws
import NakanoLattices.Signatures.DyadicNorm
import NakanoLattices.Signatures.ManyBall

/-! The equivalence between the quantifier-free diagram and modulars of rational terms. -/

namespace NakanoLattices

open ContinuousLogic ConditionalKernelsNondividing MeasureTheory
  Nakano.Analysis Nakano.ContinuousLogic
open scoped ENNReal

noncomputable section

universe u v

variable {Ω : Type u} {Y : Type v} [MeasurableSpace Ω] [MeasurableSpace Y]
  {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}
  {L : LanguageParameters} (hp : L.Compatible p) (hq : L.Compatible q)

local notation "M" => Structure.toPrestructure (standardNakanoStructure L p μ hp)
local notation "N" => Structure.toPrestructure (standardNakanoStructure L q ν hq)

/-- For tuples in the same sorts, equality of their quantifier-free types
is equivalent to equality of the unnormalized modular of every rational term. -/
theorem quantifierFree_eq_iff_term_modular_eq
    {n : ℕ} {Γ : Context (nakanoSignature L) n} (a : (M).Assignment Γ) (b : (N).Assignment Γ) :
    (∀ φ : Formula (nakanoSignature L) Γ, φ.IsQuantifierFree → φ.realize N b = φ.realize M a) ↔
    (∀ {r : BallRadius} (t : Term (nakanoSignature L) Γ r),
      p.modular μ (t.realize M a).1.1 = q.modular ν (t.realize N b).1.1) := by
  constructor
  · intro h r t
    simpa only [Rat.cast_one, one_smul] using rat_scaled_modular_eq_of_quantifierFree_eq hp hq a b h t 1
  · intro h φ hφ
    exact quantifierFree_eq_of_dyadic_term_modulars hp hq a b (fun t _ => h t) hφ

end
end NakanoLattices

namespace NakanoLattices

open ContinuousLogic ConditionalKernelsNondividing Filter GurarijBanachLattice Nakano.ContinuousLogic
open BanachLatticeTheory.ClosedBallModel (scalarRadius scalarRadius_bound)
open scoped ENNReal NNReal NNRat Topology

section ModularLattices

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [RealBanachLattice E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [RealBanachLattice F]
  {L : LanguageParameters} {n : ℕ} {Γ : Context (nakanoSignature L) n}
  (ΘE : E → ℝ≥0∞) (ΘF : F → ℝ≥0∞)
  (hboundE : ∀ r (x : ClosedBall E r), (ΘE x.1).toReal ≤ modularBound L r)
  (hboundF : ∀ r (x : ClosedBall F r), (ΘF x.1).toReal ≤ modularBound L r)
  (hdiffE : ∀ r (x y : ClosedBall E r), |(ΘE x.1).toReal - (ΘE y.1).toReal| ≤
    ((modularBound L (r + r) : ℝ) / (r : ℕ)) * ‖x.1 - y.1‖)
  (hdiffF : ∀ r (x y : ClosedBall F r), |(ΘF x.1).toReal - (ΘF y.1).toReal| ≤
    ((modularBound L (r + r) : ℝ) / (r : ℕ)) * ‖x.1 - y.1‖)

local notation "M" => Structure.toPrestructure (modularLatticeStructure L ΘE hboundE hdiffE)
local notation "N" => Structure.toPrestructure (modularLatticeStructure L ΘF hboundF hdiffF)

/-- The dyadic modular sublevels recover the norm of every rational term value. -/
theorem modularLatticeStructure_norm_eq_of_term_modular_eq
    (hunitE : ∀ x, ‖x‖ ≤ 1 ↔ ΘE x ≤ 1) (hunitF : ∀ x, ‖x‖ ≤ 1 ↔ ΘF x ≤ 1)
    (a : (M).Assignment Γ) (b : (N).Assignment Γ)
    (hterm : ∀ {r : BallRadius} (t : Term (nakanoSignature L) Γ r),
      ΘE (t.realize M a).1 = ΘF (t.realize N b).1)
    {r : BallRadius} (t : Term (nakanoSignature L) Γ r) :
    ‖(t.realize M a).1‖ = ‖(t.realize N b).1‖ := by
  have hscaled {r : BallRadius} (t : Term (nakanoSignature L) Γ r) (c : ℚ) :
      ΘE ((c : ℝ) • (t.realize M a).1) = ΘF ((c : ℝ) • (t.realize N b).1) := by
    exact hterm (.func (.smul c r (scalarRadius c r) (scalarRadius_bound c r)) (fun _ => t))
  have hs : ENNReal.ofReal '' {c : ℝ | IsPositiveDyadic c ∧ ΘE (c • (t.realize M a).1) ≤ 1} =
      ENNReal.ofReal '' {c : ℝ | IsPositiveDyadic c ∧ ΘF (c • (t.realize N b).1) ≤ 1} := by
    apply congrArg (fun S : Set ℝ => ENNReal.ofReal '' S)
    ext c
    apply and_congr_right
    rintro ⟨m, j, _, rfl⟩
    have hc := hscaled t ((m : ℚ) / (2 : ℚ) ^ j)
    push_cast at hc
    exact Iff.of_eq (congrArg (fun z : ℝ≥0∞ => z ≤ 1) hc)
  have hn := congrArg (fun s : Set ℝ≥0∞ => ((sSup s)⁻¹).toReal) hs
  dsimp only at hn
  rw [sSup_positiveDyadic_sublevels ΘE hunitE, sSup_positiveDyadic_sublevels ΘF hunitF,
    inv_inv, inv_inv, ENNReal.toReal_ofReal (norm_nonneg _),
    ENNReal.toReal_ofReal (norm_nonneg _)] at hn
  exact hn

/-- The modulars of all rational terms determine the quantifier-free type
on the original balls, using only the modular sublevel description of the unit ball. -/
theorem modularLatticeStructure_quantifierFree_eq_iff_term_modular_eq
    (hunitE : ∀ x, ‖x‖ ≤ 1 ↔ ΘE x ≤ 1) (hunitF : ∀ x, ‖x‖ ≤ 1 ↔ ΘF x ≤ 1)
    (hfiniteE : ∀ x, ΘE x ≠ ∞) (hfiniteF : ∀ x, ΘF x ≠ ∞)
    (a : (M).Assignment Γ) (b : (N).Assignment Γ) :
    (∀ φ : Formula (nakanoSignature L) Γ, φ.IsQuantifierFree → φ.realize N b = φ.realize M a) ↔
    (∀ {r : BallRadius} (t : Term (nakanoSignature L) Γ r),
      ΘE (t.realize M a).1 = ΘF (t.realize N b).1) := by
  constructor
  · intro h r t
    let φ : Formula (nakanoSignature L) Γ := .predicate (.modular r) (fun _ => t)
    have hreal := congrArg (fun z : TruthValue => (z : ℝ)) (h φ (.predicate _ _))
    change (ΘF (t.realize N b).1).toReal / (modularBound L r : ℝ) =
      (ΘE (t.realize M a).1).toReal / (modularBound L r : ℝ) at hreal
    have hM : (modularBound L r : ℝ) ≠ 0 := by exact_mod_cast (modularBound_pos L r).ne'
    exact (ENNReal.toReal_eq_toReal_iff' (hfiniteE _) (hfiniteF _)).mp
      ((div_left_inj' hM).mp hreal).symm
  · intro hterm φ hφ
    have hnorm {r : BallRadius} (t : Term (nakanoSignature L) Γ r) :=
      modularLatticeStructure_norm_eq_of_term_modular_eq ΘE ΘF hboundE hboundF
        hdiffE hdiffF hunitE hunitF a b hterm t
    apply realize_eq_of_atomic_eq_between a b ?_ ?_ hφ
    · intro r s t
      change BallRadius at r
      let neg : Term (nakanoSignature L) Γ r :=
        .func (.smul (-1) r r (by
          have habs : (-1 : ℚ).nnabs = 1 := by
            apply Subtype.ext
            norm_num [Rat.coe_nnabs]
          simp [habs])) (fun _ => t)
      let d : Term (nakanoSignature L) Γ (r + r) :=
        .func (.add r) (Fin.cons s (Fin.cons neg nofun))
      have hn := hnorm d
      change ‖(s.realize M a).1 + ((-1 : ℚ) : ℝ) • (t.realize M a).1‖ =
        ‖(s.realize N b).1 + ((-1 : ℚ) : ℝ) • (t.realize N b).1‖ at hn
      simp only [Rat.cast_neg, Rat.cast_one, neg_one_smul, ← sub_eq_add_neg] at hn
      apply (normalizedDistance_eq_iff_nndist_eq N M r _ _ _ _).mpr
      apply NNReal.coe_injective
      change dist (s.realize N b).1 (t.realize N b).1 = dist (s.realize M a).1 (t.realize M a).1
      simpa only [dist_eq_norm] using hn.symm
    · intro k Δ symbol args
      change NakanoPredicate Δ at symbol
      cases symbol with
      | norm r =>
        apply Subtype.ext
        exact congrArg (fun x : ℝ => x / (r : ℕ)) (hnorm (args 0)).symm
      | modular r =>
        apply Subtype.ext
        exact congrArg (fun x : ℝ≥0∞ => x.toReal / (modularBound L r : ℝ)) (hterm (args 0)).symm

/-- The same signed-dyadic approximants converge on the original balls, within
the original output sort of the term. -/
theorem tendsto_modularLatticeStructure_dyadicTermApprox
    (a : (M).Assignment Γ) {r : BallRadius} (t : Term (nakanoSignature L) Γ r) :
    Tendsto (fun j => ((dyadicTermApprox t j).realize M a).1) atTop
      (𝓝 (t.realize M a).1) := by
  refine Term.rec (motive := fun _ t =>
    Tendsto (fun j => ((dyadicTermApprox t j).realize M a).1) atTop
      (𝓝 (t.realize M a).1)) ?_ ?_ t
  · intro _ v
    cases v
    exact tendsto_const_nhds
  · intro k Δ r symbol args ih
    exact tendsto_dyadicFunctionApprox_on_balls (parameters := L) symbol
      (fun j i => (dyadicTermApprox (args i) j).realize M a)
      (fun i => (args i).realize M a) ih

include hdiffE in
omit [NormedSpace ℝ E] [Lattice E] [RealBanachLattice E] in
private theorem continuous_toReal_modular_on_ball (r : BallRadius) :
    Continuous (fun x : ClosedBall E r => (ΘE x.1).toReal) := by
  have h (x y : ClosedBall E r) :
      dist (ΘE x.1).toReal (ΘE y.1).toReal ≤ ((modularBound L (r + r) : ℝ) / (r : ℕ)) * dist x y := by
    simpa only [Real.dist_eq, Subtype.dist_eq, dist_eq_norm] using hdiffE r x y
  exact (LipschitzWith.of_dist_le' h).continuous

include hdiffE in
omit [NormedSpace ℝ E] [Lattice E] [RealBanachLattice E] in
/-- A real modular that is Lipschitz on each positive-integer ball is continuous
on the whole space, since every point is interior to one of those balls. -/
theorem continuous_toReal_modular_of_ball_bounds : Continuous (fun x => (ΘE x).toReal) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  let r : BallRadius := ⟨n, by exact_mod_cast (norm_nonneg x).trans_lt hn⟩
  have hx : x ∈ Metric.ball (0 : E) (r : ℕ) := by
    simpa only [Metric.mem_ball, dist_zero_right] using hn
  have hmem : {z : E | ‖z‖ ≤ (r : ℕ)} ∈ 𝓝 x := by
    simpa only [Metric.closedBall, dist_zero_right] using Metric.closedBall_mem_nhds_of_mem hx
  exact (continuousWithinAt_iff_continuousAt_restrict (fun z => (ΘE z).toReal)
    (show x ∈ {z : E | ‖z‖ ≤ (r : ℕ)} from hn.le)).mpr
      (continuous_toReal_modular_on_ball ΘE hdiffE r).continuousAt |>.continuousAt hmem

/-- Agreement on the signed-dyadic fragment extends to rational term modulars
by approximation in the fixed output ball and continuity of the modular. -/
theorem modularLatticeStructure_term_modular_eq_of_dyadic
    (hfiniteE : ∀ x, ΘE x ≠ ∞) (hfiniteF : ∀ x, ΘF x ≠ ∞)
    (a : (M).Assignment Γ) (b : (N).Assignment Γ)
    (hdyadic : ∀ {r : BallRadius} (t : Term (nakanoSignature L) Γ r), IsDyadicTerm t →
      ΘE (t.realize M a).1 = ΘF (t.realize N b).1)
    {r : BallRadius} (t : Term (nakanoSignature L) Γ r) :
    ΘE (t.realize M a).1 = ΘF (t.realize N b).1 := by
  have hlimE := ((continuous_toReal_modular_on_ball ΘE hdiffE r).tendsto (t.realize M a)).comp
    (tendsto_subtype_rng.mpr (tendsto_modularLatticeStructure_dyadicTermApprox ΘE hboundE hdiffE a t))
  have hlimF := ((continuous_toReal_modular_on_ball ΘF hdiffF r).tendsto (t.realize N b)).comp
    (tendsto_subtype_rng.mpr (tendsto_modularLatticeStructure_dyadicTermApprox ΘF hboundF hdiffF b t))
  have heq (j : ℕ) : (ΘE ((dyadicTermApprox t j).realize M a).1).toReal =
      (ΘF ((dyadicTermApprox t j).realize N b).1).toReal :=
    congrArg ENNReal.toReal (hdyadic _ (isDyadicTerm_dyadicTermApprox t j))
  exact (ENNReal.toReal_eq_toReal_iff' (hfiniteE _) (hfiniteF _)).mp
    (tendsto_nhds_unique (hlimE.congr' (Eventually.of_forall heq)) hlimF)

end ModularLattices
end NakanoLattices

namespace NakanoLattices.BooleanNakanoData

open ContinuousLogic Nakano.Analysis Nakano.ContinuousLogic
open scoped ENNReal

noncomputable section

universe u v

variable {K : CompactNakanoRange} (B : BooleanNakanoData.{u} K)
  {L : LanguageParameters} (hL : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
  {n : ℕ} {Γ : Context (nakanoSignature L) n}

/-- An assignment in the original ball sorts is just the tuple itself. -/
abbrev originalBallAssignment (a : ∀ i : Fin n, ClosedBall B.Space (Γ i)) :
    (B.originalBallStructure L hL).toPrestructure.Assignment Γ := a

/-- Evaluate a term directly in the original closed balls. -/
def originalBallTermValue (a : ∀ i : Fin n, ClosedBall B.Space (Γ i)) {r : BallRadius}
    (t : Term (nakanoSignature L) Γ r) : B.Space :=
  (t.realize (B.originalBallStructure L hL).toPrestructure (B.originalBallAssignment hL a)).1

/-- Proposition 2.3 on the original closed balls of the two Boolean Nakano lattices. -/
theorem original_quantifierFree_eq_iff_term_modular_eq
    {K' : CompactNakanoRange} (B' : BooleanNakanoData.{v} K')
    (hL' : (2 : ℝ≥0∞) ^ K'.upper ≤ L.k₀)
    (a : ∀ i : Fin n, ClosedBall B.Space (Γ i)) (b : ∀ i : Fin n, ClosedBall B'.Space (Γ i)) :
    (∀ φ : Formula (nakanoSignature L) Γ, φ.IsQuantifierFree →
      φ.realize (B'.originalBallStructure L hL').toPrestructure (B'.originalBallAssignment hL' b) =
      φ.realize (B.originalBallStructure L hL).toPrestructure (B.originalBallAssignment hL a)) ↔
    (∀ {r : BallRadius} (t : Term (nakanoSignature L) Γ r),
      B.modular (B.originalBallTermValue hL a t).1 B.exponent =
      B'.modular (B'.originalBallTermValue hL' b t).1 B'.exponent) := by
  have h := modularLatticeStructure_quantifierFree_eq_iff_term_modular_eq B.cutModular B'.cutModular
    (B.cutModular_toReal_le_modularBound L hL) (B'.cutModular_toReal_le_modularBound L hL')
    (B.abs_cutModular_toReal_sub_le_on_ball L hL) (B'.abs_cutModular_toReal_sub_le_on_ball L hL')
    (fun x => by rw [B.cutModular_eq]; exact B.norm_le_one_iff_modular_le_one x)
    (fun x => by rw [B'.cutModular_eq]; exact B'.norm_le_one_iff_modular_le_one x)
    (fun x => by rw [B.cutModular_eq]; exact x.2.ne)
    (fun x => by rw [B'.cutModular_eq]; exact x.2.ne) a b
  simpa only [B.cutModular_eq, B'.cutModular_eq, originalBallTermValue] using h

/-- The signed-dyadic fragment suffices for the original-ball comparison. -/
theorem original_quantifierFree_eq_iff_dyadicTerm_modular_eq
    {K' : CompactNakanoRange} (B' : BooleanNakanoData.{v} K')
    (hL' : (2 : ℝ≥0∞) ^ K'.upper ≤ L.k₀)
    (a : ∀ i : Fin n, ClosedBall B.Space (Γ i)) (b : ∀ i : Fin n, ClosedBall B'.Space (Γ i)) :
    (∀ φ : Formula (nakanoSignature L) Γ, φ.IsQuantifierFree →
      φ.realize (B'.originalBallStructure L hL').toPrestructure (B'.originalBallAssignment hL' b) =
      φ.realize (B.originalBallStructure L hL).toPrestructure (B.originalBallAssignment hL a)) ↔
    (∀ {r : BallRadius} (t : Term (nakanoSignature L) Γ r),
      ConditionalKernelsNondividing.IsDyadicTerm t →
      B.modular (B.originalBallTermValue hL a t).1 B.exponent =
      B'.modular (B'.originalBallTermValue hL' b t).1 B'.exponent) := by
  rw [B.original_quantifierFree_eq_iff_term_modular_eq hL B' hL' a b]
  constructor
  · intro h r t _
    exact h t
  · intro h r t
    have heq := modularLatticeStructure_term_modular_eq_of_dyadic B.cutModular B'.cutModular
      (B.cutModular_toReal_le_modularBound L hL) (B'.cutModular_toReal_le_modularBound L hL')
      (B.abs_cutModular_toReal_sub_le_on_ball L hL) (B'.abs_cutModular_toReal_sub_le_on_ball L hL')
      (fun x => by rw [B.cutModular_eq]; exact x.2.ne)
      (fun x => by rw [B'.cutModular_eq]; exact x.2.ne) a b
      (fun s hs => by simpa only [B.cutModular_eq, B'.cutModular_eq, originalBallTermValue] using h s hs) t
    simpa only [B.cutModular_eq, B'.cutModular_eq, originalBallTermValue] using heq

abbrev representedBallStructure : Structure (nakanoSignature L) :=
  standardNakanoStructure L B.representedExponent B.stoneMeasure hL

/-- Represent a tuple whose entries lie in their specified balls of the original lattice. -/
def representedBallAssignment (a : ∀ i : Fin n, ClosedBall B.Space (Γ i)) :
    (B.representedBallStructure hL).toPrestructure.Assignment Γ :=
  fun i => ⟨B.linearIsometryEquiv (a i).1, by
    simpa only [B.linearIsometryEquiv.norm_map] using (a i).2⟩

/-- Evaluate a term and recover its value in the original lattice. -/
def ballTermValue (a : ∀ i : Fin n, ClosedBall B.Space (Γ i)) {r : BallRadius}
    (t : Term (nakanoSignature L) Γ r) : B.Space :=
  B.linearIsometryEquiv.symm
    (t.realize (B.representedBallStructure hL).toPrestructure (B.representedBallAssignment hL a)).1

theorem modular_ballTermValue (a : ∀ i : Fin n, ClosedBall B.Space (Γ i)) {r : BallRadius}
    (t : Term (nakanoSignature L) Γ r) :
    B.modular (B.ballTermValue hL a t).1 B.exponent =
      B.representedExponent.modular B.stoneMeasure
        (t.realize (B.representedBallStructure hL).toPrestructure (B.representedBallAssignment hL a)).1.1 := by
  rw [B.modular_rep]
  change B.representedExponent.modular B.stoneMeasure (B.linearIsometryEquiv (B.ballTermValue hL a t)).1 = _
  rw [ballTermValue, LinearIsometryEquiv.apply_symm_apply]

/-- The same correspondence with the modulars evaluated on the original Boolean algebras,
which may have independently specified carrier universes. -/
theorem quantifierFree_eq_iff_term_modular_eq
    {K' : CompactNakanoRange} (B' : BooleanNakanoData.{v} K')
    (hL' : (2 : ℝ≥0∞) ^ K'.upper ≤ L.k₀)
    (a : ∀ i : Fin n, ClosedBall B.Space (Γ i)) (b : ∀ i : Fin n, ClosedBall B'.Space (Γ i)) :
    (∀ φ : Formula (nakanoSignature L) Γ, φ.IsQuantifierFree →
      φ.realize (B'.representedBallStructure hL').toPrestructure (B'.representedBallAssignment hL' b) =
      φ.realize (B.representedBallStructure hL).toPrestructure (B.representedBallAssignment hL a)) ↔
    (∀ {r : BallRadius} (t : Term (nakanoSignature L) Γ r),
      B.modular (B.ballTermValue hL a t).1 B.exponent =
      B'.modular (B'.ballTermValue hL' b t).1 B'.exponent) := by
  simp only [modular_ballTermValue]
  exact NakanoLattices.quantifierFree_eq_iff_term_modular_eq
    (p := B.representedExponent) (q := B'.representedExponent)
    (μ := B.stoneMeasure) (ν := B'.stoneMeasure) (L := L) hL hL'
    (B.representedBallAssignment hL a) (B'.representedBallAssignment hL' b)

end
end NakanoLattices.BooleanNakanoData
