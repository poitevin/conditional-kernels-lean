import ConditionalKernelsNondividing.SaturatedFormulaLimits
import NakanoLattices.Signatures.ManyBall
import NakanoLattices.MeasureAlgebras.DyadicMoments
import NakanoLattices.QuantifierElimination.CopyDecomposition
import Nakano.ContinuousLogic.NakanoTheory

/-! Realizing the dyadic tests of a decomposition over one fixed ball parameter. -/

namespace NakanoLattices

open ContinuousLogic ConditionalKernelsNondividing Filter GurarijBanachLattice
  MeasureTheory Nakano.ContinuousLogic Nakano.ContinuousLogic.NakanoTheory
open scoped ENNReal NNReal NNRat Topology

noncomputable section

universe u

/-- The ball reached by multiplying a vector of radius at most `r` by `2^j`. -/
def dyadicBallRadius (r : BallRadius) (j : ℕ) : BallRadius :=
  ⟨2 ^ j * (r : ℕ), by positivity⟩

theorem dyadicBallRadius_bound (r : BallRadius) (j : ℕ) :
    ((2 : ℚ) ^ j).nnabs * (r : ℚ≥0) ≤ ((dyadicBallRadius r j : ℕ) : ℚ≥0) := by
  change ((2 : ℚ) ^ j).nnabs * ((r : ℕ) : ℚ≥0) ≤ ((2 ^ j * (r : ℕ) : ℕ) : ℚ≥0)
  rw [← NNRat.coe_le_coe, NNRat.coe_mul, Rat.coe_nnabs, abs_of_nonneg (by positivity)]
  norm_cast

section Formulas

variable (L : LanguageParameters) (r : BallRadius) (k : ℕ)

local notation "Γ" => DecompositionType.formulaContext (parameters := L) r k r
local notation "Δ" => DecompositionType.pieceContext (parameters := L) k r

/-- The norm part of the fixed-anchor type. Only the term naming the
anchor is included into the larger ball used for the sum. -/
private def fixedDecompositionFormula : Formula (nakanoSignature L) Γ :=
  BanachLatticeFormula.toNakano L (BanachLatticeFormula.decomposition (N := BanachLatticeTerm.sumRadius k r)
    le_rfl (BanachLatticeTerm.inclusion (BanachLatticeTerm.le_sumRadius k r) (.variable (.ofIndex 0)))
    (fun i => .variable (.ofIndex i.succ)))

private def dyadicMomentFormula (i : Fin (k + 1)) (j : ℕ) :
    Formula (nakanoSignature L) Γ :=
  modularFormula (NakanoTerm.smul ((2 : ℚ) ^ j) r (dyadicBallRadius r j)
    (dyadicBallRadius_bound r j) (.variable (.ofIndex i.succ)))

private def formulaOverWhole (φ : Formula (nakanoSignature L) Γ) :
    ParameterizedFormula (nakanoSignature L) (DecompositionType.WholeParameter.{u} r) Δ where
  formulaArity := k + 2
  formulaDomain := Γ
  source := DecompositionType.source L k
  formula := φ

private theorem formulaOverWhole_value
    (M : Prestructure.{0, 0, 0, u} (nakanoSignature L))
    (v : M.Carrier r) (x : M.Assignment Δ) (φ : Formula (nakanoSignature L) Γ) :
    (formulaOverWhole L r k φ).value M (DecompositionType.wholeParameterInterpretation M v) x =
      φ.realize M (Fin.cons v x) := by
  change φ.realize M _ = _
  apply congrArg (φ.realize M)
  funext i
  exact Fin.cases rfl (fun j => rfl) i

end Formulas

section Realization

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [RealBanachLattice E]
  {L : LanguageParameters} (Θ : E → ℝ≥0∞)
  (hbound : ∀ r (x : ClosedBall E r), (Θ x.1).toReal ≤ modularBound L r)
  (hdiff : ∀ r (x y : ClosedBall E r), |(Θ x.1).toReal - (Θ y.1).toReal| ≤
    ((modularBound L (r + r) : ℝ) / (r : ℕ)) * ‖x.1 - y.1‖)
  {r : BallRadius} {k : ℕ}

set_option quotPrecheck false
local notation "M" => (modularLatticeStructure L Θ hbound hdiff).toPrestructure
local notation "Δ" => DecompositionType.pieceContext (parameters := L) k r

private theorem fixedDecompositionFormula_realize_eq_trueValue_iff
    (v : ClosedBall E r) (x : Fin (k + 1) → ClosedBall E r) :
    (fixedDecompositionFormula L r k).realize M (Fin.cons v x) = trueValue ↔
      BanachLatticeFormula.IsPositiveDisjointDecomposition v.1 (fun i => (x i).1) := by
  rw [fixedDecompositionFormula, BanachLatticeFormula.realize_toNakano]
  exact BanachLatticeFormula.decomposition_realize_eq_trueValue_iff
    (E := E) (Γ := DecompositionType.formulaContext (parameters := L) r k r)
    (Fin.cons v x) le_rfl _ _

private theorem dyadicMomentFormula_value (v : ClosedBall E r)
    (x : Fin (k + 1) → ClosedBall E r) (i : Fin (k + 1)) (j : ℕ) :
    ((dyadicMomentFormula L r k i j).realize M (Fin.cons v x) : ℝ) =
      (Θ (((2 : ℝ) ^ j) • (x i).1)).toReal / modularBound L (dyadicBallRadius r j) := by
  change (Θ ((((2 : ℚ) ^ j : ℚ) : ℝ) • (x i).1)).toReal /
    (modularBound L (dyadicBallRadius r j) : ℝ) = _
  rw [Rat.cast_pow, Rat.cast_ofNat]

set_option maxHeartbeats 800000 in
/-- Approximate finite dyadic tests on a single fixed ball yield an exact
positive disjoint decomposition there by saturation over the named anchor. -/
theorem exists_decomposition_matching_dyadic_modulars_of_isSaturated
    {κ : Cardinal.{u}} (hsat : IsSaturated M κ) (hκ : 1 < κ)
    (v : ClosedBall E r) (target : Fin (k + 1) → ℕ → ℝ)
    (happrox : ∀ (m : ℕ) (ε : ℝ), 0 < ε →
      ∃ x : Fin (k + 1) → ClosedBall E r,
        BanachLatticeFormula.IsPositiveDisjointDecomposition v.1 (fun i => (x i).1) ∧
        ∀ i (j : Fin m), |(Θ (((2 : ℝ) ^ (j : ℕ)) • (x i).1)).toReal - target i j| < ε) :
    ∃ x : Fin (k + 1) → ClosedBall E r,
      BanachLatticeFormula.IsPositiveDisjointDecomposition v.1 (fun i => (x i).1) ∧
      ∀ i j, (Θ (((2 : ℝ) ^ j) • (x i).1)).toReal = target i j := by
  let err (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)
  choose x hx hxclose using fun m => happrox (m + 1) (err m) (by dsimp [err]; positivity)
  let Index := Unit ⊕ (Fin (k + 1) × ℕ)
  let formula : Index → Formula (nakanoSignature L)
      (DecompositionType.formulaContext (parameters := L) r k r)
    | .inl _ => fixedDecompositionFormula L r k
    | .inr (i, j) => dyadicMomentFormula L r k i j
  let value : Index → ℝ
    | .inl _ => 0
    | .inr (i, j) => target i j / modularBound L (dyadicBallRadius r j)
  let Names := DecompositionType.WholeParameter.{u} r
  let parameter : ∀ s, Names s → (M).Carrier s :=
    DecompositionType.wholeParameterInterpretation M v
  have hNames : Cardinal.mk (Σ s, Names s) < κ := by
    haveI : Nonempty (Σ s, Names s) := ⟨⟨r, ⟨⟨rfl⟩⟩⟩⟩
    haveI : Subsingleton (Σ s, Names s) := DecompositionType.wholeParameterSigmaSubsingleton r
    simpa only [Cardinal.mk_eq_one] using hκ
  let formulas (j : Index) : ParameterizedFormula (nakanoSignature L) Names Δ :=
    formulaOverWhole L r k (formula j)
  have hlim (j : Index) : Tendsto (fun m => ((formulas j).value M parameter (x m) : ℝ))
      atTop (𝓝 (value j)) := by
    change Tendsto (fun m => ((formulaOverWhole L r k (formula j)).value M
      (DecompositionType.wholeParameterInterpretation M v) (x m) : ℝ)) atTop (𝓝 (value j))
    simp only [formulaOverWhole_value]
    cases j with
    | inl _ =>
      have hz (m : ℕ) : (formula (.inl ())).realize M (Fin.cons v (x m)) = trueValue :=
        (fixedDecompositionFormula_realize_eq_trueValue_iff Θ hbound hdiff v (x m)).mpr (hx m)
      simpa only [hz, trueValue_coe, value] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    | inr ij =>
      obtain ⟨i, j⟩ := ij
      have hm : Tendsto (fun m => (Θ (((2 : ℝ) ^ j) • (x m i).1)).toReal)
          atTop (𝓝 (target i j)) := by
        apply tendsto_iff_dist_tendsto_zero.mpr
        apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
          tendsto_one_div_add_atTop_nhds_zero_nat
        filter_upwards [eventually_ge_atTop j] with m hjm
        rw [Real.dist_eq]
        exact (hxclose m i ⟨j, Nat.lt_succ_of_le hjm⟩).le
      simp only [formula, value, dyadicMomentFormula_value Θ hbound hdiff]
      exact hm.div_const _
  obtain ⟨w, hw⟩ := exists_formulaRealValues_of_isSaturated_of_tendsto hsat parameter hNames
    formulas value x hlim
  have heq (j : Index) : ((formula j).realize M (Fin.cons v w) : ℝ) = value j := by
    simpa only [formulas, parameter, formulaOverWhole_value] using hw j
  refine ⟨w, (fixedDecompositionFormula_realize_eq_trueValue_iff Θ hbound hdiff v w).mp
    (Subtype.ext (heq (.inl ()))), fun i j => ?_⟩
  have hj := heq (.inr (i, j))
  simp only [formula, value, dyadicMomentFormula_value Θ hbound hdiff] at hj
  exact (div_left_inj' (by exact_mod_cast (modularBound_pos L (dyadicBallRadius r j)).ne')).mp hj


/-- The finite tests on an original weighted algebra realize the exact laws
of all components in a fixed saturated ball. The indicator map and its law
identity are the compatibility data for the original principal band. -/
theorem exists_decomposition_matching_boolean_laws_of_isSaturated
    {κ : Cardinal.{u}} (hsat : IsSaturated M κ) (hκ : 1 < κ) (v : ClosedBall E r)
    {K : Set ℝ} (hK : IsCompact K)
    (law : E → Measure K) [∀ x, IsFiniteMeasure (law x)]
    (hscale : ∀ x (j : ℕ), (Θ (((2 : ℝ) ^ j) • x)).toReal =
      ∫ q : K, ((2 : ℝ) ^ j) ^ (q : ℝ) ∂law x)
    {C : Type*} [BooleanAlgebra C]
    {cSup : (ℕ → C) → C} (hcSup : ∀ f, IsLUB (Set.range f) (cSup f))
    (β : SigmaBooleanEvaluation K C cSup) (μ : BooleanSigmaMeasureData C cSup)
    (hfin : μ.mass ⊤ < ∞)
    (hsplit : ∀ a : C, a ≠ ⊥ → ∃ b, ⊥ < b ∧ b < a)
    (part : C → ClosedBall E r)
    (hpart : ∀ a : Fin (k + 1) → C, Pairwise (fun i j => Disjoint (a i) (a j)) →
      Finset.univ.sup a = ⊤ →
      BanachLatticeFormula.IsPositiveDisjointDecomposition v.1 (fun i => (part (a i)).1))
    (hpartLaw : ∀ a, law (part a).1 = sigmaCoordinateEventDistribution hcSup β μ a)
    (source : Fin (k + 1) → Measure K) [∀ i, IsFiniteMeasure (source i)]
    (hsource : Measure.sum source = coordinateDistribution β hcSup μ) :
    ∃ x : Fin (k + 1) → ClosedBall E r,
      BanachLatticeFormula.IsPositiveDisjointDecomposition v.1 (fun i => (x i).1) ∧
      ∀ i, law (x i).1 = source i := by
  let target (i : Fin (k + 1)) (j : ℕ) := ∫ q : K, ((2 : ℝ) ^ j) ^ (q : ℝ) ∂source i
  have happrox (m : ℕ) (ε : ℝ) (hε : 0 < ε) := exists_partition_approximating_dyadic_moments
    hK hcSup β μ hfin hsplit source hsource (fun j : Fin m => j.1) hε
  obtain ⟨x, hx, hm⟩ := exists_decomposition_matching_dyadic_modulars_of_isSaturated
    Θ hbound hdiff hsat hκ v target (by
      intro m ε hε
      obtain ⟨a, ha, hj, _, hm⟩ := happrox m ε hε
      refine ⟨fun i => part (a i), hpart a ha hj, fun i j => ?_⟩
      dsimp only [target]
      rw [hscale, hpartLaw, abs_sub_comm]
      exact hm i j)
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  refine ⟨x, hx, fun i => measure_eq_of_dyadicMoments_eq (fun j => ?_)⟩
  simp_rw [Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact (hscale _ j).symm.trans (hm i j)

end Realization

end

end NakanoLattices
