import ConditionalKernelsNondividing.PowerProfileFormulas
import ConditionalKernelsNondividing.SaturatedFiniteTupleLimits
import NakanoLattices.QuantifierElimination.SaturatedDecomposition

/-! Fixed-ball realization of positive vectors disjoint from a named vector. -/

namespace NakanoLattices

open ContinuousLogic ConditionalKernelsNondividing Filter GurarijBanachLattice
  Nakano.ContinuousLogic Nakano.ContinuousLogic.NakanoTheory
open scoped ENNReal Topology

noncomputable section

universe u

private inductive DyadicProfileTest (normTarget : Option ℝ)
  | norm (a : ℝ) (ha : normTarget = some a)
  | positivity
  | overlap
  | modular (j : ℕ)

private def dyadicProfileFormula (L : LanguageParameters) (n r : BallRadius) (hnr : n ≤ r)
    {normTarget : Option ℝ} :
    DyadicProfileTest normTarget → Formula (nakanoSignature L) (ballPowerProfileContext n r)
  | .norm _ _ => ballPowerProfileFormula L n r hnr .norm
  | .positivity => ballPowerProfileFormula L n r hnr .positivity
  | .overlap => ballPowerProfileFormula L n r hnr .overlap
  | .modular j => modularFormula (NakanoTerm.smul ((2 : ℚ) ^ j) n (dyadicBallRadius n j)
      (dyadicBallRadius_bound n j) (.variable (.ofIndex 0)))

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [RealBanachLattice E]
  {L : LanguageParameters} (Θ : E → ℝ≥0∞)
  (hbound : ∀ r (x : ClosedBall E r), (Θ x.1).toReal ≤ modularBound L r)
  (hdiff : ∀ r (x y : ClosedBall E r), |(Θ x.1).toReal - (Θ y.1).toReal| ≤
    ((modularBound L (r + r) : ℝ) / (r : ℕ)) * ‖x.1 - y.1‖)
  {n r : BallRadius} {normTarget : Option ℝ}

set_option quotPrecheck false
local notation "M" => (modularLatticeStructure L Θ hbound hdiff).toPrestructure

private theorem dyadicProfileFormula_positivity (hnr : n ≤ r) (x : (M).Assignment (ballPowerProfileContext n r)) :
    (dyadicProfileFormula L n r hnr (normTarget := normTarget) .positivity).realize M x = trueValue ↔
      0 ≤ (x 0).1 := by
  let ab : ClosedBall E n := ballAbs n (x 0)
  change normalizedDistance M n ab (x 0) = trueValue ↔ _
  rw [normalizedDistance_eq_trueValue_iff]
  constructor
  · intro h
    have heq := congrArg Subtype.val (eq_of_nndist_eq_zero h)
    change |(x 0).1| = (x 0).1 at heq
    rw [← heq]
    exact abs_nonneg _
  · intro h
    have heq : ab = x 0 := Subtype.ext (abs_of_nonneg h)
    rw [heq, nndist_self]

private theorem dyadicProfileFormula_norm (hnr : n ≤ r) (x : (M).Assignment (ballPowerProfileContext n r))
    {a : ℝ} (ha : normTarget = some a) :
    ((dyadicProfileFormula L n r hnr (.norm a ha)).realize M x : ℝ) = ‖(x 0).1‖ / (n : ℕ) := rfl

private theorem dyadicProfileFormula_overlap (hnr : n ≤ r) (x : (M).Assignment (ballPowerProfileContext n r)) :
    ((dyadicProfileFormula L n r hnr (normTarget := normTarget) .overlap).realize M x : ℝ) =
      ‖|(x 1).1| ⊓ |(x 0).1|‖ / (((r + r : BallRadius) : ℕ) : ℝ) := rfl

private theorem dyadicProfileFormula_modular (hnr : n ≤ r) (x : (M).Assignment (ballPowerProfileContext n r)) (j : ℕ) :
    ((dyadicProfileFormula L n r hnr (normTarget := normTarget) (.modular j)).realize M x : ℝ) =
      (Θ (((2 : ℝ) ^ j) • (x 0).1)).toReal / modularBound L (dyadicBallRadius n j) := by
  change (Θ ((((2 : ℚ) ^ j : ℚ) : ℝ) • (x 0).1)).toReal /
    (modularBound L (dyadicBallRadius n j) : ℝ) = _
  rw [Rat.cast_pow, Rat.cast_ofNat]

set_option maxHeartbeats 900000 in
private theorem realize_disjoint_ball_dyadic_profile (hnr : n ≤ r)
    {κ : Cardinal.{u}} (hsat : IsSaturated M κ) (hκ : 1 < κ)
    (h : ClosedBall E r) (hh : 0 ≤ h.1)
    (w : ℕ → ClosedBall E n) (hw : ∀ k, 0 ≤ (w k).1)
    (hnorm : ∀ a, normTarget = some a → Tendsto (fun k => ‖(w k).1‖) atTop (𝓝 a))
    (hdis : Tendsto (fun k => ‖(w k).1 ⊓ h.1‖) atTop (𝓝 0))
    (target : ℕ → ℝ)
    (hmom : ∀ j, Tendsto (fun k => (Θ (((2 : ℝ) ^ j) • (w k).1)).toReal) atTop (𝓝 (target j))) :
    ∃ x : ClosedBall E n, 0 ≤ x.1 ∧ (∀ a, normTarget = some a → ‖x.1‖ = a) ∧ x.1 ⊓ h.1 = 0 ∧
      ∀ j, (Θ (((2 : ℝ) ^ j) • x.1)).toReal = target j := by
  let tests := dyadicProfileFormula L n r hnr (normTarget := normTarget)
  let Γ : Context (nakanoSignature L) 1 := fun _ => r
  let Δ : Context (nakanoSignature L) 1 := fun _ => n
  let base : (M).Assignment Γ := fun _ => h
  let assignment (x : ClosedBall E n) : (M).Assignment (ballPowerProfileContext n r) := Fin.cons x base
  let value : DyadicProfileTest normTarget → ℝ
    | .norm a _ => a / (n : ℕ)
    | .positivity => 0
    | .overlap => 0
    | .modular j => target j / modularBound L (dyadicBallRadius n j)
  have hraw (test : DyadicProfileTest normTarget) : Tendsto (fun k =>
      (((tests) test).realize M (assignment (w k)) : ℝ)) atTop (𝓝 (value test)) := by
    cases test with
    | norm a ha =>
      simpa only [tests, dyadicProfileFormula_norm Θ hbound hdiff hnr, assignment, Fin.cons_zero, value]
        using (hnorm a ha).div_const ((n : ℕ) : ℝ)
    | positivity =>
      have hp (k : ℕ) : ((tests) .positivity).realize M (assignment (w k)) = trueValue :=
        (dyadicProfileFormula_positivity Θ hbound hdiff hnr _).mpr (hw k)
      simpa only [hp, trueValue_coe, value] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    | overlap =>
      have heq (k : ℕ) : (((tests) .overlap).realize M (assignment (w k)) : ℝ) =
          ‖(w k).1 ⊓ h.1‖ / (((r + r : BallRadius) : ℕ) : ℝ) := by
        simp only [tests, dyadicProfileFormula_overlap Θ hbound hdiff hnr]
        change ‖|h.1| ⊓ |(w k).1|‖ / _ = _
        rw [abs_of_nonneg hh, abs_of_nonneg (hw k), inf_comm]
      simpa only [heq, value, zero_div] using hdis.div_const (((r + r : BallRadius) : ℕ) : ℝ)
    | modular j =>
      simpa only [tests, dyadicProfileFormula_modular Θ hbound hdiff hnr, assignment, Fin.cons_zero, value]
        using (hmom j).div_const (modularBound L (dyadicBallRadius n j) : ℝ)
  let Names := fixedTupleNames.{0, 0, 0, u} Γ
  let parameter : ∀ s, Names s → (M).Carrier s := fixedTupleParameter base
  have hNames : Cardinal.mk (Σ s, Names s) < κ := by
    simpa only [Names, mk_fixedTupleNames, Nat.cast_one] using hκ
  let formulas (test : DyadicProfileTest normTarget) : ParameterizedFormula (nakanoSignature L) Names Δ :=
    formulaOverFixedTail Γ n ((tests) test)
  let tuples (k : ℕ) : (M).Assignment Δ := fun _ => w k
  have hlim (test : DyadicProfileTest normTarget) : Tendsto (fun k =>
      ((formulas test).value M parameter (tuples k) : ℝ)) atTop (𝓝 (value test)) := by
    simpa only [formulas, parameter, tuples, formulaOverFixedTail_value, assignment] using hraw test
  obtain ⟨tuple, htuple⟩ := exists_formulaRealValues_of_isSaturated_of_tendsto
    hsat parameter hNames formulas value tuples hlim
  let x : ClosedBall E n := tuple 0
  have hval (test : DyadicProfileTest normTarget) :
      (((tests) test).realize M (assignment x) : ℝ) = value test := by
    simpa only [formulas, parameter, formulaOverFixedTail_value, assignment, x] using htuple test
  have hpos : 0 ≤ x.1 :=
    (dyadicProfileFormula_positivity Θ hbound hdiff hnr _).mp (Subtype.ext (hval .positivity))
  refine ⟨x, hpos, ?_, ?_, fun j => ?_⟩
  · intro a ha
    have heq := hval (.norm a ha)
    simp only [tests, dyadicProfileFormula_norm Θ hbound hdiff hnr, assignment, Fin.cons_zero, value] at heq
    exact (div_left_inj' (by exact_mod_cast n.pos.ne')).mp heq
  · have hzero := hval .overlap
    simp only [tests, dyadicProfileFormula_overlap Θ hbound hdiff hnr] at hzero
    change ‖|h.1| ⊓ |x.1|‖ / (((r + r : BallRadius) : ℕ) : ℝ) = 0 at hzero
    rw [abs_of_nonneg hh, abs_of_nonneg hpos, inf_comm, div_eq_zero_iff] at hzero
    exact norm_eq_zero.mp (hzero.resolve_right (by positivity))
  · have heq := hval (.modular j)
    simp only [tests, dyadicProfileFormula_modular Θ hbound hdiff hnr, assignment, Fin.cons_zero, value] at heq
    exact (div_left_inj' (by exact_mod_cast (modularBound_pos L (dyadicBallRadius n j)).ne')).mp heq

/-- Realize limiting dyadic modulars in the same fixed ball as the approximants,
with exact disjointness from the one named positive vector. -/
theorem exists_disjoint_ball_dyadic_profile_of_isSaturated (hnr : n ≤ r)
    {κ : Cardinal.{u}} (hsat : IsSaturated M κ) (hκ : 1 < κ)
    (h : ClosedBall E r) (hh : 0 ≤ h.1)
    (w : ℕ → ClosedBall E n) (hw : ∀ k, 0 ≤ (w k).1)
    (hdis : Tendsto (fun k => ‖(w k).1 ⊓ h.1‖) atTop (𝓝 0))
    (target : ℕ → ℝ)
    (hmom : ∀ j, Tendsto (fun k => (Θ (((2 : ℝ) ^ j) • (w k).1)).toReal) atTop (𝓝 (target j))) :
    ∃ x : ClosedBall E n, 0 ≤ x.1 ∧ x.1 ⊓ h.1 = 0 ∧
      ∀ j, (Θ (((2 : ℝ) ^ j) • x.1)).toReal = target j := by
  obtain ⟨x, hx, _, hxh, hxm⟩ := realize_disjoint_ball_dyadic_profile Θ hbound hdiff hnr
    (normTarget := none) hsat hκ h hh w hw (fun _ ha => by cases ha) hdis target hmom
  exact ⟨x, hx, hxh, hxm⟩

/-- Realize the limiting dyadic modulars of positive unit vectors whose
overlap with one named positive vector tends to zero. -/
theorem exists_disjoint_unit_dyadic_profile_of_isSaturated
    {κ : Cardinal.{u}} (hsat : IsSaturated M κ) (hκ : 1 < κ)
    (h : ClosedBall E r) (hh : 0 ≤ h.1)
    (w : ℕ → ClosedBall E 1) (hw : ∀ k, 0 ≤ (w k).1) (hnorm : ∀ k, ‖(w k).1‖ = 1)
    (hdis : Tendsto (fun k => ‖(w k).1 ⊓ h.1‖) atTop (𝓝 0))
    (target : ℕ → ℝ)
    (hmom : ∀ j, Tendsto (fun k => (Θ (((2 : ℝ) ^ j) • (w k).1)).toReal) atTop (𝓝 (target j))) :
    ∃ x : ClosedBall E 1, 0 ≤ x.1 ∧ ‖x.1‖ = 1 ∧ x.1 ⊓ h.1 = 0 ∧
      ∀ j, (Θ (((2 : ℝ) ^ j) • x.1)).toReal = target j := by
  have hnorm' : ∀ a, some (1 : ℝ) = some a → Tendsto (fun k => ‖(w k).1‖) atTop (𝓝 a) := by
    intro a ha
    cases ha
    simpa only [hnorm] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
  obtain ⟨x, hx, hxn, hxh, hxm⟩ := realize_disjoint_ball_dyadic_profile Θ hbound hdiff r.pos
    hsat hκ h hh w hw hnorm' hdis target hmom
  exact ⟨x, hx, hxn 1 rfl, hxh, hxm⟩

end

end NakanoLattices
