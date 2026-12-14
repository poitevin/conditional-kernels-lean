import Axioms2.ModelPartitionWitnesses

/-! Decode the scheduled fragmentation axiom at weight one half. -/

namespace Axioms2

open ContinuousLogic Nakano.ContinuousLogic Nakano.ContinuousLogic.NakanoTheory
open BanachLatticeTheory

noncomputable section

universe v

variable {parameters : LanguageParameters} {interval : WeightedDefect.ExponentInterval}
  {M : Structure.{0, 0, 0, v} (nakanoSignature parameters)}
  (hCore : Theory.Models (reconstructionTheory parameters interval) M.toPrestructure)
  [hcomplete : ∀ n, CompleteSpace (M.Carrier n)]

local notation "A" => modelReduct hCore
local notation "X" => ClosedBallModel.CompletedSeparatedDirectedPoint (modelReduct hCore)
local notation "embed" => ClosedBallModel.ballToCompletedSeparatedDirectedPoint (modelReduct hCore)

omit hcomplete in
theorem model_fragmentationTheory
    (hM : Theory.Models (theory parameters interval) M.toPrestructure) :
    Theory.Models (fragmentationTheory parameters standardFragmentationGuardSchedule)
      M.toPrestructure := by
  simp only [theory, models_sigmaNakanoScheduledCore_iff,
    models_sigmaNakanoScheduledLogConvexityCore_iff, models_sigmaNakanoScheduledWindowPinningCore_iff,
    models_sigmaNakanoScheduledFragmentationCore_iff] at hM
  tauto

private def halfWeight : InteriorDyadicWeight :=
  ⟨⟨1, 1, by norm_num⟩, by norm_num [DyadicWeight.value]⟩

private theorem halfWeight_realValue : (halfWeight.1.value : ℝ) = 1 / 2 := by
  norm_num [halfWeight, DyadicWeight.value]

private theorem model_exists_fragmentation_target
    (hfrag : Theory.Models (fragmentationTheory parameters standardFragmentationGuardSchedule)
      M.toPrestructure) {n : BallRadius} (a : M.Carrier n)
    (ha : 0 ≤ embed n a) (hpos : 0 < modelModular hCore (embed n a))
    {η : ℝ} (hη : 0 < η) :
    ∃ ξ : M.toPrestructure.Assignment (fragmentationTargetContext (parameters := parameters) n),
      ξ 2 = a ∧
      rawFragmentationDecompositionValue parameters (le_refl (n + n)) M.toPrestructure ξ +
        rawFragmentationBalanceValue parameters halfWeight M.toPrestructure ξ < η := by
  obtain ⟨q, hq₀, hq⟩ := exists_rat_btwn hpos
  obtain ⟨r, hr₀, hr⟩ := exists_rat_btwn (half_pos hη)
  let ε : PositiveRational := ⟨q, by exact_mod_cast hq₀⟩
  let ρ : PositiveRational := ⟨r, by exact_mod_cast hr₀⟩
  let hN := le_refl (n + n)
  let schedule := standardFragmentationGuardSchedule
  have hclause := (FragmentationAxiom.condition_satisfiedBy_iff parameters schedule halfWeight
    n (n + n) hN ε ρ M.toPrestructure).mp
    (hfrag _ ⟨.atTolerance halfWeight n (n + n) hN ε ρ, rfl⟩)
    (fun _ => a)
  have hres := hclause (by
    constructor
    · rw [model_positivity_guard_zero hCore n a ha]
      exact PositiveRational.realValue_pos _
    · change max ((q : ℝ) - rawModularValue parameters M.toPrestructure n a) 0 < _
      rw [← modelModular_ball hCore, max_eq_right (sub_nonpos.mpr hq.le)]
      exact PositiveRational.realValue_pos _)
  obtain ⟨ξ, hdrop, hξ⟩ := exists_fragmentationTarget_lt_add_of_residual parameters
    halfWeight hN ρ M.toPrestructure (fun _ => a) hres (η / 2) (half_pos hη)
  refine ⟨ξ, congrFun hdrop 0, hξ.trans ?_⟩
  change (r : ℝ) + η / 2 < η
  linarith

private def reconstructionEmbedding :
    Embedding (A).model.toPrestructure
      (standardBanachLatticeStructure (E := X)).toPrestructure := by
  letI : ∀ j, CompleteSpace ((A).model.Carrier j) := hcomplete
  exact (A).reconstructionIsomorphism.toEmbedding

private theorem reconstructionEmbedding_coe (n : BallRadius) (a : M.Carrier n) :
    ((reconstructionEmbedding hCore) n a).1 = embed n a :=
  rfl

private theorem model_norm_banachLatticeTerm {arity : ℕ}
    {Γ : Context banachLatticeSignature arity} {n : BallRadius}
    (t : Term banachLatticeSignature Γ n)
    (ξ : M.toPrestructure.Assignment Γ) :
    rawNormValue parameters M.toPrestructure n
        (t.realize (banachLatticeReduct parameters M.toPrestructure) ξ) =
      ‖(t.realize (standardBanachLatticeStructure (E := X)).toPrestructure
        ((reconstructionEmbedding hCore).mapAssignment ξ)).1‖ := by
  rw [modelRawNorm_eq hCore]
  change ‖((reconstructionEmbedding hCore) n (t.realize (A).model.toPrestructure ξ)).1‖ = _
  rw [(reconstructionEmbedding hCore).realize_term]

private theorem model_rawFragmentationDecompositionValue {n N : BallRadius}
    (hN : n + n ≤ N) (ξ : M.toPrestructure.Assignment
      (fragmentationTargetContext (parameters := parameters) n)) :
    let x := embed n (ξ 2)
    let y := embed n (ξ 0)
    let z := embed n (ξ 1)
    rawFragmentationDecompositionValue parameters hN M.toPrestructure ξ =
      ‖x - (y + z)‖ + ‖|x| - x‖ + ‖|y| - y‖ + ‖y - (y ⊓ x)‖ +
        ‖y ⊓ (x - y)‖ + ‖|x| - x‖ + ‖|z| - z‖ + ‖z - (z ⊓ x)‖ +
          ‖z ⊓ (x - z)‖ + ‖y ⊓ z‖ := by
  dsimp only
  have h₀ : embed (fragmentationTargetContext (parameters := parameters) n 0) (ξ 0) =
      embed n (ξ 0) := rfl
  have h₁ : embed (fragmentationTargetContext (parameters := parameters) n 1) (ξ 1) =
      embed n (ξ 1) := rfl
  have h₂ : embed (fragmentationTargetContext (parameters := parameters) n 2) (ξ 2) =
      embed n (ξ 2) := rfl
  unfold rawFragmentationDecompositionValue
  simp [Fin.sum_univ_succ, fragmentationNormTerm, BanachLatticeTerm.realize_toNakano,
    model_norm_banachLatticeTerm hCore, Context.Variable.lookup, Embedding.mapAssignment,
    reconstructionEmbedding_coe, h₀, h₁, h₂]
  abel

/-- Positive vectors of positive modular have arbitrarily accurate
two-piece decompositions whose modulars both approach half the total. -/
theorem model_exists_balanced_fragments_of_fragmentation
    (hfrag : Theory.Models (fragmentationTheory parameters standardFragmentationGuardSchedule)
      M.toPrestructure) (x : X) (hx : 0 ≤ x)
    (hpos : 0 < modelModular hCore x) {η : ℝ} (hη : 0 < η) :
    ∃ e : Fin 2 → X,
      ‖x - ∑ i, e i‖ ≤ 2 * η ∧
      (∀ i, ‖|e i| - e i‖ + ‖e i - (e i ⊓ x)‖ ≤ 2 * η) ∧
      (∀ i, ‖e i ⊓ (x - e i)‖ ≤ 2 * η) ∧
      (∀ i, |modelModular hCore (e i) - modelModular hCore x / 2| < η) := by
  obtain ⟨n, a, _, ha, _⟩ := model_exists_common_ball hCore x x
  obtain ⟨ξ, hξx, hξ⟩ := model_exists_fragmentation_target hCore hfrag a (ha ▸ hx) (ha ▸ hpos) hη
  let e : Fin 2 → X := ![embed n (ξ 0), embed n (ξ 1)]
  have hwhole : embed n (ξ 2) = x := by rw [hξx, ha]
  rw [model_rawFragmentationDecompositionValue hCore] at hξ
  simp only [rawFragmentationBalanceValue, halfWeight_realValue, ← modelModular_ball hCore,
    hwhole] at hξ
  have hy : embed n (ξ 0) = e 0 := rfl
  have hz : embed n (ξ 1) = e 1 := rfl
  rw [hy, hz] at hξ
  have hb₀ : 0 ≤ |modelModular hCore (e 0) - 1 / 2 * modelModular hCore x| := abs_nonneg _
  have hb₁ : 0 ≤ |modelModular hCore (e 1) - (1 - 1 / 2) * modelModular hCore x| := abs_nonneg _
  have hbalance₀ : 1 / 2 * modelModular hCore x = modelModular hCore x / 2 := by ring
  have hbalance₁ : (1 - 1 / 2) * modelModular hCore x = modelModular hCore x / 2 := by ring
  simp only [hbalance₀, hbalance₁] at hb₀ hb₁ hξ
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  all_goals first | rw [Fin.sum_univ_two] | (rw [Fin.forall_fin_two]; constructor)
  all_goals linarith only [hξ, hη, hb₀, hb₁,
    norm_nonneg (x - (e 0 + e 1)), norm_nonneg (|x| - x),
    norm_nonneg (|e 0| - e 0), norm_nonneg (e 0 - (e 0 ⊓ x)),
    norm_nonneg (e 0 ⊓ (x - e 0)), norm_nonneg (|e 1| - e 1),
    norm_nonneg (e 1 - (e 1 ⊓ x)), norm_nonneg (e 1 ⊓ (x - e 1)), norm_nonneg (e 0 ⊓ e 1)]

omit hCore in
/-- The seven-family theory also supplies the balanced fragmentation witnesses. -/
theorem model_exists_balanced_fragments
    (hM : Theory.Models (theory parameters interval) M.toPrestructure) :
    let hCore := models_reconstructionTheory_of_models hM
    let E := ClosedBallModel.CompletedSeparatedDirectedPoint (modelReduct hCore)
    ∀ (x : E), 0 ≤ x → 0 < modelModular hCore x → ∀ {η : ℝ}, 0 < η →
      ∃ e : Fin 2 → E,
        ‖x - ∑ i, e i‖ ≤ 2 * η ∧
        (∀ i, ‖|e i| - e i‖ + ‖e i - (e i ⊓ x)‖ ≤ 2 * η) ∧
        (∀ i, ‖e i ⊓ (x - e i)‖ ≤ 2 * η) ∧
        (∀ i, |modelModular hCore (e i) - modelModular hCore x / 2| < η) :=
  model_exists_balanced_fragments_of_fragmentation (models_reconstructionTheory_of_models hM)
    (model_fragmentationTheory hM)

end
end Axioms2
