import Axioms2.PartitionCorrection
import NakanoLattices.MeasureAlgebras.BooleanNakanoEventPieces
import NakanoLattices.Signatures.BooleanNakanoPartition
import Mathlib.Order.Atoms

/-! The scheduled fragmentation family on the original Boolean balls. -/

namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing ContinuousLogic GurarijBanachLattice
  Nakano.ContinuousLogic Nakano.ContinuousLogic.NakanoTheory BanachLatticeTheory
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

variable {C : Type*} [BooleanAlgebra C] {cSup : (ℕ → C) → C}
  {hcSup : ∀ a, IsLUB (Set.range a) (cSup a)}
  {m : BooleanSigmaMeasureData C cSup} {p : BooleanNakanoExponent cSup hcSup}

local notation "X" => BooleanNakanoSpace m p
local notation "M" => booleanNakanoModular cSup hcSup m

private theorem eventAbsPiece_component_defects (x : X) (e : C) :
    ‖eventAbsPiece x e - (eventAbsPiece x e ⊓ x)‖ ≤ ‖|x| - x‖ ∧
      ‖eventAbsPiece x e ⊓ (x - eventAbsPiece x e)‖ ≤ ‖|x| - x‖ := by
  let y := eventAbsPiece x e
  change ‖y - (y ⊓ x)‖ ≤ ‖|x| - x‖ ∧ ‖y ⊓ (x - y)‖ ≤ ‖|x| - x‖
  have hy : y ≤ |x| := eventAbsPiece_le_abs x e
  have hzero : (|x| - y) ⊓ y = 0 := by
    rw [← eventAbsPiece_add_compl x e]
    change (y + eventAbsPiece x eᶜ - y) ⊓ y = 0
    rw [add_sub_cancel_left, inf_comm]
    exact eventAbsPiece_compl_inf x e
  constructor
  · have h := norm_inf_sub_inf_le_norm |x| x y
    rwa [inf_eq_right.mpr hy, inf_comm x y] at h
  · have h := norm_inf_sub_inf_le_norm (x - y) (|x| - y) y
    rwa [hzero, sub_zero, sub_sub_sub_cancel_right, inf_comm (x - y) y, ← norm_neg (x - |x|), neg_sub] at h

variable (L : LanguageParameters) (hL : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)

local notation "P" => (originalBallStructure (m := m) L hL).toPrestructure

private theorem reduct_realize {arity : ℕ} {Γ : Context banachLatticeSignature arity} {sort : BallRadius}
    (term : Term banachLatticeSignature Γ sort) (a : Prestructure.Assignment P Γ) :
    (term.realize (banachLatticeReduct L P) a).1 =
      (term.realize (standardBanachLatticeStructure (E := X)).toPrestructure a).1 := rfl

private theorem raw_decomposition_eq {n N : BallRadius} (h : n + n ≤ N)
    (a : Prestructure.Assignment P (fragmentationTargetContext (parameters := L) n)) :
    rawFragmentationDecompositionValue L h P a =
      ‖(a 2).1 - ((a 0).1 + (a 1).1)‖ +
      ‖|(a 2).1| - (a 2).1‖ + ‖|(a 0).1| - (a 0).1‖ +
      ‖(a 0).1 - ((a 0).1 ⊓ (a 2).1)‖ + ‖(a 0).1 ⊓ ((a 2).1 - (a 0).1)‖ +
      ‖|(a 2).1| - (a 2).1‖ + ‖|(a 1).1| - (a 1).1‖ +
      ‖(a 1).1 - ((a 1).1 ⊓ (a 2).1)‖ + ‖(a 1).1 ⊓ ((a 2).1 - (a 1).1)‖ +
      ‖(a 0).1 ⊓ (a 1).1‖ := by
  unfold rawFragmentationDecompositionValue
  simp [Fin.sum_univ_succ, fragmentationNormTerm, originalBallStructure_rawNormValue,
    BanachLatticeTerm.realize_toNakano, reduct_realize, Context.Variable.lookup]
  ring

private theorem exists_fragmentationTarget_le
    (hatomless : ∀ a : C, a ≠ ⊥ → ∃ b : C, ⊥ < b ∧ b < a)
    (weight : InteriorDyadicWeight) {n N : BallRadius} (h : n + n ≤ N)
    (a : Prestructure.Assignment P (fragmentationOuterContext (parameters := L) n)) :
    ∃ target : Prestructure.Assignment P (fragmentationTargetContext (parameters := L) n),
      Context.dropPrepend P (fragmentationWitnessSorts (parameters := L) n) target = a ∧
      rawFragmentationDecompositionValue L h P target + rawFragmentationBalanceValue L weight P target ≤
        7 * ‖|(a 0).1| - (a 0).1‖ := by
  let x : X := (a 0).1
  let τ : ℝ := weight.1.value
  have hτ₀ : 0 ≤ τ := by dsimp [τ]; exact_mod_cast weight.2.1.le
  have hτ₁ : τ ≤ 1 := by dsimp [τ]; exact_mod_cast weight.2.2.le
  obtain ⟨e, _, hyMod, hzMod⟩ := exists_eventAbsPiece_modular_split x hatomless hτ₀ hτ₁
  let y := eventAbsPiece x e
  let z := eventAbsPiece x eᶜ
  let yBall : ClosedBall X n := ⟨y, (norm_eventAbsPiece_le x e).trans (a 0).2⟩
  let zBall : ClosedBall X n := ⟨z, (norm_eventAbsPiece_le x eᶜ).trans (a 0).2⟩
  let target : Prestructure.Assignment P (fragmentationTargetContext (parameters := L) n) :=
    Fin.cons yBall (Fin.cons zBall a)
  have hbal : rawFragmentationBalanceValue L weight P target = 0 := by
    simp only [rawFragmentationBalanceValue, originalBallStructure_rawModularValue]
    change |(M y.scalar p.scalar).toReal - τ * (M x.scalar p.scalar).toReal| +
      |(M z.scalar p.scalar).toReal - (1 - τ) * (M x.scalar p.scalar).toReal| = 0
    rw [hyMod, hzMod, sub_self, sub_self, abs_zero, add_zero]
  refine ⟨target, rfl, ?_⟩
  rw [hbal, add_zero, raw_decomposition_eq]
  change ‖x - (y + z)‖ + ‖|x| - x‖ + ‖|y| - y‖ + ‖y - (y ⊓ x)‖ + ‖y ⊓ (x - y)‖ +
    ‖|x| - x‖ + ‖|z| - z‖ + ‖z - (z ⊓ x)‖ + ‖z ⊓ (x - z)‖ + ‖y ⊓ z‖ ≤ 7 * ‖|x| - x‖
  have hy₀ : 0 ≤ y := eventAbsPiece_nonneg x e
  have hz₀ : 0 ≤ z := eventAbsPiece_nonneg x eᶜ
  have hsum : y + z = |x| := eventAbsPiece_add_compl x e
  have hinf : y ⊓ z = 0 := eventAbsPiece_compl_inf x e
  obtain ⟨hy₁, hy₂⟩ := eventAbsPiece_component_defects x e
  obtain ⟨hz₁, hz₂⟩ := eventAbsPiece_component_defects x eᶜ
  change ‖y - (y ⊓ x)‖ ≤ ‖|x| - x‖ at hy₁
  change ‖y ⊓ (x - y)‖ ≤ ‖|x| - x‖ at hy₂
  change ‖z - (z ⊓ x)‖ ≤ ‖|x| - x‖ at hz₁
  change ‖z ⊓ (x - z)‖ ≤ ‖|x| - x‖ at hz₂
  rw [hsum, show ‖x - |x|‖ = ‖|x| - x‖ from norm_sub_rev _ _, hinf,
    abs_of_nonneg hy₀, abs_of_nonneg hz₀, sub_self, sub_self, norm_zero]
  linarith

/-- Atomlessness of the original event algebra gives every scheduled
fragmentation sentence on the original cut balls. -/
theorem originalBallStructure_models_fragmentationTheory
    (hatomless : ∀ a : C, a ≠ ⊥ → ∃ b : C, ⊥ < b ∧ b < a) :
    Theory.Models (fragmentationTheory L standardFragmentationGuardSchedule) P := by
  rintro _ ⟨⟨weight, n, N, h, ε, ρ⟩, rfl⟩
  rw [FragmentationAxiom.condition_satisfiedBy_iff]
  rintro a ⟨hpos, _⟩
  simp only [standardFragmentationGuardSchedule, originalBallStructure_rawNormValue,
    originalBallStructure_fragmentationPositivityGuardTerm_val] at hpos
  obtain ⟨target, hdrop, htarget⟩ := exists_fragmentationTarget_le L hL hatomless weight h a
  have htargetRho : rawFragmentationDecompositionValue L h P target +
      rawFragmentationBalanceValue L weight P target ≤ (ρ.value : ℝ) := by
    apply le_of_lt
    calc
      _ ≤ 7 * ‖|(a 0).1| - (a 0).1‖ := htarget
      _ < 7 * ((standardFragmentationGuardRadius weight n N ε ρ).value : ℝ) :=
        mul_lt_mul_of_pos_left hpos (by norm_num)
      _ = (ρ.value : ℝ) := seven_mul_standardFragmentationGuardRadius weight n N ε ρ
  unfold fragmentationResidualFormula
  have hle := Formula.iInfList_realize_le
    (fragmentationWitnessSorts (parameters := L) n) (fragmentationOuterContext (parameters := L) n)
    (Formula.rawExcess (Connective.rawSumBound (fragmentationTargetBounds L h))
      ρ.value (fragmentationTargetFormula L weight h)) P target
  rw [hdrop] at hle
  have hexcess : (Formula.rawExcess
      (Connective.rawSumBound (fragmentationTargetBounds L h))
      ρ.value (fragmentationTargetFormula L weight h)).realize P target = trueValue := by
    rw [Formula.realize_rawExcess, Connective.rawExcess_eq_trueValue_iff]
    simp only [Matrix.cons_val_zero]
    rw [fragmentationTargetFormula_scaledValue]
    exact htargetRho
  exact le_antisymm (hle.trans_eq hexcess) bot_le

/-- The half-weight sentences give arbitrarily accurate components with half
the modular, directly on the original ball containing the positive vector. -/
theorem exists_approx_half_component_of_models_fragmentationTheory
    (hfrag : Theory.Models (fragmentationTheory L standardFragmentationGuardSchedule) P)
    {n : BallRadius} (a : ClosedBall X n) (ha : 0 ≤ a.1)
    (hmass : 0 < (cutModular a.1).toReal) {η : ℝ} (hη : 0 < η) :
    ∃ y : ClosedBall X n,
      ‖|y.1| - y.1‖ + ‖y.1 - (y.1 ⊓ a.1)‖ ≤ η ∧
      ‖y.1 ⊓ (a.1 - y.1)‖ ≤ η ∧
      |(cutModular y.1).toReal - (cutModular a.1).toReal / 2| < η := by
  let weight : InteriorDyadicWeight := ⟨⟨1, 1, by norm_num⟩, by norm_num [DyadicWeight.value]⟩
  have hweight : (weight.1.value : ℝ) = 1 / 2 := by norm_num [weight, DyadicWeight.value]
  obtain ⟨q, hq₀, hq⟩ := exists_rat_btwn hmass
  obtain ⟨r, hr₀, hr⟩ := exists_rat_btwn (half_pos hη)
  let ε : PositiveRational := ⟨q, by exact_mod_cast hq₀⟩
  let ρ : PositiveRational := ⟨r, by exact_mod_cast hr₀⟩
  let hN := le_refl (n + n)
  let schedule := standardFragmentationGuardSchedule
  have hclause := (FragmentationAxiom.condition_satisfiedBy_iff L schedule weight
    n (n + n) hN ε ρ P).mp (hfrag _ ⟨.atTolerance weight n (n + n) hN ε ρ, rfl⟩) (fun _ => a)
  have hres := hclause (by
    constructor
    · simp only [originalBallStructure_rawNormValue,
        originalBallStructure_fragmentationPositivityGuardTerm_val]
      rw [abs_of_nonneg ha, sub_self, norm_zero]
      exact PositiveRational.realValue_pos _
    · rw [originalBallStructure_rawModularValue]
      change max ((q : ℝ) - (cutModular a.1).toReal) 0 < _
      rw [max_eq_right (sub_nonpos.mpr hq.le)]
      exact PositiveRational.realValue_pos _)
  obtain ⟨ξ, hdrop, hξ⟩ := exists_fragmentationTarget_lt_add_of_residual L
    weight hN ρ P (fun _ => a) hres (η / 2) (half_pos hη)
  have hwhole : ξ 2 = a := congrFun hdrop 0
  rw [raw_decomposition_eq] at hξ
  simp only [rawFragmentationBalanceValue, originalBallStructure_rawModularValue, hweight, hwhole] at hξ
  have hhalf : (1 / 2 : ℝ) * (cutModular a.1).toReal = (cutModular a.1).toReal / 2 := by ring
  rw [hhalf] at hξ
  have htotal : (ρ.value : ℝ) + η / 2 < η := by change (r : ℝ) + η / 2 < η; linarith
  refine ⟨ξ 0, ?_, ?_, ?_⟩
  all_goals linarith only [hξ, htotal, abs_nonneg ((cutModular (ξ 0).1).toReal -
    (cutModular a.1).toReal / 2), abs_nonneg ((cutModular (ξ 1).1).toReal -
    (1 - 1 / 2) * (cutModular a.1).toReal), norm_nonneg (a.1 - ((ξ 0).1 + (ξ 1).1)),
    norm_nonneg (|a.1| - a.1), norm_nonneg (|(ξ 0).1| - (ξ 0).1),
    norm_nonneg ((ξ 0).1 - ((ξ 0).1 ⊓ a.1)), norm_nonneg ((ξ 0).1 ⊓ (a.1 - (ξ 0).1)),
    norm_nonneg (|(ξ 1).1| - (ξ 1).1), norm_nonneg ((ξ 1).1 - ((ξ 1).1 ⊓ a.1)),
    norm_nonneg ((ξ 1).1 ⊓ (a.1 - (ξ 1).1)), norm_nonneg ((ξ 0).1 ⊓ (ξ 1).1)]

private theorem le_or_ge_below_atom {e : C} (he : IsAtom e)
    {a b x : X} (hx : 0 ≤ x) (hs : booleanScalarSupport cSup hcSup x.scalar = e)
    (ha : 0 ≤ a) (hax : a ≤ x) (hb : 0 ≤ b) (hbx : b ≤ x) : a ≤ b ∨ b ≤ a := by
  let σ (w : X) := booleanScalarSupport cSup hcSup w.scalar
  have hdis (u v : X) : LatticeDisjoint u v ↔ σ u ⊓ σ v = ⊥ :=
    latticeDisjoint_iff_booleanScalarSupport_inf_eq_bot cSup hcSup scalar
      (fun _ _ h => scalar_le_iff.mpr h) (fun _ _ h => ext h) scalar_zero scalar_abs scalar_inf u v
  have hatom {w : X} (hw : 0 ≤ w) (hwx : w ≤ x) (hwne : w ≠ 0) : σ w = e := by
    apply (he.le_iff_eq (fun h => hwne (LatticeDisjoint.eq_zero_of_self
      ((hdis w w).mpr (by rw [h, inf_idem]))))).mp
    rw [← hs]
    simp only [σ, booleanScalarSupport_eq_abs_cut_zero, ← scalar_abs, abs_of_nonneg hw, abs_of_nonneg hx]
    exact (scalar_le_iff.mpr hwx) 0
  by_contra h
  push Not at h
  let d := a - b
  have hp : d⁺ ≤ x := sup_le ((sub_le_self a hb).trans hax) hx
  have hn : d⁻ ≤ x := by
    change (-(a - b)) ⊔ 0 ≤ x
    rw [neg_sub]
    exact sup_le ((sub_le_self b ha).trans hbx) hx
  have hpne : d⁺ ≠ 0 := fun hz => h.1 (sub_nonpos.mp (le_sup_left.trans_eq hz))
  have hnne : d⁻ ≠ 0 := fun hz => h.2 (sub_nonpos.mp
    ((show b - a ≤ d⁻ from by rw [show b - a = -d by simp [d]]; exact le_sup_left).trans_eq hz))
  have hbot := (hdis d⁺ d⁻).mp (LatticeDisjoint.posPart_negPart d)
  rw [hatom (posPart_nonneg d) hp hpne, hatom (negPart_nonneg d) hn hnne, inf_idem] at hbot
  exact he.1 hbot

/-- A mass-one atom obstructs the half-weight splitting sentences. Clipping
and rounding a proposed component puts it near either zero or the entire atom. -/
theorem originalBallStructure_not_models_fragmentationTheory_of_unit_atom {e : C}
    (he : IsAtom e) (hmass : m.mass e = 1) :
    ¬ Theory.Models (fragmentationTheory L standardFragmentationGuardSchedule) P := by
  intro hmodels
  let x : X := ⟨booleanScalarIndicator cSup hcSup e,
    (booleanNakanoModular_indicator cSup hcSup m e p.scalar).trans_lt
      (hmass ▸ ENNReal.one_lt_top)⟩
  have hx : 0 ≤ x := by
    apply scalar_le_iff.mp
    intro q
    change (booleanScalarConst cSup hcSup 0).cut q ≤ (booleanScalarIndicator cSup hcSup e).cut q
    rw [booleanScalarConst_cut, booleanScalarIndicator_cut]
    by_cases hq : q < 0 <;> simp [hq]
  have hmod : cutModular x = 1 := (booleanNakanoModular_indicator cSup hcSup m e p.scalar).trans hmass
  have hs : booleanScalarSupport cSup hcSup x.scalar = e := booleanScalarSupport_indicator cSup hcSup e
  let a : ClosedBall X 1 := ⟨x, by simpa using (norm_le_one_iff_modular_le_one x).mpr hmod.le⟩
  let D : ℝ := (modularBound L ((1 : BallRadius) + 1) : ℝ) / ((1 : BallRadius) : ℕ)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let η : ℝ := 1 / (16 * (D + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hid : 16 * (D + 1) * η = 1 := by
    dsimp [η]
    field_simp
  have hsmall : D * (4 * η) + η < 1 / 2 := by nlinarith [mul_nonneg hD hη.le]
  obtain ⟨y, hclip, hcomp, hbalance⟩ := exists_approx_half_component_of_models_fragmentationTheory L hL
    hmodels a hx (by change 0 < (cutModular x).toReal; rw [hmod, ENNReal.toReal_one]; norm_num) hη
  let z := (y.1 ⊔ 0) ⊓ x
  have hz : 0 ≤ z := le_inf le_sup_right hx
  have hzx : z ≤ x := inf_le_right
  have hez : ‖y.1 - z‖ ≤ η := (Axioms2.componentClipping_norm_le y.1 x).trans hclip
  have he' : ‖z - y.1‖ ≤ η := by rwa [norm_sub_rev]
  have he'' : ‖(x - z) - (x - y.1)‖ ≤ η := by
    rw [show (x - z) - (x - y.1) = y.1 - z by abel]
    exact hez
  have hinf : ‖z ⊓ (x - z)‖ ≤ 3 * η := by
    have h := (norm_le_norm_sub_add (z ⊓ (x - z)) (y.1 ⊓ (x - y.1))).trans
      (add_le_add (norm_inf_sub_inf_le_add_norm _ _ _ _) hcomp)
    linarith
  have hend : ∃ b : ClosedBall X 1, (b.1 = 0 ∨ b.1 = x) ∧ ‖y.1 - b.1‖ ≤ 4 * η := by
    rcases le_or_ge_below_atom he hx hs hz hzx (sub_nonneg.mpr hzx) (sub_le_self _ hz) with h | h
    · rw [inf_eq_left.mpr h] at hinf
      refine ⟨⟨0, by simp⟩, Or.inl rfl, ?_⟩
      simpa only [sub_zero] using
        (norm_le_norm_sub_add y.1 z).trans (by linarith)
    · rw [inf_eq_right.mpr h] at hinf
      refine ⟨a, Or.inr rfl, ?_⟩
      change ‖y.1 - x‖ ≤ 4 * η
      have h := norm_sub_le_norm_sub_add_norm_sub y.1 z x
      rw [norm_sub_rev z x] at h
      linarith
  obtain ⟨b, hb, hnear⟩ := hend
  have hlip := (abs_cutModular_toReal_sub_le_on_ball L hL 1 y b).trans
    (mul_le_mul_of_nonneg_left hnear hD)
  change |(cutModular y.1).toReal - (cutModular b.1).toReal| ≤ D * (4 * η) at hlip
  change |(cutModular y.1).toReal - (cutModular x).toReal / 2| < η at hbalance
  rw [hmod, ENNReal.toReal_one] at hbalance
  have hzmod : cutModular (0 : X) = 0 := booleanNakanoModular_zero cSup hcSup m p.scalar
  rcases hb with hb | hb
  · rw [hb, hzmod, ENNReal.toReal_zero] at hlip
    linarith [(abs_le.mp hlip).2, (abs_lt.mp hbalance).1]
  · rw [hb, hmod, ENNReal.toReal_one] at hlip
    linarith [(abs_le.mp hlip).1, (abs_lt.mp hbalance).2]

end
end NakanoLattices.BooleanNakanoSpace
