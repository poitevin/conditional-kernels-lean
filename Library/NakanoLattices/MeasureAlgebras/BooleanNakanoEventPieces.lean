import NakanoLattices.MeasureAlgebras.BooleanAtomlessSplitting
import NakanoLattices.MeasureAlgebras.BooleanNakanoCompleteness
import NakanoLattices.MeasureAlgebras.BooleanNakanoProjections
import NakanoLattices.MeasureAlgebras.BooleanWeightedEvents
import NakanoLattices.Signatures.BooleanExponentLawSupport
import NakanoLattices.Signatures.BooleanModularRigidity

/-! Components on original events and exact splitting of their modular mass. -/

namespace NakanoLattices.BooleanNakanoSpace

open GurarijBanachLattice MeasureTheory Set
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

variable {C : Type*} [BooleanAlgebra C] {cSup : (ℕ → C) → C}
  {hcSup : ∀ a, IsLUB (range a) (cSup a)}
  {m : BooleanSigmaMeasureData C cSup} {p : BooleanNakanoExponent cSup hcSup}

local notation "X" => BooleanNakanoSpace m p
local notation "S" => IntrinsicRationalScalar C ⊥ ⊤
local notation "Θ" => booleanNakanoModular cSup hcSup m

private abbrev pointValue : (Fin 3 → ℝ) → ℝ := Function.eval 0
private abbrev pointExponent : (Fin 3 → ℝ) → ℝ := Function.eval 1
private abbrev pointIndicator : (Fin 3 → ℝ) → ℝ := Function.eval 2
private abbrev pointAbs (z : Fin 3 → ℝ) : ℝ := |pointValue z|
private abbrev eventSet := pointIndicator ⁻¹' Ioi (0 : ℝ)

private theorem measurable_pointValue : Measurable pointValue := measurable_pi_apply 0
private theorem measurable_pointExponent : Measurable pointExponent := measurable_pi_apply 1
private theorem measurable_pointAbs : Measurable pointAbs := measurable_pointValue.abs
private theorem measurableSet_eventSet : MeasurableSet eventSet := measurable_pi_apply 2 measurableSet_Ioi

private def eventEvaluation (x : X) (e : C) : SigmaBooleanEvaluation (Fin 3 → ℝ) C cSup :=
  intrinsicJointBorel cSup hcSup (![x.scalar, p.scalar, booleanScalarIndicator cSup hcSup e] : Fin 3 → S)

local notation "eval[" x ", " e " | " f ", " hf "]" =>
  (coordinateScalar (eventEvaluation x e) hcSup f hf).toRational

variable (x : BooleanNakanoSpace m p) (e : C)

private theorem eval_pointValue : eval[x, e | pointValue, measurable_pointValue] = x.scalar := by
  apply IntrinsicRationalScalar.ext
  intro q
  exact intrinsicJointBorel_coordinateCut cSup hcSup
    (![x.scalar, p.scalar, booleanScalarIndicator cSup hcSup e] : Fin 3 → S) 0 q

private theorem eval_pointExponent : eval[x, e | pointExponent, measurable_pointExponent] = p.scalar := by
  apply IntrinsicRationalScalar.ext
  intro q
  exact intrinsicJointBorel_coordinateCut cSup hcSup
    (![x.scalar, p.scalar, booleanScalarIndicator cSup hcSup e] : Fin 3 → S) 1 q

private theorem eval_pointAbs : eval[x, e | pointAbs, measurable_pointAbs] = |x|.scalar := by
  rw [scalar_abs, ← eval_pointValue x e, booleanScalarAbs_coordinate]

private theorem value_eventSet : (eventEvaluation x e).value eventSet measurableSet_eventSet = e := by
  have h := intrinsicJointBorel_coordinateCut cSup hcSup
    (![x.scalar, p.scalar, booleanScalarIndicator cSup hcSup e] : Fin 3 → S) 2 0
  change (eventEvaluation x e).value (pointIndicator ⁻¹' Ioi ((0 : ℚ) : ℝ)) _ =
    (booleanScalarIndicator cSup hcSup e).cut 0 at h
  simpa using h

private theorem value_compl_eventSet : (eventEvaluation x e).value eventSetᶜ measurableSet_eventSet.compl = eᶜ := by
  rw [(eventEvaluation x e).map_compl eventSet measurableSet_eventSet, value_eventSet]

private theorem piece_coordinate :
    booleanScalarPositivePartOn e |x|.scalar =
      eval[x, e | eventSet.indicator pointAbs, measurable_pointAbs.indicator measurableSet_eventSet] := by
  have h := booleanScalarPositivePartOn_coordinate cSup hcSup (eventEvaluation x e) measurableSet_eventSet
    pointAbs measurable_pointAbs (fun z => abs_nonneg (pointValue z))
  rw [value_eventSet, eval_pointAbs] at h
  exact h

private theorem compl_piece_coordinate :
    booleanScalarPositivePartOn eᶜ |x|.scalar =
      eval[x, e | eventSetᶜ.indicator pointAbs, measurable_pointAbs.indicator measurableSet_eventSet.compl] := by
  have h := booleanScalarPositivePartOn_coordinate cSup hcSup (eventEvaluation x e)
    measurableSet_eventSet.compl pointAbs measurable_pointAbs (fun z => abs_nonneg (pointValue z))
  rw [value_compl_eventSet, eval_pointAbs] at h
  exact h

private theorem abs_piece_scalar_le :
    booleanScalarAbs cSup hcSup (booleanScalarPositivePartOn e |x|.scalar) ≤
      booleanScalarAbs cSup hcSup x.scalar := by
  rw [piece_coordinate x e, ← eval_pointValue x e, booleanScalarAbs_coordinate, booleanScalarAbs_coordinate]
  apply coordinateScalar_le_of_le
  intro z
  by_cases hz : z ∈ eventSet <;> simp [hz, pointAbs]

/-- The component of the absolute value of a cut vector on an original event. -/
def eventAbsPiece : X :=
  ⟨booleanScalarPositivePartOn e |x|.scalar,
    (booleanNakanoModular_mono_abs cSup hcSup m _ _ p.scalar (abs_piece_scalar_le x e)).trans_lt
      x.finite_modular⟩

theorem scalar_eventAbsPiece : (eventAbsPiece x e).scalar = booleanScalarPositivePartOn e |x|.scalar := rfl

theorem eventAbsPiece_nonneg : 0 ≤ eventAbsPiece x e := by
  apply scalar_le_iff.mp
  rw [scalar_eventAbsPiece, scalar_zero]
  intro q
  rw [booleanScalarConst_cut]
  by_cases hq : q < 0
  · have h : (q : ℝ) < 0 := Rat.cast_lt_zero.mpr hq
    simp [booleanScalarPositivePartOn, hq, h]
  · have h : ¬(q : ℝ) < 0 := fun h => hq (Rat.cast_lt_zero.mp h)
    simp [h]

theorem eventAbsPiece_le_abs : eventAbsPiece x e ≤ |x| := by
  apply scalar_le_iff.mp
  rw [← abs_of_nonneg (eventAbsPiece_nonneg x e), scalar_abs, scalar_abs]
  exact abs_piece_scalar_le x e

theorem norm_eventAbsPiece_le : ‖eventAbsPiece x e‖ ≤ ‖x‖ :=
  HasSolidNorm.solid (by
    rw [abs_of_nonneg (eventAbsPiece_nonneg x e)]
    exact eventAbsPiece_le_abs x e)

theorem support_eventAbsPiece_le :
    booleanScalarSupport cSup hcSup (eventAbsPiece x e).scalar ≤ e := by
  rw [booleanScalarSupport_eq_abs_cut_zero, ← scalar_abs, abs_of_nonneg (eventAbsPiece_nonneg x e),
    scalar_eventAbsPiece]
  exact inf_le_left

theorem eventAbsPiece_compl_inf : eventAbsPiece x e ⊓ eventAbsPiece x eᶜ = 0 := by
  have hd := latticeDisjoint_of_booleanScalarSupport_inf_eq_bot cSup hcSup (fun y : X => y.scalar)
    (fun _ _ h => scalar_le_iff.mpr h) (fun _ _ h => ext h) scalar_zero scalar_abs
    (f := eventAbsPiece x e) (g := eventAbsPiece x eᶜ)
    (le_bot_iff.mp ((inf_le_inf (support_eventAbsPiece_le x e)
      (support_eventAbsPiece_le x eᶜ)).trans_eq inf_compl_eq_bot))
  change |eventAbsPiece x e| ⊓ |eventAbsPiece x eᶜ| = 0 at hd
  simpa only [abs_of_nonneg (eventAbsPiece_nonneg x e), abs_of_nonneg (eventAbsPiece_nonneg x eᶜ)] using hd

theorem eventAbsPiece_add_compl : eventAbsPiece x e + eventAbsPiece x eᶜ = |x| := by
  apply ext
  rw [scalar_add, scalar_eventAbsPiece, scalar_eventAbsPiece, piece_coordinate x e,
    compl_piece_coordinate x e, ← eval_pointAbs x e, booleanScalarAdd_coordinate]
  have he : (fun z => eventSet.indicator pointAbs z + eventSetᶜ.indicator pointAbs z) = pointAbs := by
    funext z
    by_cases hz : z ∈ eventSet <;> simp [hz]
  apply IntrinsicRationalScalar.ext
  intro q
  simp only [IntrinsicRealScalar.toRational, coordinateScalar, he]

private def cutModularWeight : S :=
  intrinsicJointBorelApply cSup hcSup ![x.scalar, p.scalar]
    intrinsicVariablePowerGate continuous_intrinsicVariablePowerGate.measurable

private theorem measurable_weightValue : Measurable (fun z => pointAbs z ^ max 1 (pointExponent z)) := by
  change Measurable (intrinsicVariablePowerGate ∘ (fun z => ![pointValue z, pointExponent z]))
  apply continuous_intrinsicVariablePowerGate.measurable.comp
  apply measurable_pi_iff.mpr
  intro i
  fin_cases i
  · exact measurable_pointValue
  · exact measurable_pointExponent

private theorem cutModularWeight_coordinate :
    cutModularWeight x = eval[x, e | (fun z => pointAbs z ^ max 1 (pointExponent z)), measurable_weightValue] := by
  let F : Fin 2 → (Fin 3 → ℝ) → ℝ := ![pointValue, pointExponent]
  have hF (i : Fin 2) : Measurable (F i) := by
    fin_cases i
    · exact measurable_pointValue
    · exact measurable_pointExponent
  have h : (fun i => eval[x, e | F i, hF i]) = ![x.scalar, p.scalar] := by
    funext i
    fin_cases i
    · exact eval_pointValue x e
    · exact eval_pointExponent x e
  rw [cutModularWeight, ← h, intrinsicJointBorelApply_of_coordinate]
  rfl

private theorem cutModularWeight_posCut :
    (cutModularWeight x).cut 0 = booleanScalarSupport cSup hcSup x.scalar := by
  rw [cutModularWeight_coordinate x (⊤ : C), ← eval_pointValue x (⊤ : C),
    booleanScalarSupport_coordinate]
  change (eventEvaluation x ⊤).value
    ((fun z => pointAbs z ^ max 1 (pointExponent z)) ⁻¹' Ioi ((0 : ℚ) : ℝ))
    (measurable_weightValue measurableSet_Ioi) =
      (eventEvaluation x ⊤).value {z | pointValue z ≠ 0}
        (measurable_pointValue (measurableSet_singleton (0 : ℝ)).compl)
  congr 1
  ext z
  simp only [mem_preimage, mem_Ioi, mem_setOf_eq, Rat.cast_zero]
  constructor
  · intro h hz
    simp [pointAbs, hz, Real.zero_rpow (by positivity : max 1 (pointExponent z) ≠ 0)] at h
  · intro hz
    exact Real.rpow_pos_of_pos (abs_pos.mpr hz) _

/-- The modular of the component is the cut weight of its original event. -/
theorem modular_eventAbsPiece :
    Θ (eventAbsPiece x e).scalar p.scalar =
      booleanWeightedEventMass cSup hcSup m (cutModularWeight x) e := by
  have hw := booleanScalarPositivePartOn_coordinate cSup hcSup (eventEvaluation x e) measurableSet_eventSet
    (fun z => pointAbs z ^ max 1 (pointExponent z)) measurable_weightValue
    (fun z => Real.rpow_nonneg (abs_nonneg (pointValue z)) _)
  rw [value_eventSet, ← cutModularWeight_coordinate x e] at hw
  rw [scalar_eventAbsPiece, piece_coordinate x e, ← eval_pointExponent x e,
    booleanNakanoModular_coordinate, booleanWeightedEventMass, hw, booleanPositiveIntegral_coordinate]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ eventSet
  · simp [hz, pointAbs]
  · simp [hz, Real.zero_rpow (by positivity : max 1 (pointExponent z) ≠ 0)]

/-- Split the modular of any cut vector in the prescribed proportions.
The two restrictions are taken on complementary original Boolean events. -/
theorem exists_eventAbsPiece_modular_split
    (hatomless : ∀ a : C, a ≠ ⊥ → ∃ b : C, ⊥ < b ∧ b < a) {τ : ℝ}
    (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) :
    ∃ e : C, e ≤ booleanScalarSupport cSup hcSup x.scalar ∧
      (Θ (eventAbsPiece x e).scalar p.scalar).toReal = τ * (Θ x.scalar p.scalar).toReal ∧
      (Θ (eventAbsPiece x eᶜ).scalar p.scalar).toReal = (1 - τ) * (Θ x.scalar p.scalar).toReal := by
  let w := cutModularWeight x
  let s := w.cut 0
  letI := principalIdealBooleanAlgebra s
  let ν := booleanWeightedMeasureData cSup hcSup m w
  have hsplit (a : Iic s) (ha : a ≠ ⊥) : ∃ b : Iic s, ⊥ < b ∧ b < a := by
    obtain ⟨b, hb, hba⟩ := hatomless a.1 (fun h => ha (Subtype.ext h))
    exact ⟨⟨b, hba.le.trans a.2⟩, hb, hba⟩
  have htotal : ν.mass ⊤ = Θ x.scalar p.scalar :=
    booleanWeightedEventMass_posCut cSup hcSup m w
  have hfin : ν.mass ⊤ < ∞ := htotal ▸ x.finite_modular
  have hτ : ENNReal.ofReal τ * Θ x.scalar p.scalar ≤ ν.mass ⊤ := by
    rw [htotal]
    simpa only [one_mul] using mul_le_mul_left (ENNReal.ofReal_le_one.mpr hτ₁) (Θ x.scalar p.scalar)
  obtain ⟨b, _, hb⟩ := exists_subevent_mass_eq _ (principalIdealCountableSup_isLUB cSup hcSup s)
    ν hsplit hfin hτ
  let e := b.1
  have hy : (Θ (eventAbsPiece x e).scalar p.scalar).toReal = τ * (Θ x.scalar p.scalar).toReal := by
    rw [modular_eventAbsPiece, show booleanWeightedEventMass cSup hcSup m w e = ν.mass b from rfl,
      hb, ENNReal.toReal_mul, ENNReal.toReal_ofReal hτ₀]
  refine ⟨e, ?_, hy, ?_⟩
  · rw [← cutModularWeight_posCut x]
    exact b.2
  have hdis : booleanScalarSupport cSup hcSup (eventAbsPiece x e).scalar ⊓
      booleanScalarSupport cSup hcSup (eventAbsPiece x eᶜ).scalar = ⊥ :=
    le_bot_iff.mp ((inf_le_inf (support_eventAbsPiece_le x e) (support_eventAbsPiece_le x eᶜ)).trans_eq inf_compl_eq_bot)
  have hadd := booleanNakanoModular_add_of_support_inf_eq_bot cSup hcSup m _ _ p.scalar hdis
  rw [← scalar_add, eventAbsPiece_add_compl, scalar_abs, booleanNakanoModular_abs] at hadd
  have hsum := congrArg ENNReal.toReal hadd
  rw [ENNReal.toReal_add (eventAbsPiece x e).finite_modular.ne (eventAbsPiece x eᶜ).finite_modular.ne, hy] at hsum
  linarith

/-- The modular of a projection is the weight of its original event. -/
theorem modular_eventProjection :
    cutModular (eventProjection e x) = booleanWeightedEventMass cSup hcSup m
      (booleanNakanoPower cSup hcSup x.scalar p.scalar) e := by
  rw [cutModular, ← booleanNakanoModular_abs cSup hcSup m, ← scalar_abs, scalar_abs_eventProjection]
  exact modular_eventAbsPiece x e

end
end NakanoLattices.BooleanNakanoSpace
