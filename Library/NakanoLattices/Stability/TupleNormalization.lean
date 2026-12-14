import NakanoLattices.Stability.SignedPowers
import NakanoLattices.MeasureAlgebras.BooleanWeightedEvents
import Mathlib.Algebra.BigOperators.Option

/-! The common finite weight of §5.3 on the original support of a tuple. -/

namespace NakanoLattices

open MeasureTheory Nakano.ContinuousLogic Set
open scoped BigOperators ENNReal

noncomputable section

variable {C : Type*} [BooleanAlgebra C]
  (cSup : (ℕ → C) → C) (hcSup : ∀ u, IsLUB (range u) (cSup u))

local notation "S" => IntrinsicRationalScalar C ⊥ ⊤
local notation "support" => booleanScalarSupport cSup hcSup
local notation "power" => booleanNakanoPower cSup hcSup

/-- The density `|f|^p` is positive on exactly the original support of `f`. -/
theorem booleanNakanoPower_cut_zero (f p : S) : (power f p).cut 0 = support f := by
  let u : Fin 2 → S := ![f, p]
  let β := intrinsicJointBorel cSup hcSup u
  let x : (Fin 2 → ℝ) → ℝ := Function.eval 0
  let r : (Fin 2 → ℝ) → ℝ := Function.eval 1
  have hx : Measurable x := measurable_pi_apply _
  have hr : Measurable r := measurable_pi_apply _
  have hfx : (coordinateScalar β hcSup x hx).toRational = f :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut cSup hcSup u 0)
  have hpr : (coordinateScalar β hcSup r hr).toRational = p :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut cSup hcSup u 1)
  rw [← hfx, ← hpr, booleanNakanoPower_coordinate, booleanScalarSupport_coordinate]
  change β.value ((fun z => |x z| ^ max 1 (r z)) ⁻¹' Ioi ((0 : ℚ) : ℝ))
    ((hx.abs.pow (measurable_const.max hr)) measurableSet_Ioi) =
      β.value {z | x z ≠ 0} (hx (measurableSet_singleton (0 : ℝ)).compl)
  congr 1
  ext z
  simp only [Rat.cast_zero, mem_preimage, mem_Ioi, mem_setOf_eq]
  constructor
  · rintro h hz
    rw [hz, abs_zero, Real.zero_rpow (zero_lt_one.trans_le (le_max_left _ _)).ne'] at h
    exact (lt_irrefl 0) h
  · intro hz
    exact Real.rpow_pos_of_pos (abs_pos.mpr hz) _

namespace BooleanNakanoSpace

variable {cSup hcSup} {m : BooleanSigmaMeasureData C cSup}
  {p q : BooleanNakanoExponent cSup hcSup}

local notation "X" => BooleanNakanoSpace m p
local notation "Θ" => booleanNakanoModular cSup hcSup m

theorem exponentChange_support (f : X) :
    support (exponentChange p q f).scalar = support f.scalar := by
  rw [← booleanNakanoPower_cut_zero cSup hcSup (exponentChange p q f).scalar q.scalar,
    ← booleanNakanoPower_cut_zero cSup hcSup f.scalar p.scalar, exponentChange_scalar,
    booleanNakanoPower_signedExponentChange]

/-- The density `|f|^p` gives a measure on the actual events below `e`. -/
def weightOn (f : X) {e : C} (he : e ≤ support f.scalar) :
    letI := principalIdealBooleanAlgebra e
    BooleanSigmaMeasureData (Iic e) (principalIdealCountableSup cSup hcSup e) :=
  booleanWeightedMeasureDataOn cSup hcSup m (power f.scalar p.scalar)
    (he.trans_eq (booleanNakanoPower_cut_zero cSup hcSup f.scalar p.scalar).symm)

theorem weightOn_mass_support (f : X) :
    letI := principalIdealBooleanAlgebra (support f.scalar)
    (weightOn f le_rfl).mass ⊤ = Θ f.scalar p.scalar := by
  change booleanWeightedEventMass cSup hcSup m (power f.scalar p.scalar) (support f.scalar) = _
  rw [← booleanNakanoPower_cut_zero cSup hcSup f.scalar p.scalar, booleanWeightedEventMass_posCut]
  rfl

/-- Both weights are measures on the same relative algebra. The densities
agree before integration, so the equality holds on every original event. -/
theorem exponentChange_weightOn (f : X) {e : C} (he : e ≤ support f.scalar) :
    weightOn (exponentChange p q f) (e := e) (by rwa [exponentChange_support]) = weightOn f he := by
  unfold weightOn
  congr 1
  rw [exponentChange_scalar, booleanNakanoPower_signedExponentChange]

/-- The join is the pointwise maximum in any joint Borel evaluation. -/
theorem scalar_sup_in_coordinates {Z : Type*} [MeasurableSpace Z] (β : SigmaBooleanEvaluation Z C cSup)
    (f g : X) {x y : Z → ℝ} (hx : Measurable x) (hy : Measurable y)
    (hfx : f.scalar = (coordinateScalar β hcSup x hx).toRational)
    (hgy : g.scalar = (coordinateScalar β hcSup y hy).toRational) :
    (f ⊔ g).scalar = (coordinateScalar β hcSup (fun z => max (x z) (y z)) (hx.max hy)).toRational := by
  apply IntrinsicRationalScalar.ext
  intro t
  rw [scalar_sup_cut, hfx, hgy]
  change β.value (x ⁻¹' Ioi (t : ℝ)) (hx measurableSet_Ioi) ⊔
      β.value (y ⁻¹' Ioi (t : ℝ)) (hy measurableSet_Ioi) =
    β.value ((fun z => max (x z) (y z)) ⁻¹' Ioi (t : ℝ)) ((hx.max hy) measurableSet_Ioi)
  rw [← β.map_union hcSup _ _ (hx measurableSet_Ioi) (hy measurableSet_Ioi)]
  congr 1
  ext z
  change ((t : ℝ) < x z ∨ (t : ℝ) < y z) ↔ (t : ℝ) < max (x z) (y z)
  exact lt_max_iff.symm

private theorem modular_sup_le_add (f g : X) :
    Θ (f ⊔ g).scalar p.scalar ≤ Θ f.scalar p.scalar + Θ g.scalar p.scalar := by
  let u : Fin 3 → S := ![f.scalar, g.scalar, p.scalar]
  let β := intrinsicJointBorel cSup hcSup u
  let x : (Fin 3 → ℝ) → ℝ := Function.eval 0
  let y : (Fin 3 → ℝ) → ℝ := Function.eval 1
  let r : (Fin 3 → ℝ) → ℝ := Function.eval 2
  have hx : Measurable x := measurable_pi_apply _
  have hy : Measurable y := measurable_pi_apply _
  have hr : Measurable r := measurable_pi_apply _
  have hfx : (coordinateScalar β hcSup x hx).toRational = f.scalar :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut cSup hcSup u 0)
  have hgy : (coordinateScalar β hcSup y hy).toRational = g.scalar :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut cSup hcSup u 1)
  have hpr : (coordinateScalar β hcSup r hr).toRational = p.scalar :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut cSup hcSup u 2)
  rw [scalar_sup_in_coordinates β f g hx hy hfx.symm hgy.symm, ← hfx, ← hgy, ← hpr, booleanNakanoModular_coordinate,
    booleanNakanoModular_coordinate, booleanNakanoModular_coordinate]
  have measurablePower (v : (Fin 3 → ℝ) → ℝ) (hv : Measurable v) :
      Measurable (fun z => ENNReal.ofReal (|v z| ^ max 1 (r z))) :=
    (hv.abs.pow (measurable_const.max hr)).ennreal_ofReal
  rw [← lintegral_add_left (measurablePower x hx)]
  apply lintegral_mono
  intro z
  change ENNReal.ofReal (|max (x z) (y z)| ^ max 1 (r z)) ≤
    ENNReal.ofReal (|x z| ^ max 1 (r z)) + ENNReal.ofReal (|y z| ^ max 1 (r z))
  rcases le_total (x z) (y z) with h | h
  · rw [max_eq_right h]
    exact le_add_self
  · rw [max_eq_left h]
    exact le_self_add

private theorem modular_sup'_le_sum {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (g : ι → X) :
    Θ (s.sup' hs g).scalar p.scalar ≤ ∑ i ∈ s, Θ (g i).scalar p.scalar := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert i s hi ih =>
    by_cases h : s.Nonempty
    · rw [Finset.sup'_insert h, Finset.sum_insert hi]
      exact (modular_sup_le_add _ _).trans (add_le_add le_rfl (ih h))
    · have h' : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      subst s
      simp

variable {n : ℕ} (radii : Fin n → BallRadius)

/-- Normalize each declared ball to the unit ball. -/
def normalizedCoordinate (f : ∀ i, ClosedBall X (radii i)) (i : Fin n) : X :=
  ((((radii i : ℕ) : ℝ)⁻¹) • (f i).1)

/-- The join of the normalized absolute values, with zero for the empty tuple. -/
def tupleAnchor (f : ∀ i, ClosedBall X (radii i)) : X :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : Option (Fin n) =>
    i.elim 0 (fun j => |normalizedCoordinate radii f j|))

theorem tupleAnchor_nonneg (f : ∀ i, ClosedBall X (radii i)) : 0 ≤ tupleAnchor radii f :=
  Finset.le_sup' (fun i : Option (Fin n) => i.elim 0 (fun j => |normalizedCoordinate radii f j|))
    (Finset.mem_univ none)

theorem abs_normalizedCoordinate_le_tupleAnchor (f : ∀ i, ClosedBall X (radii i)) (i : Fin n) :
    |normalizedCoordinate radii f i| ≤ tupleAnchor radii f :=
  Finset.le_sup' (fun i : Option (Fin n) => i.elim 0 (fun j => |normalizedCoordinate radii f j|))
    (Finset.mem_univ (some i))

/-- The modular of the join is bounded by the sum of the unit-ball modulars. -/
theorem tupleAnchor_modular_le (f : ∀ i, ClosedBall X (radii i)) :
    Θ (tupleAnchor radii f).scalar p.scalar ≤ n := by
  let g := normalizedCoordinate radii f
  let u : Option (Fin n) → X := fun i => i.elim 0 (fun j => |g j|)
  calc
    _ ≤ ∑ i, Θ (u i).scalar p.scalar := modular_sup'_le_sum _ _ _
    _ = ∑ i, Θ (g i).scalar p.scalar := by
      rw [Fintype.sum_option]
      simp [u, booleanNakanoModular_abs]
    _ ≤ ∑ _ : Fin n, (1 : ℝ≥0∞) := by
      apply Finset.sum_le_sum
      intro i _
      have hr : (0 : ℝ) < (radii i : ℕ) := by exact_mod_cast (radii i).pos
      exact (norm_le_iff_modular_inv_smul_le_one (f i).1 hr).mp (f i).2
    _ = n := by simp

/-- The total common weight on the original support is at most the tuple length. -/
theorem tupleAnchor_weight_mass_le (f : ∀ i, ClosedBall X (radii i)) :
    let a := tupleAnchor radii f
    letI := principalIdealBooleanAlgebra (support a.scalar)
    (weightOn a le_rfl).mass ⊤ ≤ n := by
  dsimp only
  rw [weightOn_mass_support]
  exact tupleAnchor_modular_le radii f

/-- Both exponents give the same finite weight on the original support of the normalized tuple. -/
theorem tupleAnchor_commonWeight (q : BooleanNakanoExponent cSup hcSup)
    (f : ∀ i, ClosedBall X (radii i)) :
    let a := tupleAnchor radii f
    let e := support a.scalar
    letI := principalIdealBooleanAlgebra e
    weightOn (exponentChange p q a) (e := e) (exponentChange_support (q := q) a).ge =
        weightOn a le_rfl ∧ (weightOn a le_rfl).mass ⊤ ≤ n :=
  ⟨exponentChange_weightOn (tupleAnchor radii f) le_rfl, tupleAnchor_weight_mass_le radii f⟩

end BooleanNakanoSpace
end
end NakanoLattices
