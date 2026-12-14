import NakanoLattices.MeasureAlgebras.BooleanNakanoModular
import Mathlib.Topology.Order.Monotone

/-! Increasing limits under variable exponentiation on the original Boolean algebra. -/

namespace NakanoLattices

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

variable {C : Type*} [BooleanAlgebra C]
  (cSup : (ℕ → C) → C) (hcSup : ∀ a, IsLUB (range a) (cSup a))

local notation "S" => IntrinsicRationalScalar C ⊥ ⊤

/-- Variable exponentiation on the original cuts. The exponent is clamped at one
as in the definition of the Boolean Nakano modular. -/
def booleanNakanoPower (f p : S) : S :=
  intrinsicJointBorelApply cSup hcSup ![f, p]
    intrinsicVariablePowerGate continuous_intrinsicVariablePowerGate.measurable

section Coordinate

variable {Z : Type*} [MeasurableSpace Z] (β : SigmaBooleanEvaluation Z C cSup)

local notation "Q" => fun h hh => IntrinsicRealScalar.toRational (coordinateScalar β hcSup h hh)
local notation "power" => fun f p z => |f z| ^ max 1 (p z)

private theorem measurable_power {f p : Z → ℝ} (hf : Measurable f) (hp : Measurable p) :
    Measurable (power f p) := by
  have h : Measurable (fun z => (![f z, p z] : Fin 2 → ℝ)) :=
    measurable_pi_iff.mpr fun i => by fin_cases i <;> assumption
  exact continuous_intrinsicVariablePowerGate.measurable.comp h

/-- In a joint Borel evaluation, the variable power is computed on its coordinates. -/
theorem booleanNakanoPower_coordinate (f p : Z → ℝ) (hf : Measurable f) (hp : Measurable p) :
    booleanNakanoPower cSup hcSup (coordinateScalar β hcSup f hf).toRational
      (coordinateScalar β hcSup p hp).toRational =
        (coordinateScalar β hcSup (fun z => |f z| ^ max 1 (p z)) (measurable_power hf hp)).toRational := by
  let a : Fin 2 → Z → ℝ := ![f, p]
  have ha (i : Fin 2) : Measurable (a i) := by fin_cases i <;> assumption
  have htuple : (fun i => (coordinateScalar β hcSup (a i) (ha i)).toRational) =
      ![(coordinateScalar β hcSup f hf).toRational, (coordinateScalar β hcSup p hp).toRational] := by
    funext i
    fin_cases i <;> rfl
  rw [booleanNakanoPower, ← htuple]
  exact intrinsicJointBorelApply_of_coordinate cSup hcSup β a ha intrinsicVariablePowerGate
    continuous_intrinsicVariablePowerGate.measurable

/-- Truncate a joint coordinate to its nonnegative part and a scalar upper bound.
Under the corresponding cut inequalities this changes none of its Boolean cuts. -/
private theorem coordinateScalar_clamp (f g : Z → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hzero : booleanScalarConst cSup hcSup 0 ≤ Q f hf) (hle : Q f hf ≤ Q g hg) :
    Q (fun z => max 0 (min (f z) (g z))) (measurable_const.max (hf.min hg)) = Q f hf := by
  apply IntrinsicRationalScalar.ext
  intro q
  let A := (fun z => max 0 (min (f z) (g z))) ⁻¹' Ioi (q : ℝ)
  have hA : MeasurableSet A := (measurable_const.max (hf.min hg)) measurableSet_Ioi
  change β.value A hA = (Q f hf).cut q
  by_cases hq : (q : ℝ) < 0
  · have htop : (Q f hf).cut q = ⊤ := top_unique (by
      simpa only [booleanScalarConst_cut, if_pos hq] using hzero q)
    have hset : A = univ := eq_univ_of_forall fun z => hq.trans_le (le_max_left _ _)
    rw [htop]
    simpa only [hset] using β.map_univ
  · let F := f ⁻¹' Ioi (q : ℝ)
    let G := g ⁻¹' Ioi (q : ℝ)
    have hF : MeasurableSet F := hf measurableSet_Ioi
    have hG : MeasurableSet G := hg measurableSet_Ioi
    have hset : A = F ∩ G := by
      ext z
      change (q : ℝ) < max 0 (min (f z) (g z)) ↔ (q : ℝ) < f z ∧ (q : ℝ) < g z
      simp only [lt_max_iff, hq, false_or, lt_min_iff]
    calc
      _ = β.value (F ∩ G) (hF.inter hG) := by congr 1
      _ = (Q f hf).cut q ⊓ (Q g hg).cut q := β.map_inter hcSup _ _ hF hG
      _ = _ := inf_eq_left.mpr (hle q)

end Coordinate

/-- Taking an absolute value before evaluating the power leaves it unchanged. -/
theorem booleanNakanoPower_abs (f p : S) :
    booleanNakanoPower cSup hcSup (booleanScalarAbs cSup hcSup f) p =
      booleanNakanoPower cSup hcSup f p := by
  let u : Fin 2 → S := ![f, p]
  let β := intrinsicJointBorel cSup hcSup u
  let x : (Fin 2 → ℝ) → ℝ := Function.eval 0
  let q : (Fin 2 → ℝ) → ℝ := Function.eval 1
  have hx : Measurable x := measurable_pi_apply 0
  have hq : Measurable q := measurable_pi_apply 1
  have hfx : (coordinateScalar β hcSup x hx).toRational = f :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut cSup hcSup u 0)
  have hpq : (coordinateScalar β hcSup q hq).toRational = p :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut cSup hcSup u 1)
  rw [← hfx, ← hpq, booleanScalarAbs_coordinate, booleanNakanoPower_coordinate,
    booleanNakanoPower_coordinate]
  apply IntrinsicRationalScalar.ext
  intro t
  change β.value ((fun z => |(|x z|)| ^ max 1 (q z)) ⁻¹' Ioi (t : ℝ))
      (measurable_power hx.abs hq measurableSet_Ioi) =
    β.value ((fun z => |x z| ^ max 1 (q z)) ⁻¹' Ioi (t : ℝ))
      (measurable_power hx hq measurableSet_Ioi)
  congr 1
  ext z
  simp only [mem_preimage, mem_Ioi, abs_abs]

/-- The Boolean Nakano modular depends only on the absolute value of its scalar. -/
theorem booleanNakanoModular_abs (m : BooleanSigmaMeasureData C cSup) (f p : S) :
    booleanNakanoModular cSup hcSup m (booleanScalarAbs cSup hcSup f) p =
      booleanNakanoModular cSup hcSup m f p :=
  congrArg (booleanPositiveIntegral cSup hcSup m) (booleanNakanoPower_abs cSup hcSup f p)

/-- A variable power preserves an increasing nonnegative supremum on the original
algebra. This order statement needs no measure or interval bound on the exponent. -/
theorem booleanNakanoPower_monotone_isLUB (p : S) (f : ℕ → S) {g : S}
    (hzero : ∀ n, booleanScalarConst cSup hcSup 0 ≤ f n) (hmono : Monotone f)
    (hsup : IsLUB (range f) g) :
    Monotone (fun n => booleanNakanoPower cSup hcSup (f n) p) ∧
      IsLUB (range (fun n => booleanNakanoPower cSup hcSup (f n) p))
        (booleanNakanoPower cSup hcSup g p) := by
  let u : Option (Option ℕ) → S := fun i => i.elim p (fun j => j.elim g f)
  let Z := Option (Option ℕ) → ℝ
  let β := intrinsicJointBorel cSup hcSup u
  let Q (h : Z → ℝ) (hh : Measurable h) := (coordinateScalar β hcSup h hh).toRational
  let X (n : ℕ) : Z → ℝ := Function.eval (some (some n))
  let Y : Z → ℝ := Function.eval (some none)
  let P : Z → ℝ := Function.eval none
  have hX (n : ℕ) : Measurable (X n) := measurable_pi_apply _
  have hY : Measurable Y := measurable_pi_apply _
  have hP : Measurable P := measurable_pi_apply _
  have hfx (n : ℕ) : Q (X n) (hX n) = f n :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut cSup hcSup u (some (some n)))
  have hgy : Q Y hY = g :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut cSup hcSup u (some none))
  have hp : Q P hP = p :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut cSup hcSup u none)
  -- The truncation bounds the coordinates at every point of the Borel space.
  let A (n : ℕ) (z : Z) := max 0 (min (X n z) (Y z))
  have hA (n : ℕ) : Measurable (A n) := measurable_const.max ((hX n).min hY)
  have hA₀ (n : ℕ) (z : Z) : 0 ≤ A n z := le_max_left _ _
  have hAb (z : Z) : BddAbove (range fun n => A n z) := by
    refine ⟨max 0 (Y z), ?_⟩
    rintro _ ⟨n, rfl⟩
    exact max_le_max_left _ (min_le_right _ _)
  have hfA (n : ℕ) : Q (A n) (hA n) = f n := by
    have h₀ : booleanScalarConst cSup hcSup 0 ≤ Q (X n) (hX n) := by rw [hfx]; exact hzero n
    have h₁ : Q (X n) (hX n) ≤ Q Y hY := by rw [hfx, hgy]; exact hsup.1 (mem_range_self n)
    exact (coordinateScalar_clamp cSup hcSup β (X n) Y (hX n) hY h₀ h₁).trans (hfx n)
  let B (z : Z) := ⨆ n, A n z
  have hB : Measurable B := Measurable.iSup hA
  have hB₀ (z : Z) : 0 ≤ B z := (hA₀ 0 z).trans (le_ciSup (hAb z) 0)
  have hgB : Q B hB = g := by
    have h := coordinateScalar_isLUB cSup hcSup β A B hA hB fun z => isLUB_ciSup (hAb z)
    change IsLUB (range fun n => Q (A n) (hA n)) (Q B hB) at h
    rw [funext hfA] at h
    exact h.unique hsup
  let R (z : Z) := max 1 (P z)
  let W (n : ℕ) (z : Z) := |A n z| ^ R z
  let V (z : Z) := |B z| ^ R z
  have hW (n : ℕ) : Measurable (W n) := measurable_power (hA n) hP
  have hV : Measurable V := measurable_power hB hP
  have hw (n : ℕ) : Q (W n) (hW n) = booleanNakanoPower cSup hcSup (f n) p := by
    exact (booleanNakanoPower_coordinate cSup hcSup β (A n) P (hA n) hP).symm.trans
      (congrArg₂ (booleanNakanoPower cSup hcSup) (hfA n) hp)
  have hv : Q V hV = booleanNakanoPower cSup hcSup g p := by
    exact (booleanNakanoPower_coordinate cSup hcSup β B P hB hP).symm.trans
      (congrArg₂ (booleanNakanoPower cSup hcSup) hgB hp)
  have hR (z : Z) : 0 ≤ R z := zero_le_one.trans (le_max_left _ _)
  constructor
  · intro i j hij
    change booleanNakanoPower cSup hcSup (f i) p ≤ booleanNakanoPower cSup hcSup (f j) p
    rw [← hw i, ← hw j, coordinateScalar_le_iff cSup hcSup β]
    have hab : Q (A i) (hA i) ≤ Q (A j) (hA j) := by rw [hfA, hfA]; exact hmono hij
    have h := (coordinateScalar_le_iff cSup hcSup β (A i) (A j) (hA i) (hA j)).mp hab
    apply le_antisymm _ bot_le
    rw [← h]
    apply coordinateValue_mono cSup hcSup β
    intro z hz
    change A j z < A i z
    by_contra! hle
    exact hz.not_ge (by
      change |A i z| ^ R z ≤ |A j z| ^ R z
      rw [abs_of_nonneg (hA₀ i z), abs_of_nonneg (hA₀ j z)]
      exact Real.rpow_le_rpow (hA₀ i z) hle (hR z))
  · have hs (z : Z) : IsLUB (range fun n => W n z) (V z) := by
      let F (t : ℝ) := max 0 t ^ R z
      have hF : Monotone F := fun _ _ h => Real.rpow_le_rpow (le_max_left _ _)
        (max_le_max_left 0 h) (hR z)
      have hcont : Continuous F := (Real.continuous_rpow_const (hR z)).comp
        (continuous_const.max continuous_id)
      have h₁ (n : ℕ) : F (A n z) = W n z := by
        simp only [F, W, max_eq_right (hA₀ n z), abs_of_nonneg (hA₀ n z)]
      have h₂ : F (B z) = V z := by
        simp only [F, V, max_eq_right (hB₀ z), abs_of_nonneg (hB₀ z)]
      have hb : BddAbove (range fun n => F (A n z)) := by
        refine ⟨F (B z), ?_⟩
        rintro _ ⟨n, rfl⟩
        exact hF (le_ciSup (hAb z) n)
      have he : F (B z) = ⨆ n, F (A n z) :=
        hF.map_ciSup_of_continuousAt hcont.continuousAt (hAb z)
      have hlub : IsLUB (range fun n => F (A n z)) (F (B z)) := he.symm ▸ isLUB_ciSup hb
      simpa only [h₁, h₂] using hlub
    have h := coordinateScalar_isLUB cSup hcSup β W V hW hV hs
    change IsLUB (range fun n => Q (W n) (hW n)) (Q V hV) at h
    rwa [funext hw, hv] at h

/-- The variable-power limit and monotone convergence of the direct Boolean integral
give monotone convergence for the Nakano modular. Infinite values are allowed. -/
theorem booleanNakanoModular_tendsto_of_monotone (m : BooleanSigmaMeasureData C cSup)
    (p : S) (f : ℕ → S) {g : S} (hzero : ∀ n, booleanScalarConst cSup hcSup 0 ≤ f n)
    (hmono : Monotone f) (hsup : IsLUB (range f) g) :
    Tendsto (fun n => booleanNakanoModular cSup hcSup m (f n) p) atTop
      (𝓝 (booleanNakanoModular cSup hcSup m g p)) := by
  let w (n : ℕ) := booleanNakanoPower cSup hcSup (f n) p
  obtain ⟨hm, hs⟩ := booleanNakanoPower_monotone_isLUB cSup hcSup p f hzero hmono hsup
  change Tendsto (fun n => booleanPositiveIntegral cSup hcSup m (w n)) atTop
    (𝓝 (booleanPositiveIntegral cSup hcSup m (booleanNakanoPower cSup hcSup g p)))
  rw [booleanPositiveIntegral_monotone_isLUB cSup hcSup m w hm hs]
  exact tendsto_atTop_iSup (fun _ _ h => booleanPositiveIntegral_mono cSup hcSup m (hm h))

end
end NakanoLattices
