import NakanoLattices.Signatures.BooleanExponentLawSupport

/-! Disjoint additivity of the original modular and the global step in modular rigidity. -/

namespace NakanoLattices

open Filter GurarijBanachLattice MeasureTheory Set
open scoped ENNReal

noncomputable section

section Modular

variable {C : Type*} [BooleanAlgebra C]
  (cSup : (ℕ → C) → C) (hcSup : ∀ a, IsLUB (range a) (cSup a))
  (m : BooleanSigmaMeasureData C cSup)

local notation "S" => IntrinsicRationalScalar C ⊥ ⊤

/-- Taking absolute value leaves the original cut modular unchanged. -/
theorem booleanNakanoModular_abs (f p : S) :
    booleanNakanoModular cSup hcSup m (booleanScalarAbs cSup hcSup f) p =
      booleanNakanoModular cSup hcSup m f p := by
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
  rw [← hfx, ← hpq, booleanScalarAbs_coordinate cSup hcSup β,
    booleanNakanoModular_coordinate cSup hcSup m β,
    booleanNakanoModular_coordinate cSup hcSup m β]
  simp only [abs_abs]

private theorem exponentDistribution_real_univ (f p : S) :
    booleanExponentDistribution cSup hcSup m f p (univ : Set ℝ) univ =
      booleanNakanoModular cSup hcSup m f p := by
  rw [booleanExponentDistribution_apply_eq_positiveIntegral cSup hcSup m
    f p MeasurableSet.univ MeasurableSet.univ, booleanNakanoModular]
  have hset : (Subtype.val : (↑(univ : Set ℝ)) → ℝ) '' (univ : Set ↑(univ : Set ℝ)) = univ := by
    simp
  simp only [hset, preimage_univ, indicator_univ]

/-- Disjoint Boolean supports give modular additivity for the original scalars. -/
theorem booleanNakanoModular_add_of_support_inf_eq_bot (f g p : S)
    (hdis : booleanScalarSupport cSup hcSup f ⊓ booleanScalarSupport cSup hcSup g = ⊥) :
    booleanNakanoModular cSup hcSup m (booleanScalarAdd cSup hcSup f g) p =
      booleanNakanoModular cSup hcSup m f p + booleanNakanoModular cSup hcSup m g p := by
  simp only [← exponentDistribution_real_univ cSup hcSup m,
    booleanExponentDistribution_add_of_support_inf_eq_bot cSup hcSup m f g p MeasurableSet.univ hdis,
    Measure.add_apply]

end Modular

section Splitting

variable {X Y C D : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X] [RealBanachLattice X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y] [RealBanachLattice Y]
  [BooleanAlgebra C] [BooleanAlgebra D]
  (cSup : (ℕ → C) → C) (hcSup : ∀ a, IsLUB (range a) (cSup a)) (m : BooleanSigmaMeasureData C cSup)
  (dSup : (ℕ → D) → D) (hdSup : ∀ a, IsLUB (range a) (dSup a)) (n : BooleanSigmaMeasureData D dSup)

/-- The local companion lemma extends to every vector by splitting its absolute
value at the original support of one of two fixed disjoint positive vectors. -/
theorem booleanNakanoModular_preserved_of_disjoint_pair
    (valueX : X → IntrinsicRationalScalar C ⊥ ⊤) (valueY : Y → IntrinsicRationalScalar D ⊥ ⊤)
    (habsX : ∀ x, valueX |x| = booleanScalarAbs cSup hcSup (valueX x))
    (habsY : ∀ y, valueY |y| = booleanScalarAbs dSup hdSup (valueY y))
    (haddX : ∀ x y, valueX (x + y) = booleanScalarAdd cSup hcSup (valueX x) (valueX y))
    (haddY : ∀ x y, valueY (x + y) = booleanScalarAdd dSup hdSup (valueY x) (valueY y))
    (hdisX : ∀ x y, LatticeDisjoint x y ↔
      booleanScalarSupport cSup hcSup (valueX x) ⊓ booleanScalarSupport cSup hcSup (valueX y) = ⊥)
    (hdisY : ∀ x y, LatticeDisjoint x y →
      booleanScalarSupport dSup hdSup (valueY x) ⊓ booleanScalarSupport dSup hdSup (valueY y) = ⊥)
    (project : C → X → X)
    (hpart : ∀ e x, booleanScalarSupport cSup hcSup (valueX (project e x)) ≤ e)
    (hpos : ∀ e x, 0 ≤ x → 0 ≤ project e x)
    (hsplit : ∀ e x, project e x + project eᶜ x = x)
    (p : IntrinsicRationalScalar C ⊥ ⊤) (q : IntrinsicRationalScalar D ⊥ ⊤)
    (J : LatticeLinearIsometry X Y)
    (hlocal : ∀ a b : X, 0 ≤ a → 0 ≤ b → LatticeDisjoint a b → b ≠ 0 →
      booleanNakanoModular dSup hdSup n (valueY (J a)) q =
        booleanNakanoModular cSup hcSup m (valueX a) p)
    {b c : X} (hb : 0 ≤ b) (hc : 0 ≤ c) (hbn : b ≠ 0) (hcn : c ≠ 0)
    (hbc : LatticeDisjoint b c) (f : X) :
    booleanNakanoModular dSup hdSup n (valueY (J f)) q =
      booleanNakanoModular cSup hcSup m (valueX f) p := by
  let support (x : X) := booleanScalarSupport cSup hcSup (valueX x)
  let e := support b
  let u := project e |f|
  let v := project eᶜ |f|
  have huc : LatticeDisjoint u c := (hdisX u c).2
    (le_bot_iff.mp ((inf_le_inf_right _ (hpart e |f|)).trans_eq ((hdisX b c).1 hbc)))
  have hvb : LatticeDisjoint v b := (hdisX v b).2
    (le_bot_iff.mp ((inf_le_inf_right _ (hpart eᶜ |f|)).trans_eq compl_inf_eq_bot))
  have huv : support u ⊓ support v = ⊥ :=
    le_bot_iff.mp ((inf_le_inf (hpart e |f|) (hpart eᶜ |f|)).trans_eq inf_compl_eq_bot)
  have hJuv : LatticeDisjoint (J u) (J v) := by
    have h := (hdisX u v).2 huv
    unfold LatticeDisjoint at h ⊢
    rw [← J.map_latticeAbs, ← J.map_latticeAbs, ← J.map_inf, h, J.map_zero]
  have hu := hlocal u c (hpos e |f| (abs_nonneg f)) hc huc hcn
  have hv := hlocal v b (hpos eᶜ |f| (abs_nonneg f)) hb hvb hbn
  have huv_sum : u + v = |f| := hsplit e |f|
  calc
    _ = booleanNakanoModular dSup hdSup n (valueY (J |f|)) q := by
      rw [J.map_latticeAbs, habsY, booleanNakanoModular_abs]
    _ = booleanNakanoModular dSup hdSup n (valueY (J u)) q +
        booleanNakanoModular dSup hdSup n (valueY (J v)) q := by
      rw [← huv_sum, J.map_add, haddY, booleanNakanoModular_add_of_support_inf_eq_bot _ _ _ _ _ _
        (hdisY _ _ hJuv)]
    _ = booleanNakanoModular cSup hcSup m (valueX u) p +
        booleanNakanoModular cSup hcSup m (valueX v) p := congrArg₂ (· + ·) hu hv
    _ = _ := by
      rw [← booleanNakanoModular_add_of_support_inf_eq_bot _ _ _ _ _ _ huv,
        ← haddX, huv_sum, habsX, booleanNakanoModular_abs]

end Splitting

end
end NakanoLattices
