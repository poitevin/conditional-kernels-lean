import NakanoFoundations.CutOperations
import Mathlib.Order.Bounds.Image

/-! The sum mass and coordinate scalars on a product of original Boolean algebras. -/

namespace NakanoLattices

open Set

noncomputable section

variable {ι : Type*} {C : ι → Type*} [∀ i, BooleanAlgebra (C i)]

/-- Countable joins in the product are taken in each coordinate. -/
def booleanProductSup (cSup : ∀ i, (ℕ → C i) → C i) (a : ℕ → ∀ i, C i) : ∀ i, C i :=
  fun i => cSup i (fun n => a n i)

theorem isLUB_booleanProductSup {cSup : ∀ i, (ℕ → C i) → C i}
    (hcSup : ∀ i a, IsLUB (range a) (cSup i a)) (a : ℕ → ∀ i, C i) :
    IsLUB (range a) (booleanProductSup cSup a) := by
  apply isLUB_pi.mpr
  intro i
  simpa only [← range_comp, Function.comp_def, Function.eval] using hcSup i (fun n => a n i)

/-- The mass of an event is the sum of the masses of its coordinates. -/
def booleanProductMeasure {cSup : ∀ i, (ℕ → C i) → C i}
    (m : ∀ i, BooleanSigmaMeasureData (C i) (cSup i)) :
    BooleanSigmaMeasureData (∀ i, C i) (booleanProductSup cSup) where
  mass a := ∑' i, (m i).mass (a i)
  mass_eq_zero_iff a := by
    rw [ENNReal.tsum_eq_zero, funext_iff]
    exact forall_congr' fun i => (m i).mass_eq_zero_iff (a i)
  mass_disjointSup a ha := by
    change (∑' i, (m i).mass (cSup i (fun n => a n i))) = ∑' n, ∑' i, (m i).mass (a n i)
    rw [ENNReal.tsum_comm]
    exact tsum_congr fun i => (m i).mass_disjointSup _ fun n k hnk =>
      disjoint_iff.mpr (congrFun (disjoint_iff.mp (ha hnk)) i)

/-- The product scalar takes the given cuts in each coordinate. -/
def booleanProductScalar (f : ∀ i, IntrinsicRationalScalar (C i) ⊥ ⊤) :
    IntrinsicRationalScalar (∀ i, C i) ⊥ ⊤ where
  cut q i := (f i).cut q
  antitone_cut _ _ h i := (f i).antitone_cut h
  rounded q := isLUB_pi.mpr fun i => by
    simpa only [← range_comp, Function.comp_def, Function.eval] using (f i).rounded q
  exhaustive := isLUB_pi.mpr fun i => by
    simpa only [← range_comp, Function.comp_def, Function.eval] using (f i).exhaustive
  finite := isGLB_pi.mpr fun i => by
    simpa only [← range_comp, Function.comp_def, Function.eval] using (f i).finite

/-- The coordinate projection preserves Boolean operations and arbitrary existing joins. -/
def booleanProductProjection (i : ι) : BoundedLatticeHom (∀ j, C j) (C i) where
  toFun := Function.eval i
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl

theorem booleanProductProjection_leftOrdContinuous (i : ι) :
    LeftOrdContinuous (booleanProductProjection (C := C) i) := by
  intro s a ha
  exact isLUB_pi.mp ha i

def booleanProductScalarCoordinate (f : IntrinsicRationalScalar (∀ i, C i) ⊥ ⊤) (i : ι) :
    IntrinsicRationalScalar (C i) ⊥ ⊤ :=
  intrinsicScalarMap (booleanProductProjection i) (booleanProductProjection_leftOrdContinuous i) f

@[simp] theorem booleanProductScalarCoordinate_product
    (f : ∀ i, IntrinsicRationalScalar (C i) ⊥ ⊤) (i : ι) :
    booleanProductScalarCoordinate (booleanProductScalar f) i = f i :=
  IntrinsicRationalScalar.ext fun _ => rfl

end
end NakanoLattices
