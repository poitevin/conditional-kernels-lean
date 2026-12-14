import NakanoFoundations.BooleanOrderIso
import NakanoLattices.MeasureAlgebras.BooleanNakanoNormedLattice
import NakanoLattices.MeasureAlgebras.BooleanScalarTransport
import GurarijBanachLattice.Foundations.LatticeEmbedding
import Nakano.Analysis.FiniteDisjointSpan

/-! A measure-preserving Boolean automorphism that fixes the exponent acts
on the original finite-modular cut lattice. -/

namespace NakanoLattices.BooleanNakanoSpace

open GurarijBanachLattice MeasureTheory Nakano.Analysis Set

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

variable {C : Type*} [BooleanAlgebra C]
  {joins : (ℕ → C) → C} {hjoins : ∀ s, IsLUB (range s) (joins s)}
  {m : BooleanSigmaMeasureData C joins} {p : BooleanNakanoExponent joins hjoins}
  (e : C ≃o C) (hm : ∀ b, m.mass (e b) = m.mass b)
  (hp : intrinsicScalarOrderIsoOfBooleanIso e p.scalar = p.scalar)

local notation "X" => BooleanNakanoSpace m p
local notation "J" => intrinsicScalarOrderIsoOfBooleanIso e
local notation "Θ" => booleanNakanoModular joins hjoins m

include hm hp in
private theorem modular_scalarPullback (f : IntrinsicRationalScalar C ⊥ ⊤) :
    Θ (J f) p.scalar = Θ f p.scalar := by
  have he := intrinsicScalarMap_booleanNakanoModular joins joins hjoins hjoins
    (booleanHomOfOrderIso e) (booleanHomOfOrderIso_continuous e) m m hm f p.scalar
  change Θ (J f) (J p.scalar) = Θ f p.scalar at he
  rwa [hp] at he

/-- Pullback of a finite-modular vector along the original event automorphism. -/
def booleanAutomorphismVector (x : X) : X :=
  ⟨J x.scalar, (modular_scalarPullback e hm hp x.scalar).trans_lt x.2⟩

@[simp] theorem scalar_booleanAutomorphismVector (x : X) :
    (booleanAutomorphismVector e hm hp x).scalar = J x.scalar := rfl

theorem booleanAutomorphismVector_surjective : Function.Surjective (booleanAutomorphismVector e hm hp) := by
  intro y
  let j := intrinsicScalarOrderIsoOfBooleanIso e
  let f := j.symm y.scalar
  have he : J f = y.scalar := j.apply_symm_apply _
  have hfin : Θ f p.scalar < ⊤ := by
    rw [← modular_scalarPullback e hm hp f, he]
    exact y.2
  exact ⟨⟨f, hfin⟩, ext he⟩

private theorem booleanAutomorphismVector_add (x y : X) :
    booleanAutomorphismVector e hm hp (x + y) =
      booleanAutomorphismVector e hm hp x + booleanAutomorphismVector e hm hp y := by
  apply ext
  simpa only [scalar_booleanAutomorphismVector, scalar_add, booleanScalarAdd] using
    intrinsicScalarMap_jointBorelApply_pair joins joins hjoins hjoins
      (booleanHomOfOrderIso e) (booleanHomOfOrderIso_continuous e) x.scalar y.scalar
      (fun z => z 0 + z 1) ((measurable_pi_apply (0 : Fin 2)).add (measurable_pi_apply (1 : Fin 2)))

private theorem booleanAutomorphismVector_smul (r : ℝ) (x : X) :
    booleanAutomorphismVector e hm hp (r • x) = r • booleanAutomorphismVector e hm hp x := by
  apply ext
  simpa only [scalar_booleanAutomorphismVector, scalar_smul, booleanScalarSmul] using
    intrinsicScalarMap_jointBorelApply joins joins hjoins hjoins
      (booleanHomOfOrderIso e) (booleanHomOfOrderIso_continuous e) (fun _ : Fin 1 => x.scalar)
      (fun z => r * z 0) (measurable_const.mul (measurable_pi_apply (0 : Fin 1)))

private theorem booleanAutomorphismVector_abs (x : X) :
    booleanAutomorphismVector e hm hp |x| = |booleanAutomorphismVector e hm hp x| := by
  apply ext
  simpa only [scalar_booleanAutomorphismVector, scalar_abs, booleanScalarAbs] using
    intrinsicScalarMap_jointBorelApply joins joins hjoins hjoins
      (booleanHomOfOrderIso e) (booleanHomOfOrderIso_continuous e) (fun _ : Fin 1 => x.scalar)
      (fun z => |z 0|) (measurable_pi_apply (0 : Fin 1)).abs

private theorem booleanAutomorphismVector_norm (x : X) :
    ‖booleanAutomorphismVector e hm hp x‖ = ‖x‖ := by
  refine eq_of_nonneg_of_smul_eq_mul_of_le_one_iff
    (fun f : X => ‖booleanAutomorphismVector e hm hp f‖) (fun f : X => ‖f‖)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) ?_ ?_ ?_ x
  · intro r hr f
    dsimp only
    rw [booleanAutomorphismVector_smul, norm_smul, Real.norm_of_nonneg hr]
  · intro r hr f
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg hr]
  · intro f
    dsimp only
    rw [norm_le_one_iff_modular_le_one, norm_le_one_iff_modular_le_one,
      scalar_booleanAutomorphismVector, modular_scalarPullback e hm hp]

/-- The original cut pullback is a surjective lattice-linear isometry. -/
def booleanAutomorphismIsometry : LatticeLinearIsometry X X where
  toLinearIsometry :=
    { toLinearMap :=
        { toFun := booleanAutomorphismVector e hm hp
          map_add' := booleanAutomorphismVector_add e hm hp
          map_smul' := booleanAutomorphismVector_smul e hm hp }
      norm_map' := booleanAutomorphismVector_norm e hm hp }
  map_latticeAbs' := booleanAutomorphismVector_abs e hm hp

theorem booleanAutomorphismIsometry_surjective :
    Function.Surjective (booleanAutomorphismIsometry e hm hp) :=
  booleanAutomorphismVector_surjective e hm hp

theorem booleanAutomorphismIsometry_modular (x : X) :
    Θ (booleanAutomorphismIsometry e hm hp x).scalar p.scalar = Θ x.scalar p.scalar :=
  modular_scalarPullback e hm hp x.scalar

theorem booleanAutomorphismIsometry_cut (x : X) (q : ℚ) :
    (booleanAutomorphismIsometry e hm hp x).scalar.cut q = e (x.scalar.cut q) := rfl

end
end NakanoLattices.BooleanNakanoSpace
