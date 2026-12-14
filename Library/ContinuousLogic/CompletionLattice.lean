import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Algebra.Order.Module.Basic

/-!
# Normed lattices and uniform-space completion

This file packages a reusable fact needed by the many-ball reconstruction:
the uniform-space completion of a rational normed vector lattice has a
canonical lattice structure.  The construction extends lattice absolute
value by uniform continuity and derives supremum and infimum from the usual
half-sum formula.
-/

namespace ContinuousLogic.CompletionLattice

noncomputable section

set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

open UniformSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℚ E]
  [Lattice E] [IsOrderedAddMonoid E] [IsOrderedModule ℚ E]
  [HasSolidNorm E]

/-- Lattice absolute value extended continuously to the completion. -/
def latticeAbs : Completion E → Completion E :=
  Completion.map (fun x : E => |x|)

omit [NormedSpace ℚ E] [IsOrderedModule ℚ E] in
theorem lipschitzWith_latticeAbs_base :
    LipschitzWith 1 (fun x : E => |x|) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    exact norm_abs_sub_abs x y

omit [NormedSpace ℚ E] [IsOrderedModule ℚ E] in
@[simp]
theorem latticeAbs_coe (x : E) :
    latticeAbs (x : Completion E) = (|x| : E) := by
  apply Completion.map_coe
  exact lipschitzWith_latticeAbs_base.uniformContinuous

omit [NormedSpace ℚ E] [IsOrderedModule ℚ E] in
theorem lipschitzWith_latticeAbs :
    LipschitzWith 1 (latticeAbs : Completion E → Completion E) :=
  lipschitzWith_latticeAbs_base.completion_map

/-- Supremum on the completion. -/
def latticeSup (x y : Completion E) : Completion E :=
  (2⁻¹ : ℚ) • (x + y + latticeAbs (y - x))

/-- Infimum on the completion. -/
def latticeInf (x y : Completion E) : Completion E :=
  (2⁻¹ : ℚ) • (x + y - latticeAbs (y - x))

@[simp]
theorem latticeSup_coe (x y : E) :
    latticeSup (x : Completion E) y = ((x ⊔ y : E) : Completion E) := by
  rw [latticeSup, ← Completion.coe_sub, latticeAbs_coe,
    ← Completion.coe_add, ← Completion.coe_add, ← Completion.coe_smul,
    ← sup_eq_half_smul_add_add_abs_sub']

@[simp]
theorem latticeInf_coe (x y : E) :
    latticeInf (x : Completion E) y = ((x ⊓ y : E) : Completion E) := by
  rw [latticeInf, ← Completion.coe_sub, latticeAbs_coe,
    ← Completion.coe_add, ← Completion.coe_sub, ← Completion.coe_smul,
    ← inf_eq_half_smul_add_sub_abs_sub']

noncomputable instance : Max (Completion E) := ⟨latticeSup⟩

noncomputable instance : Min (Completion E) := ⟨latticeInf⟩

theorem continuous_latticeSup :
    Continuous fun pair : Completion E × Completion E => pair.1 ⊔ pair.2 := by
  change Continuous fun pair : Completion E × Completion E =>
    latticeSup pair.1 pair.2
  unfold latticeSup
  exact ((continuous_fst.add continuous_snd).add
    (lipschitzWith_latticeAbs.continuous.comp
      (continuous_snd.sub continuous_fst))).const_smul (2⁻¹ : ℚ)

theorem continuous_latticeInf :
    Continuous fun pair : Completion E × Completion E => pair.1 ⊓ pair.2 := by
  change Continuous fun pair : Completion E × Completion E =>
    latticeInf pair.1 pair.2
  unfold latticeInf
  exact ((continuous_fst.add continuous_snd).sub
    (lipschitzWith_latticeAbs.continuous.comp
      (continuous_snd.sub continuous_fst))).const_smul (2⁻¹ : ℚ)

theorem latticeSup_comm (x y : Completion E) : x ⊔ y = y ⊔ x := by
  induction x, y using Completion.induction_on₂ with
  | hp =>
      apply isClosed_eq continuous_latticeSup
      exact continuous_latticeSup.comp (continuous_snd.prodMk continuous_fst)
  | ih x y =>
      change latticeSup (x : Completion E) y = latticeSup (y : Completion E) x
      rw [latticeSup_coe, latticeSup_coe, sup_comm]

theorem latticeInf_comm (x y : Completion E) : x ⊓ y = y ⊓ x := by
  induction x, y using Completion.induction_on₂ with
  | hp =>
      apply isClosed_eq continuous_latticeInf
      exact continuous_latticeInf.comp (continuous_snd.prodMk continuous_fst)
  | ih x y =>
      change latticeInf (x : Completion E) y = latticeInf (y : Completion E) x
      rw [latticeInf_coe, latticeInf_coe, inf_comm]

theorem latticeSup_assoc (x y z : Completion E) :
    x ⊔ y ⊔ z = x ⊔ (y ⊔ z) := by
  induction x, y, z using Completion.induction_on₃ with
  | hp =>
      apply isClosed_eq
      · exact continuous_latticeSup.comp
          ((continuous_latticeSup.comp
            (continuous_fst.prodMk continuous_snd.fst)).prodMk
              continuous_snd.snd)
      · exact continuous_latticeSup.comp
          (continuous_fst.prodMk
            (continuous_latticeSup.comp
              (continuous_snd.fst.prodMk continuous_snd.snd)))
  | ih x y z =>
      change latticeSup (latticeSup (x : Completion E) y) z =
        latticeSup (x : Completion E) (latticeSup (y : Completion E) z)
      rw [latticeSup_coe, latticeSup_coe, latticeSup_coe,
        latticeSup_coe, sup_assoc]

theorem latticeInf_assoc (x y z : Completion E) :
    x ⊓ y ⊓ z = x ⊓ (y ⊓ z) := by
  induction x, y, z using Completion.induction_on₃ with
  | hp =>
      apply isClosed_eq
      · exact continuous_latticeInf.comp
          ((continuous_latticeInf.comp
            (continuous_fst.prodMk continuous_snd.fst)).prodMk
              continuous_snd.snd)
      · exact continuous_latticeInf.comp
          (continuous_fst.prodMk
            (continuous_latticeInf.comp
              (continuous_snd.fst.prodMk continuous_snd.snd)))
  | ih x y z =>
      change latticeInf (latticeInf (x : Completion E) y) z =
        latticeInf (x : Completion E) (latticeInf (y : Completion E) z)
      rw [latticeInf_coe, latticeInf_coe, latticeInf_coe,
        latticeInf_coe, inf_assoc]

theorem latticeSup_inf_self (x y : Completion E) : x ⊔ x ⊓ y = x := by
  induction x, y using Completion.induction_on₂ with
  | hp =>
      apply isClosed_eq
      · exact continuous_latticeSup.comp
          (continuous_fst.prodMk
            (continuous_latticeInf.comp
              (continuous_fst.prodMk continuous_snd)))
      · exact continuous_fst
  | ih x y =>
      change latticeSup (x : Completion E) (latticeInf x y) = x
      rw [latticeInf_coe, latticeSup_coe, sup_inf_self]

theorem latticeInf_sup_self (x y : Completion E) : x ⊓ (x ⊔ y) = x := by
  induction x, y using Completion.induction_on₂ with
  | hp =>
      apply isClosed_eq
      · exact continuous_latticeInf.comp
          (continuous_fst.prodMk
            (continuous_latticeSup.comp
              (continuous_fst.prodMk continuous_snd)))
      · exact continuous_fst
  | ih x y =>
      change latticeInf (x : Completion E) (latticeSup x y) = x
      rw [latticeSup_coe, latticeInf_coe, inf_sup_self]

/-- The canonical lattice structure on the completion. -/
noncomputable instance : Lattice (Completion E) :=
  Lattice.mk' latticeSup_comm latticeSup_assoc latticeInf_comm
    latticeInf_assoc latticeSup_inf_self latticeInf_sup_self

@[norm_cast]
theorem coe_sup (x y : E) :
    ((x ⊔ y : E) : Completion E) = (x : Completion E) ⊔ y :=
  (latticeSup_coe x y).symm

@[norm_cast]
theorem coe_inf (x y : E) :
    ((x ⊓ y : E) : Completion E) = (x : Completion E) ⊓ y :=
  (latticeInf_coe x y).symm

@[norm_cast]
theorem coe_abs (x : E) : ((|x| : E) : Completion E) = |(x : Completion E)| := by
  rw [abs, abs, ← Completion.coe_neg, coe_sup]

theorem latticeAbs_eq_abs (x : Completion E) : latticeAbs x = |x| := by
  induction x using Completion.induction_on with
  | hp =>
      apply isClosed_eq lipschitzWith_latticeAbs.continuous
      exact continuous_latticeSup.comp (continuous_id.prodMk continuous_neg)
  | ih x => rw [latticeAbs_coe, ← coe_abs]

omit [IsOrderedAddMonoid E] [IsOrderedModule ℚ E] [HasSolidNorm E] in
theorem latticeSup_add_right (x y z : Completion E) :
    (x + z) ⊔ (y + z) = (x ⊔ y) + z := by
  change latticeSup (x + z) (y + z) = latticeSup x y + z
  unfold latticeSup
  rw [show y + z - (x + z) = y - x by abel]
  module

noncomputable instance : IsOrderedAddMonoid (Completion E) where
  add_le_add_left := by
    intro x y hxy z
    change x ⊔ y = y at hxy
    change (x + z) ⊔ (y + z) = y + z
    rw [latticeSup_add_right, hxy]

theorem continuous_abs : Continuous fun x : Completion E => |x| := by
  have hfun : (fun x : Completion E => |x|) = latticeAbs := by
    funext x
    exact (latticeAbs_eq_abs x).symm
  rw [hfun]
  exact lipschitzWith_latticeAbs.continuous

theorem norm_abs (x : Completion E) : ‖|x|‖ = ‖x‖ := by
  induction x using Completion.induction_on with
  | hp =>
      apply isClosed_eq (continuous_norm.comp continuous_abs) continuous_norm
  | ih x =>
      rw [← coe_abs, Completion.norm_coe, Completion.norm_coe,
        norm_abs_eq_norm]

theorem norm_clamp_le (x y : Completion E) :
    ‖(x ⊓ |y|) ⊔ -|y|‖ ≤ ‖y‖ := by
  induction x, y using Completion.induction_on₂ with
  | hp =>
      apply isClosed_le
      · exact continuous_norm.comp <|
          continuous_latticeSup.comp
            ((continuous_latticeInf.comp
              (continuous_fst.prodMk
                (continuous_abs.comp continuous_snd))).prodMk
              ((continuous_abs.comp continuous_snd).neg))
      · exact continuous_norm.comp continuous_snd
  | ih x y =>
      rw [← coe_abs, ← Completion.coe_neg, ← coe_inf, ← coe_sup,
        Completion.norm_coe, Completion.norm_coe]
      apply HasSolidNorm.solid
      apply abs_le'.mpr
      constructor
      · apply sup_le
        · exact inf_le_right
        · exact neg_le_self (show (0 : E) ≤ |y| from abs_nonneg y)
      · simpa only [neg_neg] using neg_le_neg
          (show -|y| ≤ (x ⊓ |y|) ⊔ -|y| from le_sup_right)

/-- Solidity is preserved by metric completion. -/
noncomputable instance : HasSolidNorm (Completion E) where
  solid {x y} hxy := by
    have xLeAbsX : x ≤ |x| := by
      change x ≤ x ⊔ -x
      exact le_sup_left
    have negAbsXLeX : -|x| ≤ x := by
      have hx : -x ≤ |x| := by
        change -x ≤ x ⊔ -x
        exact le_sup_right
      simpa using neg_le_neg hx
    have upper : x ≤ |y| := xLeAbsX.trans hxy
    have lower : -|y| ≤ x := (neg_le_neg hxy).trans negAbsXLeX
    have clamp : (x ⊓ |y|) ⊔ -|y| = x := by
      rw [inf_eq_left.mpr upper, sup_eq_left.mpr lower]
    rw [← clamp]
    exact norm_clamp_le x y

end

end ContinuousLogic.CompletionLattice
