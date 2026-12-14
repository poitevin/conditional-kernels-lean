import NakanoLattices.MeasureAlgebras.SupportBands
import GurarijBanachLattice.FiniteDimensional.AtomicCoordinates
import Mathlib.LinearAlgebra.Projection

/-! Projections onto arbitrary projection bands in a real Banach lattice. -/

namespace NakanoLattices

open GurarijBanachLattice Set

noncomputable section

/-- A band is a projection band if every vector splits into a band vector
and a vector in its disjoint complement. -/
structure IsProjectionBand {E : Type*} [AddCommGroup E] [Module ℝ E] [Lattice E]
    (B : Set E) : Prop extends IsOrderClosedIdeal B where
  exists_add : ∀ x : E, ∃ b ∈ B, ∃ c ∈ latticeDisjointComplement B, b + c = x

namespace IsProjectionBand

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [RealBanachLattice E] {B : Set E}

private theorem disjoint_add_left {x y z : E} (hx : LatticeDisjoint x z)
    (hy : LatticeDisjoint y z) : LatticeDisjoint (x + y) z := by
  let w := |x + y| ⊓ |z|
  have hw : 0 ≤ w := le_inf (abs_nonneg _) (abs_nonneg _)
  have hbound : w ≤ |x| + |y| := inf_le_left.trans (abs_add_le x y)
  obtain ⟨a, b, ha, hax, hb, hby, hab⟩ :=
    exists_riesz_decomposition hw (abs_nonneg x) (abs_nonneg y) hbound
  have haz : a ≤ |z| := (le_add_of_nonneg_right hb).trans (hab.le.trans inf_le_right)
  have hbz : b ≤ |z| := (le_add_of_nonneg_left ha).trans (hab.le.trans inf_le_right)
  have ha0 : a = 0 := le_antisymm ((le_inf hax haz).trans_eq hx) ha
  have hb0 : b = 0 := le_antisymm ((le_inf hby hbz).trans_eq hy) hb
  change w = 0
  rw [← hab, ha0, hb0, add_zero]

private def complementSubmodule (B : Set E) : Submodule ℝ E where
  carrier := latticeDisjointComplement B
  zero_mem' := fun z _ => LatticeDisjoint.zero_left z
  add_mem' hx hy := fun _ hz => disjoint_add_left (hx hz) (hy hz)
  smul_mem' r x hx z hz := by
    have hd : LatticeDisjoint |x| |z| := by simpa only [LatticeDisjoint, abs_abs] using hx hz
    have hs := hd.smul (abs_nonneg x) (abs_nonneg z) r 1
    simpa only [LatticeDisjoint, latticeAbs_smul_real, abs_abs, one_smul] using hs

private def bandSubmodule (h : IsProjectionBand B) : Submodule ℝ E where
  carrier := B
  zero_mem' := h.zero_mem
  add_mem' := h.add_mem
  smul_mem' r _ := h.smul_mem r

private theorem isCompl (h : IsProjectionBand B) :
    IsCompl h.bandSubmodule (complementSubmodule B) := by
  refine ⟨Submodule.disjoint_def.mpr fun x hx hc => (hc hx).eq_zero_of_self, ?_⟩
  apply codisjoint_iff.mpr
  apply top_unique
  intro x _
  exact Submodule.mem_sup.mpr (h.exists_add x)

private abbrev linearProjection (h : IsProjectionBand B) : E →ₗ[ℝ] E :=
  Submodule.IsCompl.projection h.isCompl

private theorem linearProjection_add (h : IsProjectionBand B) {b c : E}
    (hb : b ∈ B) (hc : c ∈ latticeDisjointComplement B) :
    h.linearProjection (b + c) = b := by
  have hleft : h.linearProjection b = b :=
    Submodule.IsCompl.projection_apply_left h.isCompl ⟨b, hb⟩
  have hright : h.linearProjection c = 0 :=
    (Submodule.IsCompl.projection_apply_eq_zero_iff h.isCompl).mpr hc
  rw [map_add, hleft, hright, add_zero]

private def latticeLinearProjection (h : IsProjectionBand B) : LatticeLinearMap E E where
  toLinearMap := h.linearProjection
  map_latticeAbs' x := by
    obtain ⟨b, hb, c, hc, rfl⟩ := h.exists_add x
    have hab : |b| ∈ B := h.solid hb (abs_abs _).le
    have hac : |c| ∈ latticeDisjointComplement B := fun _ hz =>
      (hc hz).of_abs_le_left (abs_abs _).le
    rw [(hc hb).symm.abs_add, h.linearProjection_add hab hac, h.linearProjection_add hb hc]

private theorem abs_linearProjection_le (h : IsProjectionBand B) (x : E) :
    |h.linearProjection x| ≤ |x| := by
  obtain ⟨b, hb, c, hc, rfl⟩ := h.exists_add x
  rw [h.linearProjection_add hb hc, (hc hb).symm.abs_add]
  exact le_add_of_nonneg_right (abs_nonneg c)

/-- The projection onto the band along its disjoint complement. -/
def projection (h : IsProjectionBand B) : E →L[ℝ] E :=
  h.latticeLinearProjection.toLinearMap.mkContinuous 1 fun x => by
    simpa only [one_mul] using norm_le_norm_of_abs_le_abs (h.abs_linearProjection_le x)

theorem projection_apply_add (h : IsProjectionBand B) {b c : E}
    (hb : b ∈ B) (hc : c ∈ latticeDisjointComplement B) : h.projection (b + c) = b :=
  h.linearProjection_add hb hc

theorem projection_mem (h : IsProjectionBand B) (x : E) : h.projection x ∈ B :=
  Submodule.IsCompl.projection_apply_mem h.isCompl x

theorem projection_eq_self (h : IsProjectionBand B) {x : E} (hx : x ∈ B) : h.projection x = x :=
  Submodule.IsCompl.projection_apply_left h.isCompl ⟨x, hx⟩

theorem projection_range (h : IsProjectionBand B) : range h.projection = B := by
  ext x
  exact ⟨fun ⟨y, hy⟩ => hy ▸ h.projection_mem y, fun hx => ⟨x, h.projection_eq_self hx⟩⟩

theorem projection_eq_zero_iff (h : IsProjectionBand B) (x : E) :
    h.projection x = 0 ↔ x ∈ latticeDisjointComplement B :=
  Submodule.IsCompl.projection_apply_eq_zero_iff h.isCompl

@[simp] theorem projection_idempotent (h : IsProjectionBand B) (x : E) :
    h.projection (h.projection x) = h.projection x :=
  h.projection_eq_self (h.projection_mem x)

theorem norm_projection_apply_le (h : IsProjectionBand B) (x : E) : ‖h.projection x‖ ≤ ‖x‖ :=
  norm_le_norm_of_abs_le_abs (h.abs_linearProjection_le x)

theorem norm_projection_le_one (h : IsProjectionBand B) : ‖h.projection‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    simpa only [one_mul] using h.norm_projection_apply_le x

@[simp] theorem projection_map_abs (h : IsProjectionBand B) (x : E) :
    h.projection |x| = |h.projection x| :=
  h.latticeLinearProjection.map_latticeAbs x

@[simp] theorem projection_map_sup (h : IsProjectionBand B) (x y : E) :
    h.projection (x ⊔ y) = h.projection x ⊔ h.projection y :=
  h.latticeLinearProjection.map_sup x y

@[simp] theorem projection_map_inf (h : IsProjectionBand B) (x y : E) :
    h.projection (x ⊓ y) = h.projection x ⊓ h.projection y :=
  h.latticeLinearProjection.map_inf x y

end IsProjectionBand

end

end NakanoLattices
