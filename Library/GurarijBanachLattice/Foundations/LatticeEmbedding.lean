import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Operator.NormedSpace
import GurarijBanachLattice.Foundations.UnitBall

/-!
# Lattice-linear maps and isometric embeddings

The finite-dimensional arguments first produce real linear maps preserving
lattice absolute value.  Semantic embeddings additionally preserve norm.
This file records both interfaces, derives preservation of supremum and
infimum, and restricts lattice-linear isometries to the scaled
closed-unit-ball presentation.
-/

namespace GurarijBanachLattice

noncomputable section

variable (E F : Type*)
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]

/-- A real linear map preserving lattice absolute value. -/
structure LatticeLinearMap where
  toLinearMap : E →ₗ[ℝ] F
  map_latticeAbs' : ∀ x : E,
    toLinearMap |x| = |toLinearMap x|

namespace LatticeLinearMap

variable {E F}

instance : CoeFun (LatticeLinearMap E F) (fun _ => E → F) where
  coe f := f.toLinearMap

@[simp]
theorem map_zero (f : LatticeLinearMap E F) : f 0 = 0 :=
  f.toLinearMap.map_zero

@[simp]
theorem map_add (f : LatticeLinearMap E F) (x y : E) :
    f (x + y) = f x + f y :=
  f.toLinearMap.map_add x y

@[simp]
theorem map_neg (f : LatticeLinearMap E F) (x : E) :
    f (-x) = -f x :=
  f.toLinearMap.map_neg x

@[simp]
theorem map_sub (f : LatticeLinearMap E F) (x y : E) :
    f (x - y) = f x - f y :=
  f.toLinearMap.map_sub x y

@[simp]
theorem map_smul (f : LatticeLinearMap E F) (r : ℝ) (x : E) :
    f (r • x) = r • f x :=
  f.toLinearMap.map_smul r x

@[simp]
theorem map_latticeAbs (f : LatticeLinearMap E F) (x : E) :
    f |x| = |f x| :=
  f.map_latticeAbs' x

/-- Composition of lattice-linear maps. -/
def comp {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [Lattice G]
    (g : LatticeLinearMap F G) (f : LatticeLinearMap E F) :
    LatticeLinearMap E G where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_latticeAbs' := by
    intro x
    simp only [LinearMap.comp_apply, map_latticeAbs]

@[simp]
theorem comp_apply {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [Lattice G]
    (g : LatticeLinearMap F G) (f : LatticeLinearMap E F) (x : E) :
    g.comp f x = g (f x) :=
  rfl

variable [IsOrderedAddMonoid E] [IsOrderedAddMonoid F]

@[simp]
theorem map_sup (f : LatticeLinearMap E F) (x y : E) :
    f (x ⊔ y) = f x ⊔ f y := by
  rw [sup_eq_half_smul_add_add_abs_sub,
    sup_eq_half_smul_add_add_abs_sub]
  simp only [map_smul, map_add, map_sub, map_latticeAbs]

@[simp]
theorem map_inf (f : LatticeLinearMap E F) (x y : E) :
    f (x ⊓ y) = f x ⊓ f y := by
  rw [inf_eq_half_smul_add_sub_abs_sub,
    inf_eq_half_smul_add_sub_abs_sub]
  simp only [map_smul, map_sub, map_add, map_latticeAbs]

/-- A lattice-linear map is monotone. -/
theorem monotone (f : LatticeLinearMap E F) : Monotone f := by
  intro x y xLeY
  have supEq : x ⊔ y = y := sup_eq_right.mpr xLeY
  have mappedSupEq := congrArg f supEq
  rw [f.map_sup] at mappedSupEq
  exact sup_eq_right.mp mappedSupEq

end LatticeLinearMap

/-- A real linear isometry preserving lattice absolute value.  Supremum and
infimum preservation follow from these fields. -/
structure LatticeLinearIsometry where
  toLinearIsometry : E →ₗᵢ[ℝ] F
  map_latticeAbs' : ∀ x : E,
    toLinearIsometry |x| = |toLinearIsometry x|

namespace LatticeLinearIsometry

variable {E F}

/-- The identity lattice-linear isometry. -/
def id : LatticeLinearIsometry E E where
  toLinearIsometry := LinearIsometry.id
  map_latticeAbs' := fun _ => rfl

/-- The first-coordinate injection into a supremum-norm product, as a
lattice-linear isometry. -/
def prodInl [RealBanachLattice E] [RealBanachLattice F] :
    LatticeLinearIsometry E (E × F) where
  toLinearIsometry := LinearIsometry.inl ℝ E F
  map_latticeAbs' := by
    intro x
    ext
    · rfl
    · change 0 = |(0 : F)|
      simp

/-- The second-coordinate injection into a supremum-norm product, as a
lattice-linear isometry. -/
def prodInr [RealBanachLattice E] [RealBanachLattice F] :
    LatticeLinearIsometry F (E × F) where
  toLinearIsometry := LinearIsometry.inr ℝ E F
  map_latticeAbs' := by
    intro x
    ext
    · change 0 = |(0 : E)|
      simp
    · rfl

/-- Forget norm preservation from a lattice-linear isometry. -/
def toLatticeLinearMap (f : LatticeLinearIsometry E F) :
    LatticeLinearMap E F where
  toLinearMap := f.toLinearIsometry.toLinearMap
  map_latticeAbs' := f.map_latticeAbs'

instance : CoeFun (LatticeLinearIsometry E F) (fun _ => E → F) where
  coe f := f.toLinearIsometry

/-- Composition of lattice-linear isometries. -/
def comp {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [Lattice G]
    (g : LatticeLinearIsometry F G) (f : LatticeLinearIsometry E F) :
    LatticeLinearIsometry E G where
  toLinearIsometry := g.toLinearIsometry.comp f.toLinearIsometry
  map_latticeAbs' := by
    intro point
    change g (f |point|) = |g (f point)|
    rw [f.map_latticeAbs', g.map_latticeAbs']

@[simp]
theorem id_apply (point : E) : (id : LatticeLinearIsometry E E) point = point :=
  rfl

@[simp]
theorem comp_apply {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [Lattice G]
    (g : LatticeLinearIsometry F G) (f : LatticeLinearIsometry E F)
    (point : E) :
    comp g f point = g (f point) :=
  rfl

@[simp]
theorem prodInl_apply [RealBanachLattice E] [RealBanachLattice F] (point : E) :
    (prodInl : LatticeLinearIsometry E (E × F)) point = (point, 0) :=
  rfl

@[simp]
theorem prodInr_apply [RealBanachLattice E] [RealBanachLattice F] (point : F) :
    (prodInr : LatticeLinearIsometry F (E × F)) point = (0, point) :=
  rfl

@[simp]
theorem toLatticeLinearMap_apply (f : LatticeLinearIsometry E F) (x : E) :
    f.toLatticeLinearMap x = f x :=
  rfl

@[simp]
theorem map_zero (f : LatticeLinearIsometry E F) : f 0 = 0 :=
  f.toLinearIsometry.map_zero

@[simp]
theorem map_add (f : LatticeLinearIsometry E F) (x y : E) :
    f (x + y) = f x + f y :=
  f.toLinearIsometry.map_add x y

@[simp]
theorem map_neg (f : LatticeLinearIsometry E F) (x : E) :
    f (-x) = -f x :=
  f.toLinearIsometry.map_neg x

@[simp]
theorem map_sub (f : LatticeLinearIsometry E F) (x y : E) :
    f (x - y) = f x - f y :=
  f.toLinearIsometry.map_sub x y

@[simp]
theorem map_smul (f : LatticeLinearIsometry E F) (r : ℝ) (x : E) :
    f (r • x) = r • f x :=
  f.toLinearIsometry.map_smul r x

@[simp]
theorem norm_map (f : LatticeLinearIsometry E F) (x : E) :
    ‖f x‖ = ‖x‖ :=
  f.toLinearIsometry.norm_map x

@[simp]
theorem map_latticeAbs (f : LatticeLinearIsometry E F) (x : E) :
    f |x| = |f x| :=
  f.map_latticeAbs' x

section OrderedAdditive

variable [IsOrderedAddMonoid E] [IsOrderedAddMonoid F]

@[simp]
theorem map_sup (f : LatticeLinearIsometry E F) (x y : E) :
    f (x ⊔ y) = f x ⊔ f y := by
  rw [sup_eq_half_smul_add_add_abs_sub,
    sup_eq_half_smul_add_add_abs_sub]
  simp only [map_smul, map_add, map_sub, map_latticeAbs]

@[simp]
theorem map_inf (f : LatticeLinearIsometry E F) (x y : E) :
    f (x ⊓ y) = f x ⊓ f y := by
  rw [inf_eq_half_smul_add_sub_abs_sub,
    inf_eq_half_smul_add_sub_abs_sub]
  simp only [map_smul, map_sub, map_add, map_latticeAbs]

end OrderedAdditive

/-- The induced map on closed unit balls. -/
def unitBallMap (f : LatticeLinearIsometry E F) :
    ClosedUnitBall E → ClosedUnitBall F := fun x =>
  ⟨f x.1, by simpa only [norm_map] using x.2⟩

@[simp]
theorem unitBallMap_val (f : LatticeLinearIsometry E F)
    (x : ClosedUnitBall E) :
    (f.unitBallMap x).1 = f x.1 :=
  rfl

/-- Restriction to the manuscript's scaled unit balls is still an isometry. -/
theorem unitBallMap_isometry (f : LatticeLinearIsometry E F) :
    Isometry f.unitBallMap :=
  Isometry.of_dist_eq fun x y => by
    rw [ClosedUnitBall.dist_eq_half_norm,
      ClosedUnitBall.dist_eq_half_norm]
    simp only [unitBallMap_val, ← map_sub, ← map_smul, norm_map]

/-- A dense lattice-linear isometry remains dense after restriction to the
closed unit balls.  In the only nontrivial case, radially rescale an ambient
approximant to norm one.  The factor `1 / 2` in the unit-ball metric absorbs
the two applications of the ambient approximation error. -/
theorem unitBallMap_denseRange (f : LatticeLinearIsometry E F)
    (hf : DenseRange f) :
    DenseRange f.unitBallMap := by
  rw [Metric.denseRange_iff]
  intro y radius radiusPositive
  obtain ⟨x, hx⟩ :=
    Metric.denseRange_iff.mp hf y.1 radius radiusPositive
  have hxNorm : ‖f x - y.1‖ < radius := by
    simpa only [dist_eq_norm, norm_sub_rev] using hx
  by_cases hxUnit : ‖x‖ ≤ 1
  · refine ⟨⟨x, hxUnit⟩, ?_⟩
    rw [ClosedUnitBall.dist_eq_half_norm, norm_smul]
    simp only [unitBallMap_val, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    rw [norm_sub_rev]
    linarith
  · have hxLarge : 1 < ‖x‖ := lt_of_not_ge hxUnit
    have hxPositive : 0 < ‖x‖ := zero_lt_one.trans hxLarge
    have hscaledUnit : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
        inv_mul_cancel₀ hxPositive.ne']
    refine ⟨⟨‖x‖⁻¹ • x, hscaledUnit⟩, ?_⟩
    have hinverseLeOne : ‖x‖⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ hxLarge.le
    have hradial :
        ‖f (‖x‖⁻¹ • x) - f x‖ = ‖x‖ - 1 := by
      rw [map_smul, show ‖x‖⁻¹ • f x - f x =
          (‖x‖⁻¹ - 1) • f x by module,
        norm_smul, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr hinverseLeOne), norm_map]
      field_simp [hxPositive.ne']
      ring
    have hboundary : ‖x‖ - 1 ≤ ‖f x - y.1‖ := by
      calc
        ‖x‖ - 1 = ‖f x‖ - 1 := by rw [norm_map]
        _ ≤ ‖f x‖ - ‖y.1‖ := sub_le_sub_left y.2 _
        _ ≤ ‖f x - y.1‖ := norm_sub_norm_le _ _
    have hfinal :
        ‖f (‖x‖⁻¹ • x) - y.1‖ < 2 * radius := by
      calc
        ‖f (‖x‖⁻¹ • x) - y.1‖ ≤
            ‖f (‖x‖⁻¹ • x) - f x‖ + ‖f x - y.1‖ := by
          simpa only [sub_add_sub_cancel] using
            norm_add_le (f (‖x‖⁻¹ • x) - f x) (f x - y.1)
        _ ≤ 2 * ‖f x - y.1‖ := by rw [hradial]; linarith
        _ < 2 * radius := by linarith
    rw [ClosedUnitBall.dist_eq_half_norm, norm_smul]
    simp only [unitBallMap_val, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    rw [norm_sub_rev]
    linarith

@[simp]
theorem unitBallMap_zero (f : LatticeLinearIsometry E F) :
    f.unitBallMap ClosedUnitBall.zero = ClosedUnitBall.zero := by
  apply Subtype.ext
  simp only [unitBallMap_val, ClosedUnitBall.zero_val, map_zero]

@[simp]
theorem unitBallMap_neg (f : LatticeLinearIsometry E F)
    (x : ClosedUnitBall E) :
    f.unitBallMap (ClosedUnitBall.neg x) =
      ClosedUnitBall.neg (f.unitBallMap x) := by
  apply Subtype.ext
  simp only [unitBallMap_val, ClosedUnitBall.neg_val, map_neg]

@[simp]
theorem unitBallMap_midpoint (f : LatticeLinearIsometry E F)
    (x y : ClosedUnitBall E) :
    f.unitBallMap (ClosedUnitBall.midpoint x y) =
      ClosedUnitBall.midpoint (f.unitBallMap x) (f.unitBallMap y) := by
  apply Subtype.ext
  simp only [unitBallMap_val, ClosedUnitBall.midpoint_val, map_smul, map_add]

variable [RealBanachLattice E] [RealBanachLattice F]

@[simp]
theorem unitBallMap_latticeAbs (f : LatticeLinearIsometry E F)
    (x : ClosedUnitBall E) :
    f.unitBallMap (ClosedUnitBall.latticeAbs x) =
      ClosedUnitBall.latticeAbs (f.unitBallMap x) := by
  apply Subtype.ext
  simp only [unitBallMap_val, ClosedUnitBall.latticeAbs_val,
    map_latticeAbs]

end LatticeLinearIsometry

end

end GurarijBanachLattice
