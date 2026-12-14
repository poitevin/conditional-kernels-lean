import GurarijBanachLattice.ModelTheory.ExternalHullUnitBall
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Extending bounded-language embeddings to reconstructed hulls

External bounded-language embeddings preserve the contraction maps and hence
act at every dyadic scale.  Their action descends to the reconstructed hull,
where it preserves addition, norm, and lattice absolute value.  Continuity of
this additive isometry upgrades it to a real-linear isometry, yielding the
unique lattice-linear extension asserted by the manuscript.  Conversely,
every lattice-linear isometry restricts to an external unit-ball embedding.
-/

namespace GurarijBanachLattice

noncomputable section

universe u v w

namespace BoundedUnitBall.ExternalStructure

attribute [local instance] metricSpace completeSpace
attribute [local instance] BoundedUnitBall.Structure.normedAddCommGroup
  BoundedUnitBall.Structure.normedSpace BoundedUnitBall.Structure.lattice
  BoundedUnitBall.Structure.realBanachLattice

/-- An embedding between arbitrary external bounded-language structures. -/
structure Embedding (source : ExternalStructure.{u})
    (target : ExternalStructure.{v}) where
  toFun : source.Carrier → target.Carrier
  dist_eq : ∀ left right, dist (toFun left) (toFun right) = dist left right
  map_zero : toFun source.zero = target.zero
  map_neg : ∀ point, toFun (source.neg point) = target.neg (toFun point)
  map_midpoint : ∀ left right,
    toFun (source.midpoint left right) =
      target.midpoint (toFun left) (toFun right)
  map_latticeAbs : ∀ point,
    toFun (source.latticeAbs point) = target.latticeAbs (toFun point)
  map_normPredicate : ∀ point,
    target.normPredicate (toFun point) = source.normPredicate point

namespace Embedding

variable {source : ExternalStructure.{u}} {target : ExternalStructure.{v}}

instance : CoeFun (Embedding source target)
    (fun _ => source.Carrier → target.Carrier) where
  coe := toFun

/-- The identity external embedding. -/
def id (model : ExternalStructure.{u}) : Embedding model model where
  toFun := fun point => point
  dist_eq := fun _ _ => rfl
  map_zero := rfl
  map_neg := fun _ => rfl
  map_midpoint := fun _ _ => rfl
  map_latticeAbs := fun _ => rfl
  map_normPredicate := fun _ => rfl

/-- Composition of external embeddings. -/
def comp {middle : ExternalStructure.{v}} {target : ExternalStructure.{w}}
    (second : Embedding middle target) (first : Embedding source middle) :
    Embedding source target where
  toFun := fun point => second (first point)
  dist_eq := fun left right => by rw [second.dist_eq, first.dist_eq]
  map_zero := by rw [first.map_zero, second.map_zero]
  map_neg := fun point => by rw [first.map_neg, second.map_neg]
  map_midpoint := fun left right => by
    rw [first.map_midpoint, second.map_midpoint]
  map_latticeAbs := fun point => by
    rw [first.map_latticeAbs, second.map_latticeAbs]
  map_normPredicate := fun point => by
    rw [second.map_normPredicate, first.map_normPredicate]

/-- Forget surjectivity from an external structure isomorphism. -/
def ofIsomorphism (isomorphism : Isomorphism source target) :
    Embedding source target where
  toFun := isomorphism.toEquiv
  dist_eq := isomorphism.dist_eq
  map_zero := isomorphism.map_zero
  map_neg := isomorphism.map_neg
  map_midpoint := isomorphism.map_midpoint
  map_latticeAbs := isomorphism.map_latticeAbs
  map_normPredicate := isomorphism.map_normPredicate

/-- An external embedding is injective because it preserves distance. -/
theorem injective (embedding : Embedding source target) :
    Function.Injective embedding := by
  intro first second equality
  apply dist_eq_zero.mp
  rw [← embedding.dist_eq, equality, dist_self]

/-- External term evaluation commutes with every external embedding. -/
theorem evalTerm_map (embedding : Embedding source target) {arity : ℕ}
    (term : UnitBallTerm arity)
    (assignment : Fin arity → source.Carrier) :
    embedding (source.evalTerm term assignment) =
      target.evalTerm term (fun coordinate => embedding (assignment coordinate)) := by
  induction term with
  | «variable» coordinate => rfl
  | zero => exact embedding.map_zero
  | neg child induction =>
      simp only [evalTerm]
      rw [embedding.map_neg, induction]
  | midpoint left right leftInduction rightInduction =>
      simp only [evalTerm]
      rw [embedding.map_midpoint, leftInduction, rightInduction]
  | latticeAbs child induction =>
      simp only [evalTerm]
      rw [embedding.map_latticeAbs, induction]

/-- External embeddings preserve every rational quantifier-free formula
value. -/
theorem evalQF_map (embedding : Embedding source target) {arity : ℕ}
    (formula : RationalQFFormula arity)
    (assignment : Fin arity → source.Carrier) :
    target.evalQF formula (fun coordinate => embedding (assignment coordinate)) =
      source.evalQF formula assignment := by
  induction formula with
  | norm term =>
      simp only [evalQF]
      rw [← embedding.evalTerm_map, embedding.map_normPredicate]
  | constant value => rfl
  | affine₂ bias first second left right leftInduction rightInduction =>
      simp only [evalQF]
      rw [leftInduction, rightInduction]
  | min left right leftInduction rightInduction =>
      simp only [evalQF]
      rw [leftInduction, rightInduction]
  | max left right leftInduction rightInduction =>
      simp only [evalQF]
      rw [leftInduction, rightInduction]

/-- External embeddings preserve one contraction toward zero. -/
theorem map_radialContraction (embedding : Embedding source target)
    (point : source.Carrier) :
    embedding (radialContraction source point) =
      radialContraction target (embedding point) := by
  unfold radialContraction
  rw [embedding.map_midpoint, embedding.map_zero]

/-- External embeddings preserve every iterated radial contraction. -/
theorem map_radialContractionPow (embedding : Embedding source target)
    (exponent : ℕ) (point : source.Carrier) :
    embedding (radialContractionPow source exponent point) =
      radialContractionPow target exponent (embedding point) := by
  induction exponent with
  | zero => rfl
  | succ exponent induction =>
      rw [radialContractionPow_succ, radialContractionPow_succ,
        embedding.map_radialContraction, induction]

/-- A lattice-linear isometry restricts to an embedding of its external
closed-unit-ball structures. -/
def ofLatticeLinearIsometry
    (sourceModel : BoundedUnitBall.Structure.{u})
    (targetModel : BoundedUnitBall.Structure.{v})
    (embedding : LatticeLinearIsometry sourceModel.Carrier
      targetModel.Carrier) :
    Embedding (ExternalStructure.ofBundled sourceModel)
      (ExternalStructure.ofBundled targetModel) where
  toFun := embedding.unitBallMap
  dist_eq := embedding.unitBallMap_isometry.dist_eq
  map_zero := embedding.unitBallMap_zero
  map_neg := embedding.unitBallMap_neg
  map_midpoint := embedding.unitBallMap_midpoint
  map_latticeAbs := embedding.unitBallMap_latticeAbs
  map_normPredicate := by
    intro point
    apply Subtype.ext
    change ‖embedding point.1‖ = ‖point.1‖
    exact embedding.norm_map point.1

end Embedding

namespace DyadicScalePoint

variable {source : ExternalStructure.{u}} {target : ExternalStructure.{v}}

/-- Apply an external embedding without changing a representative's dyadic
scale. -/
def map (embedding : Embedding source target)
    (representative : DyadicScalePoint source) : DyadicScalePoint target :=
  ⟨representative.exponent, embedding representative.point⟩

/-- Mapping a representative preserves cross-contraction equivalence. -/
theorem map_equivalent (embedding : Embedding source target)
    {first second : DyadicScalePoint source}
    (equivalent : Equivalent first second) :
    Equivalent (map embedding first) (map embedding second) := by
  unfold Equivalent map
  dsimp only
  rw [← embedding.map_radialContractionPow,
    ← embedding.map_radialContractionPow]
  exact congrArg embedding equivalent

/-- Representative addition commutes with an external embedding. -/
theorem map_add (embedding : Embedding source target)
    (first second : DyadicScalePoint source) :
    map embedding (add first second) =
      add (map embedding first) (map embedding second) := by
  cases first with
  | mk firstExponent firstPoint =>
    cases second with
    | mk secondExponent secondPoint =>
      simp only [map, add]
      rw [embedding.map_midpoint,
        embedding.map_radialContractionPow,
        embedding.map_radialContractionPow]

/-- Representative zero commutes with an external embedding. -/
theorem map_zero (embedding : Embedding source target) :
    map embedding (zero : DyadicScalePoint source) =
      (zero : DyadicScalePoint target) := by
  unfold map zero
  dsimp only
  rw [embedding.map_zero]

/-- Representative negation commutes with an external embedding. -/
theorem map_neg (embedding : Embedding source target)
    (representative : DyadicScalePoint source) :
    map embedding (neg representative) = neg (map embedding representative) := by
  cases representative with
  | mk exponent point =>
    unfold map neg
    dsimp only
    rw [embedding.map_neg]

/-- Representative lattice absolute value commutes with an external
embedding. -/
theorem map_latticeAbs (embedding : Embedding source target)
    (representative : DyadicScalePoint source) :
    map embedding (latticeAbs representative) =
      latticeAbs (map embedding representative) := by
  cases representative with
  | mk exponent point =>
    unfold map latticeAbs
    dsimp only
    rw [embedding.map_latticeAbs]

/-- Representative scaled norms are preserved by an external embedding. -/
theorem scaledNorm_map (embedding : Embedding source target)
    (representative : DyadicScalePoint source) :
    scaledNorm (map embedding representative) = scaledNorm representative := by
  unfold scaledNorm map
  dsimp only
  rw [embedding.map_normPredicate]

end DyadicScalePoint

namespace DyadicBalancedHull

variable {source : ExternalStructure.{u}} {target : ExternalStructure.{v}}
    (sourceTheory : source.IsModel rationalRealBanachLatticeAxiomTheory)
    (targetTheory : target.IsModel rationalRealBanachLatticeAxiomTheory)

/-- The map on reconstructed hulls induced at every dyadic scale by an
external embedding. -/
def map (embedding : Embedding source target) :
    DyadicBalancedHull source sourceTheory →
      DyadicBalancedHull target targetTheory :=
  Quotient.map' (DyadicScalePoint.map embedding)
    (fun _ _ equivalent => DyadicScalePoint.map_equivalent embedding equivalent)

@[simp]
theorem map_mk (embedding : Embedding source target)
    (representative : DyadicScalePoint source) :
    map sourceTheory targetTheory embedding (Quotient.mk'' representative) =
      Quotient.mk'' (DyadicScalePoint.map embedding representative) :=
  rfl

/-- The induced hull map extends the original embedding at scale zero. -/
@[simp]
theorem map_ofCarrier (embedding : Embedding source target)
    (point : source.Carrier) :
    map sourceTheory targetTheory embedding (ofCarrier sourceTheory point) =
      ofCarrier targetTheory (embedding point) :=
  rfl

/-- The induced hull map preserves norms. -/
theorem norm_map (embedding : Embedding source target)
    (point : DyadicBalancedHull source sourceTheory) :
    ‖map sourceTheory targetTheory embedding point‖ = ‖point‖ := by
  refine Quotient.ind' ?_ point
  intro representative
  exact DyadicScalePoint.scaledNorm_map embedding representative

/-- The induced hull map preserves zero. -/
theorem map_zero (embedding : Embedding source target) :
    map sourceTheory targetTheory embedding 0 = 0 := by
  change map sourceTheory targetTheory embedding
      (Quotient.mk'' (DyadicScalePoint.zero : DyadicScalePoint source)) =
    Quotient.mk'' (DyadicScalePoint.zero : DyadicScalePoint target)
  rw [map_mk, DyadicScalePoint.map_zero]

/-- The induced hull map preserves addition. -/
theorem map_add (embedding : Embedding source target)
    (first second : DyadicBalancedHull source sourceTheory) :
    map sourceTheory targetTheory embedding (first + second) =
      map sourceTheory targetTheory embedding first +
        map sourceTheory targetTheory embedding second := by
  refine Quotient.ind₂' ?_ first second
  intro firstRepresentative secondRepresentative
  change Quotient.mk''
      (DyadicScalePoint.map embedding
        (DyadicScalePoint.add firstRepresentative secondRepresentative)) =
    Quotient.mk''
      (DyadicScalePoint.add
        (DyadicScalePoint.map embedding firstRepresentative)
        (DyadicScalePoint.map embedding secondRepresentative))
  rw [DyadicScalePoint.map_add]

/-- The induced hull map preserves negation. -/
theorem map_neg (embedding : Embedding source target)
    (point : DyadicBalancedHull source sourceTheory) :
    map sourceTheory targetTheory embedding (-point) =
      -map sourceTheory targetTheory embedding point := by
  refine Quotient.ind' ?_ point
  intro representative
  change Quotient.mk''
      (DyadicScalePoint.map embedding (DyadicScalePoint.neg representative)) =
    Quotient.mk''
      (DyadicScalePoint.neg (DyadicScalePoint.map embedding representative))
  rw [DyadicScalePoint.map_neg]

/-- The induced hull map preserves lattice absolute value. -/
theorem map_latticeAbs (embedding : Embedding source target)
    (point : DyadicBalancedHull source sourceTheory) :
    map sourceTheory targetTheory embedding |point| =
      |map sourceTheory targetTheory embedding point| := by
  rw [abs_eq_latticeAbs sourceTheory, abs_eq_latticeAbs targetTheory]
  refine Quotient.ind' ?_ point
  intro representative
  change Quotient.mk''
      (DyadicScalePoint.map embedding
        (DyadicScalePoint.latticeAbs representative)) =
    Quotient.mk''
      (DyadicScalePoint.latticeAbs
        (DyadicScalePoint.map embedding representative))
  rw [DyadicScalePoint.map_latticeAbs]

/-- The induced hull map preserves subtraction. -/
theorem map_sub (embedding : Embedding source target)
    (first second : DyadicBalancedHull source sourceTheory) :
    map sourceTheory targetTheory embedding (first - second) =
      map sourceTheory targetTheory embedding first -
        map sourceTheory targetTheory embedding second := by
  rw [sub_eq_add_neg, sub_eq_add_neg,
    map_add sourceTheory targetTheory,
    map_neg sourceTheory targetTheory]

/-- The induced hull map as an additive homomorphism. -/
def addMonoidHom (embedding : Embedding source target) :
    DyadicBalancedHull source sourceTheory →+
      DyadicBalancedHull target targetTheory where
  toFun := map sourceTheory targetTheory embedding
  map_zero' := map_zero sourceTheory targetTheory embedding
  map_add' := map_add sourceTheory targetTheory embedding

@[simp]
theorem addMonoidHom_apply (embedding : Embedding source target)
    (point : DyadicBalancedHull source sourceTheory) :
    addMonoidHom sourceTheory targetTheory embedding point =
      map sourceTheory targetTheory embedding point :=
  rfl

/-- The induced additive hull map is an isometry. -/
theorem map_isometry (embedding : Embedding source target) :
    Isometry (map sourceTheory targetTheory embedding) :=
  Isometry.of_dist_eq fun first second => by
    rw [dist_eq_norm, dist_eq_norm,
      ← map_sub sourceTheory targetTheory embedding,
      norm_map sourceTheory targetTheory embedding]

/-- Continuity upgrades the induced additive map uniquely to a real-linear
map. -/
def continuousLinearMap (embedding : Embedding source target) :
    DyadicBalancedHull source sourceTheory →L[ℝ]
      DyadicBalancedHull target targetTheory :=
  (addMonoidHom sourceTheory targetTheory embedding).toRealLinearMap
    (map_isometry sourceTheory targetTheory embedding).continuous

@[simp]
theorem continuousLinearMap_apply (embedding : Embedding source target)
    (point : DyadicBalancedHull source sourceTheory) :
    continuousLinearMap sourceTheory targetTheory embedding point =
      map sourceTheory targetTheory embedding point :=
  rfl

/-- The induced hull map as a real linear isometry. -/
def linearIsometry (embedding : Embedding source target) :
    DyadicBalancedHull source sourceTheory →ₗᵢ[ℝ]
      DyadicBalancedHull target targetTheory where
  toLinearMap :=
    (continuousLinearMap sourceTheory targetTheory embedding).toLinearMap
  norm_map' := norm_map sourceTheory targetTheory embedding

@[simp]
theorem linearIsometry_apply (embedding : Embedding source target)
    (point : DyadicBalancedHull source sourceTheory) :
    linearIsometry sourceTheory targetTheory embedding point =
      map sourceTheory targetTheory embedding point :=
  rfl

/-- The external embedding extends to a lattice-linear isometry of the
reconstructed real Banach lattices. -/
def latticeLinearIsometry (embedding : Embedding source target) :
    LatticeLinearIsometry
      (DyadicBalancedHull source sourceTheory)
      (DyadicBalancedHull target targetTheory) where
  toLinearIsometry := linearIsometry sourceTheory targetTheory embedding
  map_latticeAbs' := map_latticeAbs sourceTheory targetTheory embedding

@[simp]
theorem latticeLinearIsometry_apply (embedding : Embedding source target)
    (point : DyadicBalancedHull source sourceTheory) :
    latticeLinearIsometry sourceTheory targetTheory embedding point =
      map sourceTheory targetTheory embedding point :=
  rfl

/-- The lattice-linear extension restricts to the original embedding on the
scale-zero carrier. -/
@[simp]
theorem latticeLinearIsometry_ofCarrier (embedding : Embedding source target)
    (point : source.Carrier) :
    latticeLinearIsometry sourceTheory targetTheory embedding
        (ofCarrier sourceTheory point) =
      ofCarrier targetTheory (embedding point) :=
  rfl

private theorem latticeLinearIsometry_ext
    {first second : LatticeLinearIsometry
      (DyadicBalancedHull source sourceTheory)
      (DyadicBalancedHull target targetTheory)}
    (equal : ∀ point, first point = second point) : first = second := by
  cases first with
  | mk firstLinear firstAbs =>
    cases second with
    | mk secondLinear secondAbs =>
      have linearEqual : firstLinear = secondLinear :=
        LinearIsometry.ext equal
      subst secondLinear
      rfl

/-- A lattice-linear map out of the reconstructed hull is determined by its
values on the external scale-zero carrier. -/
theorem latticeLinearIsometry_eq_of_eq_on_ofCarrier
    (embedding : Embedding source target)
    (candidate : LatticeLinearIsometry
      (DyadicBalancedHull source sourceTheory)
      (DyadicBalancedHull target targetTheory))
    (agrees : ∀ point : source.Carrier,
      candidate (ofCarrier sourceTheory point) =
        ofCarrier targetTheory (embedding point)) :
    candidate = latticeLinearIsometry sourceTheory targetTheory embedding := by
  apply latticeLinearIsometry_ext
  intro point
  refine Quotient.ind' ?_ point
  intro representative
  change candidate (atScale sourceTheory representative.exponent
      representative.point) =
    latticeLinearIsometry sourceTheory targetTheory embedding
      (atScale sourceTheory representative.exponent representative.point)
  calc
    candidate (atScale sourceTheory representative.exponent
        representative.point) =
        ((2 : ℝ) ^ representative.exponent) •
          candidate (ofCarrier sourceTheory representative.point) := by
      rw [atScale_eq_pow_smul_ofCarrier sourceTheory,
        LatticeLinearIsometry.map_smul]
    _ = ((2 : ℝ) ^ representative.exponent) •
          ofCarrier targetTheory (embedding representative.point) := by
      rw [agrees]
    _ = atScale targetTheory representative.exponent
          (embedding representative.point) :=
      (atScale_eq_pow_smul_ofCarrier targetTheory _ _).symm
    _ = latticeLinearIsometry sourceTheory targetTheory embedding
          (atScale sourceTheory representative.exponent
            representative.point) :=
      rfl

/-- Every external embedding has a unique lattice-linear isometric extension
to the reconstructed ambient Banach lattices. -/
theorem existsUnique_latticeLinearIsometry_extension
    (embedding : Embedding source target) :
    ∃! extension : LatticeLinearIsometry
        (DyadicBalancedHull source sourceTheory)
        (DyadicBalancedHull target targetTheory),
      ∀ point : source.Carrier,
        extension (ofCarrier sourceTheory point) =
          ofCarrier targetTheory (embedding point) := by
  refine ⟨latticeLinearIsometry sourceTheory targetTheory embedding,
    latticeLinearIsometry_ofCarrier sourceTheory targetTheory embedding, ?_⟩
  intro candidate agrees
  exact latticeLinearIsometry_eq_of_eq_on_ofCarrier sourceTheory targetTheory
    embedding candidate agrees

end DyadicBalancedHull

end BoundedUnitBall.ExternalStructure

end

end GurarijBanachLattice
