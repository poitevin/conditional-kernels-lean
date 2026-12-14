import Axioms2.PrincipalBandAssembly
import NakanoLattices.MeasureAlgebras.BooleanNakanoNormedLattice
import NakanoLattices.MeasureAlgebras.ProductIntegral
import NakanoLattices.Reconstruction.ModelOrderBandSurjectivity
import NakanoLattices.Signatures.BooleanExponentDistribution
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Module.TransferInstance

/-! The modular and exponent law on the product of the original principal-band algebras. -/

namespace NakanoLattices

open Axioms2 ConditionalKernelsNondividing ContinuousLogic Filter GurarijBanachLattice MeasureTheory
  Nakano.ContinuousLogic Nakano.ContinuousLogic.NakanoTheory BanachLatticeTheory Set
open scoped ENNReal Topology

noncomputable section

universe v

variable {L : LanguageParameters} {I : WeightedDefect.ExponentInterval}
  {M : Structure.{0, 0, 0, v} (nakanoSignature L)}
  (hM : Theory.Models (reconstructionTheory L I) M.toPrestructure)
  [∀ n, CompleteSpace (M.Carrier n)]

local notation "E" => ClosedBallModel.CompletedSeparatedDirectedPoint (modelReduct hM)

local instance modelOrderProductAmbientBanachLattice : RealBanachLattice E where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

local instance modelOrderProductAmbientOrder : ConditionallyCompleteLattice E :=
  modelConditionallyCompleteLattice hM

set_option autoImplicit false
set_option maxHeartbeats 500000

private abbrev modelOrderProductBand (C : PrincipalBandCover E) (i : C.Index) : Type v :=
  (principalBandSublattice (C.generator i) (C.nonneg i)).Space

/-- The original order-closed ideals in one principal band of the cover. -/
abbrev modelOrderProductEvent (C : PrincipalBandCover E) (i : C.Index) : Type v :=
  BandEvents (modelOrderProductBand hM C i)

local notation "U" => modelOrderProductBand hM
local notation "B" => modelOrderProductEvent hM

@[implicit_reducible]
def modelOrderProductBandAlgebra (C : PrincipalBandCover E) (i : C.Index) :
    CompleteBooleanAlgebra (B C i) := modelOrderBandAlgebra hM (C.generator i) (C.nonneg i)

attribute [local instance] modelOrderProductBandAlgebra

private abbrev modelOrderProductBandJoin (C : PrincipalBandCover E) (i : C.Index)
    (a : ℕ → B C i) : B C i := ⨆ n, a n

private theorem modelOrderProductBandJoin_isLUB (C : PrincipalBandCover E) (i : C.Index)
    (a : ℕ → B C i) : IsLUB (range a) (modelOrderProductBandJoin hM C i a) := isLUB_iSup

local notation "bandJoin" => modelOrderProductBandJoin hM
local notation "bandIsLUB" => modelOrderProductBandJoin_isLUB hM
local notation "productJoin" => fun C => booleanProductSup (C := B C) (bandJoin C)
local notation "productIsLUB" => fun C => isLUB_booleanProductSup (C := B C) (bandIsLUB C)
local notation "K" => Icc I.lower I.upper

/-- The product measure sums the original order-defined band masses. -/
def modelOrderProductMeasure (C : PrincipalBandCover E) :
    BooleanSigmaMeasureData (∀ i, B C i) (productJoin C) :=
  booleanProductMeasure (C := B C) (cSup := bandJoin C)
    (fun i => modelOrderBandMeasureData hM (C.generator i) (C.nonneg i))

/-- A nonzero original event has a nonzero subevent of finite mass in a single band. -/
theorem modelOrderProductMeasure_semifinite (C : PrincipalBandCover E) (a : ∀ i, B C i)
    (ha : a ≠ ⊥) : ∃ b, b ≤ a ∧ b ≠ ⊥ ∧ (modelOrderProductMeasure hM C).mass b < ∞ := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ ⊥ := by
    by_contra! h
    exact ha (funext h)
  let b := Function.update (⊥ : ∀ i, B C i) i (a i)
  refine ⟨b, fun j => ?_, fun h => hi ?_, ?_⟩
  · by_cases hj : j = i
    · subst j
      rw [show b i = a i from Function.update_self _ _ _]
    · rw [show b j = ⊥ from Function.update_of_ne hj _ _]
      exact bot_le
  · simpa only [b, Function.update_self] using congrFun h i
  · let m j := modelOrderBandMeasureData hM (C.generator j) (C.nonneg j)
    change (∑' j, (m j).mass (b j)) < ∞
    rw [tsum_eq_single i]
    · rw [show b i = a i from Function.update_self _ _ _, modelOrderBandMeasureData_mass]
      exact ENNReal.ofReal_lt_top
    · intro j hj
      rw [show b j = ⊥ from Function.update_of_ne hj _ _]
      exact ((m j).mass_eq_zero_iff _).mpr rfl

/-- Each coordinate of the product exponent is the recovered exponent of that band. -/
def modelOrderProductExponent (C : PrincipalBandCover E) : IntrinsicRationalScalar (∀ i, B C i) ⊥ ⊤ :=
  booleanProductScalar (C := B C) (fun i => modelOrderBandExponent hM (C.generator i) (C.nonneg i))

/-- A Borel exponent event in the original product of principal-band algebras. -/
def modelOrderProductExponentValue (C : PrincipalBandCover E) (A : Set ℝ) (hA : MeasurableSet A) :
    ∀ i, B C i :=
  (booleanScalarEvaluation (productJoin C) (productIsLUB C) (modelOrderProductExponent hM C)).value A hA

theorem modelOrderProductExponentValue_coordinate (C : PrincipalBandCover E) (i : C.Index)
    {A : Set ℝ} (hA : MeasurableSet A) : modelOrderProductExponentValue hM C A hA i =
    (booleanScalarEvaluation (bandJoin C i) (bandIsLUB C i)
      (modelOrderBandExponent hM (C.generator i) (C.nonneg i))).value A hA := by
  rw [modelOrderProductExponentValue, booleanProductScalar_value (C := B C) (bandIsLUB C),
    modelOrderProductExponent, booleanProductScalarCoordinate_product]

theorem modelOrderProductExponentValue_compl (C : PrincipalBandCover E) {A : Set ℝ}
    (hA : MeasurableSet A) : modelOrderProductExponentValue hM C Aᶜ hA.compl =
      (modelOrderProductExponentValue hM C A hA)ᶜ :=
  (booleanScalarEvaluation (productJoin C) (productIsLUB C) (modelOrderProductExponent hM C)).map_compl A hA

theorem modelOrderProductExponent_value_Icc (C : PrincipalBandCover E) :
    (booleanScalarEvaluation (productJoin C) (productIsLUB C) (modelOrderProductExponent hM C)).value
      K measurableSet_Icc = ⊤ := by
  funext i
  exact (modelOrderProductExponentValue_coordinate hM C i measurableSet_Icc).trans
    (modelOrderBandExponent_value_Icc hM (C.generator i) (C.nonneg i))

/-- Project a vector onto an original principal band, with the band as codomain. -/
def modelOrderProductBandProjection (C : PrincipalBandCover E) (i : C.Index) (x : E) :
    U C i :=
  ⟨C.projection i x, by
    change C.projection i x ∈ (principalBandSublattice (C.generator i) (C.nonneg i) : Set E)
    rw [principalBandSublattice_coe]
    exact C.projection_mem i x⟩

/-- A vector gives the product scalar of its original band projections. -/
def modelOrderProductScalar (C : PrincipalBandCover E) (x : E) :
    IntrinsicRationalScalar (∀ i, B C i) ⊥ ⊤ :=
  booleanProductScalar (C := B C) (fun i => modelOrderBand_cutScalar hM (C.generator i) (C.nonneg i)
    (modelOrderProductBandProjection hM C i x))

theorem modelOrderProductScalar_coordinate (C : PrincipalBandCover E) (i : C.Index) (x : E) :
    booleanProductScalarCoordinate (modelOrderProductScalar hM C x) i =
      modelOrderBand_cutScalar hM (C.generator i) (C.nonneg i)
        (modelOrderProductBandProjection hM C i x) :=
  booleanProductScalarCoordinate_product _ _

private theorem modelOrderProductScalar_ext (C : PrincipalBandCover E)
    {f g : IntrinsicRationalScalar (∀ i, B C i) ⊥ ⊤}
    (h : ∀ i, booleanProductScalarCoordinate f i = booleanProductScalarCoordinate g i) : f = g :=
  IntrinsicRationalScalar.ext fun q => funext fun i => congrArg (fun s => s.cut q) (h i)

theorem modelOrderProductScalar_smul (C : PrincipalBandCover E) (x : E) (t : ℝ) :
    modelOrderProductScalar hM C (t • x) =
      booleanScalarSmul (productJoin C) (productIsLUB C) t (modelOrderProductScalar hM C x) := by
  apply modelOrderProductScalar_ext hM C
  intro i
  have hprojection : modelOrderProductBandProjection hM C i (t • x) =
      t • modelOrderProductBandProjection hM C i x := Subtype.ext (map_smul (C.projection i) t x)
  rw [booleanProductScalarCoordinate_smul (bandIsLUB C), modelOrderProductScalar_coordinate,
    modelOrderProductScalar_coordinate, hprojection, modelOrderBand_cutScalar_smul]

theorem modelOrderProductScalar_smul_of_pos (C : PrincipalBandCover E) (x : E) {t : ℝ} (_ht : 0 < t) :
    modelOrderProductScalar hM C (t • x) =
      booleanScalarSmul (productJoin C) (productIsLUB C) t (modelOrderProductScalar hM C x) :=
  modelOrderProductScalar_smul hM C x t

theorem modelOrderProductScalar_add (C : PrincipalBandCover E) (x y : E) :
    modelOrderProductScalar hM C (x + y) = booleanScalarAdd (productJoin C) (productIsLUB C)
      (modelOrderProductScalar hM C x) (modelOrderProductScalar hM C y) := by
  apply modelOrderProductScalar_ext hM C
  intro i
  have hprojection : modelOrderProductBandProjection hM C i (x + y) =
      modelOrderProductBandProjection hM C i x + modelOrderProductBandProjection hM C i y :=
    Subtype.ext (map_add (C.projection i) x y)
  rw [booleanProductScalarCoordinate_add (bandIsLUB C)]
  simp only [modelOrderProductScalar_coordinate, hprojection, modelOrderBand_cutScalar_add]

theorem modelOrderProductScalar_sub (C : PrincipalBandCover E) (x y : E) :
    modelOrderProductScalar hM C (x - y) = booleanScalarSub (productJoin C) (productIsLUB C)
      (modelOrderProductScalar hM C x) (modelOrderProductScalar hM C y) := by
  apply modelOrderProductScalar_ext hM C
  intro i
  have hprojection : modelOrderProductBandProjection hM C i (x - y) =
      modelOrderProductBandProjection hM C i x - modelOrderProductBandProjection hM C i y :=
    Subtype.ext (map_sub (C.projection i) x y)
  rw [booleanProductScalarCoordinate_sub (bandIsLUB C)]
  simp only [modelOrderProductScalar_coordinate, hprojection, modelOrderBand_cutScalar_sub]

theorem modelOrderProductScalar_abs (C : PrincipalBandCover E) (x : E) :
    modelOrderProductScalar hM C |x| = booleanScalarAbs (productJoin C) (productIsLUB C)
      (modelOrderProductScalar hM C x) := by
  apply modelOrderProductScalar_ext hM C
  intro i
  have hprojection : modelOrderProductBandProjection hM C i |x| = |modelOrderProductBandProjection hM C i x| :=
    Subtype.ext ((carrierCandidateLatticeLinearMap (C.generator i) (C.nonneg i)).map_latticeAbs x)
  rw [booleanProductScalarCoordinate_abs (bandIsLUB C)]
  simp only [modelOrderProductScalar_coordinate, hprojection, modelOrderBand_cutScalar_abs]

/-- The product of the original cuts detects the order of the ambient lattice. -/
theorem modelOrderProductScalar_le_iff (C : PrincipalBandCover E) (x y : E) :
    modelOrderProductScalar hM C x ≤ modelOrderProductScalar hM C y ↔ x ≤ y := by
  have hcoordinate (i : C.Index) := modelOrderBand_cutScalar_le_iff hM (C.generator i) (C.nonneg i)
    (modelOrderProductBandProjection hM C i x) (modelOrderProductBandProjection hM C i y)
  constructor
  · intro h
    have hprojection (i : C.Index) : C.projection i x ≤ C.projection i y :=
      (hcoordinate i).mp fun q => h q i
    exact le_of_tendsto_of_tendsto' (C.tendsto_sum (model_disjointSequences_normNull hM) x)
      (C.tendsto_sum (model_disjointSequences_normNull hM) y) fun s => Finset.sum_le_sum fun i _ => hprojection i
  · intro h q i
    exact (hcoordinate i).mpr
      ((carrierCandidateLatticeLinearMap (C.generator i) (C.nonneg i)).monotone h) q

private theorem modelOrderProduct_modular_eq_tsum (C : PrincipalBandCover E)
    (f : IntrinsicRationalScalar (∀ i, B C i) ⊥ ⊤) :
    booleanNakanoModular (productJoin C) (productIsLUB C) (modelOrderProductMeasure hM C)
      f (modelOrderProductExponent hM C) =
    ∑' i, booleanNakanoModular (bandJoin C i) (bandIsLUB C i)
      (modelOrderBandMeasureData hM (C.generator i) (C.nonneg i)) (booleanProductScalarCoordinate f i)
      (modelOrderBandExponent hM (C.generator i) (C.nonneg i)) := by
  rw [modelOrderProductMeasure, booleanProductNakanoModular_eq_tsum (C := B C) (bandIsLUB C),
    modelOrderProductExponent]
  simp only [booleanProductScalarCoordinate_product]

/-- The modular of a vector is the modular of its product scalar. -/
theorem modelOrderProduct_modular (C : PrincipalBandCover E) (x : E) :
    booleanNakanoModular (productJoin C) (productIsLUB C) (modelOrderProductMeasure hM C)
      (modelOrderProductScalar hM C x) (modelOrderProductExponent hM C) =
        ENNReal.ofReal (modelModular hM x) := by
  rw [modelOrderProduct_modular_eq_tsum, modelOrderProductScalar]
  simp only [booleanProductScalarCoordinate_product]
  calc
    _ = ∑' i, ENNReal.ofReal (modelModular hM (C.projection i x)) := by
      apply tsum_congr
      intro i
      exact modelOrderBand_modular hM (C.generator i) (C.nonneg i)
        (modelOrderProductBandProjection hM C i x)
    _ = _ := C.modular_tsum (modelModular hM) (modelModular_zero hM) (modelModular_nonneg hM)
      (fun h => modelModular_disjoint_add hM h) (model_disjointSequences_normNull hM)
      (continuous_modelModular hM) x

theorem modelOrderProduct_norm_le_iff_modular_inv_smul_le_one (C : PrincipalBandCover E) (x : E)
    {t : ℝ} (ht : 0 < t) : ‖x‖ ≤ t ↔
      booleanNakanoModular (productJoin C) (productIsLUB C) (modelOrderProductMeasure hM C)
        (booleanScalarSmul (productJoin C) (productIsLUB C) t⁻¹ (modelOrderProductScalar hM C x))
        (modelOrderProductExponent hM C) ≤ 1 := by
  rw [← modelOrderProductScalar_smul hM C x, modelOrderProduct_modular, ENNReal.ofReal_le_one]
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), inv_mul_le_one₀ ht] using
    model_norm_le_one_iff_modular_le_one hM (t⁻¹ • x)

/-- The Luxemburg gauge on the original product gives the original vector norm. -/
theorem modelOrderProduct_luxemburgGauge_eq_norm (C : PrincipalBandCover E) (x : E) :
    booleanNakanoLuxemburgGauge (productJoin C) (productIsLUB C) (modelOrderProductMeasure hM C)
      (modelOrderProductScalar hM C x) (modelOrderProductExponent hM C) = ‖x‖ := by
  have hS : {t : ℝ | 0 < t ∧ booleanNakanoModular (productJoin C) (productIsLUB C) (modelOrderProductMeasure hM C)
      (booleanScalarSmul (productJoin C) (productIsLUB C) t⁻¹ (modelOrderProductScalar hM C x))
      (modelOrderProductExponent hM C) ≤ 1} = {t : ℝ | 0 < t ∧ ‖x‖ ≤ t} := by
    ext t
    exact and_congr_right fun ht => (modelOrderProduct_norm_le_iff_modular_inv_smul_le_one hM C x ht).symm
  rw [booleanNakanoLuxemburgGauge, hS]
  have hglb : IsGLB {t : ℝ | 0 < t ∧ ‖x‖ ≤ t} ‖x‖ := by
    refine ⟨fun _ ht => ht.2, ?_⟩
    intro y hy
    by_contra! hyx
    obtain ⟨r, hxr, hry⟩ := exists_between hyx
    exact hry.not_ge (hy ⟨(norm_nonneg x).trans_lt hxr, hxr.le⟩)
  exact hglb.csInf_eq ⟨‖x‖ + 1, ⟨by positivity, le_add_of_nonneg_right zero_le_one⟩⟩

theorem modelOrderProduct_luxemburgGauge_sub_eq_dist (C : PrincipalBandCover E) (x y : E) :
    booleanNakanoLuxemburgGauge (productJoin C) (productIsLUB C) (modelOrderProductMeasure hM C)
      (booleanScalarSub (productJoin C) (productIsLUB C) (modelOrderProductScalar hM C x)
        (modelOrderProductScalar hM C y)) (modelOrderProductExponent hM C) = dist x y := by
  rw [← modelOrderProductScalar_sub hM C, modelOrderProduct_luxemburgGauge_eq_norm, dist_eq_norm]

/-- Finite sums of band vectors form a Cauchy net when the sum of their modulars is finite. -/
private theorem modelOrderProduct_summable_of_modular (C : PrincipalBandCover E) (f : C.Index → E)
    (hf : ∀ i, f i ∈ principalBand (C.generator i))
    (hfin : (∑' i, ENNReal.ofReal (modelModular hM (f i))) < ∞) : Summable f := by
  have hreal : Summable (fun i => modelModular hM (f i)) := by
    simpa only [ENNReal.toReal_ofReal (modelModular_nonneg hM _)] using ENNReal.summable_toReal hfin.ne
  apply summable_iff_vanishing_norm.mpr
  intro ε hε
  let δ := min (ε ^ I.lower) (ε ^ I.upper)
  have hδ : 0 < δ := lt_min (Real.rpow_pos_of_pos hε _) (Real.rpow_pos_of_pos hε _)
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp hreal δ hδ
  refine ⟨s, fun t hts => ?_⟩
  apply lt_of_not_ge
  intro hnorm
  have hlow := modelModular_threshold hM ε hε (∑ i ∈ t, f i) hnorm
  rw [C.modular_finset_of_mem (modelModular hM) (modelModular_zero hM)
    (fun hd => modelModular_disjoint_add hM hd) f hf t] at hlow
  exact (not_lt_of_ge hlow) ((le_abs_self _).trans_lt (hs t hts))

private theorem modelOrderProduct_projection_tsum (C : PrincipalBandCover E) {f : C.Index → E}
    (hf : ∀ i, f i ∈ principalBand (C.generator i)) (hs : Summable f) (i : C.Index) :
    C.projection i (∑' j, f j) = f i := by
  classical
  apply tendsto_nhds_unique ((C.projection i).continuous.continuousAt.tendsto.comp hs.hasSum)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop ({i} : Finset C.Index)] with s hs'
  change f i = C.projection i (∑ j ∈ s, f j)
  rw [C.projection_sum s f hf, if_pos (Finset.singleton_subset_iff.mp hs')]

/-- Every scalar of finite modular on the original product comes from an original vector. -/
theorem modelOrderProduct_exists_cutScalar_eq (C : PrincipalBandCover E)
    (f : IntrinsicRationalScalar (∀ i, B C i) ⊥ ⊤)
    (hfin : booleanNakanoModular (productJoin C) (productIsLUB C) (modelOrderProductMeasure hM C)
      f (modelOrderProductExponent hM C) < ∞) : ∃ x : E, modelOrderProductScalar hM C x = f := by
  let F i := booleanProductScalarCoordinate f i
  let a i := booleanNakanoModular (bandJoin C i) (bandIsLUB C i)
    (modelOrderBandMeasureData hM (C.generator i) (C.nonneg i)) (F i)
    (modelOrderBandExponent hM (C.generator i) (C.nonneg i))
  have ha : (∑' i, a i) < ∞ := (modelOrderProduct_modular_eq_tsum hM C f) ▸ hfin
  have hex (i : C.Index) : ∃ y : U C i,
      modelOrderBand_cutScalar hM (C.generator i) (C.nonneg i) y = F i :=
    modelOrderBand_exists_cutScalar_eq hM (C.generator i) (C.nonneg i) (F i)
      ((ENNReal.le_tsum i : a i ≤ ∑' j, a j).trans_lt ha)
  choose y hy using hex
  let g (i : C.Index) : E := (y i).1
  have hg (i : C.Index) : g i ∈ principalBand (C.generator i) := by
    rw [← principalBandSublattice_coe (C.nonneg i)]
    exact (y i).2
  have hgmass (i : C.Index) : ENNReal.ofReal (modelModular hM (g i)) = a i := by
    have h := modelOrderBand_modular hM (C.generator i) (C.nonneg i) (y i)
    rw [hy i] at h
    exact h.symm
  have hsum : Summable g := modelOrderProduct_summable_of_modular hM C g hg (by simpa only [hgmass] using ha)
  let x := ∑' i, g i
  have hproj (i : C.Index) : modelOrderProductBandProjection hM C i x = y i :=
    Subtype.ext (modelOrderProduct_projection_tsum hM C hg hsum i)
  refine ⟨x, IntrinsicRationalScalar.ext fun q => funext fun i => ?_⟩
  change (modelOrderBand_cutScalar hM (C.generator i) (C.nonneg i)
    (modelOrderProductBandProjection hM C i x)).cut q = (F i).cut q
  rw [hproj, hy]

theorem modelOrderProductScalar_injective (C : PrincipalBandCover E) :
    Function.Injective (modelOrderProductScalar hM C) := fun x y h =>
  le_antisymm ((modelOrderProductScalar_le_iff hM C x y).mp h.le)
    ((modelOrderProductScalar_le_iff hM C y x).mp h.ge)

/-- Vectors on the original product are exactly the rational-cut scalars of finite modular. -/
def ModelOrderProductSpace (C : PrincipalBandCover E) :=
  {f : IntrinsicRationalScalar (∀ i, B C i) ⊥ ⊤ //
    booleanNakanoModular (productJoin C) (productIsLUB C) (modelOrderProductMeasure hM C)
      f (modelOrderProductExponent hM C) < ∞}

local notation "F" => ModelOrderProductSpace hM

/-- The underlying scalar has its cuts on the original product Boolean algebra. -/
def ModelOrderProductSpace.scalar {C : PrincipalBandCover E} (f : F C) :
    IntrinsicRationalScalar (∀ i, B C i) ⊥ ⊤ := by
  unfold ModelOrderProductSpace at f
  exact f.1

instance modelOrderProductSpacePartialOrder (C : PrincipalBandCover E) : PartialOrder (F C) := by
  unfold ModelOrderProductSpace
  infer_instance

/-- The global cut map is a bijection onto the product scalars of finite modular. -/
def modelOrderProductFiniteModularEquiv (C : PrincipalBandCover E) :
    E ≃ F C :=
  show E ≃ {f // _} from
  Equiv.ofBijective (fun x => ⟨modelOrderProductScalar hM C x,
    (modelOrderProduct_modular hM C x) ▸ ENNReal.ofReal_lt_top⟩)
    ⟨fun _ _ h => modelOrderProductScalar_injective hM C (congrArg Subtype.val h), by
      intro f
      obtain ⟨x, hx⟩ := modelOrderProduct_exists_cutScalar_eq hM C f.1 f.2
      exact ⟨x, Subtype.ext hx⟩⟩

@[simp] theorem modelOrderProductFiniteModularEquiv_apply (C : PrincipalBandCover E) (x : E) :
    (modelOrderProductFiniteModularEquiv hM C x).scalar hM = modelOrderProductScalar hM C x := rfl

/-- The inherited cut order is the order of the original model. -/
def modelOrderProductOrderIso (C : PrincipalBandCover E) : E ≃o F C where
  toEquiv := modelOrderProductFiniteModularEquiv hM C
  map_rel_iff' := modelOrderProductScalar_le_iff hM C _ _

instance modelOrderProductSpaceLattice (C : PrincipalBandCover E) : Lattice (F C) :=
  let e := (modelOrderProductOrderIso hM C).symm
  letI : Max (F C) := ⟨fun x y => e.symm (e x ⊔ e y)⟩
  letI : Min (F C) := ⟨fun x y => e.symm (e x ⊓ e y)⟩
  e.injective.lattice e e.le_iff_le e.lt_iff_lt
    (fun _ _ => e.apply_symm_apply _) (fun _ _ => e.apply_symm_apply _)

instance modelOrderProductSpaceNormedAddCommGroup (C : PrincipalBandCover E) : NormedAddCommGroup (F C) :=
  (modelOrderProductFiniteModularEquiv hM C).symm.normedAddCommGroup

instance modelOrderProductSpaceNormedSpace (C : PrincipalBandCover E) : NormedSpace ℝ (F C) :=
  (modelOrderProductFiniteModularEquiv hM C).symm.normedSpace ℝ

/-- The transported norm is precisely the gauge calculated on the original Boolean product. -/
theorem ModelOrderProductSpace.norm_eq_gauge (C : PrincipalBandCover E) (f : F C) : ‖f‖ =
    booleanNakanoLuxemburgGauge (productJoin C) (productIsLUB C) (modelOrderProductMeasure hM C)
      (f.scalar hM) (modelOrderProductExponent hM C) := by
  obtain ⟨x, rfl⟩ := (modelOrderProductFiniteModularEquiv hM C).surjective f
  change ‖(modelOrderProductFiniteModularEquiv hM C).symm (modelOrderProductFiniteModularEquiv hM C x)‖ = _
  rw [Equiv.symm_apply_apply, modelOrderProductFiniteModularEquiv_apply, modelOrderProduct_luxemburgGauge_eq_norm]

theorem ModelOrderProductSpace.scalar_add (C : PrincipalBandCover E) (f g : F C) :
    (f + g).scalar hM = booleanScalarAdd (productJoin C) (productIsLUB C) (f.scalar hM) (g.scalar hM) := by
  obtain ⟨x, rfl⟩ := (modelOrderProductFiniteModularEquiv hM C).surjective f
  obtain ⟨y, rfl⟩ := (modelOrderProductFiniteModularEquiv hM C).surjective g
  change modelOrderProductScalar hM C
    ((modelOrderProductFiniteModularEquiv hM C).symm (modelOrderProductFiniteModularEquiv hM C x) +
      (modelOrderProductFiniteModularEquiv hM C).symm (modelOrderProductFiniteModularEquiv hM C y)) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, modelOrderProductScalar_add]
  rfl

theorem ModelOrderProductSpace.scalar_smul (C : PrincipalBandCover E) (t : ℝ) (f : F C) :
    (t • f).scalar hM = booleanScalarSmul (productJoin C) (productIsLUB C) t (f.scalar hM) := by
  obtain ⟨x, rfl⟩ := (modelOrderProductFiniteModularEquiv hM C).surjective f
  change modelOrderProductScalar hM C
    (t • (modelOrderProductFiniteModularEquiv hM C).symm (modelOrderProductFiniteModularEquiv hM C x)) = _
  rw [Equiv.symm_apply_apply, modelOrderProductScalar_smul]
  rfl

/-- The global cut map is a surjective linear isometry onto the original product. -/
def modelOrderProductLinearIsometryEquiv (C : PrincipalBandCover E) : E ≃ₗᵢ[ℝ] F C where
  toLinearEquiv := ((modelOrderProductFiniteModularEquiv hM C).symm.linearEquiv ℝ).symm
  norm_map' x := congrArg norm ((modelOrderProductFiniteModularEquiv hM C).symm_apply_apply x)

/-- With the original cut order and Luxemburg norm, the global cut map is a lattice isometry. -/
def modelOrderProductLatticeIsometry (C : PrincipalBandCover E) : LatticeLinearIsometry E (F C) where
  toLinearIsometry := (modelOrderProductLinearIsometryEquiv hM C).toLinearIsometry
  map_latticeAbs' x := by
    change modelOrderProductOrderIso hM C (x ⊔ -x) =
      modelOrderProductOrderIso hM C x ⊔ -modelOrderProductLinearIsometryEquiv hM C x
    rw [OrderIso.map_sup]
    exact congrArg (_ ⊔ ·) ((modelOrderProductLinearIsometryEquiv hM C).map_neg x)

@[simp] theorem modelOrderProductLatticeIsometry_apply (C : PrincipalBandCover E) (x : E) :
    (modelOrderProductLatticeIsometry hM C x).scalar hM = modelOrderProductScalar hM C x := rfl

theorem modelOrderProductLatticeIsometry_surjective (C : PrincipalBandCover E) :
    Function.Surjective (modelOrderProductLatticeIsometry hM C) :=
  (modelOrderProductLinearIsometryEquiv hM C).surjective

theorem modelOrderProductLatticeIsometry_map_sup (C : PrincipalBandCover E) (x y : E) :
    modelOrderProductLatticeIsometry hM C (x ⊔ y) =
      modelOrderProductLatticeIsometry hM C x ⊔ modelOrderProductLatticeIsometry hM C y :=
  (modelOrderProductOrderIso hM C).map_sup x y

theorem modelOrderProductLatticeIsometry_map_inf (C : PrincipalBandCover E) (x y : E) :
    modelOrderProductLatticeIsometry hM C (x ⊓ y) =
      modelOrderProductLatticeIsometry hM C x ⊓ modelOrderProductLatticeIsometry hM C y :=
  (modelOrderProductOrderIso hM C).map_inf x y

instance modelOrderProductSpaceRealBanachLattice (C : PrincipalBandCover E) :
    RealBanachLattice (F C) := by
  let e := (modelOrderProductOrderIso hM C).symm
  let J := (modelOrderProductLinearIsometryEquiv hM C).symm
  refine
    { toCompleteSpace := J.toIsometryEquiv.completeSpace
      toIsOrderedAddMonoid := Function.Injective.isOrderedAddMonoid J J.map_add e.le_iff_le
      toIsOrderedModule := { smul_le_smul_of_nonneg_left := ?_, smul_le_smul_of_nonneg_right := ?_ }
      toHasSolidNorm := ⟨?_⟩ }
  · intro t ht f g h
    apply e.le_iff_le.mp
    change J (t • f) ≤ J (t • g)
    rw [map_smul, map_smul]
    exact smul_le_smul_of_nonneg_left (e.monotone h) ht
  · intro f h s t hst
    apply e.le_iff_le.mp
    change J (s • f) ≤ J (t • f)
    rw [map_smul, map_smul]
    have hz : J 0 ≤ J f := e.monotone h
    rw [map_zero] at hz
    exact smul_le_smul_of_nonneg_right hst hz
  · intro f g h
    have habs (f : F C) : e |f| = |e f| := by
      change e (f ⊔ -f) = e f ⊔ -e f
      rw [e.map_sup]
      exact congrArg (_ ⊔ ·) (J.map_neg f)
    have hle := e.monotone h
    rw [habs, habs] at hle
    change |J f| ≤ |J g| at hle
    simpa only [J.norm_map] using (norm_le_norm_of_abs_le_abs hle)

/-- The lattice isometry carries the original modular to the Boolean product modular. -/
theorem modelOrderProductLatticeIsometry_modular (C : PrincipalBandCover E) (x : E) :
    booleanNakanoModular (productJoin C) (productIsLUB C) (modelOrderProductMeasure hM C)
      ((modelOrderProductLatticeIsometry hM C x).scalar hM) (modelOrderProductExponent hM C) =
        ENNReal.ofReal (modelModular hM x) :=
  modelOrderProduct_modular hM C x

/-- The recovered exponent with its original Boolean-full enclosing interval. -/
def modelOrderProductBoundedExponent (C : PrincipalBandCover E) :
    BooleanNakanoExponent (productJoin C) (productIsLUB C) where
  scalar := modelOrderProductExponent hM C
  lower := I.lower
  upper := I.upper
  one_le_lower := I.one_le_lower
  lower_le_upper := I.lower_le_upper
  full := modelOrderProductExponent_value_Icc hM C

local notation "CutSpace" => fun C =>
  BooleanNakanoSpace (modelOrderProductMeasure hM C) (modelOrderProductBoundedExponent hM C)

private def modelOrderProductCutVector (C : PrincipalBandCover E) (x : E) : CutSpace C :=
  ⟨modelOrderProductScalar hM C x,
    (modelOrderProduct_modular hM C x).trans_lt ENNReal.ofReal_lt_top⟩

/-- Send the reconstructed vector to its original cuts, with the cut
space's own lattice operations and Luxemburg norm. -/
def modelOrderProductCutLatticeIsometry (C : PrincipalBandCover E) : LatticeLinearIsometry E (CutSpace C) where
  toLinearIsometry :=
    { toLinearMap :=
        { toFun := modelOrderProductCutVector hM C
          map_add' := fun x y => BooleanNakanoSpace.ext (modelOrderProductScalar_add hM C x y)
          map_smul' := fun t x => BooleanNakanoSpace.ext (modelOrderProductScalar_smul hM C x t) }
      norm_map' := modelOrderProduct_luxemburgGauge_eq_norm hM C }
  map_latticeAbs' x := by
    apply BooleanNakanoSpace.ext
    rw [BooleanNakanoSpace.scalar_abs]
    exact modelOrderProductScalar_abs hM C x

theorem modelOrderProductCutLatticeIsometry_surjective (C : PrincipalBandCover E) :
    Function.Surjective (modelOrderProductCutLatticeIsometry hM C) := by
  intro f
  obtain ⟨x, hx⟩ := modelOrderProduct_exists_cutScalar_eq hM C f.scalar f.2
  exact ⟨x, BooleanNakanoSpace.ext hx⟩

theorem modelOrderProductCutLatticeIsometry_modular (C : PrincipalBandCover E) (x : E) :
    booleanNakanoModular (productJoin C) (productIsLUB C) (modelOrderProductMeasure hM C)
      (modelOrderProductCutLatticeIsometry hM C x).scalar (modelOrderProductExponent hM C) =
        ENNReal.ofReal (modelModular hM x) :=
  modelOrderProduct_modular hM C x

/-- The weighted distribution of the recovered product exponent for an original vector. -/
def modelOrderProductExponentLaw (C : PrincipalBandCover E) (x : E) : Measure K :=
  booleanExponentDistribution (productJoin C) (productIsLUB C) (modelOrderProductMeasure hM C)
    (modelOrderProductScalar hM C x) (modelOrderProductExponent hM C) K

theorem modelOrderProductExponentLaw_mass (C : PrincipalBandCover E) (x : E) :
    modelOrderProductExponentLaw hM C x univ = ENNReal.ofReal (modelModular hM x) := by
  have hK₁ : K ⊆ Ici 1 := fun _ h => I.one_le_lower.trans h.1
  rw [modelOrderProductExponentLaw,
    booleanExponentDistribution_univ _ _ _ _ _ measurableSet_Icc hK₁
      (modelOrderProductExponent_value_Icc hM C), modelOrderProduct_modular]

/-- Positive scaling changes the density of a law on the original product of bands. -/
theorem modelOrderProductExponentLaw_smul_of_pos (C : PrincipalBandCover E) (x : E)
    {t : ℝ} (ht : 0 < t) :
    modelOrderProductExponentLaw hM C (t • x) =
      (modelOrderProductExponentLaw hM C x).withDensity
        (fun q => ENNReal.ofReal (t ^ (q : ℝ))) := by
  have hK₁ : K ⊆ Ici 1 := fun _ h => I.one_le_lower.trans h.1
  rw [modelOrderProductExponentLaw, modelOrderProductExponentLaw, modelOrderProductScalar_smul_of_pos hM C x ht]
  simpa only [abs_of_pos ht] using
    booleanExponentDistribution_smul (productJoin C) (productIsLUB C) (modelOrderProductMeasure hM C)
      (modelOrderProductScalar hM C x) (modelOrderProductExponent hM C) measurableSet_Icc hK₁ ht.ne'

/-- A zero exponent event has zero mass under every weighted exponent law. -/
theorem modelOrderProductExponentLaw_preimage_eq_zero (C : PrincipalBandCover E) (x : E)
    {A : Set ℝ} (hA : MeasurableSet A) (hzero : modelOrderProductExponentValue hM C A hA = ⊥) :
    modelOrderProductExponentLaw hM C x (Subtype.val ⁻¹' A) = 0 :=
  booleanExponentDistribution_preimage_eq_zero (productJoin C) (productIsLUB C)
    (modelOrderProductMeasure hM C) (modelOrderProductScalar hM C x) (modelOrderProductExponent hM C)
    measurableSet_Icc hA hzero

set_option maxHeartbeats 700000 in
/-- A nonzero product exponent event contains a nonzero piece in one band.
Its normalized indicator gives a weighted law of positive mass on that event. -/
theorem modelOrderProduct_exists_normOne_law_pos (C : PrincipalBandCover E)
    {A : Set ℝ} (hA : MeasurableSet A) (hne : modelOrderProductExponentValue hM C A hA ≠ ⊥) :
    ∃ x : E, ‖x‖ = 1 ∧ 0 < modelOrderProductExponentLaw hM C x (Subtype.val ⁻¹' A) := by
  let event := modelOrderProductExponentValue hM C A hA
  obtain ⟨i, hi⟩ : ∃ i, event i ≠ ⊥ := by
    by_contra! h
    exact hne (funext h)
  let u := C.generator i
  have hu := C.nonneg i
  letI : RealBanachLattice (U C i) := (principalBandSublattice u hu).spaceRealBanachLattice
  letI : ConditionallyCompleteLattice (U C i) :=
    conditionallyCompleteLatticeOfDisjointSequences
      (principalBand_disjointSequences_normNull (model_disjointSequences_normNull hM) hu)
  let y : U C i := modelOrderBandIndicator hM u hu (event i)
  have hunit : 0 ≤ principalBandUnit u hu := hu
  have hys := (event i).positiveProjection_spec hunit
  have hyne : y ≠ 0 := fun hz =>
    hi ((BandEvents.positiveProjection_eq_zero_iff hunit (modelBandUnit_weak hM u hu) (event i)).mp hz)
  have hnorm := norm_pos_iff.mpr hyne
  let z : U C i := ‖y‖⁻¹ • y
  let x : E := z.1
  have hz : 0 ≤ z := smul_nonneg (inv_nonneg.mpr hnorm.le) hys.2.1
  have hzm : z ∈ (event i).1 := (event i).2.smul_mem _ hys.1
  have hznorm : ‖z‖ = 1 := by
    change ‖‖y‖⁻¹ • y‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le), inv_mul_cancel₀ hnorm.ne']
  have hproj : modelOrderProductBandProjection hM C i x = z := by
    apply Subtype.ext
    apply principalBandProjection_eq_self hu
    have hx : x ∈ (principalBandSublattice u hu : Set E) := z.2
    rwa [principalBandSublattice_coe] at hx
  let f := modelOrderProductScalar hM C x
  have hcut : f.cut 0 i = BandEvents.generated z := by
    change (modelOrderBand_cutScalar hM u hu (modelOrderProductBandProjection hM C i x)).cut 0 = _
    rw [hproj]
    change BandEvents.upperCut (principalBandUnit u hu) z 0 = _
    rw [BandEvents.upperCut, Rat.cast_zero, zero_smul, sub_zero, posPart_of_nonneg hz]
  have hcutSupport : f.cut 0 ≤ booleanScalarSupport (productJoin C) (productIsLUB C) f := by
    let β := booleanScalarEvaluation (productJoin C) (productIsLUB C) f
    let T : Set ℝ := {q | q ≠ 0}
    have hT : MeasurableSet T := (measurableSet_singleton (0 : ℝ)).compl
    have hsub : Ioi (0 : ℝ) ⊆ T := fun _ h => (mem_Ioi.mp h).ne'
    have hmeet :
        β.value (Ioi (0 : ℝ)) measurableSet_Ioi ⊓ β.value T hT = β.value (Ioi 0) measurableSet_Ioi :=
      (β.map_inter (productIsLUB C) _ _ measurableSet_Ioi hT).symm.trans (by
        congr 1
        exact inter_eq_left.mpr hsub)
    rw [← booleanScalarEvaluation_cut (productJoin C) (productIsLUB C) f 0]
    simpa only [Rat.cast_zero] using inf_eq_left.mp hmeet
  refine ⟨x, hznorm, pos_iff_ne_zero.mpr ?_⟩
  intro hzero
  have hmeet := (booleanExponentDistribution_preimage_eq_zero_iff (productJoin C) (productIsLUB C)
    (modelOrderProductMeasure hM C) f (modelOrderProductExponent hM C) measurableSet_Icc
    (modelOrderProductExponent_value_Icc hM C) hA).mp hzero
  have hbelow : BandEvents.generated z ≤ (⊥ : B C i) := by
    have h := le_inf (BandEvents.generated_le_iff z (event i) |>.mpr hzm)
      (hcut ▸ hcutSupport i : BandEvents.generated z ≤
        booleanScalarSupport (productJoin C) (productIsLUB C) f i)
    exact h.trans_eq (congrFun hmeet i)
  have hz0 : z = 0 := (BandEvents.mem_zeroBand z).mp ((BandEvents.generated_le_iff z ⊥).mp hbelow)
  simp [hz0] at hznorm

/-- The extended nonnegative form of the scaling formula. -/
theorem modelOrderProduct_scaling_lintegral (C : PrincipalBandCover E) (x : E) {t : ℝ} (ht : 0 < t) :
    (∫⁻ q, ENNReal.ofReal (t ^ (q : ℝ)) ∂modelOrderProductExponentLaw hM C x) =
      ENNReal.ofReal (modelModular hM (t • x)) := by
  have hK₁ : K ⊆ Ici 1 := fun _ h => I.one_le_lower.trans h.1
  rw [modelOrderProductExponentLaw, ← booleanNakanoModular_smul_eq_lintegral
    _ _ _ _ _ measurableSet_Icc hK₁ (modelOrderProductExponent_value_Icc hM C) ht,
    ← modelOrderProductScalar_smul_of_pos hM C x ht, modelOrderProduct_modular]

/-- The scaling formula on the product of the original bands. -/
theorem modelOrderProduct_scaling (C : PrincipalBandCover E) (x : E) {t : ℝ} (ht : 0 < t) :
    modelModular hM (t • x) = ∫ q, t ^ (q : ℝ) ∂modelOrderProductExponentLaw hM C x := by
  have hK₁ : K ⊆ Ici 1 := fun _ h => I.one_le_lower.trans h.1
  rw [modelOrderProductExponentLaw, ← booleanNakanoModular_smul_toReal_eq_integral
    _ _ _ _ _ measurableSet_Icc hK₁ (modelOrderProductExponent_value_Icc hM C) ht,
    ← modelOrderProductScalar_smul_of_pos hM C x ht, modelOrderProduct_modular,
    ENNReal.toReal_ofReal (modelModular_nonneg hM _)]

end
end NakanoLattices
