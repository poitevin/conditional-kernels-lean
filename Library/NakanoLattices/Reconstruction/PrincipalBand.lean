import Axioms2.BandNakano
import ConditionalKernelsNondividing.MeasurePreservingNakano
import NakanoLattices.Reconstruction.OrderBandCoordinates
import NakanoLattices.MeasureAlgebras.Intrinsic
import ConditionalKernelsNondividing.IntrinsicSignedIntegral

/-! The indicator mass and Nakano modular on the actual bands of a principal band
and the rational-cut scalars over those bands. -/

open Axioms2 ConditionalKernelsNondividing Filter GurarijBanachLattice
  MeasureTheory Nakano.Analysis Set
open scoped ENNReal Topology

noncomputable section

namespace Axioms2.BandNakanoRepresentation

open NakanoLattices

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [RealBanachLattice E]
  {u : E} {θ : E → ℝ} (R : Axioms2.BandNakanoRepresentation E u θ)

local instance : MeasurableSpace R.coordinates.carrier := R.coordinates.measurable
local instance : IsFiniteMeasure R.measure := R.finite
local notation "ν" => R.measure
local notation "p" => R.exponent

def nativeEquiv : E ≃ₗᵢ[ℝ] (p).Space ν :=
  LinearIsometryEquiv.ofSurjective R.map.toLinearIsometry R.surjective

def nativeOrderIso : E ≃o (p).Space ν where
  toEquiv := R.nativeEquiv.toEquiv
  map_rel_iff' := by
    intro x y
    change R.map x ≤ R.map y ↔ x ≤ y
    refine ⟨fun h => sup_eq_right.mp (R.map.toLinearIsometry.injective ?_),
      fun h => R.map.toLatticeLinearMap.monotone h⟩
    exact (R.map.map_sup x y).trans (sup_eq_right.mpr h)

/-- The event of a band is computed by its supported vectors in the
representation. Its source is the original inclusion order on bands. -/
def bandEventIso : BandEvents E ≃o MeasureAlgebra ν :=
  ((eventBandOrderIso p (fun A hA hpos => ⟨A, Subset.rfl, hA, hpos, measure_lt_top ν A⟩)
    (fun A => ⟨sSup A, isLUB_sSup A⟩)).trans
    (orderClosedIdealOrderIso R.nativeEquiv.toLinearEquiv R.nativeOrderIso (fun _ => rfl))).symm

theorem mem_band_iff_support_le (A : BandEvents E) (x : E) :
    x ∈ A.1 ↔ supportEvent (R.map x) ≤ R.bandEventIso A := by
  have h : (R.bandEventIso.symm (R.bandEventIso A)).1 = A.1 :=
    congrArg Subtype.val (R.bandEventIso.symm_apply_apply A)
  change (fun x => supportEvent (R.map x) ≤ R.bandEventIso A) = A.1 at h
  rw [← h]
  rfl

/-- The complete Boolean operations retain the inclusion order on actual
bands. The order isomorphism supplies existence of these operations. -/
@[implicit_reducible]
def bandBooleanAlgebra : CompleteBooleanAlgebra (BandEvents E) := by
  let e := R.bandEventIso
  letI : Max (BandEvents E) := ⟨fun a b => e.symm (e a ⊔ e b)⟩
  letI : Min (BandEvents E) := ⟨fun a b => e.symm (e a ⊓ e b)⟩
  letI : SupSet (BandEvents E) := ⟨fun s => e.symm (⨆ a ∈ s, e a)⟩
  letI : InfSet (BandEvents E) := ⟨fun s => e.symm (⨅ a ∈ s, e a)⟩
  letI : Top (BandEvents E) := ⟨e.symm ⊤⟩
  letI : Bot (BandEvents E) := ⟨e.symm ⊥⟩
  letI : Compl (BandEvents E) := ⟨fun a => e.symm (e a)ᶜ⟩
  letI : HImp (BandEvents E) := ⟨fun a b => e.symm (e a ⇨ e b)⟩
  letI : SDiff (BandEvents E) := ⟨fun a b => e.symm (e a \ e b)⟩
  exact Function.Injective.completeBooleanAlgebra e e.injective
    (fun {_ _} => e.le_iff_le) (fun {_ _} => e.lt_iff_lt)
    (fun _ _ => e.apply_symm_apply _) (fun _ _ => e.apply_symm_apply _)
    (fun _ => e.apply_symm_apply _) (fun _ => e.apply_symm_apply _)
    (e.apply_symm_apply _) (e.apply_symm_apply _)
    (fun _ => e.apply_symm_apply _) (fun _ _ => e.apply_symm_apply _)
    (fun _ _ => e.apply_symm_apply _)

local notation "e" => R.bandEventIso
local notation "S" => fun A => MeasureAlgebra.representative ν (e A)

/-- The indicator as an element of the original Banach lattice. -/
def bandIndicator (A : BandEvents E) : E := R.coordinates.indicator ((S A).2)

theorem ae_map_bandIndicator (A : BandEvents E) :
    ((R.map (R.bandIndicator A)).1 : R.coordinates.carrier → ℝ) =ᵐ[ν]
      (S A).1.indicator (fun _ => 1) :=
  (R.coordinate_ae _).trans (R.absolutelyContinuous.ae_le (R.coordinates.ae_map_indicator (S A).2))

theorem bandIndicator_nonneg (A : BandEvents E) : 0 ≤ R.bandIndicator A :=
  R.coordinates.indicator_nonneg _

theorem bandIndicator_support (A : BandEvents E) :
    supportEvent (R.map (R.bandIndicator A)) = e A := by
  rw [← MeasureAlgebra.ofSet_representative ν (e A), supportEvent]
  apply (MeasureAlgebra.ofSet_eq_iff ν _ _).mpr
  filter_upwards [R.ae_map_bandIndicator A] with x hx
  change ((R.map (R.bandIndicator A)).1 x ≠ 0) = (x ∈ (S A).1)
  rw [hx]
  by_cases h : x ∈ (S A).1 <;> simp [h]

theorem bandIndicator_mem (A : BandEvents E) : R.bandIndicator A ∈ A.1 := by
  rw [R.mem_band_iff_support_le, R.bandIndicator_support]

theorem bandIndicator_ofSet (s : Set R.coordinates.carrier) (hs : MeasurableSet s) :
    R.bandIndicator ((e).symm (MeasureAlgebra.ofSet ν s hs)) = R.coordinates.indicator hs := by
  let A := (e).symm (MeasureAlgebra.ofSet ν s hs)
  apply R.map.toLinearIsometry.injective
  apply Subtype.ext
  apply AEEqFun.ext
  have he : (S A).1 =ᵐ[ν] s := by
    apply (MeasureAlgebra.ofSet_eq_iff ν (S A).2 hs).mp
    rw [MeasureAlgebra.ofSet_representative]
    exact (e).apply_symm_apply _
  have hright := (R.coordinate_ae (R.coordinates.indicator hs)).trans
    (R.absolutelyContinuous.ae_le (R.coordinates.ae_map_indicator hs))
  filter_upwards [R.ae_map_bandIndicator A, hright, he] with x hl hr heq
  change (R.map (R.bandIndicator A)).1 x = (R.map (R.coordinates.indicator hs)).1 x
  rw [hl, hr]
  change (x ∈ (S A).1) = (x ∈ s) at heq
  by_cases h : x ∈ (S A).1
  · rw [indicator_of_mem h, indicator_of_mem (heq ▸ h)]
  · rw [indicator_of_notMem h, indicator_of_notMem (heq ▸ h)]

theorem bandIndicator_top : letI := R.bandBooleanAlgebra; R.bandIndicator ⊤ = u := by
  letI := R.bandBooleanAlgebra
  rw [← (e).symm_apply_apply (⊤ : BandEvents E), (e).map_top, ← MeasureAlgebra.ofSet_univ,
    R.bandIndicator_ofSet]
  apply R.coordinates.injective
  apply Lp.ext
  filter_upwards [R.coordinates.ae_map_indicator MeasurableSet.univ, R.coordinates.map_unit]
    with x hl hr
  rw [hl, hr, indicator_of_mem (mem_univ x)]

/-- Recovered mass is evaluated on the original indicator vector. -/
def bandMass (A : BandEvents E) : ℝ≥0∞ := ENNReal.ofReal (θ (R.bandIndicator A))

private theorem map_bandIndicator_val (A : BandEvents E) :
    (R.map (R.bandIndicator A)).1 = aeIndicator (μ := ν) (S A).1 (S A).2 1 := by
  have hcoe : ((R.map (R.bandIndicator A)).1 : R.coordinates.carrier → ℝ) =ᵐ[ν]
      (aeIndicator (μ := ν) (S A).1 (S A).2 1 : R.coordinates.carrier → ℝ) := by
    apply (R.ae_map_bandIndicator A).trans
    refine ((aeIndicator_coeFn (μ := ν) (S A).1 (S A).2 1).trans ?_).symm
    filter_upwards [AEEqFun.coeFn_one (α := R.coordinates.carrier) (μ := ν) (β := ℝ)] with x hx
    by_cases h : x ∈ (S A).1 <;> simp [h, hx]
  exact AEEqFun.ext hcoe

theorem bandMass_eq (A : BandEvents E) : R.bandMass A = MeasureAlgebra.mass ν (e A) := by
  rw [bandMass, ← R.modular_eq, map_bandIndicator_val, Exponent.modular_aeIndicator_one]
  rfl

/-- The actual bands with their recovered countably additive indicator mass. -/
def bandMeasureData : letI := R.bandBooleanAlgebra
    BooleanSigmaMeasureData (BandEvents E) (fun f => ⨆ n : ℕ, f n) := by
  letI := R.bandBooleanAlgebra
  refine ⟨R.bandMass, fun A => ?_, fun f hf => ?_⟩
  · rw [R.bandMass_eq, MeasureAlgebra.mass_eq_zero_iff, ← (e).map_bot, (e).injective.eq_iff]
  · simp only [R.bandMass_eq, (e).map_iSup]
    apply MeasureAlgebra.mass_iSup ν
    intro i j hij
    rw [disjoint_iff, ← (e).map_inf, disjoint_iff.mp (hf hij), (e).map_bot]

theorem bandMeasureData_total : letI := R.bandBooleanAlgebra
    R.bandMeasureData.mass ⊤ = ENNReal.ofReal (θ u) := by
  letI := R.bandBooleanAlgebra
  change ENNReal.ofReal (θ (R.bandIndicator ⊤)) = _
  rw [R.bandIndicator_top]

theorem bandEventIso_compl (A : BandEvents E) : letI := R.bandBooleanAlgebra
    e Aᶜ = (e A)ᶜ := (e).apply_symm_apply _

private theorem latticeDisjoint_iff_bandSupports (x y : E) :
    LatticeDisjoint x y ↔ Disjoint (supportEvent (R.map x)) (supportEvent (R.map y)) := by
  have hmap : LatticeDisjoint x y ↔ LatticeDisjoint (R.map x) (R.map y) := by
    change |x| ⊓ |y| = 0 ↔ |R.map x| ⊓ |R.map y| = 0
    rw [← R.map.map_latticeAbs, ← R.map.map_latticeAbs, ← R.map.map_inf, ← R.map.map_zero]
    exact R.map.toLinearIsometry.injective.eq_iff.symm
  rw [hmap, latticeDisjoint_iff_ae_eq_zero_or, disjoint_iff, supportEvent, supportEvent,
    ← MeasureAlgebra.ofSet_inter, ← MeasureAlgebra.ofSet_empty, MeasureAlgebra.ofSet_eq_iff]
  constructor <;> intro h <;> filter_upwards [h] with a ha
  · change ((_ ≠ 0) ∧ (_ ≠ 0)) = False
    exact eq_false (by tauto)
  · change ((_ ≠ 0) ∧ (_ ≠ 0)) = False at ha
    tauto

/-- The Boolean complement is the disjoint complement in the original lattice. -/
theorem bandCompl_carrier (A : BandEvents E) : letI := R.bandBooleanAlgebra
    (Aᶜ : BandEvents E).1 = latticeDisjointComplement A.1 := by
  letI := R.bandBooleanAlgebra
  ext x
  rw [R.mem_band_iff_support_le, R.bandEventIso_compl, le_compl_iff_disjoint_right]
  constructor
  · intro hx y hy
    exact (latticeDisjoint_iff_bandSupports R x y).mpr
      (hx.mono_right ((R.mem_band_iff_support_le A y).mp hy))
  · intro hx
    have h := (latticeDisjoint_iff_bandSupports R x (R.bandIndicator A)).mp
      (hx (R.bandIndicator_mem A))
    rwa [R.bandIndicator_support] at h

theorem bandIndicator_compl (A : BandEvents E) : letI := R.bandBooleanAlgebra
    u - R.bandIndicator A = R.bandIndicator Aᶜ := by
  letI := R.bandBooleanAlgebra
  have hcompl : Aᶜ = (e).symm (MeasureAlgebra.ofSet ν (S A).1ᶜ (S A).2.compl) := by
    apply (e).injective
    rw [R.bandEventIso_compl, (e).apply_symm_apply, MeasureAlgebra.ofSet_compl ν (S A).1 (S A).2,
      MeasureAlgebra.ofSet_representative]
  have hsum := R.coordinates.indicator_union (S A).2 (S A).2.compl disjoint_compl_right
  rw [R.coordinates.indicator_congr _ MeasurableSet.univ (union_compl_self _)] at hsum
  have hunit : R.coordinates.indicator (s := univ) MeasurableSet.univ = u := by
    rw [← R.bandIndicator_ofSet univ MeasurableSet.univ, MeasureAlgebra.ofSet_univ,
      (e).symm.map_top, R.bandIndicator_top]
  rw [hcompl, R.bandIndicator_ofSet]
  calc
    _ = (R.bandIndicator A + R.coordinates.indicator (S A).2.compl) - R.bandIndicator A :=
      congrArg (fun x => x - R.bandIndicator A) (hunit.symm.trans hsum)
    _ = _ := add_sub_cancel_left _ _

theorem bandIndicator_isComponent (A : BandEvents E) :
    0 ≤ R.bandIndicator A ∧ R.bandIndicator A ≤ u ∧
      R.bandIndicator A ⊓ (u - R.bandIndicator A) = 0 := by
  letI := R.bandBooleanAlgebra
  have h := R.bandIndicator_compl A
  have ha := R.bandIndicator_nonneg A
  have hb := R.bandIndicator_nonneg Aᶜ
  have hd : LatticeDisjoint (R.bandIndicator A) (R.bandIndicator Aᶜ) := by
    apply (latticeDisjoint_iff_bandSupports R _ _).mpr
    rw [R.bandIndicator_support, R.bandIndicator_support, R.bandEventIso_compl]
    exact disjoint_compl_right
  refine ⟨ha, sub_nonneg.mp (h ▸ hb), ?_⟩
  simpa only [h, LatticeDisjoint, abs_of_nonneg ha, abs_of_nonneg hb] using hd

/-- The indicator of a band is the component of the anchor obtained by projecting onto it. -/
theorem bandIndicator_eq_of_decomposition (A : BandEvents E) {x : E} :
    letI := R.bandBooleanAlgebra
    x ∈ A.1 → u - x ∈ (Aᶜ : BandEvents E).1 → R.bandIndicator A = x := by
  letI := R.bandBooleanAlgebra
  intro hx hcomp
  let v := R.bandIndicator A - x
  have hsub (B : BandEvents E) {y z : E} (hy : y ∈ B.1) (hz : z ∈ B.1) : y - z ∈ B.1 := by
    simpa only [neg_one_smul, ← sub_eq_add_neg] using B.2.add_mem hy (B.2.smul_mem (-1) hz)
  have hv : v ∈ A.1 := hsub A (R.bandIndicator_mem A) hx
  have hvc : v ∈ (Aᶜ : BandEvents E).1 := by
    have h := hsub Aᶜ hcomp (R.bandIndicator_mem Aᶜ)
    rw [← R.bandIndicator_compl A,
      show u - x - (u - R.bandIndicator A) = v by dsimp [v]; abel] at h
    exact h
  rw [R.bandCompl_carrier] at hvc
  exact sub_eq_zero.mp ((hvc hv).eq_zero_of_self)

/-- The original bands index the components of the anchor bijectively. -/
theorem bandIndicator_existsUnique {x : E} (hx : 0 ≤ x) (hu : x ≤ u) (hd : x ⊓ (u - x) = 0) :
    ∃! A : BandEvents E, R.bandIndicator A = x := by
  letI := R.bandBooleanAlgebra
  let A := (e).symm (supportEvent (R.map x))
  have hex : R.bandIndicator A = x := by
    apply R.bandIndicator_eq_of_decomposition A
    · exact (R.mem_band_iff_support_le A x).mpr ((e).apply_symm_apply _).symm.le
    · have hlat : LatticeDisjoint x (u - x) := by
        simpa only [LatticeDisjoint, abs_of_nonneg hx, abs_of_nonneg (sub_nonneg.mpr hu)] using hd
      apply (R.mem_band_iff_support_le Aᶜ (u - x)).mpr
      rw [R.bandEventIso_compl, (e).apply_symm_apply, le_compl_iff_disjoint_right]
      exact ((latticeDisjoint_iff_bandSupports R _ _).mp hlat).symm
  refine ⟨A, hex, fun B hB => (e).injective ?_⟩
  rw [← R.bandIndicator_support B, hB, (e).apply_symm_apply]

private theorem bandEventIso_bot : letI := R.bandBooleanAlgebra
    e ⊥ = MeasureAlgebra.ofSet ν ∅ MeasurableSet.empty := by
  letI := R.bandBooleanAlgebra
  rw [(e).map_bot, MeasureAlgebra.ofSet_empty]

private theorem bandEventIso_top : letI := R.bandBooleanAlgebra
    e ⊤ = MeasureAlgebra.ofSet ν univ MeasurableSet.univ := by
  letI := R.bandBooleanAlgebra
  rw [(e).map_top, MeasureAlgebra.ofSet_univ]

/-- Interpret original rational cuts in the finite measure representation. -/
def bandScalarRepresentation : letI := R.bandBooleanAlgebra
    IntrinsicRationalScalar (BandEvents E) ⊥ ⊤ ≃o (R.coordinates.carrier →ₘ[ν] ℝ) :=
  letI := R.bandBooleanAlgebra
  intrinsicScalarRepresentation ν e R.bandEventIso_bot R.bandEventIso_top

/-- The coordinates of a vector take values in the original band algebra. -/
def bandCoordinates (x : E) : letI := R.bandBooleanAlgebra
    IntrinsicRationalScalar (BandEvents E) ⊥ ⊤ :=
  letI := R.bandBooleanAlgebra
  R.bandScalarRepresentation.symm (R.map x).1

theorem bandCoordinates_indicator (A : BandEvents E) : letI := R.bandBooleanAlgebra
    R.bandCoordinates (R.bandIndicator A) =
      intrinsicScalarIndicator ν e R.bandEventIso_bot R.bandEventIso_top A := by
  letI := R.bandBooleanAlgebra
  apply R.bandScalarRepresentation.injective
  rw [bandCoordinates, OrderIso.apply_symm_apply, map_bandIndicator_val]
  exact (intrinsicScalarIndicator_rep ν e R.bandEventIso_bot R.bandEventIso_top A).symm

theorem bandCoordinates_unit : letI := R.bandBooleanAlgebra
    R.bandCoordinates u = intrinsicScalarConst ν e R.bandEventIso_bot R.bandEventIso_top 1 := by
  letI := R.bandBooleanAlgebra
  apply R.bandScalarRepresentation.injective
  rw [bandCoordinates, OrderIso.apply_symm_apply]
  refine Eq.trans ?_ (intrinsicScalarConst_rep ν e R.bandEventIso_bot R.bandEventIso_top 1).symm
  apply AEEqFun.ext
  exact ((R.coordinate_ae u).trans (R.absolutelyContinuous.ae_le R.coordinates.map_unit)).trans
    (AEEqFun.coeFn_const _ _).symm

/-- The exponent, specified by its rational cuts in the original band algebra. -/
def bandExponent : letI := R.bandBooleanAlgebra
    IntrinsicRationalScalar (BandEvents E) ⊥ ⊤ :=
  letI := R.bandBooleanAlgebra
  R.bandScalarRepresentation.symm (AEEqFun.mk p (p).measurable_toFun.aestronglyMeasurable)

theorem bandExponent_rep :
    (R.bandScalarRepresentation R.bandExponent : R.coordinates.carrier → ℝ) =ᵐ[ν] p := by
  letI := R.bandBooleanAlgebra
  rw [bandExponent, OrderIso.apply_symm_apply]
  exact AEEqFun.coeFn_mk _ _

def bandData (K : CompactNakanoRange) (hp : ∀ x, p x ∈ K.values) : BooleanNakanoData K := by
  letI := R.bandBooleanAlgebra
  let m := R.bandMeasureData
  let cSup (f : ℕ → BandEvents E) := ⨆ n, f n
  have hcSup : ∀ f, IsLUB (range f) (cSup f) := fun _ => isLUB_iSup
  refine ⟨BandEvents E, inferInstance, cSup, hcSup, m, R.bandExponent, ?_⟩
  let μ := booleanStoneMeasure cSup hcSup m
  let d := booleanStoneEventOrderIso cSup hcSup m
  have heq := intrinsicBorelEvaluation_independent μ ν d e
    (booleanStoneEventOrderIso_bot cSup hcSup m) (booleanStoneEventOrderIso_top cSup hcSup m)
    R.bandEventIso_bot R.bandEventIso_top cSup hcSup (fun _ : Fin 1 => R.bandExponent)
    ((measurable_pi_apply (0 : Fin 1)) K.compact.isClosed.measurableSet)
  change (intrinsicBorelEvaluation μ d (booleanStoneEventOrderIso_bot cSup hcSup m)
    (booleanStoneEventOrderIso_top cSup hcSup m) cSup hcSup (fun _ : Fin 1 => R.bandExponent)).value
    ((fun z : Fin 1 → ℝ => z 0) ⁻¹' K.values)
    ((measurable_pi_apply (0 : Fin 1)) K.compact.isClosed.measurableSet) = ⊤
  rw [heq]
  let F := R.bandScalarRepresentation R.bandExponent
  change (e).symm (MeasureAlgebra.ofSet ν ((F : R.coordinates.carrier → ℝ) ⁻¹' K.values)
    (F.measurable K.compact.isClosed.measurableSet)) = ⊤
  apply (e).injective
  rw [(e).apply_symm_apply, R.bandEventIso_top]
  apply (MeasureAlgebra.ofSet_eq_iff ν _ MeasurableSet.univ).mpr
  filter_upwards [R.bandExponent_rep] with x hx
  change (F x ∈ K.values) = True
  rw [hx]
  exact eq_true (hp x)

theorem bandData_modular (K : CompactNakanoRange) (hp : ∀ x, p x ∈ K.values) (x : E) :
    (R.bandData K hp).modular (R.bandCoordinates x) (R.bandData K hp).exponent =
      ENNReal.ofReal (θ x) := by
  letI := R.bandBooleanAlgebra
  let B := R.bandData K hp
  change booleanStoneNakanoModular B.countableSup B.isLUB_countableSup B.measure
    (R.bandCoordinates x) R.bandExponent = _
  rw [booleanStoneNakanoModular_independent B.countableSup B.isLUB_countableSup B.measure ν e
    R.bandEventIso_bot R.bandEventIso_top]
  calc
    _ = (p).modular ν (R.bandScalarRepresentation (R.bandCoordinates x)) :=
      intrinsicNakanoModular_eq ν e R.bandEventIso_bot R.bandEventIso_top R.bandMass
        R.bandMass_eq R.bandExponent p R.bandExponent_rep (R.bandCoordinates x)
    _ = ENNReal.ofReal (θ x) := by
      rw [bandCoordinates, OrderIso.apply_symm_apply, R.modular_eq]

section Isometry

/-- Comparison of the intrinsic Nakano space with the finite coordinate model. -/
def bandNativeEquiv (K : CompactNakanoRange) (hp : ∀ x, p x ∈ K.values) :
    (R.bandData K hp).Space ≃ₗᵢ[ℝ] (p).Space ν := by
  letI := R.bandBooleanAlgebra
  let b := R.bandData K hp
  refine b.linearIsometryEquiv.trans ?_
  exact nativeNakanoRepresentationLinearIsometryEquiv b.stoneMeasure ν b.eventIso e
    b.eventIso_bot b.eventIso_top R.bandEventIso_bot R.bandEventIso_top
    b.measure.mass b.countableSup b.isLUB_countableSup b.mass_eq R.bandMass_eq
    b.exponent b.representedExponent p b.exponent_rep R.bandExponent_rep

theorem bandNativeEquiv_val (K : CompactNakanoRange) (hp : ∀ x, p x ∈ K.values)
    (f : (R.bandData K hp).Space) :
    (bandNativeEquiv R K hp f).1 = R.bandScalarRepresentation f.1 := by
  let b := R.bandData K hp
  change R.bandScalarRepresentation (b.linearIsometryEquiv.symm (b.linearIsometryEquiv f)).1 = _
  rw [LinearIsometryEquiv.symm_apply_apply]

/-- The original band is linearly isometric onto the full intrinsic Nakano space. -/
def bandIsometry (K : CompactNakanoRange) (hp : ∀ x, p x ∈ K.values) :
    E ≃ₗᵢ[ℝ] (R.bandData K hp).Space := R.nativeEquiv.trans (bandNativeEquiv R K hp).symm

theorem bandIsometry_val (K : CompactNakanoRange) (hp : ∀ x, p x ∈ K.values) (x : E) :
    (R.bandIsometry K hp x).1 = R.bandCoordinates x := by
  apply R.bandScalarRepresentation.injective
  rw [← bandNativeEquiv_val R K hp, bandCoordinates, OrderIso.apply_symm_apply]
  change (bandNativeEquiv R K hp ((bandNativeEquiv R K hp).symm (R.map x))).1 = _
  rw [LinearIsometryEquiv.apply_symm_apply]

/-- The same map preserves the lattice order in both directions. -/
def bandOrderIso (K : CompactNakanoRange) (hp : ∀ x, p x ∈ K.values) : E ≃o (R.bandData K hp).Space where
  toEquiv := (R.bandIsometry K hp).toEquiv
  map_rel_iff' := by
    intro x y
    change (R.bandIsometry K hp x).1 ≤ (R.bandIsometry K hp y).1 ↔ x ≤ y
    simp only [R.bandIsometry_val]
    change R.bandScalarRepresentation.symm (R.map x).1 ≤
      R.bandScalarRepresentation.symm (R.map y).1 ↔ x ≤ y
    exact R.bandScalarRepresentation.symm.le_iff_le.trans R.nativeOrderIso.le_iff_le

theorem bandIsometry_modular (K : CompactNakanoRange) (hp : ∀ x, p x ∈ K.values) (x : E) :
    (R.bandData K hp).modular (R.bandIsometry K hp x).1 (R.bandData K hp).exponent =
      ENNReal.ofReal (θ x) := by
  rw [R.bandIsometry_val, R.bandData_modular]

end Isometry

section Integrals

local notation "χ" => intrinsicScalarIndicator ν e R.bandEventIso_bot R.bandEventIso_top

/-- The intrinsic signed integral of the original scalar over the given band. -/
def bandIntegralOn (A : BandEvents E) : letI := R.bandBooleanAlgebra
    IntrinsicRationalScalar (BandEvents E) ⊥ ⊤ → ℝ := by
  letI := R.bandBooleanAlgebra
  intro f
  exact intrinsicScalarIntegral ν e R.bandEventIso_bot R.bandEventIso_top R.bandMass
    (intrinsicScalarMul ν e R.bandEventIso_bot R.bandEventIso_top (χ A) f)

theorem bandIntegralOn_eq (A : BandEvents E)
    (f : letI := R.bandBooleanAlgebra; IntrinsicRationalScalar (BandEvents E) ⊥ ⊤)
    (hf : Integrable (R.bandScalarRepresentation f : R.coordinates.carrier → ℝ) ν) :
    R.bandIntegralOn A f = ∫ x in (S A).1, R.bandScalarRepresentation f x ∂ν := by
  letI := R.bandBooleanAlgebra
  let H := intrinsicScalarMul ν e R.bandEventIso_bot R.bandEventIso_top (χ A) f
  have hrep : (R.bandScalarRepresentation H : R.coordinates.carrier → ℝ) =ᵐ[ν]
      (S A).1.indicator (R.bandScalarRepresentation f : R.coordinates.carrier → ℝ) := by
    change (intrinsicScalarRepresentation ν e R.bandEventIso_bot R.bandEventIso_top H :
      R.coordinates.carrier → ℝ) =ᵐ[ν] _
    dsimp only [H]
    rw [intrinsicScalarIndicator_mul_rep]
    exact aeIndicator_coeFn _ _ _
  change intrinsicScalarIntegral ν e R.bandEventIso_bot R.bandEventIso_top R.bandMass H = _
  have hH := (intrinsicScalarIntegrable_iff ν e R.bandEventIso_bot R.bandEventIso_top
    R.bandMass R.bandMass_eq H).mpr ((hf.indicator (S A).2).congr hrep.symm)
  rw [intrinsicScalarIntegral_eq_integral ν e R.bandEventIso_bot R.bandEventIso_top
    R.bandMass R.bandMass_eq H hH]
  change ∫ x, R.bandScalarRepresentation H x ∂ν = _
  rw [integral_congr_ae hrep, integral_indicator (S A).2]

theorem bandIntegralOn_hasSum
    (f : letI := R.bandBooleanAlgebra; IntrinsicRationalScalar (BandEvents E) ⊥ ⊤)
    (hf : Integrable (R.bandScalarRepresentation f : R.coordinates.carrier → ℝ) ν)
    (a : ℕ → BandEvents E) : letI := R.bandBooleanAlgebra
    Pairwise (fun i j => Disjoint (a i) (a j)) →
      HasSum (fun i => R.bandIntegralOn (a i) f) (R.bandIntegralOn (⨆ i, a i) f) := by
  letI := R.bandBooleanAlgebra
  intro hd
  have hdisj : Pairwise (fun i j => AEDisjoint ν (S (a i)).1 (S (a j)).1) := by
    intro i j hij
    change ν ((S (a i)).1 ∩ (S (a j)).1) = 0
    rw [← MeasureAlgebra.mass_ofSet ν _ ((S (a i)).2.inter (S (a j)).2),
      MeasureAlgebra.ofSet_inter ν _ _ (S (a i)).2 (S (a j)).2, MeasureAlgebra.ofSet_representative,
      MeasureAlgebra.ofSet_representative, ← (e).map_inf,
      disjoint_iff.mp (hd hij), (e).map_bot, MeasureAlgebra.mass_bot]
  have he : (S (⨆ i, a i)).1 =ᵐ[ν] ⋃ i, (S (a i)).1 := by
    apply (MeasureAlgebra.ofSet_eq_iff ν (S (⨆ i, a i)).2 (.iUnion fun i => (S (a i)).2)).mp
    rw [MeasureAlgebra.ofSet_representative,
      MeasureAlgebra.ofSet_iUnion ν (fun i => (S (a i)).1) (fun i => (S (a i)).2), (e).map_iSup]
    simp only [MeasureAlgebra.ofSet_representative]
  simp only [R.bandIntegralOn_eq _ f hf]
  rw [Measure.restrict_congr_set he]
  exact hasSum_integral_iUnion_ae (fun i => (S (a i)).2.nullMeasurableSet) hdisj hf.integrableOn

theorem bandExponent_integrable :
    Integrable (R.bandScalarRepresentation R.bandExponent : R.coordinates.carrier → ℝ) ν := by
  have hp : Integrable (p : R.coordinates.carrier → ℝ) ν :=
    (integrable_const (p).upper).mono' (p).measurable_toFun.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg ((p).nonneg x)]; exact (p).le_upper x)
  exact hp.congr R.bandExponent_rep.symm

theorem bandIntegralOn_exponent (A : BandEvents E) :
    R.bandIntegralOn A R.bandExponent = ∫ x in (S A).1, p x ∂ν := by
  rw [R.bandIntegralOn_eq A R.bandExponent R.bandExponent_integrable,
    integral_congr_ae (ae_restrict_of_ae R.bandExponent_rep)]

/-- The integrals over the original bands determine the recovered scalar. -/
theorem bandExponent_unique
    (f : letI := R.bandBooleanAlgebra; IntrinsicRationalScalar (BandEvents E) ⊥ ⊤)
    (hf : Integrable (R.bandScalarRepresentation f : R.coordinates.carrier → ℝ) ν)
    (h : ∀ A, R.bandIntegralOn A f = R.bandIntegralOn A R.bandExponent) :
    f = R.bandExponent := by
  apply R.bandScalarRepresentation.injective
  apply AEEqFun.ext
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ hf R.bandExponent_integrable
  intro s hs _
  let A := (e).symm (MeasureAlgebra.ofSet ν s hs)
  have he : (S A).1 =ᵐ[ν] s := by
    apply (MeasureAlgebra.ofSet_eq_iff ν (S A).2 hs).mp
    rw [MeasureAlgebra.ofSet_representative]
    exact (e).apply_symm_apply _
  have hh := h A
  rw [R.bandIntegralOn_eq A f hf, R.bandIntegralOn_eq A R.bandExponent R.bandExponent_integrable,
    Measure.restrict_congr_set he] at hh
  exact hh

/-- The scalar `exp (t p)` via Borel evaluation on the original band algebra. -/
def bandExponentExp (t : ℝ) : letI := R.bandBooleanAlgebra
    IntrinsicRationalScalar (BandEvents E) ⊥ ⊤ :=
  letI := R.bandBooleanAlgebra
  intrinsicScalarUnary ν e R.bandEventIso_bot R.bandEventIso_top (fun x => Real.exp (t * x))
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)) R.bandExponent

theorem bandIntegralOn_exponentExp (A : BandEvents E) (t : ℝ) :
    R.bandIntegralOn A (R.bandExponentExp t) = ∫ x in (S A).1, Real.exp (t * p x) ∂ν := by
  letI := R.bandBooleanAlgebra
  let g (x : ℝ) := Real.exp (t * x)
  have hg : Continuous g := Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hrep : (R.bandScalarRepresentation (R.bandExponentExp t) : R.coordinates.carrier → ℝ)
      =ᵐ[ν] fun x => g (p x) := by
    change (intrinsicScalarRepresentation ν e R.bandEventIso_bot R.bandEventIso_top
      (intrinsicScalarUnary ν e R.bandEventIso_bot R.bandEventIso_top g hg R.bandExponent) :
      R.coordinates.carrier → ℝ) =ᵐ[ν] _
    rw [intrinsicScalarUnary_rep]
    exact (AEEqFun.coeFn_comp g hg _).trans (R.bandExponent_rep.mono fun x hx => congrArg g hx)
  have hInt : Integrable (fun x => g (p x)) ν := by
    apply (integrable_const (Real.exp (|t| * (p).upper))).mono' (hg.measurable.comp
      (p).measurable_toFun).aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      change ‖Real.exp (t * p x)‖ ≤ Real.exp (|t| * (p).upper)
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_monotone ((mul_le_mul_of_nonneg_right (le_abs_self t) ((p).nonneg x)).trans
        (mul_le_mul_of_nonneg_left ((p).le_upper x) (abs_nonneg t)))
  rw [R.bandIntegralOn_eq A _ (hInt.congr hrep.symm), integral_congr_ae (ae_restrict_of_ae hrep)]

end Integrals

end Axioms2.BandNakanoRepresentation
end

namespace Axioms2.BandNakanoRepresentation

open NakanoLattices

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ConditionallyCompleteLattice E] [RealBanachLattice E]
  {u : E} {θ : E → ℝ} (R : Axioms2.BandNakanoRepresentation E u θ)

local instance : MeasurableSpace R.coordinates.carrier := R.coordinates.measurable
local instance : IsFiniteMeasure R.measure := R.finite
local notation "ν" => R.measure
local notation "e" => R.bandEventIso

theorem bandIndicator_eq_positiveProjection (A : BandEvents E) (hu : 0 ≤ u) :
    R.bandIndicator A = A.positiveProjection u := by
  letI := R.bandBooleanAlgebra
  obtain ⟨hmem, _, _, hc⟩ := A.positiveProjection_spec hu
  apply R.bandIndicator_eq_of_decomposition A hmem
  rwa [R.bandCompl_carrier]

private theorem bandEventIso_generated (x : E) :
    e (BandEvents.generated x) = supportEvent (R.map x) := by
  apply le_antisymm
  · rw [← (e).apply_symm_apply (supportEvent (R.map x)), (e).le_iff_le, BandEvents.generated_le_iff,
      R.mem_band_iff_support_le, (e).apply_symm_apply]
  · exact (R.mem_band_iff_support_le (BandEvents.generated x) x).mp (generator_mem_principalBand x)

private theorem ae_map_upperCut_generator (x : E) (q : ℚ) :
    ((R.map (x - (q : ℝ) • u)⁺).1 : R.coordinates.carrier → ℝ) =ᵐ[ν]
      fun t => ((R.map x).1 t - (q : ℝ)) ⊔ 0 := by
  have hu : ((R.map u).1 : R.coordinates.carrier → ℝ) =ᵐ[ν] fun _ => 1 :=
    (R.coordinate_ae u).trans (R.absolutelyContinuous.ae_le R.coordinates.map_unit)
  have hmap : (R.map (x - (q : ℝ) • u)⁺).1 =
      ((R.map x).1 - (q : ℝ) • (R.map u).1) ⊔ 0 := by
    change (R.map ((x - (q : ℝ) • u) ⊔ 0)).1 = _
    rw [R.map.map_sup, map_sub, map_smul, map_zero]
    rfl
  rw [hmap]
  filter_upwards [AEEqFun.coeFn_sup ((R.map x).1 - (q : ℝ) • (R.map u).1) 0,
    AEEqFun.coeFn_sub (R.map x).1 ((q : ℝ) • (R.map u).1), AEEqFun.coeFn_smul (q : ℝ) (R.map u).1,
    AEEqFun.coeFn_zero (α := R.coordinates.carrier) (μ := ν) (β := ℝ), hu] with t hsup hsub hsmul hz hunit
  rw [hsup, hsub, Pi.sub_apply, hsmul, Pi.smul_apply, hunit, smul_eq_mul, mul_one, hz, Pi.zero_apply]

/-- The represented reconstruction has exactly the cuts defined by the original lattice order. -/
theorem bandCoordinates_cut_eq_upperCut (x : E) (q : ℚ) : letI := R.bandBooleanAlgebra
    (R.bandCoordinates x).cut q = BandEvents.upperCut u x q := by
  letI := R.bandBooleanAlgebra
  apply (e).injective
  have h := intrinsicScalarRepresentation_cut ν e R.bandEventIso_bot R.bandEventIso_top
    (R.bandCoordinates x) q
  let b (g : R.coordinates.carrier →ₘ[ν] ℝ) :=
    MeasureAlgebra.ofSet ν (g ⁻¹' Ioi (q : ℝ)) (g.measurable measurableSet_Ioi)
  change e ((R.bandCoordinates x).cut q) = b (R.bandScalarRepresentation (R.bandCoordinates x)) at h
  have hx : R.bandScalarRepresentation (R.bandCoordinates x) = (R.map x).1 :=
    (R.bandScalarRepresentation).apply_symm_apply _
  rw [hx] at h
  rw [h, BandEvents.upperCut, R.bandEventIso_generated, supportEvent]
  apply (MeasureAlgebra.ofSet_eq_iff ν _ _).mpr
  filter_upwards [R.ae_map_upperCut_generator x q] with t ht
  change ((q : ℝ) < (R.map x).1 t) = ((R.map (x - (q : ℝ) • u)⁺).1 t ≠ 0)
  rw [ht]
  simp only [ne_eq, sup_eq_right, sub_nonpos, not_le]

end
end Axioms2.BandNakanoRepresentation
