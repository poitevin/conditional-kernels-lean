import NakanoLattices.MeasureAlgebras.BooleanNakanoProduct
import NakanoLattices.MeasureAlgebras.PrincipalBands
import ConditionalKernelsNondividing.IntrinsicNakanoChangeRepresentation

/-! Principal-band assembly over the original abstract Boolean measure algebras. -/

namespace NakanoLattices

open Axioms2 ConditionalKernelsNondividing Filter GurarijBanachLattice MeasureTheory Nakano.Analysis Set
open scoped ENNReal NNReal

noncomputable section

universe u v

private def latticeIsometryOfEquivs {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y]
    (L : X ≃ₗᵢ[ℝ] Y) (O : X ≃o Y) (h : ∀ x, L x = O x) :
    LatticeLinearIsometry X Y where
  toLinearIsometry := L.toLinearIsometry
  map_latticeAbs' x := by
    change L (x ⊔ -x) = L x ⊔ -L x
    rw [h, O.map_sup, ← h, ← h, map_neg]

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [RealBanachLattice E]

private theorem principalBand_isClosed (a : E) : IsClosed (principalBand a) := by
  have heq : principalBand a = ⋂ z : {z : E // LatticeDisjoint z a}, {x | |x| ⊓ |z.1| = 0} := by
    ext x
    exact mem_principalBand_iff.trans (by
      simp only [mem_iInter, mem_setOf_eq, Subtype.forall, LatticeDisjoint])
  rw [heq]
  have habs : Continuous (fun x : E => |x|) := continuous_id.sup continuous_neg
  exact isClosed_iInter fun _ => isClosed_eq (habs.inf continuous_const) continuous_const

/-- The principal band with its inherited norm, real vector operations, and lattice order. -/
def principalClosedBand (a : E) : ClosedBanachSublattice E where
  toClosedSubmodule := ⟨{
    carrier := principalBand a
    zero_mem' := zero_mem_principalBand a
    add_mem' := fun {x y} hx hy => by
      apply mem_principalBand_iff.mpr
      intro w hw
      let z := |x + y| ⊓ |w|
      have hz : 0 ≤ z := le_inf (abs_nonneg _) (abs_nonneg _)
      obtain ⟨b, c, hb0, hb, hc0, hc, hbc⟩ := exists_riesz_decomposition hz
        (abs_nonneg x) (abs_nonneg y) (inf_le_left.trans (abs_add_le x y))
      have hw' : b + c ≤ |w| := hbc.trans_le inf_le_right
      have hbx := (mem_principalBand_iff.mp hx w hw : |x| ⊓ |w| = 0)
      have hcy := (mem_principalBand_iff.mp hy w hw : |y| ⊓ |w| = 0)
      have hb' : b = 0 := le_antisymm
        ((le_inf hb ((le_add_of_nonneg_right hc0).trans hw')).trans_eq hbx) hb0
      have hc' : c = 0 := le_antisymm
        ((le_inf hc ((le_add_of_nonneg_left hb0).trans hw')).trans_eq hcy) hc0
      change z = 0
      simpa only [hb', hc', add_zero] using hbc.symm
    smul_mem' := fun c {x} hx => by
      apply mem_principalBand_iff.mpr
      intro w hw
      have hd : LatticeDisjoint |x| |w| := by
        simpa only [LatticeDisjoint, abs_abs] using (mem_principalBand_iff.mp hx w hw)
      simpa only [LatticeDisjoint, latticeAbs_smul_real, abs_abs, one_smul] using
        LatticeDisjoint.smul (abs_nonneg x) (abs_nonneg w) hd c 1
    }, principalBand_isClosed a⟩
  latticeAbs_mem' := fun hx => principalBand_solid (by rw [abs_abs]) hx

/-- A projection onto the actual principal band and its given abstract Nakano representation. -/
structure AbstractPrincipalBandRepresentation
    (θ : E → ℝ≥0) (K : CompactNakanoRange) (a : E) where
  project : E → (principalClosedBand a).Space
  project_remainder : ∀ x, x - (project x).1 ∈ latticeDisjointComplement (principalBand a)
  target : BooleanNakanoData.{v} K
  finite : target.measure.mass ⊤ < ∞
  map : LatticeLinearIsometry (principalClosedBand a).Space target.Space
  surjective : Function.Surjective map
  modular_eq : ∀ x, target.modular (map x).1 target.exponent = (θ x.1 : ℝ≥0∞)

namespace AbstractPrincipalBandRepresentation

variable {θ : E → ℝ≥0} {K : CompactNakanoRange} {a : E}
  (R : AbstractPrincipalBandRepresentation.{u, v} θ K a)

private def toNative :
    FinitePrincipalBandRepresentation.{u, v} E (fun x => (θ x : ℝ)) K.values a where
  band := principalClosedBand a
  band_eq := rfl
  points := BooleanStonePoint R.target.Events
  measurable := inferInstance
  measure := R.target.stoneMeasure
  finite := R.target.isFinite_stoneMeasure R.finite
  exponent := R.target.representedExponent
  exponent_mem := R.target.representedExponent_mem
  map := (latticeIsometryOfEquivs R.target.linearIsometryEquiv R.target.orderIso
    (fun _ => rfl)).comp R.map
  surjective := R.target.linearIsometryEquiv.surjective.comp R.surjective
  modular_eq x := by
    change R.target.representedExponent.modular R.target.stoneMeasure
      (R.target.scalarIso (R.map x).1) = _
    rw [← R.target.modular_rep, R.modular_eq, ENNReal.ofReal_coe_nnreal]

end AbstractPrincipalBandRepresentation

/-- The separation field of a principal-band cover is exactly maximality
of its disjoint family of nonzero positive generators. -/
theorem maximal_disjointFamily_iff_separates {ι : Type*} (a : ι → E)
    (hnonneg : ∀ i, 0 ≤ a i) (hne : ∀ i, a i ≠ 0)
    (hdisjoint : Pairwise fun i j => LatticeDisjoint (a i) (a j)) :
    Maximal (fun s : Set E => (∀ x ∈ s, 0 ≤ x ∧ x ≠ 0) ∧ s.Pairwise LatticeDisjoint) (range a) ↔
      (∀ x : E, 0 ≤ x → (∀ i, LatticeDisjoint x (a i)) → x = 0) := by
  have ha : (∀ x ∈ range a, 0 ≤ x ∧ x ≠ 0) ∧ (range a).Pairwise LatticeDisjoint := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨hnonneg i, hne i⟩
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
      exact hdisjoint (fun he => hij (congrArg a he))
  constructor
  · intro h x hx hd
    by_contra hn
    have hdis : ∀ y ∈ range a, LatticeDisjoint x y := by
      rintro _ ⟨i, rfl⟩
      exact hd i
    have hinsert : (∀ y ∈ insert x (range a), 0 ≤ y ∧ y ≠ 0) ∧
        (insert x (range a)).Pairwise LatticeDisjoint := by
      refine ⟨?_, ?_⟩
      · intro y hy
        rcases mem_insert_iff.mp hy with rfl | hy
        · exact ⟨hx, hn⟩
        · exact ha.1 y hy
      · intro y hy z hz hyz
        rcases mem_insert_iff.mp hy with rfl | hyRange
        · rcases mem_insert_iff.mp hz with rfl | hzRange
          · exact (hyz rfl).elim
          · exact hdis z hzRange
        · rcases mem_insert_iff.mp hz with rfl | hzRange
          · exact (hdis y hyRange).symm
          · exact ha.2 hyRange hzRange hyz
    obtain ⟨i, hi⟩ := h.2 hinsert (subset_insert x _) (mem_insert x _)
    exact hn ((hi ▸ hd i).eq_zero_of_self)
  · intro h
    refine ⟨ha, ?_⟩
    intro s hs hsub y hy
    by_contra hnot
    exact (hs.1 y hy).2 (h y (hs.1 y hy).1 fun i =>
      hs.2 hy (hsub (mem_range_self i)) (fun he => hnot ⟨i, he.symm⟩))

namespace BooleanNakanoData

variable {ι : Type u} {K : CompactNakanoRange} (B : ι → BooleanNakanoData.{v} K)
  (p : Exponent (Sigma (fiberPoints B)))
  (hp : ∀ i x, p ⟨i, x⟩ = (B i).representedExponent x)

local notation "D" => product B
local notation "ν" => sumMeasure B
local notation "e" => sumEventIso B
local notation "e₀" => sumEventIso_bot B
local notation "e₁" => sumEventIso_top B

include hp in
private theorem product_rep :
    (sumScalarIso B (D).exponent : Sigma (fiberPoints B) → ℝ) =ᵐ[ν] p := by
  have h : (fun x : Sigma (fiberPoints B) => (B x.1).representedExponent x.2) = (p : _ → ℝ) :=
    funext fun x => (hp x.1 x.2).symm
  simpa only [h] using productExponent_rep B

local notation "hP" => product_rep B p hp

include hp in
private def fromSumLinearIsometry : p.Space ν ≃ₗᵢ[ℝ] (D).Space := by
  let S := IntrinsicNakanoSpace ν e e₀ e₁ (D).measure.mass (D).exponent
  let V := intrinsicNakanoSpaceEquiv ν e e₀ e₁ (D).measure.mass
    (productMass_eq B) (D).exponent p hP
  letI : NormedAddCommGroup S := V.normedAddCommGroup
  letI : NormedSpace ℝ S := V.normedSpace ℝ
  exact (intrinsicNakanoLinearIsometryEquiv ν e e₀ e₁ (D).measure.mass
    (productMass_eq B) (D).exponent p hP).symm.trans
    (intrinsicNakanoChangeLinearIsometryEquiv ν (D).stoneMeasure e (D).eventIso e₀ e₁
      (D).eventIso_bot (D).eventIso_top (D).measure.mass (D).countableSup (D).isLUB_countableSup
      (productMass_eq B) (D).mass_eq (D).exponent p (D).representedExponent hP (D).exponent_rep)

private def fromSumOrderIso : p.Space ν ≃o (D).Space :=
  (intrinsicNakanoOrderIso ν e e₀ e₁ (D).measure.mass (productMass_eq B) (D).exponent p hP).symm.trans
    (intrinsicNakanoChangeOrderIso ν (D).stoneMeasure e (D).eventIso e₀ e₁ (D).eventIso_bot
      (D).eventIso_top (D).measure.mass (D).countableSup (D).isLUB_countableSup (D).exponent)

private def fromSumIsometry : LatticeLinearIsometry (p.Space ν) (D).Space :=
  latticeIsometryOfEquivs (fromSumLinearIsometry B p hp) (fromSumOrderIso B p hp)
    (fun F => Subtype.ext (rfl : (sumScalarIso B).symm F.1 = _))

private theorem fromSumIsometry_cut (F : p.Space ν) (i : ι) (r : ℚ) :
    (fromSumIsometry B p hp F).1.cut r i =
      ((B i).scalarIso.symm (SigmaMeasure.fiber (fiberMeasure B) i F.1)).cut r := by
  change ((sumScalarIso B).symm F.1).cut r i = _
  have h := fiber_sumScalarIso_cut B ((sumScalarIso B).symm F.1) i r
  rw [OrderIso.apply_symm_apply] at h
  exact h.symm

private theorem fromSumIsometry_modular (F : p.Space ν) :
    (D).modular (fromSumIsometry B p hp F).1 (D).exponent = p.modular ν F.1 := by
  let f := (sumScalarIso B).symm F.1
  change booleanStoneNakanoModular (D).countableSup (D).isLUB_countableSup (D).measure
    f (D).exponent = _
  rw [booleanStoneNakanoModular_independent (D).countableSup (D).isLUB_countableSup (D).measure
    ν e e₀ e₁]
  exact (intrinsicNakanoModular_eq ν e e₀ e₁ _ (productMass_eq B) _ p hP f).trans
    (congrArg (p.modular ν) ((sumScalarIso B).apply_symm_apply F.1))

end BooleanNakanoData

variable (θ : E → ℝ≥0) (K : CompactNakanoRange)
  (represent : ∀ a : E, 0 ≤ a → a ≠ 0 → AbstractPrincipalBandRepresentation.{u, v} θ K a)

/-- Chapter 1's assembly theorem on the product of the supplied abstract measure algebras. -/
theorem exists_abstractPrincipalBandRepresentation (hzero : θ 0 = 0) (C : PrincipalBandCover E) :
    let R (i : C.Index) := represent (C.generator i) (C.nonneg i) (C.ne_zero i)
    let B (i : C.Index) := (R i).target
    let D := BooleanNakanoData.product B
    (∀ A : Set D.Events, ∃ a, IsLUB A a) ∧
    (∀ a : D.Events, a ≠ ⊥ → ∃ b, b ≤ a ∧ b ≠ ⊥ ∧ D.measure.mass b < ∞) ∧
    (∀ a : D.Events, D.measure.mass a = ∑' i, (B i).measure.mass (a i)) ∧
    (∀ i, BooleanNakanoData.scalarCoordinate B D.exponent i = (B i).exponent) ∧
    ∃ T : LatticeLinearIsometry E D.Space, Function.Surjective T ∧
      (∀ (x : E) (i : C.Index),
        BooleanNakanoData.scalarCoordinate B (T x).1 i = ((R i).map ((R i).project x)).1) ∧
      ∀ x, D.modular (T x).1 D.exponent = (θ x : ℝ≥0∞) := by
  let t := fun x => (θ x : ℝ)
  let N := fun a ha hn => (represent a ha hn).toNative
  letI := principalBandConditionalComplete t K.values N
  let R (i : C.Index) := represent (C.generator i) (C.nonneg i) (C.ne_zero i)
  let B (i : C.Index) := (R i).target
  obtain ⟨p, T, _, hT, _, hp, hcoord, hm⟩ :=
    exists_principalBandRepresentation t K.values N (by simp [t, hzero])
      (fun x => (θ x).coe_nonneg) C K.compact K.nonempty K.one_le
  let J := BooleanNakanoData.fromSumIsometry B p hp
  have hlocal := BooleanNakanoData.product_localizable B fun i => (R i).finite
  refine ⟨hlocal.1, hlocal.2, fun _ => rfl,
    BooleanNakanoData.scalarCoordinate_product B (fun i => (B i).exponent), J.comp T,
    (BooleanNakanoData.fromSumLinearIsometry B p hp).surjective.comp hT, ?_, ?_⟩
  · intro x i
    apply IntrinsicRationalScalar.ext
    intro r
    change (J (T x)).1.cut r i = _
    have hc : SigmaMeasure.fiber (BooleanNakanoData.fiberMeasure B) i (T x).1 =
        principalBandCoordinate t K.values N C i x := hcoord x i
    rw [BooleanNakanoData.fromSumIsometry_cut B p hp, hc]
    have hb : ((R i).project x).1 ∈ principalBand (C.generator i) := ((R i).project x).2
    have hd := (R i).project_remainder x (generator_mem_principalBand (C.generator i))
    have hz := (principalBandProjection_eq_zero_iff (C.nonneg i) _).mpr hd
    have heq : C.projection i x = ((R i).project x).1 := by
      change principalBandProjection (C.generator i) (C.nonneg i) (_ - _) = 0 at hz
      rw [map_sub, principalBandProjection_eq_self (C.nonneg i) hb, sub_eq_zero] at hz
      exact hz
    have hy : principalBandCoordinate t K.values N C i x =
        (B i).scalarIso ((R i).map ((R i).project x)).1 := by
      change (B i).scalarIso ((R i).map ⟨C.projection i x, _⟩).1 = _
      rw [show (⟨C.projection i x, _⟩ : (principalClosedBand (C.generator i)).Space) =
        (R i).project x from Subtype.ext heq]
    rw [hy, OrderIso.symm_apply_apply]
  · intro x
    change (BooleanNakanoData.product B).modular (J (T x)).1
      (BooleanNakanoData.product B).exponent = _
    rw [BooleanNakanoData.fromSumIsometry_modular B p hp]
    exact (hm x).trans ENNReal.ofReal_coe_nnreal

end

end NakanoLattices
