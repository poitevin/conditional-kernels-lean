import GurarijBanachLattice.Foundations.LatticeBand
import NakanoLattices.MeasureAlgebras.BooleanSupportSum
import NakanoLattices.Signatures.BooleanExponentDistribution
import Mathlib.MeasureTheory.Measure.Support

/-! The support of an exponent law and essential ranges on the original Boolean algebra. -/

namespace NakanoLattices

open GurarijBanachLattice MeasureTheory Set
open scoped ENNReal

variable {C : Type*} [BooleanAlgebra C]
  (cSup : (ℕ → C) → C) (hcSup : ∀ a, IsLUB (range a) (cSup a))
  (m : BooleanSigmaMeasureData C cSup)

local notation "S" => IntrinsicRationalScalar C ⊥ ⊤

/-- The essential range in `K` on an original event `a`, defined by its nonzero
meets with the Boolean values of neighborhoods. -/
def booleanEssentialRangeOn (p : S) (K : Set ℝ) (a : C) : Set K :=
  {q | ∀ r > 0, (booleanScalarEvaluation cSup hcSup p).value
    (Metric.ball (q : ℝ) r) measurableSet_ball ⊓ a ≠ ⊥}

variable {K : Set ℝ}

theorem booleanExponentDistribution_ball_pos_iff (f p : S) (hK : MeasurableSet K)
    (hfull : (booleanScalarEvaluation cSup hcSup p).value K hK = ⊤) (q : K) (r : ℝ) :
    0 < booleanExponentDistribution cSup hcSup m f p K (Metric.ball q r) ↔
      (booleanScalarEvaluation cSup hcSup p).value (Metric.ball (q : ℝ) r) measurableSet_ball ⊓
        booleanScalarSupport cSup hcSup f ≠ ⊥ := by
  let β := booleanScalarEvaluation cSup hcSup p
  have himage : Subtype.val '' Metric.ball q r = K ∩ Metric.ball (q : ℝ) r := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · rintro ⟨hx, hr⟩
      exact ⟨⟨x, hx⟩, hr, rfl⟩
  have hvalue : β.value (Subtype.val '' Metric.ball q r)
      ((MeasurableEmbedding.subtype_coe hK).measurableSet_image' measurableSet_ball) =
      β.value (Metric.ball (q : ℝ) r) measurableSet_ball := by
    calc
      _ = β.value (K ∩ Metric.ball (q : ℝ) r) (hK.inter measurableSet_ball) := by congr 1
      _ = _ := by rw [β.map_inter hcSup _ _ hK measurableSet_ball, hfull, top_inf_eq]
  rw [pos_iff_ne_zero, ne_eq, booleanExponentDistribution_apply_eq_zero_iff cSup hcSup m f p hK
    measurableSet_ball, hvalue, booleanScalarSupport]

/-- The exponent law and the exponent restricted to the original scalar support
have the same support in `K`. -/
theorem support_booleanExponentDistribution (f p : S) (hK : MeasurableSet K)
    (hfull : (booleanScalarEvaluation cSup hcSup p).value K hK = ⊤) :
    (booleanExponentDistribution cSup hcSup m f p K).support =
      booleanEssentialRangeOn cSup hcSup p K (booleanScalarSupport cSup hcSup f) := by
  ext q
  rw [Metric.nhds_basis_ball.mem_measureSupport]
  exact forall_congr' fun r => imp_congr_right fun _ =>
    booleanExponentDistribution_ball_pos_iff cSup hcSup m f p hK hfull q r

private theorem isLUB_inf_image {A : Set C} {a : C} (ha : IsLUB A a) (b : C) :
    IsLUB ((b ⊓ ·) '' A) (b ⊓ a) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact inf_le_inf_left b (ha.1 hx)
  · intro y hy
    rw [inf_comm]
    apply (isCompl_compl : IsCompl b bᶜ).le_sup_right_iff_inf_left_le.mp
    apply ha.2
    intro x hx
    apply (isCompl_compl : IsCompl b bᶜ).le_sup_right_iff_inf_left_le.mpr
    rw [inf_comm]
    exact hy (mem_image_of_mem _ hx)

private theorem inf_supportJoin_ne_bot_iff (F : Set S) {a : C}
    (ha : IsLUB (booleanScalarSupport cSup hcSup '' F) a) (b : C) :
    b ⊓ a ≠ ⊥ ↔ ∃ f ∈ F, b ⊓ booleanScalarSupport cSup hcSup f ≠ ⊥ := by
  have hjoin := isLUB_inf_image ha b
  rw [image_image] at hjoin
  constructor
  · intro h
    by_contra! hzero
    apply h
    apply le_bot_iff.mp (hjoin.2 ?_)
    rintro _ ⟨f, hf, rfl⟩
    exact (hzero f hf).le
  · rintro ⟨f, hf, hne⟩ hzero
    apply hne
    exact le_bot_iff.mp ((hjoin.1 (mem_image_of_mem _ hf)).trans_eq hzero)

/-- The essential range on the indicated support join is the closure of the
union of the individual exponent-law supports. -/
theorem booleanEssentialRangeOn_supportJoin (p : S) (hK : MeasurableSet K)
    (hfull : (booleanScalarEvaluation cSup hcSup p).value K hK = ⊤) (F : Set S) {a : C}
    (ha : IsLUB (booleanScalarSupport cSup hcSup '' F) a) :
    booleanEssentialRangeOn cSup hcSup p K a =
      closure (⋃ f ∈ F, (booleanExponentDistribution cSup hcSup m f p K).support) := by
  ext q
  rw [Metric.mem_closure_iff]
  change (∀ r > 0, (booleanScalarEvaluation cSup hcSup p).value
    (Metric.ball (q : ℝ) r) measurableSet_ball ⊓ a ≠ ⊥) ↔ _
  apply forall_congr'
  intro r
  apply imp_congr_right
  intro _
  rw [inf_supportJoin_ne_bot_iff cSup hcSup F ha]
  simp_rw [← booleanExponentDistribution_ball_pos_iff cSup hcSup m _ p hK hfull q r]
  constructor
  · rintro ⟨f, hf, hp⟩
    obtain ⟨y, hy, hys⟩ := Measure.nonempty_inter_support_of_pos hp
    refine ⟨y, mem_iUnion.mpr ⟨f, mem_iUnion.mpr ⟨hf, hys⟩⟩, ?_⟩
    simpa only [Metric.mem_ball, dist_comm] using hy
  · rintro ⟨y, hy, hd⟩
    obtain ⟨f, hf⟩ := mem_iUnion.mp hy
    obtain ⟨hF, hys⟩ := mem_iUnion.mp hf
    have hyball : y ∈ Metric.ball q r := by simpa only [Metric.mem_ball, dist_comm] using hd
    exact ⟨f, hF, (Measure.mem_support_iff_forall y).mp hys _
      (Metric.isOpen_ball.mem_nhds hyball)⟩

/-- If a family contains a support-sum witness for each of its sequences,
the union of the supports of its exponent laws is closed in `K`. -/
theorem isClosed_iUnion_support_booleanExponentDistribution {X : Type*} (value : X → S)
    (p : S) (hK : MeasurableSet K)
    (hfull : (booleanScalarEvaluation cSup hcSup p).value K hK = ⊤) (F : Set X)
    (hsum : ∀ g : ℕ → X, (∀ j, g j ∈ F) → ∃ b ∈ F,
      booleanScalarSupport cSup hcSup (value b) =
        cSup (fun j => booleanScalarSupport cSup hcSup (value (g j)))) :
    IsClosed (⋃ f ∈ F, (booleanExponentDistribution cSup hcSup m (value f) p K).support) := by
  classical
  let law (f : X) := booleanExponentDistribution cSup hcSup m (value f) p K
  change IsClosed (⋃ f ∈ F, (law f).support)
  rw [← closure_subset_iff_isClosed]
  intro q hq
  have hex (n : ℕ) : ∃ f ∈ F, 0 < law f (Metric.ball q (1 / (↑n + 1 : ℝ))) := by
    obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.mp hq _ (by positivity : 0 < 1 / (↑n + 1 : ℝ))
    obtain ⟨f, hf⟩ := mem_iUnion.mp hy
    obtain ⟨hfF, hys⟩ := mem_iUnion.mp hf
    have hyball : y ∈ Metric.ball q (1 / (↑n + 1 : ℝ)) := by
      simpa only [Metric.mem_ball, dist_comm] using hd
    exact ⟨f, hfF, (Measure.mem_support_iff_forall y).mp hys _
      (Metric.isOpen_ball.mem_nhds hyball)⟩
  choose f hf hpos using hex
  obtain ⟨b, hb, hsupport⟩ := hsum f hf
  refine mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨hb, ?_⟩⟩
  rw [Metric.nhds_basis_ball_inv_nat_succ.mem_measureSupport]
  intro n _
  have hle : booleanScalarSupport cSup hcSup (value (f n)) ≤
      booleanScalarSupport cSup hcSup (value b) := by
    rw [hsupport]
    exact (hcSup _).1 (mem_range_self n)
  apply (booleanExponentDistribution_ball_pos_iff cSup hcSup m (value b) p hK hfull q _).2
  intro hzero
  exact (booleanExponentDistribution_ball_pos_iff cSup hcSup m (value (f n)) p hK hfull q _).1
    (hpos n) (le_bot_iff.mp ((inf_le_inf_left _ hle).trans_eq hzero))

/-- The positive support sum supplies the witness in a norm-closed vector sublattice. -/
theorem isClosed_iUnion_support_booleanExponentDistribution_of_closedSublattice
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X] [RealBanachLattice X]
    (value : X → S) (hmono : Monotone value) (habs : ∀ x, value |x| = booleanScalarAbs cSup hcSup (value x))
    (project : C → X →L[ℝ] X)
    (hproject : ∀ a f, project a f = f ↔ booleanScalarSupport cSup hcSup (value f) ≤ a)
    (p : S) (hK : MeasurableSet K)
    (hfull : (booleanScalarEvaluation cSup hcSup p).value K hK = ⊤) (F : ClosedBanachSublattice X) :
    IsClosed (⋃ f ∈ F, (booleanExponentDistribution cSup hcSup m (value f) p K).support) := by
  apply isClosed_iUnion_support_booleanExponentDistribution cSup hcSup m value p hK hfull (F : Set X)
  intro g hg
  exact ⟨positiveSupportSum g, positiveSupportSum_mem F g hg,
    booleanScalarSupport_positiveSupportSum cSup hcSup value hmono habs project hproject g⟩

/-- Disjoint Boolean supports imply lattice disjointness through the original
cut order, with no representation of the Boolean algebra. -/
theorem latticeDisjoint_of_booleanScalarSupport_inf_eq_bot
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X] [RealBanachLattice X]
    (value : X → S) (hmono : Monotone value) (hinj : Function.Injective value)
    (hzero : value 0 = booleanScalarConst cSup hcSup 0)
    (habs : ∀ x, value |x| = booleanScalarAbs cSup hcSup (value x))
    {f g : X} (hdis : booleanScalarSupport cSup hcSup (value f) ⊓
      booleanScalarSupport cSup hcSup (value g) = ⊥) : LatticeDisjoint f g := by
  let v := |f| ⊓ |g|
  have hv : 0 ≤ v := le_inf (abs_nonneg _) (abs_nonneg _)
  have hle {x : X} (hx : v ≤ |x|) :
      (value v).cut 0 ≤ booleanScalarSupport cSup hcSup (value x) := by
    rw [booleanScalarSupport_eq_abs_cut_zero, ← habs]
    exact hmono hx 0
  have hcut : (value v).cut 0 = ⊥ :=
    le_bot_iff.mp ((le_inf (hle inf_le_left) (hle inf_le_right)).trans_eq hdis)
  change v = 0
  apply hinj
  apply IntrinsicRationalScalar.ext
  intro q
  rw [hzero, booleanScalarConst_cut]
  by_cases hq : (q : ℝ) < 0
  · have hqle := hmono hv q
    rw [hzero, booleanScalarConst_cut, if_pos hq] at hqle
    exact (top_unique hqle).trans (if_pos hq).symm
  · rw [if_neg hq]
    have hq₀ : 0 ≤ q := le_of_not_gt (fun h => hq (Rat.cast_lt_zero.mpr h))
    exact le_bot_iff.mp (((value v).antitone_cut hq₀).trans_eq hcut)

/-- The cut map identifies lattice disjointness with disjoint Boolean supports. -/
theorem latticeDisjoint_iff_booleanScalarSupport_inf_eq_bot
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X] [RealBanachLattice X]
    (value : X → S) (hmono : Monotone value) (hinj : Function.Injective value)
    (hzero : value 0 = booleanScalarConst cSup hcSup 0)
    (habs : ∀ x, value |x| = booleanScalarAbs cSup hcSup (value x))
    (hinf : ∀ x y, value (x ⊓ y) = booleanScalarInf cSup hcSup (value x) (value y))
    (f g : X) : LatticeDisjoint f g ↔
      booleanScalarSupport cSup hcSup (value f) ⊓ booleanScalarSupport cSup hcSup (value g) = ⊥ := by
  refine ⟨?_, latticeDisjoint_of_booleanScalarSupport_inf_eq_bot cSup hcSup value hmono hinj hzero habs⟩
  intro h
  have hcut := congrArg (fun x => (value x).cut 0) h
  simp only [hinf, habs, booleanScalarInf_cut, hzero, booleanScalarConst_cut, Rat.cast_zero, lt_self_iff_false,
    if_false] at hcut
  simpa only [booleanScalarSupport_eq_abs_cut_zero] using hcut

/-- In a semifinite algebra, a family has support join one if every
finite-modular scalar disjoint from the family has zero support. -/
theorem isLUB_booleanScalarSupport_image_top (p : S) (F : Set S)
    (hsemi : ∀ a : C, a ≠ ⊥ → ∃ b : C, b ≤ a ∧ b ≠ ⊥ ∧ m.mass b < ∞)
    (hband : ∀ f, booleanNakanoModular cSup hcSup m f p < ∞ →
      (∀ g ∈ F, booleanScalarSupport cSup hcSup f ⊓ booleanScalarSupport cSup hcSup g = ⊥) →
        booleanScalarSupport cSup hcSup f = ⊥) :
    IsLUB (booleanScalarSupport cSup hcSup '' F) ⊤ := by
  refine ⟨fun _ _ => le_top, fun b hb => ?_⟩
  by_contra htop
  have hcompl : bᶜ ≠ ⊥ := fun h => htop (by simpa using (congrArg compl h).ge)
  obtain ⟨a, hab, hne, hfin⟩ := hsemi bᶜ hcompl
  let f := booleanScalarIndicator cSup hcSup a
  have hf : booleanNakanoModular cSup hcSup m f p < ∞ :=
    (booleanNakanoModular_indicator cSup hcSup m a p).trans_lt hfin
  have hsupport : booleanScalarSupport cSup hcSup f = a := booleanScalarSupport_indicator cSup hcSup a
  apply hne
  rw [← hsupport]
  apply hband f hf
  intro g hg
  rw [hsupport]
  have hgle : booleanScalarSupport cSup hcSup g ≤ b := hb (mem_image_of_mem _ hg)
  exact le_bot_iff.mp ((inf_le_inf hab hgle).trans_eq compl_inf_eq_bot)

/-- A band-generating family has support join one on a semifinite original
algebra. Its cut interface realizes every finite-modular scalar as a vector. -/
theorem isLUB_booleanScalarSupport_image_top_of_bandGenerating
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X] [RealBanachLattice X]
    (value : X → S) (hmono : Monotone value) (hinj : Function.Injective value)
    (hzero : value 0 = booleanScalarConst cSup hcSup 0)
    (habs : ∀ x, value |x| = booleanScalarAbs cSup hcSup (value x))
    (p : S) (hrealize : ∀ f, booleanNakanoModular cSup hcSup m f p < ∞ → ∃ x, value x = f)
    (F : Set X) (hsemi : ∀ a : C, a ≠ ⊥ → ∃ b : C, b ≤ a ∧ b ≠ ⊥ ∧ m.mass b < ∞)
    (hband : latticeDisjointComplement (latticeDisjointComplement F) = univ) :
    IsLUB ((fun x => booleanScalarSupport cSup hcSup (value x)) '' F) ⊤ := by
  rw [← image_image]
  apply isLUB_booleanScalarSupport_image_top cSup hcSup m p _ hsemi
  intro f hf hdis
  obtain ⟨x, rfl⟩ := hrealize f hf
  have hx : x ∈ latticeDisjointComplement F := by
    intro y hy
    exact latticeDisjoint_of_booleanScalarSupport_inf_eq_bot cSup hcSup value hmono hinj hzero habs
      (hdis (value y) (mem_image_of_mem value hy))
  have hxx : LatticeDisjoint x x := by
    have hmem : x ∈ latticeDisjointComplement (latticeDisjointComplement F) := hband ▸ mem_univ x
    exact hmem hx
  have hxx' : |x| = 0 := by simpa only [LatticeDisjoint, inf_idem] using hxx
  have hx0 : x = 0 := norm_eq_zero.mp (by rw [← norm_abs_eq_norm x, hxx', norm_zero])
  rw [hx0, booleanScalarSupport_eq_abs_cut_zero, ← habs, abs_zero, hzero, booleanScalarConst_cut]
  simp

/-- On a semifinite Boolean algebra the supports of the finite-modular scalars
have least upper bound one. -/
theorem isLUB_booleanScalarSupports_top (p : S)
    (hsemi : ∀ a : C, a ≠ ⊥ → ∃ b : C, b ≤ a ∧ b ≠ ⊥ ∧ m.mass b < ∞) :
    IsLUB (booleanScalarSupport cSup hcSup '' {f | booleanNakanoModular cSup hcSup m f p < ∞}) ⊤ := by
  apply isLUB_booleanScalarSupport_image_top cSup hcSup m p _ hsemi
  intro f hf hdis
  simpa only [inf_idem] using hdis f hf

end NakanoLattices
