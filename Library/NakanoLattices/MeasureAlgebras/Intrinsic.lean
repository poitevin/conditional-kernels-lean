import NakanoLattices.MeasureAlgebras.BooleanNakanoData
import NakanoLattices.MeasureAlgebras.BooleanScalarOrder
import NakanoLattices.MeasureAlgebras.FiniteMeasureSimple
import NakanoLattices.MeasureAlgebras.SupportBands
import ConditionalKernelsNondividing.BooleanStoneNakano
import ConditionalKernelsNondividing.IntrinsicEventScalars

/-! The density and band theorems for the original abstract measure algebra. -/

namespace NakanoLattices

open ConditionalKernelsNondividing Filter GurarijBanachLattice MeasureTheory Nakano.Analysis
  Nakano.ContinuousLogic Set
open scoped ENNReal Topology

noncomputable section

section IdealTransport

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [Lattice V]
  [AddCommGroup W] [Module ℝ W] [Lattice W]

private theorem IsOrderClosedIdeal.iInter {ι : Type*} {I : ι → Set V}
    (hI : ∀ i, IsOrderClosedIdeal (I i)) : IsOrderClosedIdeal (⋂ i, I i) where
  zero_mem := mem_iInter.mpr fun i => (hI i).zero_mem
  add_mem hf hg := mem_iInter.mpr fun i => (hI i).add_mem (mem_iInter.mp hf i) (mem_iInter.mp hg i)
  smul_mem := by
    intro c f hf
    exact mem_iInter.mpr fun i => (hI i).smul_mem c (mem_iInter.mp hf i)
  solid hg hfg := mem_iInter.mpr fun i => (hI i).solid (mem_iInter.mp hg i) hfg
  isLUB_mem hne hsub hsup := mem_iInter.mpr fun i =>
    (hI i).isLUB_mem hne (fun _ hx => mem_iInter.mp (hsub hx) i) hsup

private theorem IsOrderClosedIdeal.preimage {B : Set W} (hB : IsOrderClosedIdeal B)
    (L : V ≃ₗ[ℝ] W) (O : V ≃o W) (h : ∀ x, L x = O x) :
    IsOrderClosedIdeal (O ⁻¹' B) := by
  have habs (x : V) : O |x| = |O x| := by
    change O (x ⊔ -x) = O x ⊔ -O x
    rw [O.map_sup, ← h (-x), map_neg, h x]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change O 0 ∈ B
    rw [← h, map_zero]
    exact hB.zero_mem
  · intro a b ha hb
    change O a ∈ B at ha
    change O b ∈ B at hb
    change O (a + b) ∈ B
    rw [← h, map_add, h a, h b]
    exact hB.add_mem ha hb
  · intro c a ha
    change O a ∈ B at ha
    change O (c • a) ∈ B
    rw [← h, map_smul, h a]
    exact hB.smul_mem c ha
  · intro a b hb hle
    have hle' := O.monotone hle
    rw [habs a, habs b] at hle'
    exact hB.solid hb hle'
  · intro S a hne hsub hsup
    apply hB.isLUB_mem (hne.image O) _ (O.isLUB_image'.mpr hsup)
    rintro _ ⟨x, hx, rfl⟩
    exact hsub hx

/-- A linear order isomorphism transports order-closed ideals by preimage. -/
def orderClosedIdealOrderIso
    (L : V ≃ₗ[ℝ] W) (O : V ≃o W) (h : ∀ x, L x = O x) :
    {B : Set W // IsOrderClosedIdeal B} ≃o {B : Set V // IsOrderClosedIdeal B} where
  toFun B := ⟨O ⁻¹' B.1, B.2.preimage L O h⟩
  invFun B := ⟨O.symm ⁻¹' B.1, B.2.preimage L.symm O.symm (fun x => by
    apply O.injective
    rw [← h, L.apply_symm_apply, O.apply_symm_apply])⟩
  left_inv B := Subtype.ext (by
    ext x
    simp only [mem_preimage, O.apply_symm_apply])
  right_inv B := Subtype.ext (by
    ext x
    simp only [mem_preimage, O.symm_apply_apply])
  map_rel_iff' := by
    intro A B
    change (O ⁻¹' A.1) ⊆ (O ⁻¹' B.1) ↔ A.1 ⊆ B.1
    refine ⟨fun H x hx => ?_, preimage_mono⟩
    have hA : O.symm x ∈ O ⁻¹' A.1 := by simpa only [mem_preimage, O.apply_symm_apply] using hx
    simpa only [mem_preimage, O.apply_symm_apply] using H hA

end IdealTransport

variable {C : Type*} [BooleanAlgebra C]
  (cSup : (ℕ → C) → C) (hcSup : ∀ c, IsLUB (range c) (cSup c))
  (m : BooleanSigmaMeasureData C cSup)

local notation "μ" => booleanStoneMeasure cSup hcSup m
local notation "e" => booleanStoneEventOrderIso cSup hcSup m
local notation "R" => booleanStoneScalarOrderIso cSup hcSup m
local notation "β" => booleanStoneUnaryBorelEvaluation cSup hcSup m

/-- The Boolean value that the scalar is nonzero. -/
def intrinsicSupportEvent (f : IntrinsicRationalScalar C ⊥ ⊤) : C :=
  (β f).value {r | r ≠ 0} (measurableSet_singleton (0 : ℝ)).compl

/-- The original Boolean value of the strict absolute-value cut. -/
def intrinsicAbsCut (f : IntrinsicRationalScalar C ⊥ ⊤) (ε : ℝ) : C :=
  (β f).value {x | ε < |x|} (measurableSet_lt measurable_const measurable_id.abs)

/-- A simple scalar has Boolean value one of lying in a finite set
of real values. Its support is a finite-measure event. -/
def IsIntrinsicFiniteMeasureSimple (f : IntrinsicRationalScalar C ⊥ ⊤) : Prop :=
  (∃ A : Finset ℝ, (β f).value (↑A : Set ℝ) A.finite_toSet.measurableSet = ⊤) ∧
    m.mass (intrinsicSupportEvent cSup hcSup m f) < ∞

private theorem booleanValue_rep (f : IntrinsicRationalScalar C ⊥ ⊤) (A : Set ℝ)
    (hA : MeasurableSet A) :
    e ((β f).value A hA) = MeasureAlgebra.ofSet μ
      ((R f : BooleanStonePoint C → ℝ) ⁻¹' A) ((R f).measurable hA) :=
  (e).apply_symm_apply _

/-- The original support corresponds to the event where a representative is nonzero. -/
theorem intrinsicSupportEvent_rep (f : IntrinsicRationalScalar C ⊥ ⊤) :
    e (intrinsicSupportEvent cSup hcSup m f) =
      MeasureAlgebra.ofSet μ {x | R f x ≠ 0}
        ((measurableSet_eq_fun (R f).measurable measurable_const).compl) :=
  booleanValue_rep cSup hcSup m f _ _

theorem intrinsicSupport_isLUB_absCuts (f : IntrinsicRationalScalar C ⊥ ⊤) :
    IsLUB (range fun n : ℕ => intrinsicAbsCut cSup hcSup m f (1 / ((n : ℝ) + 1)))
      (intrinsicSupportEvent cSup hcSup m f) := by
  let cuts (n : ℕ) := {x | 1 / ((n : ℝ) + 1) < |R f x|}
  have hcuts (n : ℕ) : MeasurableSet (cuts n) := measurableSet_lt measurable_const (R f).measurable.abs
  have hsupport : (⋃ n, cuts n) = {x | R f x ≠ 0} := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact abs_pos.mp ((by positivity : 0 < 1 / ((n : ℝ) + 1)).trans hn)
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr hx)
      exact mem_iUnion.mpr ⟨n, hn⟩
  rw [← (e).isLUB_image', ← range_comp]
  have heq : (e) ∘ (fun n : ℕ => intrinsicAbsCut cSup hcSup m f (1 / ((n : ℝ) + 1))) =
      fun n => MeasureAlgebra.ofSet μ (cuts n) (hcuts n) := by
    funext n
    exact booleanValue_rep cSup hcSup m f _ _
  rw [heq]
  unfold intrinsicSupportEvent
  rw [booleanValue_rep]
  have h := MeasureAlgebra.isLUB_ofSet_iUnion μ cuts hcuts
  convert h using 2
  exact hsupport.symm

variable (K : WeightedDefect.ExponentInterval) (p : IntrinsicRationalScalar C ⊥ ⊤)
  (hK : (booleanStoneUnaryBorelEvaluation cSup hcSup m p).value
    (Icc K.lower K.upper) measurableSet_Icc = ⊤)

local notation "X" => BooleanStoneNakanoSpace cSup hcSup m p
local notation "P" => booleanStoneExponent cSup hcSup m K p
local notation "E" => booleanStoneNakanoSpaceEquiv cSup hcSup m K p hK
local notation "L" => booleanStoneNakanoLinearIsometryEquiv cSup hcSup m K p hK
local notation "lattice" => booleanStoneNakanoLattice cSup hcSup m K p hK

include hK

private theorem intrinsicSupport_rep (f : X) :
    e (intrinsicSupportEvent cSup hcSup m f.1) = supportEvent (E f) :=
  intrinsicSupportEvent_rep cSup hcSup m f.1

/-- The exact two-endpoint bound on the mass of every positive cut. -/
theorem intrinsicAbsCut_mass_le (f : X) {ε : ℝ} (hε : 0 < ε) :
    m.mass (intrinsicAbsCut cSup hcSup m f.1 ε) ≤
      booleanStoneNakanoModular cSup hcSup m f.1 p /
        min (ENNReal.ofReal ε ^ K.lower) (ENNReal.ofReal ε ^ K.upper) ∧
    booleanStoneNakanoModular cSup hcSup m f.1 p /
        min (ENNReal.ofReal ε ^ K.lower) (ENNReal.ofReal ε ^ K.upper) < ∞ := by
  unfold intrinsicAbsCut
  rw [← booleanStoneEventOrderIso_mass cSup hcSup m, booleanValue_rep, MeasureAlgebra.mass_ofSet,
    booleanStoneNakanoModular_eq_native cSup hcSup m K p hK]
  have hp : ∀ᵐ x ∂μ, P x ∈ Icc K.lower K.upper :=
    Eventually.of_forall fun x => ⟨(P).lower_le x, (P).le_upper x⟩
  exact ⟨measure_strictCut_le_modular_div K hp (E f) hε,
    ENNReal.div_lt_top (E f).property.ne (modular_cut_denominator_pos K hε).ne'⟩

/-- Multiplication by an original Boolean indicator on the finite-modular space. -/
def intrinsicIndicatorPart (a : C) (f : X) : X :=
  (E).symm (restrictToEvent (e a) (E f))

theorem intrinsicIndicatorPart_val (a : C) (f : X) :
    (intrinsicIndicatorPart cSup hcSup m K p hK a f).1 =
      intrinsicScalarMul μ e (booleanStoneEventOrderIso_bot cSup hcSup m)
        (booleanStoneEventOrderIso_top cSup hcSup m)
        (intrinsicScalarIndicator μ e (booleanStoneEventOrderIso_bot cSup hcSup m)
          (booleanStoneEventOrderIso_top cSup hcSup m) a) f.1 := by
  apply (R).injective
  have h := intrinsicScalarIndicator_mul_rep μ e (booleanStoneEventOrderIso_bot cSup hcSup m)
    (booleanStoneEventOrderIso_top cSup hcSup m) a f.1
  change R _ = _ at h
  rw [h]
  change (E (intrinsicIndicatorPart cSup hcSup m K p hK a f)).1 = _
  rw [intrinsicIndicatorPart, (E).apply_symm_apply]
  rfl

omit K p hK in
private theorem booleanStoneEventOrderIso_compl_ofSet (a : C) :
    e aᶜ = MeasureAlgebra.ofSet μ (booleanStoneEvent a)ᶜ
      (measurableSet_booleanStoneEvent a).compl := by
  change MeasureAlgebra.ofSet μ (booleanStoneEvent aᶜ) (measurableSet_booleanStoneEvent aᶜ) = _
  congr 1
  exact booleanStoneEvent_compl a

/-- Splitting a vector by an original Boolean event and its complement
splits its modular into the sum of the two modulars. -/
theorem intrinsicIndicatorPart_modular_split (a : C) (f : X) :
    booleanStoneNakanoModular cSup hcSup m f.1 p =
      booleanStoneNakanoModular cSup hcSup m
        (intrinsicIndicatorPart cSup hcSup m K p hK a f).1 p +
      booleanStoneNakanoModular cSup hcSup m
        (intrinsicIndicatorPart cSup hcSup m K p hK aᶜ f).1 p := by
  simp only [booleanStoneNakanoModular_eq_native cSup hcSup m K p hK]
  change (P).modular μ (E f).1 =
    (P).modular μ (E (intrinsicIndicatorPart cSup hcSup m K p hK a f)).1 +
    (P).modular μ (E (intrinsicIndicatorPart cSup hcSup m K p hK aᶜ f)).1
  simp only [intrinsicIndicatorPart, Equiv.apply_symm_apply,
    booleanStoneEventOrderIso_compl_ofSet cSup hcSup m]
  exact restrictToEvent_modular_split (booleanStoneEvent a) (measurableSet_booleanStoneEvent a) (E f)

/-- Truncating at the original cuts with levels `1/(n+1)` converges in the Luxemburg norm. -/
theorem intrinsicAbsCut_truncations_tendsto (f : X) :
    letI : NormedAddCommGroup X := (E).normedAddCommGroup
    Tendsto (fun n : ℕ => intrinsicIndicatorPart cSup hcSup m K p hK
      (intrinsicAbsCut cSup hcSup m f.1 (1 / ((n : ℝ) + 1))) f) atTop (𝓝 f) := by
  letI : NormedAddCommGroup X := (E).normedAddCommGroup
  letI : NormedSpace ℝ X := (E).normedSpace ℝ
  have h := (L).symm.continuous.tendsto (L f)
  rw [(L).symm_apply_apply] at h
  refine (h.comp (strictCut_restrictions_tendsto (E f))).congr' (Eventually.of_forall fun n => ?_)
  change (E).symm _ = (E).symm _
  congr 1
  unfold intrinsicAbsCut
  rw [booleanValue_rep, restrictToEvent_ofSet]
  rfl

private theorem intrinsicSimple_of_representedSimple (f : X)
    (hf : IsFiniteMeasureSimple (E f)) :
    IsIntrinsicFiniteMeasureSimple cSup hcSup m f.1 := by
  obtain ⟨s, D, hD, hfD, hoff, heq⟩ := hf
  refine ⟨⟨s.range, ?_⟩, ?_⟩
  · apply (e).injective
    rw [booleanValue_rep, booleanStoneEventOrderIso_top]
    apply (MeasureAlgebra.ofSet_eq_iff μ _ MeasurableSet.univ).mpr
    filter_upwards [heq] with x hx
    have hmem : R f.1 x ∈ s.range := by
      change (E f).1 x ∈ s.range
      rw [hx]
      exact s.mem_range_self x
    exact propext ⟨fun _ => mem_univ x, fun _ => hmem⟩
  · rw [← booleanStoneEventOrderIso_mass cSup hcSup m, intrinsicSupport_rep cSup hcSup m K p hK f,
      supportEvent, MeasureAlgebra.mass_ofSet]
    apply lt_of_le_of_lt (measure_mono_ae ?_) hfD
    filter_upwards [heq] with x hx hne
    by_contra h
    exact hne (hx.trans (hoff x h))

/-- Proposition 1.9 on the intrinsic finite-modular scalars of any
Boolean sigma measure algebra, in their Luxemburg norm. -/
theorem dense_intrinsicFiniteMeasureSimple :
    letI : NormedAddCommGroup X := (E).normedAddCommGroup
    Dense {f : X | IsIntrinsicFiniteMeasureSimple cSup hcSup m f.1} := by
  letI : NormedAddCommGroup X := (E).normedAddCommGroup
  letI : NormedSpace ℝ X := (E).normedSpace ℝ
  have hd := (dense_finiteMeasureSimple P μ).preimage (L).toHomeomorph.isOpenMap
  exact hd.mono (fun f hf => intrinsicSimple_of_representedSimple cSup hcSup m K p hK f hf)

private def representedOrderIso : letI : Lattice X := lattice; X ≃o (P).Space μ := by
  letI : Lattice X := lattice
  letI : NormedAddCommGroup X := (E).normedAddCommGroup
  letI : NormedSpace ℝ X := (E).normedSpace ℝ
  refine { toEquiv := E, map_rel_iff' := fun {f g} => ?_ }
  change L f ≤ L g ↔ f ≤ g
  have hsup := booleanStoneNakanoLinearIsometryEquiv_map_sup cSup hcSup m K p hK f g
  constructor
  · intro h
    exact sup_eq_right.mp ((L).injective (hsup.trans (sup_eq_right.mpr h)))
  · intro h
    exact sup_eq_right.mp (hsup.symm.trans (congrArg (L) (sup_eq_right.mpr h)))

local notation "O" => representedOrderIso cSup hcSup m K p hK

private theorem disjointComplement_image (S : Set X) :
    letI : Lattice X := lattice
    letI : NormedAddCommGroup X := (E).normedAddCommGroup
    O '' latticeDisjointComplement S = latticeDisjointComplement (O '' S) := by
  letI : Lattice X := lattice
  letI : NormedAddCommGroup X := (E).normedAddCommGroup
  letI : NormedSpace ℝ X := (E).normedSpace ℝ
  have habs (f : X) : O |f| = |O f| := by
    rw [abs, (O).map_sup]
    change L f ⊔ L (-f) = |L f|
    rw [map_neg, abs]
  have hdisj (f g : X) : LatticeDisjoint (O f) (O g) ↔ LatticeDisjoint f g := by
    unfold LatticeDisjoint
    rw [← habs f, ← habs g, ← (O).map_inf]
    change L _ = 0 ↔ _
    rw [← (L).map_zero, (L).injective.eq_iff]
  ext y
  obtain ⟨f, rfl⟩ := (O).surjective y
  constructor
  · rintro ⟨g, hg, hgf⟩
    have := (O).injective hgf
    subst g
    rintro _ ⟨g, hgS, rfl⟩
    exact (hdisj f g).mpr (hg hgS)
  · intro hf
    exact ⟨f, fun g hg => (hdisj f g).mp (hf (mem_image_of_mem _ hg)), rfl⟩

/-- The support identities and indicator decomposition require only the given support join. -/
theorem intrinsicSupportBand_projection (S : Set X) (a : C)
    (hjoin : IsLUB ((fun f : X => intrinsicSupportEvent cSup hcSup m f.1) '' S) a) :
    letI : Lattice X := lattice
    letI : NormedAddCommGroup X := (E).normedAddCommGroup
    let supportedOn := fun b : C => {f : X | intrinsicSupportEvent cSup hcSup m f.1 ≤ b}
    latticeDisjointComplement S = supportedOn aᶜ ∧
      latticeDisjointComplement (latticeDisjointComplement S) = supportedOn a ∧
      ∀ f : X, intrinsicIndicatorPart cSup hcSup m K p hK a f +
        intrinsicIndicatorPart cSup hcSup m K p hK aᶜ f = f := by
  letI : Lattice X := lattice
  letI : NormedAddCommGroup X := (E).normedAddCommGroup
  letI : NormedSpace ℝ X := (E).normedSpace ℝ
  let D := booleanStoneEvent a
  have hD := measurableSet_booleanStoneEvent a
  have hcompl : e aᶜ = MeasureAlgebra.ofSet μ Dᶜ hD.compl :=
    booleanStoneEventOrderIso_compl_ofSet cSup hcSup m a
  have hS : IsLUB (supportEvent '' (O '' S)) (MeasureAlgebra.ofSet μ D hD) := by
    change IsLUB (supportEvent '' (O '' S)) (e a)
    rw [image_image, show (fun f : X => supportEvent (O f)) = e ∘
      (fun f : X => intrinsicSupportEvent cSup hcSup m f.1) from
        funext fun f => (intrinsicSupport_rep cSup hcSup m K p hK f).symm]
    simpa only [image_image, Function.comp_def] using (e).isLUB_image'.mpr hjoin
  have hpre (b : C) :
      O ⁻¹' vectorsSupportedOn P (e b) = {f : X | intrinsicSupportEvent cSup hcSup m f.1 ≤ b} := by
    ext f
    change supportEvent (E f) ≤ e b ↔ intrinsicSupportEvent cSup hcSup m f.1 ≤ b
    rw [← intrinsicSupport_rep cSup hcSup m K p hK f, (e).le_iff_le]
  have h₁ := disjointComplement_eq_of_support_isLUB (O '' S) hD hS
  have h₂ := doubleDisjointComplement_eq_of_support_isLUB (O '' S) hD hS
  rw [← hcompl, ← disjointComplement_image cSup hcSup m K p hK S] at h₁
  rw [← disjointComplement_image cSup hcSup m K p hK S,
    ← disjointComplement_image cSup hcSup m K p hK] at h₂
  change O '' _ = vectorsSupportedOn P (e a) at h₂
  refine ⟨?_, ?_, fun f => ?_⟩
  · change latticeDisjointComplement S = {f : X | intrinsicSupportEvent cSup hcSup m f.1 ≤ aᶜ}
    rw [← hpre aᶜ, ← h₁, (O).injective.preimage_image]
  · change latticeDisjointComplement (latticeDisjointComplement S) =
      {f : X | intrinsicSupportEvent cSup hcSup m f.1 ≤ a}
    rw [← hpre a, ← h₂, (O).injective.preimage_image]
  · apply (L).injective
    rw [map_add]
    change E (intrinsicIndicatorPart cSup hcSup m K p hK a f) +
      E (intrinsicIndicatorPart cSup hcSup m K p hK aᶜ f) = E f
    simp only [intrinsicIndicatorPart, Equiv.apply_symm_apply]
    rw [hcompl, restrictToEvent_ofSet]
    change restrictToEvent (MeasureAlgebra.ofSet μ D hD) (E f) + _ = _
    rw [restrictToEvent_ofSet]
    exact Exponent.Space.indicatorPart_add_compl P (E f) D hD

omit K p hK in
private theorem representativeSemifinite
    (hsemi : ∀ a : C, a ≠ ⊥ → ∃ b : C, b ≤ a ∧ b ≠ ⊥ ∧ m.mass b < ∞) :
    SemifiniteEvents μ := by
  intro D hD hp
  let a := (e).symm (MeasureAlgebra.ofSet μ D hD)
  have ha : m.mass a = μ D := by
    rw [← booleanStoneEventOrderIso_mass cSup hcSup m, (e).apply_symm_apply, MeasureAlgebra.mass_ofSet]
  obtain ⟨b, hba, hb, hbfin⟩ := hsemi a (fun h => hp.ne' (ha.symm.trans ((m.mass_eq_zero_iff a).mpr h)))
  let B := MeasureAlgebra.representative μ (e b)
  have hBd : B.1 ≤ᵐ[μ] D := by
    apply (MeasureAlgebra.ofSet_le_iff μ B.2 hD).mp
    rw [MeasureAlgebra.ofSet_representative, ← (e).apply_symm_apply (MeasureAlgebra.ofSet μ D hD)]
    exact (e).monotone hba
  have hMass : μ B.1 = m.mass b := booleanStoneEventOrderIso_mass cSup hcSup m b
  have hEq : (B.1 ∩ D : Set _) =ᵐ[μ] B.1 := by
    have hle : (B.1 ∩ D : Set _) ≤ᵐ[μ] B.1 := Eventually.of_forall inter_subset_left
    exact hle.antisymm (hBd.mono (fun _ h hx => ⟨hx, h hx⟩))
  refine ⟨B.1 ∩ D, inter_subset_right, B.2.inter hD, ?_, ?_⟩
  · rw [measure_congr hEq, hMass]
    exact bot_lt_iff_ne_bot.mpr (mt (m.mass_eq_zero_iff b).mp hb)
  · rw [measure_congr hEq, hMass]
    exact hbfin

/-- Proposition 1.10 on an abstract localizable measure algebra. The
image of an original event is the band of intrinsic scalars supported there. -/
def intrinsicEventBandOrderIso
    (hsemi : ∀ a : C, a ≠ ⊥ → ∃ b : C, b ≤ a ∧ b ≠ ⊥ ∧ m.mass b < ∞)
    (hcomplete : ∀ A : Set C, ∃ a, IsLUB A a) :
    letI : NormedAddCommGroup X := (E).normedAddCommGroup
    letI : NormedSpace ℝ X := (E).normedSpace ℝ
    letI : Lattice X := booleanStoneNakanoLattice cSup hcSup m K p hK
    C ≃o {B : Set X // IsOrderClosedIdeal B} := by
  letI : NormedAddCommGroup X := (E).normedAddCommGroup
  letI : NormedSpace ℝ X := (E).normedSpace ℝ
  letI : Lattice X := booleanStoneNakanoLattice cSup hcSup m K p hK
  have hc : ∀ A : Set (MeasureAlgebra μ), ∃ a, IsLUB A a := by
    intro A
    obtain ⟨a, ha⟩ := hcomplete (e ⁻¹' A)
    exact ⟨e a, (e).isLUB_preimage.mp ha⟩
  exact ((e).trans (eventBandOrderIso P (representativeSemifinite cSup hcSup m hsemi) hc)).trans
    (orderClosedIdealOrderIso (L).toLinearEquiv O (fun _ => rfl))

theorem mem_intrinsicEventBandOrderIso
    (hsemi : ∀ a : C, a ≠ ⊥ → ∃ b : C, b ≤ a ∧ b ≠ ⊥ ∧ m.mass b < ∞)
    (hcomplete : ∀ A : Set C, ∃ a, IsLUB A a) (a : C) (f : X) :
    letI : NormedAddCommGroup X := (E).normedAddCommGroup
    letI : NormedSpace ℝ X := (E).normedSpace ℝ
    letI : Lattice X := booleanStoneNakanoLattice cSup hcSup m K p hK
    f ∈ ((intrinsicEventBandOrderIso cSup hcSup m K p hK hsemi hcomplete a).1 : Set X) ↔
      intrinsicSupportEvent cSup hcSup m f.1 ≤ a := by
  change supportEvent (E f) ≤ e a ↔ _
  rw [← intrinsicSupport_rep cSup hcSup m K p hK f, (e).le_iff_le]

end

namespace BooleanNakanoData

noncomputable section

variable {K : CompactNakanoRange} (B : BooleanNakanoData K)

local notation "L" => B.linearIsometryEquiv
local notation "O" => B.orderIso
local notation "e" => B.eventIso

/-- The support event of a vector in its original Boolean algebra. -/
abbrev vectorSupport (f : B.Space) : B.Events :=
  intrinsicSupportEvent B.countableSup B.isLUB_countableSup B.measure f.1

theorem booleanScalarEvaluation_eq_stone (f : B.Scalar) {s : Set ℝ} (hs : MeasurableSet s) :
    (booleanScalarEvaluation B.countableSup B.isLUB_countableSup f).value s hs =
      (booleanStoneUnaryBorelEvaluation B.countableSup B.isLUB_countableSup B.measure f).value s hs := by
  apply SigmaBooleanEvaluation.value_eq_of_ratUpperCuts _ _ _ hs
  intro q
  rw [booleanScalarEvaluation_cut]
  exact (intrinsicBorelEvaluation_coordinateCut B.stoneMeasure B.eventIso B.eventIso_bot B.eventIso_top
    B.countableSup B.isLUB_countableSup (fun _ : Fin 1 => f) 0 q).symm

theorem booleanScalarSupport_eq_vectorSupport (f : B.Space) :
    booleanScalarSupport B.countableSup B.isLUB_countableSup f.1 = B.vectorSupport f := by
  rw [booleanScalarSupport, B.booleanScalarEvaluation_eq_stone]
  rfl

private theorem eventIso_vectorSupport (f : B.Space) :
    e (B.vectorSupport f) = supportEvent (L f) :=
  intrinsicSupportEvent_rep B.countableSup B.isLUB_countableSup B.measure f.1

theorem orderIso_abs (f : B.Space) : O |f| = |O f| := by
  rw [abs, (O).map_sup]
  change L f ⊔ L (-f) = |L f|
  rw [map_neg, abs]

/-- Multiplication by an original Boolean indicator, as a continuous linear map. -/
def eventProjection (a : B.Events) : B.Space →L[ℝ] B.Space :=
  (L).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((eventBandProjection (e a)).comp (L).toLinearIsometry.toContinuousLinearMap)

private theorem map_eventProjection (a : B.Events) (f : B.Space) :
    L (B.eventProjection a f) = restrictToEvent (e a) (L f) :=
  (L).apply_symm_apply _

/-- The projections onto an original event and its complement sum to the identity. -/
theorem eventProjection_add_compl (a : B.Events) (f : B.Space) :
    B.eventProjection a f + B.eventProjection aᶜ f = f := by
  apply (L).injective
  simp only [map_add, B.map_eventProjection]
  rw [booleanStoneEventOrderIso_compl_ofSet]
  change restrictToEvent (MeasureAlgebra.ofSet B.stoneMeasure (booleanStoneEvent a)
      (measurableSet_booleanStoneEvent a)) (L f) +
    restrictToEvent (MeasureAlgebra.ofSet B.stoneMeasure (booleanStoneEvent a)ᶜ
      (measurableSet_booleanStoneEvent a).compl) (L f) = L f
  simpa only [restrictToEvent_ofSet] using
    Exponent.Space.indicatorPart_add_compl B.representedExponent (L f) _ (measurableSet_booleanStoneEvent a)

theorem eventProjection_val (a : B.Events) (f : B.Space) :
    (B.eventProjection a f).1 =
      intrinsicScalarMul B.stoneMeasure e B.eventIso_bot B.eventIso_top
        (intrinsicScalarIndicator B.stoneMeasure e B.eventIso_bot B.eventIso_top a) f.1 := by
  apply B.scalarIso.injective
  have h := intrinsicScalarIndicator_mul_rep B.stoneMeasure e B.eventIso_bot B.eventIso_top a f.1
  change B.scalarIso _ = _ at h
  rw [h]
  change (L (B.eventProjection a f)).1 = _
  rw [B.map_eventProjection]
  rfl

theorem eventProjection_nonneg (a : B.Events) {f : B.Space} (hf : 0 ≤ f) :
    0 ≤ B.eventProjection a f := by
  have h := (O).monotone hf
  change L 0 ≤ L f at h
  rw [map_zero] at h
  apply (O).le_iff_le.mp
  change L 0 ≤ L (B.eventProjection a f)
  rw [map_zero, B.map_eventProjection]
  exact restrictToEvent_nonneg (e a) h

theorem abs_eventProjection_le (a : B.Events) (f : B.Space) :
    |B.eventProjection a f| ≤ |f| := by
  apply (O).le_iff_le.mp
  rw [B.orderIso_abs, B.orderIso_abs]
  change |L (B.eventProjection a f)| ≤ |L f|
  rw [B.map_eventProjection]
  exact abs_restrictToEvent_le (e a) (L f)

theorem norm_eventProjection_apply_le (a : B.Events) (f : B.Space) :
    ‖B.eventProjection a f‖ ≤ ‖f‖ :=
  norm_le_norm_of_abs_le_abs (B.abs_eventProjection_le a f)

theorem norm_eventProjection_le_one (a : B.Events) : ‖B.eventProjection a‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    simpa only [one_mul] using B.norm_eventProjection_apply_le a f

theorem eventProjection_support_le (a : B.Events) (f : B.Space) :
    B.vectorSupport (B.eventProjection a f) ≤ a := by
  rw [← (e).le_iff_le, B.eventIso_vectorSupport, B.map_eventProjection]
  exact restrictToEvent_mem (e a) (L f)

theorem eventProjection_eq_self (a : B.Events) {f : B.Space} (hf : B.vectorSupport f ≤ a) :
    B.eventProjection a f = f := by
  apply (L).injective
  rw [B.map_eventProjection]
  apply restrictToEvent_eq_self
  change supportEvent (L f) ≤ e a
  rw [← B.eventIso_vectorSupport]
  exact (e).monotone hf

/-- Compatibility of the event projection with the direct Boolean support. -/
theorem eventProjection_eq_self_iff_booleanScalarSupport (a : B.Events) (f : B.Space) :
    B.eventProjection a f = f ↔ booleanScalarSupport B.countableSup B.isLUB_countableSup f.1 ≤ a := by
  rw [B.booleanScalarSupport_eq_vectorSupport]
  refine ⟨fun h => ?_, B.eventProjection_eq_self a⟩
  rw [← h]
  exact B.eventProjection_support_le a f

@[simp] theorem eventProjection_idempotent (a : B.Events) (f : B.Space) :
    B.eventProjection a (B.eventProjection a f) = B.eventProjection a f :=
  B.eventProjection_eq_self a (B.eventProjection_support_le a f)

/-- The event projection has range exactly the vectors supported on the event. -/
theorem eventProjection_range (a : B.Events) :
    range (B.eventProjection a) = {f | B.vectorSupport f ≤ a} := by
  ext f
  exact ⟨by rintro ⟨g, rfl⟩; exact B.eventProjection_support_le a g,
    fun hf => ⟨f, B.eventProjection_eq_self a hf⟩⟩

/-- Two vectors are lattice-disjoint exactly when their original support events have zero meet. -/
theorem latticeDisjoint_iff_support_inf_eq_bot (f g : B.Space) :
    LatticeDisjoint f g ↔ B.vectorSupport f ⊓ B.vectorSupport g = ⊥ := by
  have hdisj : LatticeDisjoint (O f) (O g) ↔ LatticeDisjoint f g := by
    unfold LatticeDisjoint
    rw [← B.orderIso_abs, ← B.orderIso_abs, ← (O).map_inf]
    change L _ = 0 ↔ _
    rw [← (L).map_zero, (L).injective.eq_iff]
  have hg : booleanStoneEvent (B.vectorSupport g) =ᵐ[B.stoneMeasure]
      {x | (L g).1 x ≠ 0} :=
    (MeasureAlgebra.ofSet_eq_iff B.stoneMeasure (measurableSet_booleanStoneEvent _)
      ((measurableSet_eq_fun (L g).1.measurable measurable_const).compl)).mp
      (B.eventIso_vectorSupport g)
  rw [← hdisj, latticeDisjoint_iff_ae_eq_zero_or, ← disjoint_iff,
    ← le_compl_iff_disjoint_right, ← (e).le_iff_le,
    booleanStoneEventOrderIso_compl_ofSet B.countableSup B.isLUB_countableSup B.measure,
    B.eventIso_vectorSupport, supportEvent, MeasureAlgebra.ofSet_le_iff]
  apply eventually_congr
  filter_upwards [hg] with x hx
  change (L f).1 x = 0 ∨ (L g).1 x = 0 ↔ (L f).1 x ≠ 0 →
    x ∉ booleanStoneEvent (B.vectorSupport g)
  rw [show (x ∈ booleanStoneEvent (B.vectorSupport g)) = ((L g).1 x ≠ 0) from hx]
  tauto

/-- Vectors supported on an original Boolean event form an order-closed ideal. -/
theorem isOrderClosedIdeal_supportedOn (a : B.Events) :
    IsOrderClosedIdeal {f : B.Space | B.vectorSupport f ≤ a} := by
  have h := (vectorsSupportedOn_isOrderClosedIdeal B.representedExponent (e a)).preimage
    (L).toLinearEquiv O (fun _ => rfl)
  convert h using 1
  ext f
  change B.vectorSupport f ≤ a ↔ supportEvent (L f) ≤ e a
  rw [← B.eventIso_vectorSupport, (e).le_iff_le]

/-- The disjoint complement is the intersection of the bands supported on
the complement of each individual support. -/
theorem isOrderClosedIdeal_disjointComplement (S : Set B.Space) :
    IsOrderClosedIdeal (latticeDisjointComplement S) := by
  let I (g : S) := {f : B.Space | B.vectorSupport f ≤ (B.vectorSupport g.1)ᶜ}
  have h : latticeDisjointComplement S = ⋂ g : S, I g := by
    ext f
    rw [mem_iInter, mem_latticeDisjointComplement_iff]
    simp only [I, mem_setOf_eq, le_compl_iff_disjoint_right, disjoint_iff,
      ← B.latticeDisjoint_iff_support_inf_eq_bot, Subtype.forall]
  rw [h]
  exact IsOrderClosedIdeal.iInter fun g => B.isOrderClosedIdeal_supportedOn (B.vectorSupport g.1)ᶜ

/-- The band generated by any set is its double disjoint complement. This uses
suprema of bounded sets of vectors in the Nakano lattice. -/
theorem isLeast_doubleDisjointComplement (S : Set B.Space) :
    IsLeast {I : Set B.Space | S ⊆ I ∧ IsOrderClosedIdeal I}
      (latticeDisjointComplement (latticeDisjointComplement S)) := by
  refine ⟨⟨subset_latticeDisjointComplement_latticeDisjointComplement S,
    B.isOrderClosedIdeal_disjointComplement _⟩, ?_⟩
  intro I hI
  letI := nativeConditionallyCompleteLattice B.representedExponent B.stoneMeasure
  letI : SupSet B.Space := ⟨fun T => (O).symm (sSup (O '' T))⟩
  letI : ConditionallyCompleteLattice B.Space :=
    conditionallyCompleteLatticeOfLatticeOfsSup _ fun T hb hne =>
      (O).isLUB_image'.mp (by
        change IsLUB (O '' T) (O ((O).symm (sSup (O '' T))))
        rw [(O).apply_symm_apply]
        exact isLUB_csSup (hne.image O) ((O).monotone.map_bddAbove hb))
  have hband : IsLatticeBand I := hI.2.isLatticeBand
  exact (latticeDisjointComplement_antitone (latticeDisjointComplement_antitone hI.1)).trans_eq hband

end

end BooleanNakanoData

end NakanoLattices
