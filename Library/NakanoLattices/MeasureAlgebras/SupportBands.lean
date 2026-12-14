import ConditionalKernelsNondividing.FiniteEventIndicators
import ConditionalKernelsNondividing.FiniteMeasureAlgebra
import ConditionalKernelsNondividing.CoveringAnchor
import ConditionalKernelsNondividing.NativeOrderCompleteness
import ConditionalKernelsNondividing.NativeEventExhaustion

/-! Support bands over measure algebras (Proposition 1.10). -/

namespace NakanoLattices

open ConditionalKernelsNondividing Filter GurarijBanachLattice MeasureTheory Nakano.Analysis Set
open scoped ENNReal

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : Exponent Ω}

private theorem measurableSet_vectorSupport (f : p.Space μ) :
    MeasurableSet {x | f.1 x ≠ 0} :=
  (measurableSet_eq_fun f.1.measurable measurable_const).compl

/-- The measurable support modulo null sets. -/
def supportEvent (f : p.Space μ) : MeasureAlgebra μ :=
  MeasureAlgebra.ofSet μ {x | f.1 x ≠ 0} (measurableSet_vectorSupport f)

/-- Multiplication by the indicator of a measurable event. -/
def restrictToEvent (e : MeasureAlgebra μ) (f : p.Space μ) : p.Space μ :=
  Exponent.Space.indicatorPart p f (MeasureAlgebra.representative μ e).1
    (MeasureAlgebra.representative μ e).2

/-- The vectors with support below the event. -/
def vectorsSupportedOn (p : Exponent Ω) (e : MeasureAlgebra μ) : Set (p.Space μ) :=
  {f | supportEvent f ≤ e}

private theorem support_le_ofSet_iff (f : p.Space μ) {E : Set Ω} (hE : MeasurableSet E) :
    supportEvent f ≤ MeasureAlgebra.ofSet μ E hE ↔
      ∀ᵐ x ∂μ, f.1 x ≠ 0 → x ∈ E :=
  MeasureAlgebra.ofSet_le_iff μ _ hE

private theorem support_le_compl_iff (f : p.Space μ) {E : Set Ω} (hE : MeasurableSet E) :
    supportEvent f ≤ MeasureAlgebra.ofSet μ Eᶜ hE.compl ↔
      ∀ᵐ x ∂μ, x ∈ E → f.1 x = 0 := by
  rw [support_le_ofSet_iff]
  exact ⟨fun h => h.mono fun _ hx he => not_not.mp (fun hn => hx hn he),
    fun h => h.mono fun _ hx hn he => hn (hx he)⟩

private theorem support_le_iff (f : p.Space μ) {E : Set Ω} (hE : MeasurableSet E) :
    supportEvent f ≤ MeasureAlgebra.ofSet μ E hE ↔
      ∀ᵐ x ∂μ, x ∉ E → f.1 x = 0 := by
  simpa only [compl_compl, mem_compl_iff] using support_le_compl_iff f hE.compl

theorem restrictToEvent_ofSet (E : Set Ω) (hE : MeasurableSet E) (f : p.Space μ) :
    restrictToEvent (MeasureAlgebra.ofSet μ E hE) f =
      Exponent.Space.indicatorPart p f E hE := by
  let e := MeasureAlgebra.ofSet μ E hE
  let R := MeasureAlgebra.representative μ e
  have hEq : R.1 =ᵐ[μ] E := (MeasureAlgebra.ofSet_eq_iff μ R.2 hE).mp
    (MeasureAlgebra.ofSet_representative μ e)
  apply Subtype.ext
  apply AEEqFun.ext
  change (aeIndicator R.1 R.2 f.1 : Ω → ℝ) =ᵐ[μ] (aeIndicator E hE f.1 : Ω → ℝ)
  filter_upwards [aeIndicator_coeFn R.1 R.2 f.1, aeIndicator_coeFn E hE f.1, hEq]
    with x hx hy h
  rw [hx, hy]
  change (x ∈ R.1) = (x ∈ E) at h
  by_cases hm : x ∈ R.1
  · rw [indicator_of_mem hm, indicator_of_mem (h ▸ hm)]
  · rw [indicator_of_notMem hm, indicator_of_notMem (h ▸ hm)]

private theorem support_indicatorPart_le (E : Set Ω) (hE : MeasurableSet E)
    (f : p.Space μ) :
    supportEvent (Exponent.Space.indicatorPart p f E hE) ≤ MeasureAlgebra.ofSet μ E hE := by
  rw [support_le_ofSet_iff]
  filter_upwards [aeIndicator_coeFn E hE f.1] with x hx hn
  by_contra he
  exact hn (hx.trans (indicator_of_notMem he _))

private theorem indicatorPart_eq_self {E : Set Ω} (hE : MeasurableSet E) {f : p.Space μ}
    (hf : supportEvent f ≤ MeasureAlgebra.ofSet μ E hE) :
    Exponent.Space.indicatorPart p f E hE = f := by
  apply Subtype.ext
  apply AEEqFun.ext
  filter_upwards [aeIndicator_coeFn E hE f.1, (support_le_ofSet_iff f hE).mp hf]
    with x hx hfx
  by_cases h : x ∈ E
  · exact hx.trans (indicator_of_mem h _)
  · exact (hx.trans (indicator_of_notMem h _)).trans (of_not_not (mt hfx h)).symm

theorem restrictToEvent_mem (e : MeasureAlgebra μ) (f : p.Space μ) :
    restrictToEvent e f ∈ vectorsSupportedOn p e := by
  rw [← MeasureAlgebra.ofSet_representative μ e, restrictToEvent_ofSet]
  exact support_indicatorPart_le _ _ f

theorem restrictToEvent_eq_self {e : MeasureAlgebra μ} {f : p.Space μ}
    (h : f ∈ vectorsSupportedOn p e) : restrictToEvent e f = f := by
  rw [← MeasureAlgebra.ofSet_representative μ e] at h ⊢
  rw [restrictToEvent_ofSet]
  exact indicatorPart_eq_self _ h

theorem restrictToEvent_nonneg (e : MeasureAlgebra μ) {f : p.Space μ} (hf : 0 ≤ f) :
    0 ≤ restrictToEvent e f := Exponent.Space.indicatorPart_nonneg p (f := f) hf _ _

theorem abs_restrictToEvent_le (e : MeasureAlgebra μ) (f : p.Space μ) :
    |restrictToEvent e f| ≤ |f| := by
  let E := MeasureAlgebra.representative μ e
  change |aeIndicator E.1 E.2 f.1| ≤ |f.1|
  apply AEEqFun.coeFn_le.mp
  filter_upwards [aeIndicator_coeFn E.1 E.2 f.1, AEEqFun.coeFn_abs (aeIndicator E.1 E.2 f.1),
    AEEqFun.coeFn_abs f.1] with x h₁ h₂ h₃
  rw [h₂, h₁, h₃]
  by_cases hx : x ∈ E.1 <;> simp [hx]

theorem norm_restrictToEvent_le (e : MeasureAlgebra μ) (f : p.Space μ) :
    ‖restrictToEvent e f‖ ≤ ‖f‖ :=
  norm_le_norm_of_abs_le_abs (abs_restrictToEvent_le e f)

/-- The positive contractive linear projection given by the event's indicator. -/
def eventBandProjection (e : MeasureAlgebra μ) : p.Space μ →L[ℝ] p.Space μ := by
  let E := MeasureAlgebra.representative μ e
  have h (f : p.Space μ) :
      ((restrictToEvent e f).1 : Ω → ℝ) =ᵐ[μ] E.1.indicator f.1 :=
    aeIndicator_coeFn E.1 E.2 f.1
  let P : p.Space μ →ₗ[ℝ] p.Space μ :=
    { toFun := restrictToEvent e
      map_add' := fun f g => by
        apply Subtype.ext
        apply AEEqFun.ext
        filter_upwards [h (f + g), h f, h g, AEEqFun.coeFn_add f.1 g.1,
          AEEqFun.coeFn_add (restrictToEvent e f).1 (restrictToEvent e g).1]
          with x hfg hf hg hAdd hAdd'
        change (restrictToEvent e (f + g)).1 x =
          ((restrictToEvent e f).1 + (restrictToEvent e g).1) x
        by_cases hx : x ∈ E.1
        · simpa only [hfg, hf, hg, hAdd', indicator_of_mem hx, Pi.add_apply] using hAdd
        · simp only [hfg, hf, hg, hAdd', indicator_of_notMem hx, Pi.add_apply, add_zero]
      map_smul' := fun c f => by
        apply Subtype.ext
        apply AEEqFun.ext
        filter_upwards [h (c • f), h f, AEEqFun.coeFn_smul c f.1,
          AEEqFun.coeFn_smul c (restrictToEvent e f).1] with x hcf hf hSmul hSmul'
        change (restrictToEvent e (c • f)).1 x = (c • (restrictToEvent e f).1) x
        by_cases hx : x ∈ E.1
        · simpa only [hcf, hf, hSmul', indicator_of_mem hx, Pi.smul_apply] using hSmul
        · simp only [hcf, hf, hSmul', indicator_of_notMem hx, Pi.smul_apply, smul_zero] }
  exact P.mkContinuous 1 (fun f => by simpa only [one_mul] using norm_restrictToEvent_le e f)

theorem eventBandProjection_range (e : MeasureAlgebra μ) :
    range (eventBandProjection (p := p) e) = vectorsSupportedOn p e :=
  Subset.antisymm (by rintro _ ⟨f, rfl⟩; exact restrictToEvent_mem e f)
    (fun f hf => ⟨f, restrictToEvent_eq_self hf⟩)

theorem restrictToEvent_modular_split (E : Set Ω) (hE : MeasurableSet E) (f : p.Space μ) :
    p.modular μ f.1 =
      p.modular μ (restrictToEvent (MeasureAlgebra.ofSet μ E hE) f).1 +
      p.modular μ (restrictToEvent (MeasureAlgebra.ofSet μ Eᶜ hE.compl) f).1 := by
  simp only [restrictToEvent_ofSet, nativeIndicator_modular_splitting f E hE]

private theorem disjointComplement_supported_eq (E : Set Ω) (hE : MeasurableSet E) :
    latticeDisjointComplement (vectorsSupportedOn p (MeasureAlgebra.ofSet μ E hE)) =
      vectorsSupportedOn p (MeasureAlgebra.ofSet μ Eᶜ hE.compl) := by
  ext f
  change f ∈ latticeDisjointComplement _ ↔ supportEvent f ≤ MeasureAlgebra.ofSet μ Eᶜ hE.compl
  rw [support_le_compl_iff f hE]
  constructor
  · intro hf
    let g := Exponent.Space.indicatorPart p f E hE
    have hd := (latticeDisjoint_iff_ae_eq_zero_or.mp
      (hf (show g ∈ vectorsSupportedOn p _ from support_indicatorPart_le E hE f)))
    filter_upwards [hd, aeIndicator_coeFn E hE f.1] with x hdx hx he
    exact hdx.elim id (fun hg => (indicator_of_mem he (f.1 : Ω → ℝ)).symm.trans (hx.symm.trans hg))
  · intro hf g hg
    apply latticeDisjoint_iff_ae_eq_zero_or.mpr
    have hgs := (support_le_ofSet_iff g hE).mp hg
    filter_upwards [hf, hgs] with x hx hgx
    by_cases h : g.1 x = 0
    · exact Or.inr h
    · exact Or.inl (hx (hgx h))

/-- The first support identity needs only the specified join of supports. -/
theorem disjointComplement_eq_of_support_isLUB (S : Set (p.Space μ))
    {E : Set Ω} (hE : MeasurableSet E)
    (hjoin : IsLUB (supportEvent '' S) (MeasureAlgebra.ofSet μ E hE)) :
    latticeDisjointComplement S = vectorsSupportedOn p (MeasureAlgebra.ofSet μ Eᶜ hE.compl) := by
  ext f
  change f ∈ latticeDisjointComplement S ↔ supportEvent f ≤ MeasureAlgebra.ofSet μ Eᶜ hE.compl
  rw [support_le_compl_iff f hE]
  constructor
  · intro hf
    let Z := {x | f.1 x = 0}
    have hZ : MeasurableSet Z := measurableSet_eq_fun f.1.measurable measurable_const
    have hle := hjoin.2 (show MeasureAlgebra.ofSet μ Z hZ ∈ upperBounds (supportEvent '' S) from by
      rintro _ ⟨g, hg, rfl⟩
      apply (support_le_ofSet_iff g hZ).mpr
      exact (latticeDisjoint_iff_ae_eq_zero_or.mp (hf hg)).mono fun _ hd hn =>
        hd.resolve_right hn)
    exact (MeasureAlgebra.ofSet_le_iff μ hE hZ).mp hle
  · intro hf g hg
    apply latticeDisjoint_iff_ae_eq_zero_or.mpr
    have hgs := (support_le_ofSet_iff g hE).mp (hjoin.1 (mem_image_of_mem supportEvent hg))
    filter_upwards [hf, hgs] with x hx hgx
    by_cases h : g.1 x = 0
    · exact Or.inr h
    · exact Or.inl (hx (hgx h))

/-- The second support identity for the very same join. -/
theorem doubleDisjointComplement_eq_of_support_isLUB (S : Set (p.Space μ))
    {E : Set Ω} (hE : MeasurableSet E)
    (hjoin : IsLUB (supportEvent '' S) (MeasureAlgebra.ofSet μ E hE)) :
    latticeDisjointComplement (latticeDisjointComplement S) =
      vectorsSupportedOn p (MeasureAlgebra.ofSet μ E hE) := by
  rw [disjointComplement_eq_of_support_isLUB S hE hjoin,
    disjointComplement_supported_eq Eᶜ hE.compl]
  simp only [compl_compl]

/-- The two indicator restrictions are precisely the complementary band
components associated with the join. -/
theorem supportBand_projection (S : Set (p.Space μ)) {E : Set Ω}
    (hE : MeasurableSet E)
    (hjoin : IsLUB (supportEvent '' S) (MeasureAlgebra.ofSet μ E hE)) (f : p.Space μ) :
    let fE := restrictToEvent (MeasureAlgebra.ofSet μ E hE) f
    let fEc := restrictToEvent (MeasureAlgebra.ofSet μ Eᶜ hE.compl) f
    fE ∈ latticeDisjointComplement (latticeDisjointComplement S) ∧
      fEc ∈ latticeDisjointComplement S ∧ fE + fEc = f := by
  dsimp only
  rw [restrictToEvent_ofSet, restrictToEvent_ofSet,
    doubleDisjointComplement_eq_of_support_isLUB S hE hjoin,
    disjointComplement_eq_of_support_isLUB S hE hjoin]
  exact ⟨support_indicatorPart_le E hE f, support_indicatorPart_le Eᶜ hE.compl f,
    Exponent.Space.indicatorPart_add_compl p f E hE⟩

theorem vectorsSupportedOn_isLatticeBand (p : Exponent Ω) (e : MeasureAlgebra μ) :
    IsLatticeBand (vectorsSupportedOn p e) := by
  rw [← MeasureAlgebra.ofSet_representative μ e]
  unfold IsLatticeBand
  rw [disjointComplement_supported_eq, disjointComplement_supported_eq]
  simp only [compl_compl]

/-- The chapter's band predicate: a solid vector subspace closed under the
suprema of its nonempty subsets whenever those suprema exist. -/
structure IsOrderClosedIdeal {V : Type*} [AddCommGroup V] [Module ℝ V] [Lattice V]
    (B : Set V) : Prop where
  zero_mem : (0 : V) ∈ B
  add_mem : ∀ {f g}, f ∈ B → g ∈ B → f + g ∈ B
  smul_mem : ∀ (c : ℝ) {f}, f ∈ B → c • f ∈ B
  solid : ∀ {f g : V}, g ∈ B → |f| ≤ |g| → f ∈ B
  isLUB_mem : ∀ {S : Set V} {f}, S.Nonempty → S ⊆ B → IsLUB S f → f ∈ B

theorem vectorsSupportedOn_isOrderClosedIdeal (p : Exponent Ω) (e : MeasureAlgebra μ) :
    IsOrderClosedIdeal (vectorsSupportedOn p e) := by
  rw [← MeasureAlgebra.ofSet_representative μ e]
  let E := (MeasureAlgebra.representative μ e).1
  let hE := (MeasureAlgebra.representative μ e).2
  have hmem (f : p.Space μ) :
      f ∈ vectorsSupportedOn p (MeasureAlgebra.ofSet μ E hE) ↔ ∀ᵐ x ∂μ, x ∉ E → f.1 x = 0 :=
    support_le_iff f hE
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply (hmem 0).mpr
    exact (AEEqFun.coeFn_zero (α := Ω) (μ := μ) (β := ℝ)).mono fun _ h _ => h
  · intro f g hf hg
    apply (hmem (f + g)).mpr
    filter_upwards [(hmem f).mp hf, (hmem g).mp hg, AEEqFun.coeFn_add f.1 g.1]
      with x hfx hgx hadd hx
    change (f.1 + g.1) x = 0
    simp only [hadd, Pi.add_apply, hfx hx, hgx hx, add_zero]
  · intro c f hf
    apply (hmem (c • f)).mpr
    filter_upwards [(hmem f).mp hf, AEEqFun.coeFn_smul c f.1] with x hfx hsmul hx
    change (c • f.1) x = 0
    simp only [hsmul, Pi.smul_apply, hfx hx, smul_zero]
  · intro f g hg hfg
    apply (hmem f).mpr
    change |f.1| ≤ |g.1| at hfg
    filter_upwards [(hmem g).mp hg, AEEqFun.coeFn_le.mpr hfg,
      AEEqFun.coeFn_abs f.1, AEEqFun.coeFn_abs g.1] with x hgx hle hfabs hgabs hx
    exact abs_eq_zero.mp (le_antisymm (by simpa only [hfabs, hgabs, hgx hx, abs_zero]
      using hle) (abs_nonneg _))
  · intro S f hne hsub hlub
    let r := Exponent.Space.indicatorPart p f E hE
    have hr : (r.1 : Ω → ℝ) =ᵐ[μ] E.indicator f.1 := aeIndicator_coeFn E hE f.1
    have hfr : f ≤ r := hlub.2 (by
      intro g hg
      change g.1 ≤ r.1
      apply AEEqFun.coeFn_le.mp
      have hgf : g.1 ≤ f.1 := hlub.1 hg
      filter_upwards [(hmem g).mp (hsub hg), AEEqFun.coeFn_le.mpr hgf, hr]
        with x hgx hle hrx
      by_cases hx : x ∈ E
      · simpa only [hrx, indicator_of_mem hx] using hle
      · simp only [hrx, indicator_of_notMem hx, hgx hx, le_refl])
    obtain ⟨g, hg⟩ := hne
    have hgf : g.1 ≤ f.1 := hlub.1 hg
    apply (hmem f).mpr
    filter_upwards [(hmem g).mp (hsub hg), AEEqFun.coeFn_le.mpr hgf,
      AEEqFun.coeFn_le.mpr (show f.1 ≤ r.1 from hfr), hr] with x hgx hle hupper hrx hx
    exact le_antisymm (by simpa only [hrx, indicator_of_notMem hx] using hupper)
      (by simpa only [hgx hx] using hle)

/-- Closed ideals are bands. The supremum of the positive ideal vectors
below |f| leaves a remainder disjoint from the entire ideal. -/
theorem IsOrderClosedIdeal.isLatticeBand {V : Type*} [AddCommGroup V] [Module ℝ V]
    [ConditionallyCompleteLattice V] [IsOrderedAddMonoid V] {B : Set V} (hB : IsOrderClosedIdeal B) :
    IsLatticeBand B := by
  refine Subset.antisymm (fun f hf => ?_) (subset_latticeDisjointComplement_latticeDisjointComplement B)
  let S := {g ∈ B | 0 ≤ g ∧ g ≤ |f|}
  have hzero : 0 ∈ S := ⟨hB.zero_mem, le_rfl, abs_nonneg f⟩
  have hne : S.Nonempty := ⟨0, hzero⟩
  have hLUB := isLUB_csSup hne (show BddAbove S from ⟨|f|, fun _ hg => hg.2.2⟩)
  let u := sSup S
  have huB : u ∈ B := hB.isLUB_mem hne (fun _ h => h.1) hLUB
  have hu : u ≤ |f| := hLUB.2 (fun _ hg => hg.2.2)
  have hu0 : 0 ≤ u := hLUB.1 hzero
  let v := |f| - u
  have hv0 : 0 ≤ v := sub_nonneg.mpr hu
  have hvle : v ≤ |f| := sub_le_self _ hu0
  have hvdis : v ∈ latticeDisjointComplement B := by
    intro g hg
    let w := v ⊓ |g|
    have hw0 : 0 ≤ w := le_inf hv0 (abs_nonneg g)
    have hwB : w ∈ B := hB.solid hg (by rw [abs_of_nonneg hw0]; exact inf_le_right)
    have huw : u + w ∈ S := ⟨hB.add_mem huB hwB, add_nonneg hu0 hw0, by
      calc
        u + w ≤ u + v := add_le_add le_rfl inf_le_left
        _ = |f| := by change u + (|f| - u) = |f|; rw [add_comm u, sub_add_cancel]⟩
    have hw : w ≤ 0 := by
      have hle : u + w ≤ u := hLUB.1 huw
      exact (add_le_add_iff_left u).mp (hle.trans_eq (add_zero u).symm)
    exact show |v| ⊓ |g| = 0 by rw [abs_of_nonneg hv0]; exact le_antisymm hw hw0
  have hvzero : v = 0 := by
    have hd : LatticeDisjoint v v :=
      (hf hvdis).symm.of_abs_le_right (by rw [abs_of_nonneg hv0]; exact hvle)
    exact hd.eq_zero_of_self
  have heq : |f| = u := sub_eq_zero.mp hvzero
  exact hB.solid huB (by rw [← heq, abs_abs])

/-- Semifiniteness in terms of measurable positive finite-measure subevents. -/
def SemifiniteEvents (μ : Measure Ω) : Prop :=
  ∀ E : Set Ω, MeasurableSet E → 0 < μ E →
    ∃ D ⊆ E, MeasurableSet D ∧ 0 < μ D ∧ μ D < ∞

theorem vectorsSupportedOn_le_iff (hsemi : SemifiniteEvents μ) (e d : MeasureAlgebra μ) :
    vectorsSupportedOn p e ⊆ vectorsSupportedOn p d ↔ e ≤ d := by
  refine ⟨?_, fun h _ hf => le_trans hf h⟩
  intro h
  let E := MeasureAlgebra.representative μ e
  let D := MeasureAlgebra.representative μ d
  have hle : e ≤ d ↔ (E.1 ≤ᵐ[μ] D.1) := by
    rw [← MeasureAlgebra.ofSet_representative μ e, ← MeasureAlgebra.ofSet_representative μ d,
      MeasureAlgebra.ofSet_le_iff]
  by_contra hn
  have hpos : 0 < μ (E.1 \ D.1) :=
    bot_lt_iff_ne_bot.mpr fun hz => hn (hle.mpr (ae_le_set.mpr hz))
  obtain ⟨B, hB, hmB, hposB, hfinB⟩ := hsemi _ (E.2.diff D.2) hpos
  let b := finiteEventIndicator (p := p) B hmB hfinB
  have hbe : b ∈ vectorsSupportedOn p e := by
    rw [← MeasureAlgebra.ofSet_representative μ e]
    exact (support_le_ofSet_iff b E.2).mpr
      ((finiteEventIndicator_supported (p := p) B hmB hfinB).mono fun _ hx hb => (hB (hx hb)).1)
  have hbd := h hbe
  rw [← MeasureAlgebra.ofSet_representative μ d] at hbd
  have hbD := (support_le_ofSet_iff b D.2).mp hbd
  have hbzero : b = 0 := by
    apply Subtype.ext
    apply AEEqFun.ext
    filter_upwards [hbD, finiteEventIndicator_supported (p := p) B hmB hfinB,
      AEEqFun.coeFn_zero (α := Ω) (μ := μ) (β := ℝ)] with x hx hbx h0
    change b.1 x = (0 : Ω →ₘ[μ] ℝ) x
    rw [h0]
    by_contra hb
    exact (hB (hbx hb)).2 (hx hb)
  exact finiteEventIndicator_ne_zero (p := p) B hmB hfinB hposB hbzero

/-- For a localizable measure algebra, e ↦ X_e is an order isomorphism onto
all bands, with the native event quotient and the native Nakano lattice. -/
def eventBandOrderIso (p : Exponent Ω) (hsemi : SemifiniteEvents μ)
    (hcomplete : ∀ A : Set (MeasureAlgebra μ), ∃ e, IsLUB A e) :
    MeasureAlgebra μ ≃o {B : Set (p.Space μ) // IsOrderClosedIdeal B} := by
  let F := fun e => (⟨vectorsSupportedOn p e, vectorsSupportedOn_isOrderClosedIdeal p e⟩ :
    {B : Set (p.Space μ) // IsOrderClosedIdeal B})
  have horder (e d : MeasureAlgebra μ) : F e ≤ F d ↔ e ≤ d :=
    vectorsSupportedOn_le_iff hsemi e d
  have hsurj : Function.Surjective F := by
    intro B
    obtain ⟨e, he⟩ := hcomplete (supportEvent '' B.1)
    refine ⟨e, Subtype.ext ?_⟩
    rw [← MeasureAlgebra.ofSet_representative μ e] at he ⊢
    letI := nativeConditionallyCompleteLattice p μ
    exact (doubleDisjointComplement_eq_of_support_isLUB B.1 _ he).symm.trans B.2.isLatticeBand
  exact ⟨Equiv.ofBijective F ⟨fun _ _ h => le_antisymm ((horder _ _).mp h.le)
    ((horder _ _).mp h.ge), hsurj⟩, horder _ _⟩

end

end NakanoLattices
