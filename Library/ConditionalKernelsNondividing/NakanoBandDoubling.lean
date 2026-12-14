import Axioms2.GlobalNakano
import ConditionalKernelsNondividing.CoveringAnchor
import Nakano.Analysis.ModularIndicator

/-! Two copies that agree on a specified measurable band. -/

namespace ConditionalKernelsNondividing

open Filter GurarijBanachLattice MeasureTheory Nakano.Analysis Set
open Axioms2.SigmaMeasure
open scoped ENNReal

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}

/-- The sum of two copies of the ambient measure. -/
def doubledMeasure (μ : Measure Ω) : Measure (Σ _ : Bool, Ω) := measure (fun _ : Bool => μ)

instance (μ : Measure Ω) [IsFiniteMeasure μ] : IsFiniteMeasure (doubledMeasure μ) where
  measure_univ_lt_top := by
    rw [doubledMeasure, measure_apply _ MeasurableSet.univ, tsum_bool, preimage_univ, preimage_univ]
    exact ENNReal.add_lt_top.mpr ⟨measure_lt_top μ univ, measure_lt_top μ univ⟩

/-- The inverse images of the original localization pieces under the
second-coordinate map give a strict localization of the doubled measure. -/
def doubledStrictLocalization (D : Axioms2.StrictLocalization μ) :
    Axioms2.StrictLocalization (doubledMeasure μ) := by
  let t (i : D.Index) : Set (Σ _ : Bool, Ω) := {ω | ω.2 ∈ D.piece i}
  have ht (i : D.Index) : MeasurableSet (t i) :=
    Axioms2.SigmaMeasure.measurableSet_iff.mpr fun _ => D.measurableSet_piece i
  refine { Index := D.Index
           piece := t
           measurableSet_piece := ht
           measure_piece_lt_top := ?_
           pairwise := ?_
           iUnion_piece := ?_
           measurableSet_iff := ?_
           measure_eq_tsum := ?_ }
  · intro i
    rw [doubledMeasure, measure_apply _ (ht i), tsum_bool]
    exact ENNReal.add_lt_top.mpr ⟨D.measure_piece_lt_top i, D.measure_piece_lt_top i⟩
  · intro i j hij
    exact Set.disjoint_left.mpr fun ω hi hj => Set.disjoint_left.mp (D.pairwise hij)
      (show ω.2 ∈ D.piece i from hi) (show ω.2 ∈ D.piece j from hj)
  · apply eq_univ_of_forall
    intro ω
    have hω : ω.2 ∈ ⋃ i, D.piece i := D.iUnion_piece.symm ▸ mem_univ ω.2
    obtain ⟨i, hi⟩ := mem_iUnion.mp hω
    exact mem_iUnion.mpr ⟨i, hi⟩
  · intro s
    refine ⟨fun hs i => hs.inter (ht i), fun hs => Axioms2.SigmaMeasure.measurableSet_iff.mpr ?_⟩
    intro b
    exact D.measurableSet_iff.mpr fun i => (Axioms2.SigmaMeasure.measurableSet_iff.mp (hs i)) b
  · intro s hs
    have hs' (b : Bool) : MeasurableSet (Sigma.mk b ⁻¹' s) :=
      Axioms2.SigmaMeasure.measurableSet_iff.mp hs b
    rw [doubledMeasure, measure_apply _ hs, tsum_bool,
      D.measure_eq_tsum (hs' false), D.measure_eq_tsum (hs' true), ← ENNReal.tsum_add]
    congr 1
    funext i
    rw [measure_apply _ (hs.inter (ht i)), tsum_bool]
    rfl

/-- Both copies inherit the same exponent and the same declared bounds. -/
def doubledExponent (p : Exponent Ω) : Exponent (Σ _ : Bool, Ω) where
  lower := p.lower
  upper := p.upper
  one_le_lower := p.one_le_lower
  lower_le_upper := p.lower_le_upper
  toFun x := p x.2
  measurable_toFun := Axioms2.SigmaMeasure.measurable_iff.mpr fun _ => p.measurable_toFun
  lower_le x := p.lower_le x.2
  le_upper x := p.le_upper x.2

private def restrictedCoordinate (s : Set Ω) (hs : MeasurableSet s) :
    p.Space μ →ₗ[ℝ] (Ω →ₘ[μ] ℝ) where
  toFun f := aeIndicator s hs f.1
  map_add' f g := by
    apply AEEqFun.ext
    change (aeIndicator s hs (f.1 + g.1) : Ω → ℝ) =ᵐ[μ]
      (aeIndicator s hs f.1 + aeIndicator s hs g.1 : Ω →ₘ[μ] ℝ)
    filter_upwards [aeIndicator_coeFn s hs (f.1 + g.1), aeIndicator_coeFn s hs f.1,
      aeIndicator_coeFn s hs g.1, AEEqFun.coeFn_add f.1 g.1,
      AEEqFun.coeFn_add (aeIndicator s hs f.1) (aeIndicator s hs g.1)]
      with ω hl hf hg hin hout
    rw [hl, hout, Pi.add_apply, hf, hg]
    by_cases hmem : ω ∈ s
    · simp only [indicator_of_mem hmem, hin, Pi.add_apply]
    · simp only [indicator_of_notMem hmem, add_zero]
  map_smul' c f := by
    apply AEEqFun.ext
    change (aeIndicator s hs (c • f.1) : Ω → ℝ) =ᵐ[μ] (c • aeIndicator s hs f.1 : Ω →ₘ[μ] ℝ)
    filter_upwards [aeIndicator_coeFn s hs (c • f.1), aeIndicator_coeFn s hs f.1,
      AEEqFun.coeFn_smul c f.1, AEEqFun.coeFn_smul c (aeIndicator s hs f.1)]
      with ω hl hf hin hout
    rw [hl, hout, Pi.smul_apply, hf]
    by_cases hmem : ω ∈ s
    · simp only [indicator_of_mem hmem, hin, Pi.smul_apply]
    · simp only [indicator_of_notMem hmem, smul_zero]

private theorem restrictedCoordinate_abs (s : Set Ω) (hs : MeasurableSet s) (f : p.Space μ) :
    restrictedCoordinate s hs |f| = |restrictedCoordinate s hs f| := by
  apply AEEqFun.ext
  change (aeIndicator s hs |f.1| : Ω → ℝ) =ᵐ[μ] (|aeIndicator s hs f.1| : Ω →ₘ[μ] ℝ)
  filter_upwards [aeIndicator_coeFn s hs |f.1|, aeIndicator_coeFn s hs f.1,
    AEEqFun.coeFn_abs f.1, AEEqFun.coeFn_abs (aeIndicator s hs f.1)] with ω hl hf hin hout
  rw [hl, hout, hf]
  by_cases hmem : ω ∈ s
  · rw [indicator_of_mem hmem, indicator_of_mem hmem, hin]
  · simp only [indicator_of_notMem hmem, abs_zero]

private def splitCoordinates (s : Set Ω) (hs : MeasurableSet s) :
    Bool → p.Space μ →ₗ[ℝ] (Ω →ₘ[μ] ℝ)
  | false => restrictedCoordinate s hs
  | true => restrictedCoordinate sᶜ hs.compl

private theorem modular_glue_split (s : Set Ω) (hs : MeasurableSet s) (f : p.Space μ) :
    (doubledExponent p).modular (doubledMeasure μ)
        (glue (fun _ : Bool => μ) (fun i => splitCoordinates s hs i f)) = p.modular μ f.1 := by
  change (doubledExponent p).modular (measure (fun _ : Bool => μ))
      (glue (fun _ : Bool => μ) (fun i => splitCoordinates s hs i f)) = _
  rw [modular_glue (fun _ : Bool => μ) (p := doubledExponent p) (q := fun _ => p) (fun _ _ => rfl), tsum_bool]
  change p.modular μ (aeIndicator s hs f.1) + p.modular μ (aeIndicator sᶜ hs.compl f.1) = _
  rw [p.modular_indicatorPart s hs, p.modular_indicatorPart sᶜ hs.compl,
    measure_add_measure_compl hs, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rfl

/-- Place the part on `s` in the first fiber and its complement in the
second fiber. This gives a modular-preserving lattice-linear isometry. -/
def splitNakanoIsometry (s : Set Ω) (hs : MeasurableSet s) :
    LatticeLinearIsometry (p.Space μ) ((doubledExponent p).Space (doubledMeasure μ)) :=
  gluedIsometry (fun _ : Bool => μ) (doubledExponent p) (splitCoordinates s hs) (p.realModular μ)
    (fun f => (modular_glue_split s hs f).trans (ENNReal.ofReal_toReal (ne_of_lt f.property)).symm)
    (p.norm_le_one_iff_realModular_le_one μ)
    (fun i f => by cases i <;> exact restrictedCoordinate_abs _ _ f)

/-- Splitting between the two fibers leaves the full modular unchanged. -/
theorem modular_splitNakanoIsometry (s : Set Ω) (hs : MeasurableSet s) (f : p.Space μ) :
    (doubledExponent p).modular (doubledMeasure μ) (splitNakanoIsometry s hs f).1 =
      p.modular μ f.1 := modular_glue_split s hs f

private theorem aeIndicator_univ_eq (f : Ω →ₘ[μ] ℝ) : aeIndicator univ MeasurableSet.univ f = f := by
  apply AEEqFun.ext
  simpa only [indicator_univ] using aeIndicator_coeFn univ MeasurableSet.univ f

private theorem aeIndicator_compl_eq_zero_iff (s : Set Ω) (hs : MeasurableSet s) (f : Ω →ₘ[μ] ℝ) :
    aeIndicator sᶜ hs.compl f = 0 ↔ ∀ᵐ ω ∂μ, ω ∉ s → f ω = 0 := by
  have hcoe := aeIndicator_coeFn sᶜ hs.compl f
  have hzero := AEEqFun.coeFn_zero (α := Ω) (β := ℝ) (μ := μ)
  constructor
  · intro h
    rw [h] at hcoe
    filter_upwards [hcoe, hzero] with ω hω hz hn
    rw [indicator_of_mem (show ω ∈ sᶜ from hn), hz, Pi.zero_apply] at hω
    exact hω.symm
  · intro h
    apply AEEqFun.ext
    filter_upwards [h, hcoe, hzero] with ω hω hc hz
    rw [hc, hz, Pi.zero_apply]
    by_cases hn : ω ∈ sᶜ
    · rw [indicator_of_mem hn, hω hn]
    · rw [indicator_of_notMem hn]

/-- The inclusion in the first fiber and the split inclusion agree exactly
on the vectors supported by `s`. -/
theorem splitNakanoIsometry_eq_iff (s : Set Ω) (hs : MeasurableSet s) (f : p.Space μ) :
    splitNakanoIsometry univ MeasurableSet.univ f = splitNakanoIsometry s hs f ↔
      ∀ᵐ ω ∂μ, ω ∉ s → f.1 ω = 0 := by
  have hzero : aeIndicator univᶜ MeasurableSet.univ.compl f.1 = 0 :=
    (aeIndicator_compl_eq_zero_iff univ MeasurableSet.univ f.1).mpr
      (Eventually.of_forall fun _ h => (h (mem_univ _)).elim)
  rw [← aeIndicator_compl_eq_zero_iff s hs f.1]
  constructor
  · intro h
    have htrue := congrArg (fun x : (doubledExponent p).Space (doubledMeasure μ) =>
      fiber (fun _ : Bool => μ) true x.1) h
    change fiber (fun _ : Bool => μ) true (glue (fun _ : Bool => μ)
      (fun i => splitCoordinates univ MeasurableSet.univ i f)) =
      fiber (fun _ : Bool => μ) true (glue (fun _ : Bool => μ) (fun i => splitCoordinates s hs i f)) at htrue
    rw [fiber_glue, fiber_glue] at htrue
    exact htrue.symm.trans hzero
  · intro h
    have hfirst := aeIndicator_add_compl s hs f.1
    rw [h, add_zero] at hfirst
    apply Subtype.ext
    apply eq_of_fiber_eq (fun _ : Bool => μ)
    intro i
    change fiber (fun _ : Bool => μ) i (glue (fun _ : Bool => μ)
      (fun j => splitCoordinates univ MeasurableSet.univ j f)) =
      fiber (fun _ : Bool => μ) i (glue (fun _ : Bool => μ) (fun j => splitCoordinates s hs j f))
    rw [fiber_glue, fiber_glue]
    cases i
    · exact (aeIndicator_univ_eq f.1).trans hfirst.symm
    · exact hzero.trans h.symm

/-- The two full summand inclusions into the doubled measure presentation
have disjoint images. -/
theorem splitNakanoIsometry_univ_disjoint_empty (f g : p.Space μ) :
    LatticeDisjoint (splitNakanoIsometry univ MeasurableSet.univ f)
      (splitNakanoIsometry ∅ MeasurableSet.empty g) := by
  let L := splitNakanoIsometry (p := p) (μ := μ) univ MeasurableSet.univ
  let R := splitNakanoIsometry (p := p) (μ := μ) ∅ MeasurableSet.empty
  let μi (_ : Bool) := μ
  have hL : fiber μi true (L f).1 = 0 := by
    change fiber μi true (glue μi (fun i => splitCoordinates univ MeasurableSet.univ i f)) = 0
    rw [fiber_glue]
    apply (aeIndicator_compl_eq_zero_iff univ MeasurableSet.univ f.1).mpr
    exact Eventually.of_forall fun ω hn => (hn (mem_univ ω)).elim
  have hR : fiber μi false (R g).1 = 0 := by
    change fiber μi false (glue μi (fun i => splitCoordinates ∅ MeasurableSet.empty i g)) = 0
    rw [fiber_glue]
    apply AEEqFun.ext
    change (aeIndicator ∅ MeasurableSet.empty g.1 : Ω → ℝ) =ᵐ[μ] (0 : Ω →ₘ[μ] ℝ)
    exact ((aeIndicator_coeFn ∅ MeasurableSet.empty g.1).trans
      (EventuallyEq.of_eq (indicator_empty' (g.1 : Ω → ℝ)))).trans AEEqFun.coeFn_zero.symm
  apply latticeDisjoint_iff_ae_eq_zero_or.mpr
  apply (ae_iff μi ((measurableSet_eq_fun (L f).1.measurable measurable_const).union
    (measurableSet_eq_fun (R g).1.measurable measurable_const))).mpr
  intro i
  cases i
  · have h := (ae_fiber μi false (R g).1).symm.trans
      (show (fiber μi false (R g).1 : Ω → ℝ) =ᵐ[μ] fun _ => 0 from by rw [hR]; exact AEEqFun.coeFn_zero)
    exact h.mono fun _ he => Or.inr he
  · have h := (ae_fiber μi true (L f).1).symm.trans
      (show (fiber μi true (L f).1 : Ω → ℝ) =ᵐ[μ] fun _ => 0 from by rw [hL]; exact AEEqFun.coeFn_zero)
    exact h.mono fun _ he => Or.inl he

end
end ConditionalKernelsNondividing
