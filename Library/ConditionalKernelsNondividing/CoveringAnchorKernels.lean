import ConditionalKernelsNondividing.AnchorNormalization
import ConditionalKernelsNondividing.ConditioningTransport
import ConditionalKernelsNondividing.KernelChange

/-! Comparing the conditional laws over two covering anchors. -/

namespace ConditionalKernelsNondividing

open Filter GurarijBanachLattice MeasureTheory Nakano.Analysis Set
open scoped ENNReal Topology

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}

local instance nakanoRealBanachLatticeForCoveringAnchorKernels : RealBanachLattice (p.Space μ) where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

local instance isFiniteMeasure_anchorForCoveringAnchorKernels (a : p.Space μ) :
    IsFiniteMeasure (anchorMeasure μ p a.1) := isFiniteMeasure_anchorMeasure a.property

private noncomputable def measurableRatioSublattice (a : p.Space μ) (ha : 0 ≤ a) (m : MeasurableSpace Ω) :
    ClosedBanachSublattice (@Exponent.Space Ω mΩ p μ) := by
  letI : MeasurableSpace Ω := mΩ
  let ρ := anchorMeasure μ p a.1
  have hAC : ρ ≪ μ := withDensity_absolutelyContinuous μ _
  refine
    { toClosedSubmodule :=
        { carrier := {f | ∃ r : Ω → ℝ, Measurable[m] r ∧ r =ᵐ[ρ] fun ω => f.1 ω / a.1 ω}
          zero_mem' := ?_
          add_mem' := ?_
          smul_mem' := ?_
          isClosed' := ?_ }
      latticeAbs_mem' := ?_ }
  · rintro f g ⟨r, hr, he⟩ ⟨s, hs, hf⟩
    refine ⟨r + s, hr.add hs, ?_⟩
    filter_upwards [he, hf, hAC.ae_eq (AEEqFun.coeFn_add f.1 g.1)] with ω heω hfω hadd
    change r ω + s ω = ((f.1 + g.1 : Ω →ₘ[μ] ℝ) : Ω → ℝ) ω / a.1 ω
    rw [heω, hfω, hadd, Pi.add_apply, add_div]
  · refine ⟨fun _ => 0, measurable_const, ?_⟩
    filter_upwards [hAC.ae_eq (AEEqFun.coeFn_zero (α := Ω) (β := ℝ) (μ := μ))] with ω hz
    change 0 = ((0 : Ω →ₘ[μ] ℝ) : Ω → ℝ) ω / a.1 ω
    rw [hz, Pi.zero_apply, zero_div]
  · rintro c f ⟨r, hr, he⟩
    refine ⟨fun ω => c * r ω, measurable_const.mul hr, ?_⟩
    filter_upwards [he, hAC.ae_eq (AEEqFun.coeFn_smul c f.1)] with ω heω hsmul
    change c * r ω = ((c • f.1 : Ω →ₘ[μ] ℝ) : Ω → ℝ) ω / a.1 ω
    rw [heω, hsmul, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
  · apply closure_subset_iff_isClosed.mp
    intro f hf
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hf
    exact exists_measurable_anchorRatio_of_tendsto a hlim hu
  · rintro f ⟨r, hr, he⟩
    have hrAbs : Measurable[m] (fun ω => |r ω|) := by
      letI : MeasurableSpace Ω := m
      exact hr.abs
    refine ⟨fun ω => |r ω|, hrAbs, ?_⟩
    filter_upwards [he, hAC.ae_eq (AEEqFun.coeFn_abs f.1), ae_anchorWeight_pos a ha] with ω heω habs hpos
    change |r ω| = ((|f.1| : Ω →ₘ[μ] ℝ) : Ω → ℝ) ω / a.1 ω
    rw [heω, habs, abs_div, abs_of_nonneg hpos.le]

/-- Every member of the closed parameter lattice has a measurable ratio
on a nonnegative anchor, modulo its weight. -/
theorem exists_measurable_anchorRatio_of_mem_generated {ι : Type*}
    (a : p.Space μ) (ha : 0 ≤ a) (c : ι → p.Space μ) {f : p.Space μ}
    (hf : f ∈ ClosedBanachSublattice.generated (range c)) :
    ∃ r : Ω → ℝ, Measurable[anchorConditioning a.1 p (fun i ω => (c i).1 ω)] r ∧
      r =ᵐ[anchorMeasure μ p a.1] fun ω => f.1 ω / a.1 ω := by
  refine ClosedBanachSublattice.generated_minimal
    (measurableRatioSublattice a ha (anchorConditioning a.1 p (fun i ω => (c i).1 ω))) ?_ hf
  rintro _ ⟨i, rfl⟩
  exact ⟨_, measurable_anchorRatio a.1 p (fun i ω => (c i).1 ω) i, ae_eq_rfl⟩

/-- On a common positive support, a measurable ratio of anchors makes
the new conditioning events measurable modulo null sets of that support. -/
theorem anchorConditioning_le_of_ratio_ae {ι : Type*} {ρ : Measure Ω}
    (a b : p.Space μ) (c : ι → p.Space μ)
    (ha : ∀ᵐ ω ∂ρ, 0 < a.1 ω) (hb : ∀ᵐ ω ∂ρ, 0 < b.1 ω)
    {r : Ω → ℝ} (hr : Measurable[anchorConditioning a.1 p (fun i ω => (c i).1 ω)] r)
    (hre : r =ᵐ[ρ] fun ω => b.1 ω / a.1 ω) :
    anchorConditioning b.1 p (fun i ω => (c i).1 ω) ≤
      conditioningWithNullSets (anchorConditioning a.1 p (fun i ω => (c i).1 ω)) ρ := by
  apply anchorConditioning_le_iff.mpr
  refine ⟨⟨univ, MeasurableSet.univ, ?_⟩, ?_, ?_⟩
  · filter_upwards [hb] with ω hω
    change (0 < b.1 ω) = (ω ∈ univ)
    simp [hω]
  · apply measurable_conditioningWithNullSets_of_ae_eq
      (measurable_anchorExponent a.1 p (fun i ω => (c i).1 ω))
    filter_upwards [ha, hb] with ω haω hbω
    rw [indicator_of_mem (show ω ∈ {ω | 0 < b.1 ω} from hbω),
      indicator_of_mem (show ω ∈ {ω | 0 < a.1 ω} from haω)]
  · intro i
    apply measurable_conditioningWithNullSets_of_ae_eq
      ((measurable_anchorRatio a.1 p (fun i ω => (c i).1 ω) i).div hr)
    filter_upwards [ha, hre] with ω haω hrω
    rw [hrω, div_div_div_cancel_right₀ haω.ne']

/-- Reweighting by the variable power of the anchor ratio produces the
new anchor measure restricted to the positive support of the old anchor. -/
theorem anchorMeasure_withDensity_ratio_eq_restrict (a b : p.Space μ) (ha : 0 ≤ a) :
    (anchorMeasure μ p a.1).withDensity (variablePower p (fun ω => b.1 ω / a.1 ω)) =
      (anchorMeasure μ p b.1).restrict {ω | 0 < a.1 ω} := by
  let e : Set Ω := {ω | 0 < a.1 ω}
  have he : MeasurableSet e := measurableSet_lt measurable_const a.1.measurable
  have haPower := variablePower_measurable p.measurable_toFun a.1.measurable p.one_le
  have hrPower := variablePower_measurable p.measurable_toFun (b.1.measurable.div a.1.measurable) p.one_le
  unfold anchorMeasure
  rw [← withDensity_mul μ haPower hrPower, restrict_withDensity he, ← withDensity_indicator he]
  apply withDensity_congr_ae
  filter_upwards [ae_nonneg_of_nakano_nonneg ha] with ω haω
  change variablePower p a.1 ω * variablePower p (fun x => b.1 x / a.1 x) ω =
    e.indicator (variablePower p b.1) ω
  by_cases hpos : 0 < a.1 ω
  · rw [indicator_of_mem (show ω ∈ e from hpos), ← variablePower_mul]
    have hmul : a.1 ω * (b.1 ω / a.1 ω) = b.1 ω := by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hpos.ne']
    simp only [variablePower, Pi.mul_apply, hmul]
  · rw [indicator_of_notMem (show ω ∉ e from hpos)]
    have hz : a.1 ω = 0 := le_antisymm (le_of_not_gt hpos) haω
    simp [variablePower, hz, ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le (p.one_le ω))]

/-- The change-of-anchor law on the overlap allows a conditioning-measurable
representative of the ratio and gives a finite restricted measure. -/
theorem conditionalKernel_changeAnchor_on_overlap (a b : p.Space μ) (ha : 0 ≤ a)
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (hp : letI : MeasurableSpace Ω := mΩ
          Measurable[m] ({ω | 0 < a.1 ω}.indicator (p : Ω → ℝ)))
    {r : Ω → ℝ} (hr : Measurable[m] r)
    (hre : letI : MeasurableSpace Ω := mΩ
           r =ᵐ[anchorMeasure μ p a.1] fun ω => b.1 ω / a.1 ω)
    {n : ℕ} (u : Fin n → @Exponent.Space Ω mΩ p μ) :
    letI : MeasurableSpace Ω := mΩ
    let ρ := (anchorMeasure μ p b.1).restrict {ω | 0 < a.1 ω}
    conditionalKernel m ρ (anchoredRatios b u) =ᵐ[ρ] fun ω =>
      (conditionalKernel m (anchorMeasure μ p a.1) (anchoredRatios a u) ω).map
        (fun z i => z i / r ω) := by
  letI : MeasurableSpace Ω := mΩ
  let ρ := (anchorMeasure μ p b.1).restrict {ω | 0 < a.1 ω}
  let w := variablePower (fun ω => max 1 ({x | 0 < a.1 x}.indicator (p : Ω → ℝ) ω)) r
  let F : Ω × (Fin n → ℝ) → Fin n → ℝ := fun x i => x.2 i / r x.1
  have hW : Measurable[m] w := by
    letI : MeasurableSpace Ω := m
    exact variablePower_measurable (measurable_const.max hp) hr (fun _ => le_max_left _ _)
  have hF : @Measurable _ (Fin n → ℝ) (m.prod inferInstance) _ F := by
    letI : MeasurableSpace Ω := m
    exact measurable_pi_iff.mpr fun i =>
      ((measurable_pi_apply i).comp measurable_snd).div (hr.comp measurable_fst)
  have hwe : w =ᵐ[anchorMeasure μ p a.1] variablePower p (fun ω => b.1 ω / a.1 ω) := by
    filter_upwards [ae_anchorWeight_pos a ha, hre] with ω haω hrω
    simp only [w, variablePower, hrω, indicator_of_mem (show ω ∈ {x | 0 < a.1 x} from haω),
      max_eq_right (p.one_le ω)]
  have hρ : ρ = (anchorMeasure μ p a.1).withDensity w :=
    (anchorMeasure_withDensity_ratio_eq_restrict a b ha).symm.trans (withDensity_congr_ae hwe.symm)
  have hAC : ρ ≪ anchorMeasure μ p a.1 := by
    rw [hρ]
    exact withDensity_absolutelyContinuous _ _
  have hrescale : (fun ω => F (ω, anchoredRatios a u ω)) =ᵐ[ρ] anchoredRatios b u := by
    filter_upwards [hAC.ae_eq hre, hAC.ae_le (ae_anchorWeight_pos a ha)] with ω hrω haω
    funext i
    change (u i).1 ω / a.1 ω / r ω = (u i).1 ω / b.1 ω
    rw [hrω, div_div_div_cancel_right₀ haω.ne']
  have hchange (ρ' : Measure Ω) [IsFiniteMeasure ρ'] (hρ' : ρ' = (anchorMeasure μ p a.1).withDensity w) :
      conditionalKernel m ρ' (fun ω => F (ω, anchoredRatios a u ω)) =ᵐ[ρ']
        fun ω => (conditionalKernel m (anchorMeasure μ p a.1) (anchoredRatios a u) ω).map
          (fun z => F (ω, z)) := by
    subst ρ'
    exact conditionalKernel_withDensity_map_ae hm (measurable_anchoredRatios a u) hW hF
  have h := hchange ρ hρ
  rwa [conditionalKernel_congr_ae hrescale] at h

@[implicit_reducible] private noncomputable def vectorConditioning {ι : Type*}
    (e : p.Space μ) (c : ι → p.Space μ) :
    MeasurableSpace Ω := anchorConditioning e.1 p (fun i ω => (c i).1 ω)

local notation "cond(" e ", " c ")" => vectorConditioning e c

/-- A kernel equality prescribing the larger-base law from the smaller
base persists under a change of anchor. Both anchors come from the smaller
parameter lattice, and the two tuples are supported on the old anchor. -/
theorem conditionalKernel_prescribed_ae_eq_changeCoveringAnchor
    {ι κ : Type*} (c : ι → p.Space μ) (d : κ → p.Space μ) (j : ι → κ) (hj : ∀ i, c i = d (j i))
    (a b : p.Space μ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haS : a ∈ ClosedBanachSublattice.generated (range c))
    (hbS : b ∈ ClosedBanachSublattice.generated (range c))
    {n : ℕ} (u w : Fin n → p.Space μ)
    (hu : ∀ i, u i ∈ principalBand a) (hw : ∀ i, w i ∈ principalBand a)
    (hK : conditionalKernel (cond(a, d)) (anchorMeasure μ p a.1) (anchoredRatios a w) =ᵐ[anchorMeasure μ p a.1]
      conditionalKernel (cond(a, c)) (anchorMeasure μ p a.1) (anchoredRatios a u)) :
    conditionalKernel (cond(b, d)) (anchorMeasure μ p b.1) (anchoredRatios b w) =ᵐ[anchorMeasure μ p b.1]
      conditionalKernel (cond(b, c)) (anchorMeasure μ p b.1) (anchoredRatios b u) := by
  let νa := anchorMeasure μ p a.1
  let νb := anchorMeasure μ p b.1
  let e : Set Ω := {ω | 0 < a.1 ω}
  let ρ := νb.restrict e
  have hρ : ρ = νa.withDensity (variablePower p (fun ω => b.1 ω / a.1 ω)) :=
    (anchorMeasure_withDensity_ratio_eq_restrict a b ha).symm
  have hACa : ρ ≪ νa := by rw [hρ]; exact withDensity_absolutelyContinuous _ _
  have hACb : ρ ≪ νb := Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hposA := hACa.ae_le (ae_anchorWeight_pos a ha)
  have hposB := hACb.ae_le (ae_anchorWeight_pos b hb)
  have hsub (x : p.Space μ) : cond(x, c) ≤ cond(x, d) :=
    anchorConditioning_le_of_family j (fun i => congrArg (fun f : p.Space μ => (f.1 : Ω → ℝ)) (hj i))
  have hc (x : p.Space μ) : cond(x, c) ≤ mΩ :=
    anchorConditioning_le_ambient x.1.measurable p.measurable_toFun fun i => (c i).1.measurable
  have hd (x : p.Space μ) : cond(x, d) ≤ mΩ :=
    anchorConditioning_le_ambient x.1.measurable p.measurable_toFun fun i => (d i).1.measurable
  obtain ⟨r, hr, hre⟩ := exists_measurable_anchorRatio_of_mem_generated a ha c hbS
  obtain ⟨s, hs, hse⟩ := exists_measurable_anchorRatio_of_mem_generated b hb c haS
  have hrc := anchorConditioning_le_of_ratio_ae a b c hposA hposB hr (hACa.ae_eq hre)
  have hsc := anchorConditioning_le_of_ratio_ae b a c hposB hposA hs (hACb.ae_eq hse)
  have hrd := anchorConditioning_le_of_ratio_ae a b d hposA hposB (hr.mono (hsub a) le_rfl) (hACa.ae_eq hre)
  have hsd := anchorConditioning_le_of_ratio_ae b a d hposB hposA (hs.mono (hsub b) le_rfl) (hACb.ae_eq hse)
  have hKc := conditionalKernel_ae_eq_of_same_aeEvents (hc a) (hc b) hsc hrc
    ((measurable_anchoredRatios b u).aemeasurable (μ := ρ))
  have hKd := conditionalKernel_ae_eq_of_same_aeEvents (hd a) (hd b) hsd hrd
    ((measurable_anchoredRatios b w).aemeasurable (μ := ρ))
  have hpushC := conditionalKernel_changeAnchor_on_overlap a b ha (hc a)
    (measurable_anchorExponent a.1 p (fun i ω => (c i).1 ω)) hr hre u
  have hpushD := conditionalKernel_changeAnchor_on_overlap a b ha (hd a)
    (measurable_anchorExponent a.1 p (fun i ω => (d i).1 ω)) (hr.mono (hsub a) le_rfl) hre w
  have hmap : (fun ω => (conditionalKernel (cond(a, d)) νa (anchoredRatios a w) ω).map
        (fun z i => z i / r ω)) =ᵐ[ρ]
      fun ω => (conditionalKernel (cond(a, c)) νa (anchoredRatios a u) ω).map (fun z i => z i / r ω) :=
    (hACa.ae_eq hK).mono fun ω hω => congrArg (Measure.map (fun (z : Fin n → ℝ) i => z i / r ω)) hω
  have hoverlap : conditionalKernel (cond(b, d)) ρ (anchoredRatios b w) =ᵐ[ρ]
      conditionalKernel (cond(b, c)) ρ (anchoredRatios b u) :=
    hKd.symm.trans (hpushD.trans (hmap.trans (hpushC.symm.trans hKc)))
  let t : Set Ω := {ω | 0 < s ω}
  have ht : MeasurableSet[cond(b, c)] t := measurableSet_lt measurable_const hs
  have htD := hsub b t ht
  have hte : t =ᵐ[νb] e := by
    filter_upwards [hse, ae_anchorWeight_pos b hb] with ω hω hbω
    change (0 < s ω) = (0 < a.1 ω)
    rw [hω, div_pos_iff_of_pos_right hbω]
  have hRestrict : νb.restrict t = ρ := Measure.restrict_congr_set hte
  have hRestrictK (τ : Measure Ω) [IsFiniteMeasure τ] (hτ : τ = ρ) :
      conditionalKernel (cond(b, d)) τ (anchoredRatios b w) =ᵐ[τ]
        conditionalKernel (cond(b, c)) τ (anchoredRatios b u) := by
    subst τ
    exact hoverlap
  apply ae_of_ae_restrict_of_ae_restrict_compl t
  · exact (conditionalKernel_restrict_ae_eq (hd b) (measurable_anchoredRatios b w) htD).symm.trans
      ((hRestrictK _ hRestrict).trans (conditionalKernel_restrict_ae_eq (hc b) (measurable_anchoredRatios b u) ht))
  · have hvanish (f : Fin n → p.Space μ) (hf : ∀ i, f i ∈ principalBand a) :
        anchoredRatios b f =ᵐ[νb.restrict tᶜ] fun _ => 0 := by
      have hν : νb ≪ μ := withDensity_absolutelyContinuous μ _
      have hzero := hν.ae_le (ae_all_iff.mpr fun i => mem_principalBand_iff_ae_vanishes.mp (hf i))
      have hnonneg := hν.ae_le (ae_nonneg_of_nakano_nonneg ha)
      have hmem := ae_restrict_mem (μ := νb) ((hc b t ht).compl : MeasurableSet tᶜ)
      filter_upwards [hmem, ae_restrict_of_ae hte, ae_restrict_of_ae hzero,
        ae_restrict_of_ae hnonneg] with ω hω he hz hω₀
      change (ω ∈ t) = (ω ∈ e) at he
      have hnot : ω ∉ e := fun hem => hω ((Iff.of_eq he).mpr hem)
      have hzeroA : a.1 ω = 0 := le_antisymm (le_of_not_gt hnot) hω₀
      funext i
      change (f i).1 ω / b.1 ω = 0
      rw [hz i hzeroA, zero_div]
    have hzW := conditionalKernel_ae_eq_dirac_of_ae_eq_const (hd b) (hvanish w hw)
    have hzU := conditionalKernel_ae_eq_dirac_of_ae_eq_const (hc b) (hvanish u hu)
    exact (conditionalKernel_restrict_ae_eq (hd b) (measurable_anchoredRatios b w) htD.compl).symm.trans
      (hzW.trans (hzU.symm.trans (conditionalKernel_restrict_ae_eq (hc b) (measurable_anchoredRatios b u) ht.compl)))

end ConditionalKernelsNondividing
