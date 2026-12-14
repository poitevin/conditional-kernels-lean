import ConditionalKernelsNondividing.PositiveGeneratorElementary
import ConditionalKernelsNondividing.ExponentTransport
import Axioms2.Characterization

/-! The converse elementary-submodel criterion for one nonnegative parameter. -/

namespace ConditionalKernelsNondividing

open Filter ContinuousLogic GurarijBanachLattice MeasureTheory Nakano.Analysis
  Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section

section Representation

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {p : Exponent X} {q : Exponent Y} {μ : Measure X} {ν : Measure Y}

private def indicatorOne {s : Set X} (hs : MeasurableSet s) (hfin : μ s < ∞) : p.Space μ :=
  ⟨aeIndicator s hs 1, by
    change p.modular μ (aeIndicator s hs 1) < ∞
    rwa [p.modular_aeIndicator_one]⟩

private theorem ae_indicatorOne {s : Set X} (hs : MeasurableSet s) (hfin : μ s < ∞) :
    ((indicatorOne (p := p) hs hfin).1 : X → ℝ) =ᵐ[μ] s.indicator (fun _ => 1) := by
  filter_upwards [aeIndicator_coeFn s hs (1 : X →ₘ[μ] ℝ), AEEqFun.coeFn_one (μ := μ) (β := ℝ)]
    with x h₁ h₂
  change aeIndicator s hs (1 : X →ₘ[μ] ℝ) x = _
  rw [h₁, Pi.one_apply] at *
  by_cases hx : x ∈ s <;> simp [hx, h₂]

private theorem modularMeasure_indicatorOne {s : Set X} (hs : MeasurableSet s) (hfin : μ s < ∞) :
    (p.modularMeasure μ (indicatorOne (p := p) hs hfin) : Measure X) = μ.restrict s := by
  have hpow : variablePower p (indicatorOne (p := p) hs hfin) =ᵐ[μ] s.indicator (fun _ => 1) := by
    filter_upwards [ae_indicatorOne (p := p) hs hfin] with x hx
    unfold variablePower
    rw [hx]
    by_cases hxs : x ∈ s
    · simp [hxs]
    · simp [hxs, ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le (p.one_le x))]
  rw [p.modularMeasure_toMeasure, withDensity_congr_ae hpow]
  exact withDensity_indicator_one hs

/-- An onto modular-preserving lattice isometry reflects the essential exponent range
of a strictly localizable presentation. -/
theorem hasEssentialRange_of_surjective_modularIsometry
    (loc : Axioms2.StrictLocalization ν)
    (J : LatticeLinearIsometry (p.Space μ) (q.Space ν)) (honto : Function.Surjective J)
    (hmod : ∀ f, q.modular ν (J f).1 = p.modular μ f.1)
    {K : Set ℝ} (hess : q.HasEssentialRange ν K) :
    p.HasEssentialRange μ K := by
  intro t ht ε hε
  let U := Metric.ball t ε
  have hU : MeasurableSet U := measurableSet_ball
  obtain ⟨s, hsU, hs, hspos, hsfin⟩ := loc.exists_finite_positive_subset
    (hU.preimage q.measurable_toFun) (hess t ht ε hε)
  obtain ⟨f, hf⟩ := honto (indicatorOne (p := q) hs hsfin)
  have hmap := congrArg (fun m : Measure ℝ => m U) (map_modularMeasure_exponent_eq_of_isometry J hmod f)
  change ((q.modularMeasure ν (J f) : Measure Y).map q) U =
    ((p.modularMeasure μ f : Measure X).map p) U at hmap
  rw [Measure.map_apply q.measurable_toFun hU, Measure.map_apply p.measurable_toFun hU, hf,
    modularMeasure_indicatorOne hs hsfin,
    Measure.restrict_apply (hU.preimage q.measurable_toFun),
    inter_eq_right.mpr hsU] at hmap
  by_contra! hz
  have hnull : μ (p ⁻¹' U) = 0 := le_antisymm hz bot_le
  have hnull' : (p.modularMeasure μ f : Measure X) (p ⁻¹' U) = 0 := by
    rw [p.modularMeasure_toMeasure]
    exact withDensity_absolutelyContinuous μ _ hnull
  exact hspos.ne' (hmap.trans hnull')

private theorem withDensity_pos_iff (d : Y → ℝ≥0∞) (hd : Measurable d)
    {s : Set Y} (hs : MeasurableSet s) :
    0 < ν.withDensity d s ↔ 0 < ν (s ∩ {y | d y ≠ 0}) := by
  have hc : MeasurableSet {y | d y ≠ 0} := (measurableSet_eq_fun hd measurable_const).compl
  rw [withDensity_apply _ hs, pos_iff_ne_zero, pos_iff_ne_zero]
  apply not_congr
  rw [lintegral_eq_zero_iff hd]
  change (∀ᵐ y ∂ν.restrict s, d y = 0) ↔ _
  rw [ae_iff, Measure.restrict_apply hc, inter_comm]

/-- Strict localization extends atomlessness of measurable densities to
bases with infinite ambient measure. -/
theorem isAtomlessMeasure_withDensity_of_strictLocalization
    (loc : Axioms2.StrictLocalization ν) (hν : IsAtomlessMeasure ν)
    (d : Y → ℝ≥0∞) (hd : Measurable d) : IsAtomlessMeasure (ν.withDensity d) := by
  intro s hs hspos hsfin
  let ρ := ν.withDensity d
  let E : Set Y := {y | d y ≠ 0}
  have hE : MeasurableSet E := (measurableSet_eq_fun hd measurable_const).compl
  have hspos' : 0 < ρ s := (ENNReal.toReal_pos_iff.mp hspos).1
  obtain ⟨b, hbS, hb, hbpos, hbfin⟩ :=
    loc.exists_finite_positive_subset (hs.inter hE) ((withDensity_pos_iff d hd hs).mp hspos')
  obtain ⟨t, ht, htb, htpos, htsmall⟩ := hν hb (ENNReal.toReal_pos hbpos.ne' hbfin.ne) hbfin.ne
  have hbE : b ⊆ E := hbS.trans inter_subset_right
  have hbs : b ⊆ s := hbS.trans inter_subset_left
  have hts := htb.trans hbs
  have htd : t ⊆ E := htb.trans hbE
  have hρt : 0 < ρ t := (withDensity_pos_iff d hd ht).mpr (by
    rw [inter_eq_left.mpr htd]
    exact (ENNReal.toReal_pos_iff.mp htpos).1)
  have hdiff : 0 < ν.real (b \ t) := by
    rw [measureReal_diff htb ht hbfin.ne]
    exact sub_pos.mpr htsmall
  have hrest : 0 < ρ (b \ t) := (withDensity_pos_iff d hd (hb.diff ht)).mpr (by
    rw [inter_eq_left.mpr (diff_subset.trans hbE)]
    exact (ENNReal.toReal_pos_iff.mp hdiff).1)
  have hremain : 0 < ρ (s \ t) :=
    hrest.trans_le (measure_mono (diff_subset_diff_left hbs))
  refine ⟨t, ht, hts, ENNReal.toReal_pos hρt.ne' (measure_ne_top_of_subset hts hsfin), ?_⟩
  have hremain' : 0 < ρ.real (s \ t) :=
    ENNReal.toReal_pos hremain.ne' (measure_ne_top_of_subset diff_subset hsfin)
  rw [measureReal_diff hts ht hsfin] at hremain'
  exact sub_pos.mp hremain'

/-- A disjoint decomposition of a measurable indicator is an indicator partition. -/
private theorem firstPart_eq_indicatorOne_of_disjoint_sum {s : Set X} (hs : MeasurableSet s)
    (hsfin : μ s < ∞) (f g : p.Space μ) (hdisj : LatticeDisjoint f g)
    (hsum : f + g = indicatorOne (p := p) hs hsfin) :
    ∃ t ⊆ s, ∃ ht : MeasurableSet t, ∃ htfin : μ t < ∞,
      f = indicatorOne (p := p) ht htfin := by
  let t := s ∩ {x | f.1 x ≠ 0}
  have ht : MeasurableSet t := hs.inter (measurableSet_eq_fun f.1.measurable measurable_const).compl
  have htfin : μ t < ∞ := (measure_mono inter_subset_left).trans_lt hsfin
  refine ⟨t, inter_subset_left, ht, htfin, Subtype.ext (AEEqFun.ext ?_)⟩
  have hsum' : ∀ᵐ x ∂μ, f.1 x + g.1 x = s.indicator (fun _ => 1) x := by
    filter_upwards [AEEqFun.coeFn_add f.1 g.1, ae_indicatorOne (p := p) hs hsfin] with x hadd hone
    change (f + g).1 x = f.1 x + g.1 x at hadd
    rw [← hadd, hsum, hone]
  filter_upwards [hsum', latticeDisjoint_iff_ae_eq_zero_or.mp hdisj, ae_indicatorOne (p := p) ht htfin]
    with x hsumx hzero hind
  rw [hind]
  by_cases hfx : f.1 x = 0
  · have hxt : x ∉ t := fun hx => hx.2 hfx
    rw [hfx, indicator_of_notMem hxt]
  · have hgx := hzero.resolve_left hfx
    have hxs : x ∈ s := by
      by_contra hn
      rw [hgx, add_zero, indicator_of_notMem hn] at hsumx
      exact hfx hsumx
    rw [hgx, add_zero, indicator_of_mem hxs] at hsumx
    rw [indicator_of_mem (show x ∈ t from ⟨hxs, hfx⟩)]
    exact hsumx

set_option maxHeartbeats 1000000 in
/-- Atomlessness is reflected by an onto modular-preserving lattice
isometry from a strictly localizable atomless presentation. -/
theorem isAtomlessMeasure_of_surjective_modularIsometry
    (loc : Axioms2.StrictLocalization ν) (hν : IsAtomlessMeasure ν)
    (J : LatticeLinearIsometry (p.Space μ) (q.Space ν)) (honto : Function.Surjective J)
    (hmod : ∀ f, q.modular ν (J f).1 = p.modular μ f.1) : IsAtomlessMeasure μ := by
  intro s hs hspos hsfin
  let f := indicatorOne (p := p) hs hsfin.lt_top
  let ρ : Measure Y := q.modularMeasure ν (J f)
  have hρ : IsAtomlessMeasure ρ := by
    rw [show ρ = ν.withDensity (variablePower q (J f)) from q.modularMeasure_toMeasure ν (J f)]
    exact isAtomlessMeasure_withDensity_of_strictLocalization loc hν _
      (variablePower_measurable q.measurable_toFun (J f).1.measurable q.one_le)
  have hmass : ρ.real univ = μ.real s := by
    change ((q.modularMeasure ν (J f) : Measure Y) univ).toReal = (μ s).toReal
    rw [q.modularMeasure_univ, hmod]
    exact congrArg ENNReal.toReal (p.modular_aeIndicator_one μ s hs)
  obtain ⟨t, ht, _, hhalf⟩ := hρ.exists_subset_measureReal_eq MeasurableSet.univ
    (measure_ne_top ρ univ) (r := μ.real s / 2) (by positivity) (by rw [hmass]; linarith)
  let y := Exponent.Space.indicatorPart q (J f) t ht
  let z := Exponent.Space.indicatorPart q (J f) tᶜ ht.compl
  obtain ⟨u, hu⟩ := honto y
  obtain ⟨v, hv⟩ := honto z
  have hsum : u + v = f := by
    apply J.toLinearIsometry.injective
    rw [J.map_add, hu, hv]
    exact Exponent.Space.indicatorPart_add_compl q (J f) t ht
  have hdisj : LatticeDisjoint u v := by
    change |u| ⊓ |v| = 0
    apply J.toLinearIsometry.injective
    rw [J.map_inf, J.map_latticeAbs, J.map_latticeAbs, J.map_zero, hu, hv]
    apply latticeDisjoint_iff_ae_eq_zero_or.mpr
    filter_upwards [aeIndicator_coeFn t ht (J f).1, aeIndicator_coeFn tᶜ ht.compl (J f).1] with x hy hz
    change aeIndicator t ht (J f).1 x = 0 ∨ aeIndicator tᶜ ht.compl (J f).1 x = 0
    by_cases hxt : x ∈ t
    · exact Or.inr (hz.trans (indicator_of_notMem (notMem_compl_iff.mpr hxt) _))
    · exact Or.inl (hy.trans (indicator_of_notMem hxt _))
  obtain ⟨b, hbs, hb, hbfin, hbu⟩ := firstPart_eq_indicatorOne_of_disjoint_sum hs hsfin.lt_top u v hdisj hsum
  have hmeasure : μ.real b = μ.real s / 2 := by
    calc
      μ.real b = (p.modular μ u.1).toReal := by
        rw [hbu]
        exact congrArg ENNReal.toReal (p.modular_aeIndicator_one μ b hb).symm
      _ = (q.modular ν y.1).toReal := by rw [← hu, hmod]
      _ = ρ.real t := by
        unfold Measure.real
        rw [← q.modularMeasure_univ, modularMeasure_indicatorPart, Measure.restrict_apply MeasurableSet.univ,
          univ_inter]
      _ = _ := hhalf
  exact ⟨b, hb, hbs, by rw [hmeasure]; linarith, by rw [hmeasure]; linarith⟩

end Representation

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}
  {parameters : LanguageParameters}
  (K : WeightedDefect.ExponentInterval) (hpK : K.Contains p)
  (hp : parameters.Compatible p)
  (hbound : (2 : ℝ≥0∞) ^ K.upper ≤ (parameters.k₀ : ℝ≥0∞))

local notation "Model" => standardNakanoStructure parameters p μ hp
local notation "M₀" => Structure.toPrestructure Model
local notation "qₖ" => intervalCoordinateExponent K
local notation "λ(" a ")" => anchorExponentDistribution K p hpK a
local notation "DistributionModel(" a ")" =>
  standardNakanoStructure parameters qₖ λ(a) hbound

/-- The exponent-generator substructure is elementary exactly when its
weighted exponent distribution is atomless and has full support. -/
theorem exponentGeneratorSubstructure_isElementary_iff_atomless_fullSupport
    (hM : Theory.Models (Axioms2.theory parameters K) M₀)
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters K))
    (a : p.Space μ) (ha : 0 ≤ a) :
    (exponentGeneratorSubstructure K hpK hp hbound a ha).IsElementary ↔
      IsAtomlessMeasure λ(a) ∧ (λ(a)).support = univ := by
  constructor
  · intro he
    have hD := (exponentGeneratorSubstructure_isElementary_iff_models K hpK hp hbound hM hqe a ha).mp he
    letI : ∀ n : BallRadius, CompleteSpace ((DistributionModel(a)).Carrier n) := fun n => by
      change CompleteSpace (ClosedBall ((qₖ).Space λ(a)) n)
      exact (isClosed_le continuous_norm continuous_const).completeSpace_coe
    obtain ⟨Y, mY, ν, q, loc, hq, hatomless, _, hess, ⟨σ⟩⟩ :=
      (Axioms2.models_iff_hasAtomlessNakanoPresentation hbound DistributionModel(a)).mp hD
    letI : MeasurableSpace Y := mY
    let J := latticeIsometryOfStandardNakanoEmbedding (p := qₖ) (q := q) (μ := λ(a)) (ν := ν) σ.toEmbedding
    have honto : Function.Surjective J :=
      latticeIsometryOfStandardNakanoEmbedding_surjective (p := qₖ) (q := q) (μ := λ(a)) (ν := ν)
        σ.toEmbedding (fun r => (σ.bijective r).surjective)
    have hmod := modular_latticeIsometryOfStandardNakanoEmbedding (p := qₖ) (q := q)
      (μ := λ(a)) (ν := ν) σ.toEmbedding
    exact ⟨isAtomlessMeasure_of_surjective_modularIsometry loc hatomless J honto hmod,
      (intervalCoordinateExponent_hasEssentialRange_iff_support_eq_univ K _).mp
        (hasEssentialRange_of_surjective_modularIsometry loc J honto hmod hess)⟩
  · rintro ⟨hatomless, hfull⟩
    exact exponentGeneratorSubstructure_isElementary_of_atomless_fullSupport K hpK hp hbound
      hM hqe a ha hatomless hfull

end

end ConditionalKernelsNondividing
