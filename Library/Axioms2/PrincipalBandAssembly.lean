import Axioms2.BandDecomposition
import Axioms2.BandNakano
import Axioms2.GlobalNakano

/-! Glue a disjoint cover of principal-band Nakano representations. -/

namespace Axioms2.PrincipalBandCover

open GurarijBanachLattice MeasureTheory Nakano.Analysis Filter
open scoped ENNReal Topology

noncomputable section

universe v

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ConditionallyCompleteLattice E] [RealBanachLattice E]
  (C : PrincipalBandCover E)

variable (θ : E → ℝ) (hzero : θ 0 = 0) (hnonneg : ∀ x, 0 ≤ θ x)
  (hadd : ∀ {x y}, LatticeDisjoint x y → θ (x + y) = θ x + θ y)

include hzero hadd in
/-- The modular of a finite sum of vectors from distinct bands is the sum of their modulars. -/
theorem modular_finset_of_mem (f : C.Index → E)
    (hf : ∀ i, f i ∈ principalBand (C.generator i)) (s : Finset C.Index) :
    θ (∑ i ∈ s, f i) = ∑ i ∈ s, θ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hzero
  | @insert i s hi ih =>
    have hp : C.projection i (∑ j ∈ s, f j) = 0 := by
      rw [C.projection_sum s f hf, if_neg hi]
    have hd := (principalBandProjection_eq_zero_iff (C.nonneg i) _).mp hp
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      hadd (mem_principalBand_iff.mp (hf i) _ hd), ih]

include hzero hnonneg hadd in
/-- The original modular is the sum of the modulars of the projected components. -/
theorem modular_tsum_of_tendsto (x : E)
    (hlimit : Tendsto (fun s : Finset C.Index => θ (∑ i ∈ s, C.projection i x))
      atTop (𝓝 (θ x))) :
    (∑' i, ENNReal.ofReal (θ (C.projection i x))) = ENNReal.ofReal (θ x) := by
  have hlimit := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlimit
  have hfin (s : Finset C.Index) :
      ENNReal.ofReal (θ (∑ i ∈ s, C.projection i x)) =
        ∑ i ∈ s, ENNReal.ofReal (θ (C.projection i x)) := by
    rw [C.modular_finset_of_mem θ hzero hadd _ (fun i => C.projection_mem i x),
      ENNReal.ofReal_sum_of_nonneg]
    exact fun i _ => hnonneg _
  change Tendsto (fun s : Finset C.Index => ENNReal.ofReal (θ (∑ i ∈ s, C.projection i x)))
    atTop (𝓝 (ENNReal.ofReal (θ x))) at hlimit
  simp only [hfin] at hlimit
  exact tendsto_nhds_unique (ENNReal.summable.hasSum : HasSum
    (fun i => ENNReal.ofReal (θ (C.projection i x))) _) hlimit

include hzero hnonneg hadd in
theorem modular_tsum (hE : DisjointSequencesAreNormNull E) (hcont : Continuous θ) (x : E) :
    (∑' i, ENNReal.ofReal (θ (C.projection i x))) = ENNReal.ofReal (θ x) :=
  C.modular_tsum_of_tendsto θ hzero hnonneg hadd x
    (hcont.continuousAt.tendsto.comp (C.tendsto_sum hE x))

private abbrev band (i : C.Index) : ClosedBanachSublattice E :=
  principalBandSublattice (C.generator i) (C.nonneg i)

private def bandProjection (i : C.Index) : E →ₗ[ℝ] (C.band i).Space :=
  (C.projection i).toLinearMap.codRestrict (C.band i).toClosedSubmodule.toSubmodule fun x => by
    change C.projection i x ∈ (C.band i : Set E)
    rw [principalBandSublattice_coe]
    exact C.projection_mem i x

private theorem bandProjection_abs (i : C.Index) (x : E) :
    C.bandProjection i |x| = |C.bandProjection i x| := by
  apply Subtype.ext
  exact (carrierCandidateLatticeLinearMap (C.generator i) (C.nonneg i)).map_latticeAbs x

variable (R : ∀ i : C.Index, BandNakanoRepresentation (C.band i).Space
  (principalBandUnit (C.generator i) (C.nonneg i)) (fun x => θ x.1))

private abbrev bandCarrier (i : C.Index) : Type v := (R i).coordinates.carrier

local instance bandMeasurable (i : C.Index) : MeasurableSpace (bandCarrier C θ R i) :=
  (R i).coordinates.measurable

private abbrev bandMeasure (i : C.Index) : Measure (bandCarrier C θ R i) := (R i).measure
private abbrev bandExponent (i : C.Index) : Exponent (bandCarrier C θ R i) := (R i).exponent

local notation "Ω" => bandCarrier C θ R
local notation "μ" => bandMeasure C θ R
local notation "q" => bandExponent C θ R

private def coordinate (i : C.Index) : E →ₗ[ℝ] (Ω i →ₘ[μ i] ℝ) :=
  (((q i).finiteModularSubmodule (μ i)).subtype.comp
    (R i).map.toLinearIsometry.toLinearMap).comp (C.bandProjection i)

private theorem coordinate_abs (i : C.Index) (x : E) :
    C.coordinate θ R i |x| = |C.coordinate θ R i x| := by
  change ((R i).map (C.bandProjection i |x|)).1 =
    (|((R i).map (C.bandProjection i x)).1| : Ω i →ₘ[μ i] ℝ)
  rw [C.bandProjection_abs, (R i).map.map_latticeAbs, Exponent.Space.coe_abs]

open scoped Classical in
private theorem coordinate_finite (p : Exponent (Sigma Ω))
    (hp : ∀ i ω, p ⟨i, ω⟩ = q i ω) (g : p.Space (SigmaMeasure.measure μ))
    (s : Finset C.Index) :
    ∃ x, ∀ i, C.coordinate θ R i x =
      if i ∈ s then SigmaMeasure.fiber μ i g.1 else 0 := by
  classical
  let gi (i : C.Index) : (q i).Space (μ i) :=
    ⟨SigmaMeasure.fiber μ i g.1, SigmaMeasure.fiber_memFinite μ p hp g i⟩
  choose f hf using fun i => (R i).surjective (gi i)
  refine ⟨∑ i ∈ s, (f i).1, fun i => ?_⟩
  have hmem (j : C.Index) : (f j).1 ∈ principalBand (C.generator j) := by
    rw [← principalBandSublattice_coe (C.nonneg j)]
    exact (f j).property
  have hproj : (C.bandProjection i (∑ j ∈ s, (f j).1)).1 =
      if i ∈ s then (f i).1 else 0 :=
    C.projection_sum s (fun j => (f j).1) hmem i
  by_cases hi : i ∈ s
  · have heq : C.bandProjection i (∑ j ∈ s, (f j).1) = f i :=
      Subtype.ext (by simpa only [if_pos hi] using hproj)
    change ((R i).map (C.bandProjection i (∑ j ∈ s, (f j).1))).1 = _
    rw [heq, hf, if_pos hi]
  · have heq : C.bandProjection i (∑ j ∈ s, (f j).1) = 0 :=
      Subtype.ext (by simpa only [if_neg hi] using hproj)
    change ((R i).map.toLinearIsometry (C.bandProjection i (∑ j ∈ s, (f j).1))).1 = _
    rw [heq, map_zero, if_neg hi]
    rfl

include hzero hnonneg hadd in
/-- Local Nakano representations on a disjoint principal-band cover assemble
to a surjective global representation with the same exponent bounds. -/
def nakanoRepresentation (hE : DisjointSequencesAreNormNull E)
    (hcont : Continuous θ) (hunit : ∀ x, ‖x‖ ≤ 1 ↔ θ x ≤ 1)
    {lower upper : ℝ} (hlo : 1 ≤ lower) (hlu : lower ≤ upper)
    (hql : ∀ i, (q i).lower = lower) (hqu : ∀ i, (q i).upper = upper) :
    GlobalNakanoRepresentation.{v, v} E θ lower upper := by
  let p : Exponent (Sigma Ω) :=
    { lower := lower
      upper := upper
      one_le_lower := hlo
      lower_le_upper := hlu
      toFun := fun ω => q ω.1 ω.2
      measurable_toFun := SigmaMeasure.measurable_iff.mpr fun i => (q i).measurable_toFun
      lower_le := fun ω => by simpa only [hql ω.1] using (q ω.1).lower_le ω.2
      le_upper := fun ω => by simpa only [hqu ω.1] using (q ω.1).le_upper ω.2 }
  have hp (i : C.Index) (ω : Ω i) : p ⟨i, ω⟩ = q i ω := rfl
  have hm (x : E) :
      p.modular (SigmaMeasure.measure μ)
        (SigmaMeasure.glue μ (fun i => C.coordinate θ R i x)) = ENNReal.ofReal (θ x) := by
    rw [SigmaMeasure.modular_glue μ hp]
    have hlocal (i : C.Index) :
        (q i).modular (μ i) (C.coordinate θ R i x) =
          ENNReal.ofReal (θ (C.projection i x)) :=
      (R i).modular_eq (C.bandProjection i x)
    simp_rw [hlocal]
    exact C.modular_tsum θ hzero hnonneg hadd hE hcont x
  let J := SigmaMeasure.gluedIsometry μ p (C.coordinate θ R) θ hm hunit (C.coordinate_abs θ R)
  letI (i : C.Index) : IsFiniteMeasure (μ i) := (R i).finite
  exact
    { carrier := Sigma Ω
      measurable := inferInstance
      measure := SigmaMeasure.measure μ
      localization := SigmaMeasure.strictLocalization μ
      exponent := p
      lower_eq := rfl
      upper_eq := rfl
      map := J
      surjective := SigmaMeasure.surjective_of_finite_support μ p hp J.toLinearIsometry
        fun g s => by
          obtain ⟨x, hx⟩ := C.coordinate_finite θ R p hp g s
          refine ⟨x, fun i => ?_⟩
          change SigmaMeasure.fiber μ i (J x).1 = _
          simpa only [J, SigmaMeasure.gluedIsometry_coe, SigmaMeasure.fiber_glue] using hx i
      modular_eq := hm }

end
end Axioms2.PrincipalBandCover
