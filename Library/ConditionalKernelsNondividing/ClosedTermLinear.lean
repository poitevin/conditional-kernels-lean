import ConditionalKernelsNondividing.ClosedTermOperations
import Mathlib.Topology.Algebra.Module.ClosedSubmodule
import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-! Closed ambient term values form a real closed submodule, and the
canonical term correspondence is a surjective real linear isometry.
Its ambient lattice absolute-value preservation is retained. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter MeasureTheory Nakano.Analysis Nakano.ContinuousLogic Set
open scoped Topology

noncomputable section

universe u v

variable {parameters : LanguageParameters} {m : ℕ} {Γ : Context (nakanoSignature parameters) m}
  {Ω : Type u} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}
  (hp : parameters.Compatible p)
  (a : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ)

private theorem exists_rat_cast_seq_tendsto (c : ℝ) :
    ∃ s : ℕ → ℚ, Tendsto (fun n => (s n : ℝ)) atTop (𝓝 c) := by
  obtain ⟨values, hvalues, hlim⟩ := mem_closure_iff_seq_limit.mp (Rat.denseRange_cast c)
  choose s hs using hvalues
  exact ⟨s, by simpa only [hs] using hlim⟩

theorem closedAmbientTermValues_realSmul_mem {z : p.Space μ}
    (hz : z ∈ closedAmbientTermValues hp a) (c : ℝ) :
    c • z ∈ closedAmbientTermValues hp a := by
  obtain ⟨s, hs⟩ := exists_rat_cast_seq_tendsto c
  have hlim : Tendsto (fun n => (s n : ℝ) • z) atTop (𝓝 (c • z)) :=
    hs.smul tendsto_const_nhds
  apply isClosed_closure.mem_of_tendsto hlim
  exact Eventually.of_forall fun n => closedAmbientTermValues_ratSmul_mem hp a hz (s n)

def closedAmbientTermSubmodule : ClosedSubmodule ℝ (p.Space μ) where
  carrier := closedAmbientTermValues hp a
  zero_mem' := closedAmbientTermValues_zero_mem hp a
  add_mem' := fun hz hw => closedAmbientTermValues_add_mem hp a hz hw
  smul_mem' := fun c _ hz => closedAmbientTermValues_realSmul_mem hp a hz c
  isClosed' := isClosed_closure

variable {Y : Type v} [MeasurableSpace Y] {q : Exponent Y} {ν : Measure Y}
  (hq : parameters.Compatible q)
  (b : Assignment (L := nakanoSignature parameters) (ClosedBall (q.Space ν)) Γ)
  (hbase : ∀ φ : Formula (nakanoSignature parameters) Γ, φ.IsQuantifierFree →
    φ.realize (standardNakanoStructure parameters q ν hq).toPrestructure b =
      φ.realize (standardNakanoStructure parameters p μ hp).toPrestructure a)

theorem closedAmbientTermMap_realSmul (z : ClosedTermCarrier hp a) (c : ℝ) :
    (closedAmbientTermMap hp hq a b hbase
      ⟨c • z.1, closedAmbientTermValues_realSmul_mem hp a z.property c⟩).1 =
      c • (closedAmbientTermMap hp hq a b hbase z).1 := by
  obtain ⟨s, hs⟩ := exists_rat_cast_seq_tendsto c
  obtain ⟨t, ht, ht', _⟩ := closedAmbientTermMap_spec hp hq a b hbase z
  apply closedAmbientTermMap_eq_of_paired_limits hp hq a b hbase _ _
    (fun n => ambientTermRatSmul (s n) (t n))
  · simpa only [ambientTermValue_ratSmul] using hs.smul ht
  · simpa only [ambientTermValue_ratSmul] using hs.smul ht'

def closedAmbientTermLinearIsometry :
    (closedAmbientTermSubmodule hp a).toSubmodule →ₗᵢ[ℝ]
      (closedAmbientTermSubmodule hq b).toSubmodule where
  toFun := closedAmbientTermMap hp hq a b hbase
  map_add' := by
    intro z w
    apply Subtype.ext
    exact closedAmbientTermMap_add (hp := hp) (hq := hq) (a := a) (b := b) (hbase := hbase) z w
  map_smul' := by
    intro c z
    apply Subtype.ext
    exact closedAmbientTermMap_realSmul (hp := hp) (hq := hq) (a := a) (b := b) (hbase := hbase) z c
  norm_map' := closedAmbientTermMap_norm hp hq a b hbase

def closedAmbientTermLinearIsometryEquiv :
    (closedAmbientTermSubmodule hp a).toSubmodule ≃ₗᵢ[ℝ]
      (closedAmbientTermSubmodule hq b).toSubmodule :=
  LinearIsometryEquiv.ofSurjective
    (closedAmbientTermLinearIsometry hp a hq b hbase)
    (closedAmbientTermMap_surjective hp hq a b hbase)

end
end ConditionalKernelsNondividing
