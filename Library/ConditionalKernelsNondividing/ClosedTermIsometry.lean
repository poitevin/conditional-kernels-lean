import ConditionalKernelsNondividing.NakanoTermLimits
import Mathlib.Topology.MetricSpace.Isometry

/-! A canonical isometry between the closed ambient term-value sets
of quantifier-free equal finite Nakano tuples. Output balls may vary
along every approximating sequence. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter MeasureTheory Nakano.Analysis Nakano.ContinuousLogic Set
open scoped Topology

noncomputable section

universe u v

variable {Ω : Type u} {Y : Type v} [MeasurableSpace Ω] [MeasurableSpace Y]
  {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}
  {parameters : LanguageParameters} {m : ℕ} {Γ : Context (nakanoSignature parameters) m}

abbrev AmbientTermIndex (Γ : Context (nakanoSignature parameters) m) :=
  Σ r : BallRadius, Term (nakanoSignature parameters) Γ r

def ambientTermValue (hp : parameters.Compatible p)
    (a : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ)
    (t : AmbientTermIndex Γ) : p.Space μ :=
  (t.2.realize (standardNakanoStructure parameters p μ hp).toPrestructure a).1

def closedAmbientTermValues (hp : parameters.Compatible p)
    (a : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ) : Set (p.Space μ) :=
  closure (range (ambientTermValue hp a))

abbrev ClosedTermCarrier (hp : parameters.Compatible p)
    (a : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ) :=
  ↥(closedAmbientTermValues hp a)

variable (hp : parameters.Compatible p) (hq : parameters.Compatible q)
  (a : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ)
  (b : Assignment (L := nakanoSignature parameters) (ClosedBall (q.Space ν)) Γ)
  (hbase : ∀ φ : Formula (nakanoSignature parameters) Γ, φ.IsQuantifierFree →
    φ.realize (standardNakanoStructure parameters q ν hq).toPrestructure b =
      φ.realize (standardNakanoStructure parameters p μ hp).toPrestructure a)

include hp hq a b hbase

theorem exists_paired_term_limit_of_mem_closedAmbientTermValues
    (z : ClosedTermCarrier hp a) :
    ∃ z' : ClosedTermCarrier hq b, ∃ t : ℕ → AmbientTermIndex Γ,
      Tendsto (fun n => ambientTermValue hp a (t n)) atTop (𝓝 z.1) ∧
      Tendsto (fun n => ambientTermValue hq b (t n)) atTop (𝓝 z'.1) ∧
      ‖z'.1‖ = ‖z.1‖ := by
  obtain ⟨values, hvalues, hlim⟩ := mem_closure_iff_seq_limit.mp z.property
  choose t ht using hvalues
  have hsource : Tendsto (fun n => ambientTermValue hp a (t n)) atTop (𝓝 z.1) := by
    simpa only [ht] using hlim
  obtain ⟨z', htarget, hnorm⟩ := exists_ambient_term_limit_of_quantifierFree_eq hp hq a b hbase
    (fun n => (t n).1) (fun n => (t n).2) z.1 hsource
  have hmem : z' ∈ closedAmbientTermValues hq b := by
    apply isClosed_closure.mem_of_tendsto htarget
    exact Eventually.of_forall fun n => subset_closure ⟨t n, rfl⟩
  exact ⟨⟨z', hmem⟩, t, hsource, htarget, hnorm⟩

def closedAmbientTermMap (z : ClosedTermCarrier hp a) : ClosedTermCarrier hq b :=
  (exists_paired_term_limit_of_mem_closedAmbientTermValues hp hq a b hbase z).choose

theorem closedAmbientTermMap_spec (z : ClosedTermCarrier hp a) :
    ∃ t : ℕ → AmbientTermIndex Γ,
      Tendsto (fun n => ambientTermValue hp a (t n)) atTop (𝓝 z.1) ∧
      Tendsto (fun n => ambientTermValue hq b (t n)) atTop
        (𝓝 (closedAmbientTermMap hp hq a b hbase z).1) ∧
      ‖(closedAmbientTermMap hp hq a b hbase z).1‖ = ‖z.1‖ :=
  (exists_paired_term_limit_of_mem_closedAmbientTermValues hp hq a b hbase z).choose_spec

theorem closedAmbientTermMap_isometry : Isometry (closedAmbientTermMap hp hq a b hbase) := by
  apply Isometry.of_dist_eq
  intro z w
  obtain ⟨t, ht, ht', _⟩ := closedAmbientTermMap_spec hp hq a b hbase z
  obtain ⟨s, hs, hs', _⟩ := closedAmbientTermMap_spec hp hq a b hbase w
  exact dist_ambient_term_limits_eq_of_quantifierFree_eq hp hq a b hbase
    (fun n => (t n).1) (fun n => (s n).1) (fun n => (t n).2) (fun n => (s n).2)
    ht hs ht' hs'

/-- Any paired sequence determines the chosen map value, so the map
does not depend on the sequence used in its definition. -/
theorem closedAmbientTermMap_eq_of_paired_limits
    (z : ClosedTermCarrier hp a) (z' : q.Space ν) (t : ℕ → AmbientTermIndex Γ)
    (ht : Tendsto (fun n => ambientTermValue hp a (t n)) atTop (𝓝 z.1))
    (ht' : Tendsto (fun n => ambientTermValue hq b (t n)) atTop (𝓝 z')) :
    (closedAmbientTermMap hp hq a b hbase z).1 = z' := by
  obtain ⟨s, hs, hs', _⟩ := closedAmbientTermMap_spec hp hq a b hbase z
  have h := dist_ambient_term_limits_eq_of_quantifierFree_eq hp hq a b hbase
    (fun n => (s n).1) (fun n => (t n).1) (fun n => (s n).2) (fun n => (t n).2)
    hs ht hs' ht'
  exact dist_eq_zero.mp (by simpa only [dist_self] using h)

theorem closedAmbientTermMap_norm (z : ClosedTermCarrier hp a) :
    ‖(closedAmbientTermMap hp hq a b hbase z).1‖ = ‖z.1‖ := by
  obtain ⟨_, _, _, h⟩ := closedAmbientTermMap_spec hp hq a b hbase z
  exact h

theorem closedAmbientTermMap_term (t : AmbientTermIndex Γ) :
    (closedAmbientTermMap hp hq a b hbase
      ⟨ambientTermValue hp a t, subset_closure ⟨t, rfl⟩⟩).1 = ambientTermValue hq b t :=
  closedAmbientTermMap_eq_of_paired_limits hp hq a b hbase _ _ (fun _ => t)
    tendsto_const_nhds tendsto_const_nhds

theorem closedAmbientTermMap_surjective :
    Function.Surjective (closedAmbientTermMap hp hq a b hbase) := by
  intro z'
  obtain ⟨z, t, ht', ht, _⟩ := exists_paired_term_limit_of_mem_closedAmbientTermValues
    hq hp b a (fun φ hφ => (hbase φ hφ).symm) z'
  exact ⟨z, Subtype.ext (closedAmbientTermMap_eq_of_paired_limits hp hq a b hbase z z'.1 t ht ht')⟩

def closedAmbientTermIsometry : ClosedTermCarrier hp a ≃ᵢ ClosedTermCarrier hq b where
  toEquiv := Equiv.ofBijective (closedAmbientTermMap hp hq a b hbase)
    ⟨(closedAmbientTermMap_isometry hp hq a b hbase).injective,
      closedAmbientTermMap_surjective hp hq a b hbase⟩
  isometry_toFun := closedAmbientTermMap_isometry hp hq a b hbase

end
end ConditionalKernelsNondividing
