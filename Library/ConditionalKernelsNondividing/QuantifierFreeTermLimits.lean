import ContinuousLogic.Types.Definable
import ContinuousLogic.Types.GeneratedSubstructure
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Sequences

/-! Quantifier-free equality extends to paired limits of actual terms.
Only completeness of the target output sort is required; neither QE nor
saturation is assumed. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter Set
open scoped Topology

universe u v w x y

variable {L : Signature.{u, v, w}} {m : ℕ} {Γ : Context L m}
  {M : Prestructure.{u, v, w, x} L} {N : Prestructure.{u, v, w, y} L}

/-- Replace the adjoined head by a term and leave the original base
variables unchanged. -/
def termHeadSubstitution {r : L.SortType} (t : Term L Γ r) :
    Term.Substitution (Context.cons r Γ) Γ
  | _, .ofIndex i => Fin.cases t (fun j => .variable (.ofIndex j)) i

theorem realize_termHeadSubstitution {r : L.SortType} (t : Term L Γ r)
    (M : Prestructure.{u, v, w, x} L) (a : M.Assignment Γ) :
    (fun i => (termHeadSubstitution t (.ofIndex i)).realize M a) =
      Fin.cons (t.realize M a) a := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem quantifierFree_eq_adjoin_term (a : M.Assignment Γ) (b : N.Assignment Γ)
    (hbase : ∀ φ : Formula L Γ, φ.IsQuantifierFree → φ.realize N b = φ.realize M a)
    {r : L.SortType} (t : Term L Γ r)
    {φ : Formula L (Context.cons r Γ)} (hφ : φ.IsQuantifierFree) :
    φ.realize N (Fin.cons (t.realize N b) b) =
      φ.realize M (Fin.cons (t.realize M a) a) := by
  have h := hbase (φ.substitute (termHeadSubstitution t))
    (hφ.substitute (termHeadSubstitution t))
  simpa only [Formula.realize_substitute, realize_termHeadSubstitution] using h

/-- Distances between corresponding term values agree exactly. -/
theorem dist_terms_eq_of_quantifierFree_eq (a : M.Assignment Γ) (b : N.Assignment Γ)
    (hbase : ∀ φ : Formula L Γ, φ.IsQuantifierFree → φ.realize N b = φ.realize M a)
    {r : L.SortType} (s t : Term L Γ r) :
    dist (s.realize N b) (t.realize N b) = dist (s.realize M a) (t.realize M a) := by
  have h := (normalizedDistance_eq_iff_nndist_eq N M r _ _ _ _).mp
    (hbase (.distance s t) (.distance s t))
  exact congrArg (fun d : NNReal => (d : ℝ)) h

theorem exists_quantifierFree_eq_adjoin_term_limit
    (a : M.Assignment Γ) (b : N.Assignment Γ)
    (hbase : ∀ φ : Formula L Γ, φ.IsQuantifierFree → φ.realize N b = φ.realize M a)
    {r : L.SortType} [CompleteSpace (N.Carrier r)]
    (t : ℕ → Term L Γ r) (z : M.Carrier r)
    (hz : Tendsto (fun n => (t n).realize M a) atTop (𝓝 z)) :
    ∃ z' : N.Carrier r,
      Tendsto (fun n => (t n).realize N b) atTop (𝓝 z') ∧
      ∀ φ : Formula L (Context.cons r Γ), φ.IsQuantifierFree →
        φ.realize N (Fin.cons z' b) = φ.realize M (Fin.cons z a) := by
  have hM : CauchySeq (fun n => (t n).realize M a) := hz.cauchySeq
  have hN : CauchySeq (fun n => (t n).realize N b) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨n, hn⟩ := Metric.cauchySeq_iff.mp hM ε hε
    exact ⟨n, fun i hi j hj => by
      rw [dist_terms_eq_of_quantifierFree_eq a b hbase]
      exact hn i hi j hj⟩
  obtain ⟨z', hz'⟩ := cauchySeq_tendsto_of_complete hN
  have htupleM : Tendsto (fun n =>
      (Fin.cons ((t n).realize M a) a : M.Assignment (Context.cons r Γ))) atTop
        (𝓝 (Fin.cons z a)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    exact Fin.cases hz (fun _ => tendsto_const_nhds) i
  have htupleN : Tendsto (fun n =>
      (Fin.cons ((t n).realize N b) b : N.Assignment (Context.cons r Γ))) atTop
        (𝓝 (Fin.cons z' b)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    exact Fin.cases hz' (fun _ => tendsto_const_nhds) i
  refine ⟨z', hz', fun φ hφ => ?_⟩
  have hlimN := ((φ.realize_uniformContinuous N).continuous.tendsto _).comp htupleN
  have hlimM := ((φ.realize_uniformContinuous M).continuous.tendsto _).comp htupleM
  exact tendsto_nhds_unique
    (hlimN.congr' (Eventually.of_forall fun n => quantifierFree_eq_adjoin_term a b hbase (t n) hφ))
    hlimM

/-- Every point in the closure of the term values in a fixed sort
has a target copy with its entire joint qf diagram over the base. -/
theorem exists_quantifierFree_eq_adjoin_of_mem_termValue_closure
    (a : M.Assignment Γ) (b : N.Assignment Γ)
    (hbase : ∀ φ : Formula L Γ, φ.IsQuantifierFree → φ.realize N b = φ.realize M a)
    {r : L.SortType} [CompleteSpace (N.Carrier r)] (z : M.Carrier r)
    (hz : z ∈ closure (range (fun t : Term L Γ r => t.realize M a))) :
    ∃ z' : N.Carrier r, ∀ φ : Formula L (Context.cons r Γ), φ.IsQuantifierFree →
      φ.realize N (Fin.cons z' b) = φ.realize M (Fin.cons z a) := by
  obtain ⟨values, hvalues, hlim⟩ := mem_closure_iff_seq_limit.mp hz
  choose t ht using hvalues
  have htlim : Tendsto (fun n => (t n).realize M a) atTop (𝓝 z) := by
    simpa only [ht] using hlim
  obtain ⟨z', _, hqf⟩ := exists_quantifierFree_eq_adjoin_term_limit a b hbase t z htlim
  exact ⟨z', hqf⟩

end ConditionalKernelsNondividing
