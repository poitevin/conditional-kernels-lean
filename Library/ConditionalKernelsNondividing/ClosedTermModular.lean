import ConditionalKernelsNondividing.ClosedTermLinear
import ConditionalKernelsNondividing.NormModularContinuity
import ConditionalKernelsNondividing.FiniteDisjointModularLaws

/-! The closed ambient term correspondence preserves every vector's
modular-weighted exponent law, hence all real scalar modular tests. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter MeasureTheory Nakano.Analysis Nakano.ContinuousLogic Set
open scoped Topology

universe u v

variable {Ω : Type u} {Y : Type v} [MeasurableSpace Ω] [MeasurableSpace Y]
  {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}
  {parameters : LanguageParameters} {m : ℕ} {Γ : Context (nakanoSignature parameters) m}
  (hp : parameters.Compatible p) (hq : parameters.Compatible q)
  (a : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ)
  (b : Assignment (L := nakanoSignature parameters) (ClosedBall (q.Space ν)) Γ)
  (hbase : ∀ φ : Formula (nakanoSignature parameters) Γ, φ.IsQuantifierFree →
    φ.realize (standardNakanoStructure parameters q ν hq).toPrestructure b =
      φ.realize (standardNakanoStructure parameters p μ hp).toPrestructure a)

theorem closedAmbientTermMap_exponentLaw (z : ClosedTermCarrier hp a) :
    (p.modularMeasure μ z.1 : Measure Ω).map p =
      (q.modularMeasure ν (closedAmbientTermMap hp hq a b hbase z).1 : Measure Y).map q := by
  obtain ⟨t, ht, ht', hnorm⟩ := closedAmbientTermMap_spec hp hq a b hbase z
  obtain ⟨R, hbound, hzR⟩ :=
    exists_ballRadius_bound_of_tendsto (fun n => ambientTermValue hp a (t n)) z.1 ht
  have hbound' (n : ℕ) : ‖ambientTermValue hq b (t n)‖ ≤ ((R : ℕ) : ℝ) := by
    calc
      ‖ambientTermValue hq b (t n)‖ = ‖ambientTermValue hp a (t n)‖ :=
        norm_ambient_termValue_eq_of_quantifierFree_eq hp hq a b hbase (t n).2
      _ ≤ ((R : ℕ) : ℝ) := hbound n
  have hzR' : ‖(closedAmbientTermMap hp hq a b hbase z).1‖ ≤ ((R : ℕ) : ℝ) := by
    rw [hnorm]
    exact hzR
  apply map_modularMeasure_exponent_eq_of_rat_smul_modular_eq
  intro c _
  have hM := tendsto_realModular_smul_of_tendsto_of_norm_bounded hp R
    (fun n => ambientTermValue hp a (t n)) z.1 hbound hzR ht (c : ℝ)
  have hN := tendsto_realModular_smul_of_tendsto_of_norm_bounded hq R
    (fun n => ambientTermValue hq b (t n)) (closedAmbientTermMap hp hq a b hbase z).1
      hbound' hzR' ht' (c : ℝ)
  have hvalues (n : ℕ) : p.realModular μ ((c : ℝ) • ambientTermValue hp a (t n)) =
      q.realModular ν ((c : ℝ) • ambientTermValue hq b (t n)) :=
    congrArg ENNReal.toReal (rat_scaled_modular_eq_of_quantifierFree_eq hp hq a b hbase (t n).2 c)
  have hreal := tendsto_nhds_unique (hM.congr' (Eventually.of_forall hvalues)) hN
  exact (ENNReal.toReal_eq_toReal_iff'
    ((c : ℝ) • z.1 : p.Space μ).property.ne
    ((c : ℝ) • (closedAmbientTermMap hp hq a b hbase z).1 : q.Space ν).property.ne).mp hreal

theorem closedAmbientTermMap_smul_modular (z : ClosedTermCarrier hp a) (c : ℝ) :
    p.modular μ (c • z.1 : p.Space μ).1 =
      q.modular ν (c • (closedAmbientTermMap hp hq a b hbase z).1 : q.Space ν).1 :=
  smul_modular_eq_of_exponentLaw_eq (closedAmbientTermMap_exponentLaw hp hq a b hbase z) c

theorem closedAmbientTermMap_modular (z : ClosedTermCarrier hp a) :
    p.modular μ z.1.1 = q.modular ν (closedAmbientTermMap hp hq a b hbase z).1.1 := by
  simpa only [one_smul] using closedAmbientTermMap_smul_modular hp hq a b hbase z 1

theorem closedAmbientTermMap_realModular (z : ClosedTermCarrier hp a) :
    p.realModular μ z.1 = q.realModular ν (closedAmbientTermMap hp hq a b hbase z).1 :=
  congrArg ENNReal.toReal (closedAmbientTermMap_modular hp hq a b hbase z)

end ConditionalKernelsNondividing
