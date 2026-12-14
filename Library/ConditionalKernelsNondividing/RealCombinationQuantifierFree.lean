import ConditionalKernelsNondividing.ClosedTupleQuantifierFree

/-! Exact qf diagrams transport arbitrary bounded real combinations of a
qf-equal tuple. The actual language still has only rational scalar symbols;
real linearity of the canonical closed-term map supplies this transport. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic GurarijBanachLattice MeasureTheory Nakano.Analysis
open Nakano.ContinuousLogic
open scoped BigOperators

noncomputable section

universe u v

variable {Ω : Type u} {Y : Type v} [MeasurableSpace Ω] [MeasurableSpace Y]
  {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}
  {parameters : LanguageParameters} {k m : ℕ}
  {Θ : Context (nakanoSignature parameters) k} {Γ : Context (nakanoSignature parameters) m}

variable (hp : parameters.Compatible p) (hq : parameters.Compatible q)
  (x : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Θ)
  (y : Assignment (L := nakanoSignature parameters) (ClosedBall (q.Space ν)) Θ)
  (hbase : ∀ φ : Formula (nakanoSignature parameters) Θ, φ.IsQuantifierFree →
    φ.realize (standardNakanoStructure parameters q ν hq).toPrestructure y =
      φ.realize (standardNakanoStructure parameters p μ hp).toPrestructure x)

include hbase in
/-- Shared real coefficient arrays preserve all actual qf formulas,
without positivity or disjointness of the underlying tuple. -/
theorem quantifierFree_eq_of_real_combinations
    (a : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ)
    (b : Assignment (L := nakanoSignature parameters) (ClosedBall (q.Space ν)) Γ)
    (c : Fin m → Fin k → ℝ)
    (ha : ∀ i, (a i).1 = ∑ j, c i j • (x j).1)
    (hb : ∀ i, (b i).1 = ∑ j, c i j • (y j).1)
    {φ : Formula (nakanoSignature parameters) Γ} (hφ : φ.IsQuantifierFree) :
    φ.realize (standardNakanoStructure parameters q ν hq).toPrestructure b =
      φ.realize (standardNakanoStructure parameters p μ hp).toPrestructure a := by
  let S := (closedAmbientTermSubmodule hp x).toSubmodule
  let I := closedAmbientTermLinearIsometry hp x hq y hbase
  let X (j : Fin k) : S := ⟨(x j).1, variable_mem_closedAmbientTermValues hp x j⟩
  have haS (i : Fin m) : (a i).1 ∈ S := by
    rw [ha i]
    exact S.sum_mem (fun j _ => S.smul_mem _ (X j).property)
  have hvar (j : Fin k) : (I (X j)).1 = (y j).1 :=
    closedAmbientTermMap_term hp hq x y hbase ⟨Θ j, .variable (.ofIndex j)⟩
  have htarget : closedAmbientTermMatchedAssignment hp hq x y hbase a haS = b := by
    funext i
    apply Subtype.ext
    have hcomb : (⟨(a i).1, haS i⟩ : S) = ∑ j, c i j • X j := by
      apply Subtype.ext
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using ha i
    change (I ⟨(a i).1, haS i⟩).1 = (b i).1
    rw [hcomb, map_sum]
    simp only [LinearIsometry.map_smul, Submodule.coe_sum, Submodule.coe_smul, hvar]
    exact (hb i).symm
  have h := closedAmbientTermMatchedAssignment_quantifierFree_eq hp hq x y hbase a haS hφ
  rw [htarget] at h
  exact h

/-- A new object remains literally fixed when the tail coordinates are
replaced by shared real combinations of a qf-equal object/generator tuple. -/
theorem quantifierFree_eq_over_real_combinations
    {ρ : Context (nakanoSignature parameters) k} {r : BallRadius}
    (z : ClosedBall (p.Space μ) r) (w : ClosedBall (q.Space ν) r)
    (f : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) ρ)
    (g : Assignment (L := nakanoSignature parameters) (ClosedBall (q.Space ν)) ρ)
    (hcopy : ∀ ψ : Formula (nakanoSignature parameters)
        (Context.cons (L := nakanoSignature parameters) r ρ), ψ.IsQuantifierFree →
      ψ.realize (standardNakanoStructure parameters q ν hq).toPrestructure (Fin.cons w g) =
        ψ.realize (standardNakanoStructure parameters p μ hp).toPrestructure (Fin.cons z f))
    (a : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ)
    (b : Assignment (L := nakanoSignature parameters) (ClosedBall (q.Space ν)) Γ)
    (c : Fin m → Fin k → ℝ)
    (ha : ∀ i, (a i).1 = ∑ j, c i j • (f j).1)
    (hb : ∀ i, (b i).1 = ∑ j, c i j • (g j).1)
    {φ : Formula (nakanoSignature parameters)
      (Context.cons (L := nakanoSignature parameters) r Γ)} (hφ : φ.IsQuantifierFree) :
    φ.realize (standardNakanoStructure parameters q ν hq).toPrestructure (Fin.cons w b) =
      φ.realize (standardNakanoStructure parameters p μ hp).toPrestructure (Fin.cons z a) := by
  let d : Fin (m + 1) → Fin (k + 1) → ℝ :=
    Fin.cons (Fin.cons 1 (fun _ => 0)) (fun i => Fin.cons 0 (c i))
  apply quantifierFree_eq_of_real_combinations
    (Θ := Context.cons (L := nakanoSignature parameters) r ρ)
    (Γ := Context.cons (L := nakanoSignature parameters) r Γ)
    hp hq (Fin.cons z f) (Fin.cons w g) hcopy
    (Fin.cons z a) (Fin.cons w b) d ?_ ?_ hφ
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [d, Fin.sum_univ_succ]
    · simpa only [d, Fin.cons_succ, Fin.sum_univ_succ, Fin.cons_zero, zero_smul, zero_add]
        using ha j
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [d, Fin.sum_univ_succ]
    · simpa only [d, Fin.cons_succ, Fin.sum_univ_succ, Fin.cons_zero, zero_smul, zero_add]
        using hb j

end
end ConditionalKernelsNondividing
