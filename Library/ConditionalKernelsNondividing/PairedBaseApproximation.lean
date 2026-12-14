import ConditionalKernelsNondividing.ClosedTupleQuantifierFree
import ConditionalKernelsNondividing.SublatticeTupleApproximation

/-! Qf-equal arbitrary finite bases admit paired disjoint approximations
with shared real coefficients, matched weighted laws, and all original
coordinate balls. This is an approximation theorem, not the extension step. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter GurarijBanachLattice MeasureTheory Nakano.Analysis
open Nakano.ContinuousLogic
open scoped BigOperators Topology

noncomputable section

universe u v

variable {Ω : Type u} {Y : Type v} [MeasurableSpace Ω] [MeasurableSpace Y]
  {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}
  {parameters : LanguageParameters} {m : ℕ} {Γ : Context (nakanoSignature parameters) m}

local instance pairedApproxNakanoRealBanachLattice : RealBanachLattice (p.Space μ) where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

variable (hp : parameters.Compatible p) (hq : parameters.Compatible q)
  (a : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ)
  (b : Assignment (L := nakanoSignature parameters) (ClosedBall (q.Space ν)) Γ)
  (hbase : ∀ φ : Formula (nakanoSignature parameters) Γ, φ.IsQuantifierFree →
    φ.realize (standardNakanoStructure parameters q ν hq).toPrestructure b =
      φ.realize (standardNakanoStructure parameters p μ hp).toPrestructure a)

include hbase in
/-- The same finite real coefficient arrays approximate both original
bases in their original sorts, using positive disjoint equal-law pieces. -/
theorem exists_paired_finiteDisjointBaseApproximation :
    ∃ K : ℕ → ℕ, ∃ f : ∀ n, Fin (K n) → p.Space μ,
      ∃ g : ∀ n, Fin (K n) → q.Space ν,
      ∃ c : ∀ n, Fin m → Fin (K n) → ℝ,
      ∃ source : ℕ → Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ,
      ∃ target : ℕ → Assignment (L := nakanoSignature parameters) (ClosedBall (q.Space ν)) Γ,
        (∀ n l, 0 ≤ f n l) ∧ (∀ n l, 0 ≤ g n l) ∧
        (∀ n, Pairwise fun l j => |f n l| ⊓ |f n j| = 0) ∧
        (∀ n, Pairwise fun l j => |g n l| ⊓ |g n j| = 0) ∧
        (∀ n l, (p.modularMeasure μ (f n l) : Measure Ω).map p =
          (q.modularMeasure ν (g n l) : Measure Y).map q) ∧
        (∀ n i, (source n i).1 = ∑ l, c n i l • f n l) ∧
        (∀ n i, (target n i).1 = ∑ l, c n i l • g n l) ∧
        Tendsto source atTop (𝓝 a) ∧ Tendsto target atTop (𝓝 b) ∧
        (∀ n (φ : Formula (nakanoSignature parameters) Γ), φ.IsQuantifierFree →
          φ.realize (standardNakanoStructure parameters q ν hq).toPrestructure (target n) =
            φ.realize (standardNakanoStructure parameters p μ hp).toPrestructure (source n)) := by
  classical
  let S := closedAmbientTermSublattice hp a
  let T := closedAmbientTermSublattice hq b
  let I := closedAmbientTermLatticeIsometry hp a hq b hbase
  letI : RealBanachLattice S.Space := S.spaceRealBanachLattice
  letI : RealBanachLattice T.Space := T.spaceRealBanachLattice
  obtain ⟨K, f, c, u, hfS, hfpos, hfdisj, _, hrep, _, hnorm, hlim⟩ :=
    exists_finiteDisjointSublatticeApproximation S (fun i => (a i).1)
      (fun i => variable_mem_closedAmbientTermValues hp a i)
  let F (n : ℕ) (l : Fin (K n)) : S.Space := ⟨f n l, hfS n l⟩
  let g (n : ℕ) (l : Fin (K n)) := (I (F n l)).1
  have huS (n : ℕ) (i : Fin m) : u n i ∈ S := by
    rw [hrep n i]
    exact S.toClosedSubmodule.sum_mem (fun l _ => S.toClosedSubmodule.smul_mem _ (hfS n l))
  let source (n : ℕ) : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ :=
    fun i => ⟨u n i, (hnorm n i).trans (a i).property⟩
  let target (n : ℕ) := closedAmbientTermMatchedAssignment hp hq a b hbase
    (source n) (huS n)
  have hsource (i : Fin m) : Tendsto (fun n => source n i) atTop (𝓝 (a i)) :=
    tendsto_subtype_rng.mpr (hlim i)
  have hbaseval (i : Fin m) :
      (I ⟨(a i).1, variable_mem_closedAmbientTermValues hp a i⟩).1 = (b i).1 :=
    closedAmbientTermMap_term hp hq a b hbase ⟨Γ i, .variable (.ofIndex i)⟩
  have hdist (n : ℕ) (i : Fin m) : dist (target n i) (b i) = dist (source n i) (a i) := by
    have h := I.toLinearIsometry.isometry.dist_eq
      (⟨u n i, huS n i⟩ : S.Space)
      (⟨(a i).1, variable_mem_closedAmbientTermValues hp a i⟩ : S.Space)
    change dist (target n i).1 (I ⟨(a i).1, variable_mem_closedAmbientTermValues hp a i⟩).1 =
      dist (source n i).1 (a i).1 at h
    rw [hbaseval i] at h
    exact h
  have htarget (i : Fin m) : Tendsto (fun n => target n i) atTop (𝓝 (b i)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have h := tendsto_iff_dist_tendsto_zero.mp (hsource i)
    exact h.congr (fun n => (hdist n i).symm)
  refine ⟨K, f, g, c, source, target, hfpos, ?_, hfdisj, ?_, ?_, hrep, ?_,
    tendsto_pi_nhds.mpr hsource, tendsto_pi_nhds.mpr htarget, ?_⟩
  · intro n l
    have h : (0 : S.Space) ≤ F n l := hfpos n l
    have hI := I.toLatticeLinearMap.monotone h
    simpa only [LatticeLinearIsometry.toLatticeLinearMap_apply, I.map_zero] using hI
  · intro n l j hlj
    have h : |F n l| ⊓ |F n j| = 0 := Subtype.ext (hfdisj n hlj)
    have hI := congrArg I h
    rw [I.map_inf, I.map_latticeAbs, I.map_latticeAbs, I.map_zero] at hI
    exact congrArg Subtype.val hI
  · intro n l
    exact closedAmbientTermLatticeIsometry_exponentLaw hp a hq b hbase (F n l)
  · intro n i
    have hcomb : (⟨u n i, huS n i⟩ : S.Space) = ∑ l, c n i l • F n l := by
      apply Subtype.ext
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using hrep n i
    change (I ⟨u n i, huS n i⟩).1 = _
    rw [hcomb]
    change (I.toLinearIsometry (∑ l, c n i l • F n l)).1 = _
    rw [map_sum]
    simp only [LinearIsometry.map_smul, Submodule.coe_sum, Submodule.coe_smul]
    rfl
  · intro n φ hφ
    exact closedAmbientTermMatchedAssignment_quantifierFree_eq hp hq a b hbase
      (source n) (huS n) hφ

end
end ConditionalKernelsNondividing
