import ConditionalKernelsNondividing.ClosedTermSublattice
import ConditionalKernelsNondividing.FiniteDisjointQuantifierFree

/-! Modular-preserving lattice linear isometries of closed Nakano
sublattices preserve all actual qf formulas on arbitrary bounded tuples.
The tuple coordinates may overlap and every original ball is retained. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic MeasureTheory Nakano.Analysis Nakano.ContinuousLogic Set
open GurarijBanachLattice

noncomputable section

universe u v

variable {Ω : Type u} {Y : Type v} [MeasurableSpace Ω] [MeasurableSpace Y]
  {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}
  {parameters : LanguageParameters}

local instance sublatticeQFNakanoRealBanachLattice : RealBanachLattice (p.Space μ) where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

variable {S : ClosedBanachSublattice (p.Space μ)} {T : ClosedBanachSublattice (q.Space ν)}
  {n : ℕ} {Θ : Context (nakanoSignature parameters) n}

def sublatticeMatchedAssignment (I : LatticeLinearIsometry S.Space T.Space)
    (x : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Θ)
    (hx : ∀ i, (x i).1 ∈ S) :
    Assignment (L := nakanoSignature parameters) (ClosedBall (q.Space ν)) Θ := fun i =>
  ⟨(I ⟨(x i).1, hx i⟩).1, by
    have h := I.norm_map (⟨(x i).1, hx i⟩ : S.Space)
    exact h.le.trans (x i).property⟩

theorem realize_term_sublatticeMatchedAssignment
    (hp : parameters.Compatible p) (hq : parameters.Compatible q)
    (I : LatticeLinearIsometry S.Space T.Space)
    (x : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Θ)
    (hx : ∀ i, (x i).1 ∈ S)
    {r : BallRadius} (t : Term (nakanoSignature parameters) Θ r) :
    (I ⟨(t.realize (standardNakanoStructure parameters p μ hp).toPrestructure x).1,
      termValue_mem_closedBanachSublattice hp x S hx t⟩).1 =
      (t.realize (standardNakanoStructure parameters q ν hq).toPrestructure
        (sublatticeMatchedAssignment I x hx)).1 := by
  let M := (standardNakanoStructure parameters p μ hp).toPrestructure
  let N := (standardNakanoStructure parameters q ν hq).toPrestructure
  let y := sublatticeMatchedAssignment I x hx
  let sourceTerm {r : BallRadius} (t : Term (nakanoSignature parameters) Θ r) : S.Space :=
    ⟨(t.realize M x).1, termValue_mem_closedBanachSublattice hp x S hx t⟩
  letI : RealBanachLattice S.Space := S.spaceRealBanachLattice
  letI : RealBanachLattice T.Space := T.spaceRealBanachLattice
  change (I (sourceTerm t)).1 = (t.realize N y).1
  refine Term.rec (motive := fun _ t => (I (sourceTerm t)).1 = (t.realize N y).1) ?_ ?_ t
  · intro _ var
    cases var
    rfl
  · intro _ _ _ symbol args ih
    cases symbol with
    | zero =>
        change (I 0).1 = (0 : q.Space ν)
        rw [I.map_zero]
        rfl
    | inclusion => exact ih 0
    | smul c =>
        change (I ((c : ℝ) • sourceTerm (args 0))).1 =
          (c : ℝ) • ((args 0).realize N y).1
        rw [I.map_smul]
        change (c : ℝ) • (I (sourceTerm (args 0))).1 = _
        rw [ih 0]
    | add =>
        change (I (sourceTerm (args 0) + sourceTerm (args 1))).1 =
          ((args 0).realize N y).1 + ((args 1).realize N y).1
        rw [I.map_add]
        change (I (sourceTerm (args 0))).1 + (I (sourceTerm (args 1))).1 = _
        rw [ih 0, ih 1]
    | inf =>
        change (I (sourceTerm (args 0) ⊓ sourceTerm (args 1))).1 =
          ((args 0).realize N y).1 ⊓ ((args 1).realize N y).1
        rw [I.map_inf]
        change (I (sourceTerm (args 0))).1 ⊓ (I (sourceTerm (args 1))).1 = _
        rw [ih 0, ih 1]
    | sup =>
        change (I (sourceTerm (args 0) ⊔ sourceTerm (args 1))).1 =
          ((args 0).realize N y).1 ⊔ ((args 1).realize N y).1
        rw [I.map_sup]
        change (I (sourceTerm (args 0))).1 ⊔ (I (sourceTerm (args 1))).1 = _
        rw [ih 0, ih 1]
    | abs =>
        change (I |sourceTerm (args 0)|).1 = |((args 0).realize N y).1|
        rw [I.map_latticeAbs]
        change |(I (sourceTerm (args 0))).1| = _
        rw [ih 0]

theorem sublatticeMatchedAssignment_quantifierFree_eq
    (hp : parameters.Compatible p) (hq : parameters.Compatible q)
    (I : LatticeLinearIsometry S.Space T.Space)
    (hmod : ∀ z : S.Space, p.modular μ z.1.1 = q.modular ν (I z).1.1)
    (x : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Θ)
    (hx : ∀ i, (x i).1 ∈ S)
    {φ : Formula (nakanoSignature parameters) Θ} (hφ : φ.IsQuantifierFree) :
    φ.realize (standardNakanoStructure parameters q ν hq).toPrestructure
        (sublatticeMatchedAssignment I x hx) =
      φ.realize (standardNakanoStructure parameters p μ hp).toPrestructure x := by
  let M := (standardNakanoStructure parameters p μ hp).toPrestructure
  let N := (standardNakanoStructure parameters q ν hq).toPrestructure
  let y := sublatticeMatchedAssignment I x hx
  let sourceTerm {r : BallRadius} (t : Term (nakanoSignature parameters) Θ r) : S.Space :=
    ⟨(t.realize M x).1, termValue_mem_closedBanachSublattice hp x S hx t⟩
  have hmap {r} (t : Term (nakanoSignature parameters) Θ r) :
      (I (sourceTerm t)).1 = (t.realize N y).1 :=
    realize_term_sublatticeMatchedAssignment hp hq I x hx t
  have hnorm {r} (t : Term (nakanoSignature parameters) Θ r) :
      ‖(t.realize N y).1‖ = ‖(t.realize M x).1‖ := by
    calc
      _ = ‖(I (sourceTerm t)).1‖ := congrArg norm (hmap t).symm
      _ = _ := I.norm_map (sourceTerm t)
  have hmodular {r} (t : Term (nakanoSignature parameters) Θ r) :
      p.modular μ (t.realize M x).1.1 = q.modular ν (t.realize N y).1.1 :=
    (hmod (sourceTerm t)).trans (congrArg (fun z : q.Space ν => q.modular ν z.1) (hmap t))
  have hdist {r} (s t : Term (nakanoSignature parameters) Θ r) :
      dist (s.realize N y).1 (t.realize N y).1 = dist (s.realize M x).1 (t.realize M x).1 := by
    have h := I.toLinearIsometry.isometry.dist_eq (sourceTerm s) (sourceTerm t)
    change dist (I (sourceTerm s)).1 (I (sourceTerm t)).1 =
      dist (s.realize M x).1 (t.realize M x).1 at h
    rw [hmap s, hmap t] at h
    exact h
  apply realize_eq_of_atomic_eq_between (M := M) (N := N) x y ?_ ?_ hφ
  · intro r s t
    apply (normalizedDistance_eq_iff_nndist_eq N M r _ _ _ _).mpr
    apply NNReal.coe_injective
    exact hdist s t
  · intro k Δ symbol args
    change (Fin k → BallRadius) at Δ
    change NakanoPredicate Δ at symbol
    cases symbol with
    | norm r =>
        apply Subtype.ext
        exact congrArg (fun z : ℝ => z / ((r : ℕ) : ℝ)) (hnorm (args 0))
    | modular r =>
        apply Subtype.ext
        exact congrArg (fun z : ENNReal => z.toReal / (modularBound parameters r : ℝ))
          (hmodular (args 0)).symm

end
end ConditionalKernelsNondividing
