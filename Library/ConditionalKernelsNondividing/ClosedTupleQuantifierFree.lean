import ConditionalKernelsNondividing.SublatticeQuantifierFree

/-! The closed term map transports full actual qf diagrams of arbitrary
bounded closed-lattice tuples, including adjunction over the literal
original base. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic MeasureTheory Nakano.Analysis Nakano.ContinuousLogic Set
open GurarijBanachLattice

noncomputable section

universe u v

variable {Ω : Type u} {Y : Type v} [MeasurableSpace Ω] [MeasurableSpace Y]
  {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}
  {parameters : LanguageParameters} {m : ℕ} {Γ : Context (nakanoSignature parameters) m}

local instance closedTupleQFNakanoRealBanachLattice : RealBanachLattice (p.Space μ) where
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

def closedAmbientTermMatchedAssignment
    {n : ℕ} {Θ : Context (nakanoSignature parameters) n}
    (x : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Θ)
    (hx : ∀ i, (x i).1 ∈ closedAmbientTermValues hp a) :
    Assignment (L := nakanoSignature parameters) (ClosedBall (q.Space ν)) Θ :=
  sublatticeMatchedAssignment (closedAmbientTermLatticeIsometry hp a hq b hbase) x hx

theorem closedAmbientTermMatchedAssignment_val
    {n : ℕ} {Θ : Context (nakanoSignature parameters) n}
    (x : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Θ)
    (hx : ∀ i, (x i).1 ∈ closedAmbientTermValues hp a) (i : Fin n) :
    (closedAmbientTermMatchedAssignment hp hq a b hbase x hx i).1 =
      (closedAmbientTermMap hp hq a b hbase ⟨(x i).1, hx i⟩).1 := rfl

theorem closedAmbientTermMatchedAssignment_quantifierFree_eq
    {n : ℕ} {Θ : Context (nakanoSignature parameters) n}
    (x : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Θ)
    (hx : ∀ i, (x i).1 ∈ closedAmbientTermValues hp a)
    {φ : Formula (nakanoSignature parameters) Θ} (hφ : φ.IsQuantifierFree) :
    φ.realize (standardNakanoStructure parameters q ν hq).toPrestructure
        (closedAmbientTermMatchedAssignment hp hq a b hbase x hx) =
      φ.realize (standardNakanoStructure parameters p μ hp).toPrestructure x := by
  exact sublatticeMatchedAssignment_quantifierFree_eq hp hq
    (closedAmbientTermLatticeIsometry hp a hq b hbase)
    (fun z => closedAmbientTermMap_modular hp hq a b hbase z) x hx hφ

theorem closedAmbientTermMatchedAssignment_base :
    closedAmbientTermMatchedAssignment hp hq a b hbase a
      (fun i => variable_mem_closedAmbientTermValues hp a i) = b := by
  funext i
  apply Subtype.ext
  exact closedAmbientTermMap_term hp hq a b hbase ⟨Γ i, .variable (.ofIndex i)⟩

include hbase in
theorem exists_closedTerm_fixedTuple_quantifierFree_eq
    {r : BallRadius} (z : ClosedBall (p.Space μ) r)
    (hz : z.1 ∈ closedAmbientTermValues hp a) :
    ∃ w : ClosedBall (q.Space ν) r,
      ∀ φ : Formula (nakanoSignature parameters) (Context.cons (L := nakanoSignature parameters) r Γ), φ.IsQuantifierFree →
        φ.realize (Γ := Context.cons (L := nakanoSignature parameters) r Γ)
            (standardNakanoStructure parameters q ν hq).toPrestructure
            (Fin.cons w b : Assignment (L := nakanoSignature parameters)
              (ClosedBall (q.Space ν)) (Context.cons (L := nakanoSignature parameters) r Γ)) =
          φ.realize (Γ := Context.cons (L := nakanoSignature parameters) r Γ)
            (standardNakanoStructure parameters p μ hp).toPrestructure
            (Fin.cons z a : Assignment (L := nakanoSignature parameters)
              (ClosedBall (p.Space μ)) (Context.cons (L := nakanoSignature parameters) r Γ)) := by
  let x : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ))
      (Context.cons (L := nakanoSignature parameters) r Γ) := Fin.cons z a
  have hx (i : Fin (m + 1)) : (x i).1 ∈ closedAmbientTermValues hp a :=
    Fin.cases hz (fun j => variable_mem_closedAmbientTermValues hp a j) i
  let y := closedAmbientTermMatchedAssignment hp hq a b hbase x hx
  have htail (i : Fin m) : y i.succ = b i := by
    apply Subtype.ext
    exact closedAmbientTermMap_term hp hq a b hbase ⟨Γ i, .variable (.ofIndex i)⟩
  have hy : y = Fin.cons (y 0) b := by
    funext i
    exact Fin.cases rfl htail i
  refine ⟨y 0, fun φ hφ => ?_⟩
  rw [← hy]
  exact closedAmbientTermMatchedAssignment_quantifierFree_eq hp hq a b hbase x hx hφ

end
end ConditionalKernelsNondividing
