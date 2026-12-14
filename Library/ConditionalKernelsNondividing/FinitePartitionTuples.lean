import ConditionalKernelsNondividing.FinitePartitionExtension

/-! Exact qf extension of a fixed positive disjoint generator tuple by
one arbitrary real combination of a finite multiway refinement. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic MeasureTheory Nakano.Analysis Nakano.ContinuousLogic
open scoped ENNReal BigOperators

/-- Coefficients of the new vector, followed by coefficient one on
every piece belonging to the corresponding original generator. -/
def finitePartitionTupleCoefficients {m k : ℕ} (c : Fin m × Fin k → ℝ)
    (j : Fin m × Fin k) : Fin (m + 1) → ℝ :=
  Fin.cons (c j) (fun i => if j.1 = i then 1 else 0)

theorem finitePartitionTupleCoefficients_sum_zero
    {Ω : Type*} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω} {m k : ℕ}
    (f : Fin m → Fin k → p.Space μ) (c : Fin m × Fin k → ℝ) :
    (∑ j, finitePartitionTupleCoefficients c j 0 • f j.1 j.2) =
      ∑ j, c j • f j.1 j.2 := rfl

theorem finitePartitionTupleCoefficients_sum_succ
    {Ω : Type*} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω} {m k : ℕ}
    (f : Fin m → Fin k → p.Space μ) (c : Fin m × Fin k → ℝ) (i : Fin m) :
    (∑ j, finitePartitionTupleCoefficients c j i.succ • f j.1 j.2) = ∑ l, f i l := by
  simp [finitePartitionTupleCoefficients, Fintype.sum_prod_type, Finset.sum_ite_irrel]

/-- Every original target generator is fixed literally, and the new
real combination of source partition pieces acquires its entire qf
diagram in the original ball. No sign or rationality restriction is
placed on the new vector's coefficients. -/
theorem exists_fixedTuple_partitionExtension_of_isSaturated
    {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}
    {parameters : LanguageParameters} {m k : ℕ} {ρ : Fin m → BallRadius}
    {r : BallRadius} {κ : Cardinal}
    (hp : parameters.Compatible p) (hq : parameters.Compatible q)
    (hν : IsAtomlessMeasure ν)
    (hsat : IsSaturated (standardNakanoStructure parameters q ν hq).toPrestructure κ)
    (hκ : 1 < κ)
    (a : ∀ i, ClosedBall (p.Space μ) (ρ i))
    (b : ∀ i, ClosedBall (q.Space ν) (ρ i))
    (ha : ∀ i, 0 ≤ (a i).1) (hb : ∀ i, 0 ≤ (b i).1)
    (hdisja : Pairwise fun i j => |(a i).1| ⊓ |(a j).1| = 0)
    (hdisjb : Pairwise fun i j => |(b i).1| ⊓ |(b j).1| = 0)
    (hlaw : ∀ i, (p.modularMeasure μ (a i).1 : Measure Ω).map p =
      (q.modularMeasure ν (b i).1 : Measure Y).map q)
    (f : Fin m → Fin k → p.Space μ) (hf : ∀ i l, 0 ≤ f i l)
    (hwithin : ∀ i, Pairwise fun l j => |f i l| ⊓ |f i j| = 0)
    (hsum : ∀ i, ∑ l, f i l = (a i).1)
    (c : Fin m × Fin k → ℝ) (z : ClosedBall (p.Space μ) r)
    (hz : z.1 = ∑ j, c j • f j.1 j.2) :
    ∃ w : ClosedBall (q.Space ν) r,
      ∀ φ : Formula (nakanoSignature parameters) (Context.cons r ρ), φ.IsQuantifierFree →
        φ.realize (Γ := Context.cons r ρ)
            (standardNakanoStructure parameters q ν hq).toPrestructure
            (Fin.cons w b : Assignment (L := nakanoSignature parameters)
              (ClosedBall (q.Space ν)) (Context.cons r ρ)) =
          φ.realize (Γ := Context.cons r ρ)
            (standardNakanoStructure parameters p μ hp).toPrestructure
            (Fin.cons z a : Assignment (L := nakanoSignature parameters)
              (ClosedBall (p.Space μ)) (Context.cons r ρ)) := by
  let x : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ))
      (Context.cons r ρ) := Fin.cons z a
  have hx (i : Fin (m + 1)) : (x i).1 =
      ∑ j, finitePartitionTupleCoefficients c j i • f j.1 j.2 := by
    refine Fin.cases ?_ (fun i => ?_) i
    · exact hz
    · exact (hsum i).symm.trans (finitePartitionTupleCoefficients_sum_succ f c i).symm
  obtain ⟨g, y, _, _, hsumg, _, hy, hqf⟩ := exists_finitePartitionExtension_of_isSaturated
    hp hq hν hsat hκ a b ha hb hdisja hdisjb hlaw f hf hwithin hsum x
      (finitePartitionTupleCoefficients c) hx
  have hytail (i : Fin m) : y i.succ = b i := by
    apply Subtype.ext
    exact (hy i.succ).trans ((finitePartitionTupleCoefficients_sum_succ g c i).trans (hsumg i))
  have hyall : y = Fin.cons (y 0) b := by
    funext i
    exact Fin.cases rfl hytail i
  refine ⟨y 0, fun φ hφ => ?_⟩
  rw [← hyall]
  exact hqf φ hφ

end ConditionalKernelsNondividing
