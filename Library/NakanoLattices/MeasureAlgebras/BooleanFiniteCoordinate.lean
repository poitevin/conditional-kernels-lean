import NakanoLattices.MeasureAlgebras.IntrinsicCoordinates

/-! The original Boolean fibers and cuts of a finite-valued coordinate. -/

namespace NakanoLattices

open MeasureTheory Set

noncomputable section

variable {C : Type*} [BooleanAlgebra C] {Z : Type*} [MeasurableSpace Z]
  {join : (ℕ → C) → C} (hjoin : ∀ a, IsLUB (range a) (join a))
  (β : SigmaBooleanEvaluation Z C join)

/-- The Boolean fibers of an injective list of values cover the algebra
and determine every cut of the evaluated finite coordinate. -/
theorem finiteCoordinate_fibers {ι : Type*} [Countable ι] [Nonempty ι]
    (Q : Z → ℝ) (hQ : Measurable Q) (c : ι → ℝ) (hc : Function.Injective c)
    (hvalues : ∀ z, Q z ∈ range c) :
    let a i := β.value (Q ⁻¹' {c i}) (hQ (measurableSet_singleton _))
    (Pairwise fun i j => Disjoint (a i) (a j)) ∧ IsLUB (range a) ⊤ ∧
      ∀ q : ℚ, IsLUB (range fun i => if (q : ℝ) < c i then a i else ⊥)
        ((coordinateScalar β hjoin Q hQ).toRational.cut q) := by
  classical
  let A (i : ι) := Q ⁻¹' {c i}
  have hA (i : ι) : MeasurableSet (A i) := hQ (measurableSet_singleton _)
  let a (i : ι) := β.value (A i) (hA i)
  have hcover : (⋃ i, A i) = univ := eq_univ_of_forall fun z => by
    obtain ⟨i, hi⟩ := hvalues z
    exact mem_iUnion.mpr ⟨i, hi.symm⟩
  refine ⟨?_, ?_, fun q => ?_⟩
  · intro i j hij
    have he : A i ∩ A j = ∅ := eq_empty_iff_forall_notMem.mpr fun _ ⟨hi, hj⟩ =>
      hij (hc ((mem_singleton_iff.mp hi).symm.trans (mem_singleton_iff.mp hj)))
    have hevent : β.value (A i ∩ A j) ((hA i).inter (hA j)) = ⊥ := by
      simpa only [he] using β.map_empty
    exact disjoint_iff.mpr ((β.map_inter hjoin _ _ (hA i) (hA j)).symm.trans hevent)
  · simpa only [a, hcover, β.map_univ] using coordinate_isLUB_iUnion β hjoin A hA
  · let B (i : ι) := if (q : ℝ) < c i then A i else ∅
    have hB (i : ι) : MeasurableSet (B i) := by
      by_cases hi : (q : ℝ) < c i <;> simp [B, hi, hA]
    have hb (i : ι) : β.value (B i) (hB i) = if (q : ℝ) < c i then a i else ⊥ := by
      by_cases hi : (q : ℝ) < c i
      · simp only [B, if_pos hi, a]
      · simpa only [B, if_neg hi] using β.map_empty
    have he : (⋃ i, B i) = Q ⁻¹' Ioi (q : ℝ) := by
      ext z
      simp only [mem_iUnion, mem_preimage, mem_Ioi]
      constructor
      · rintro ⟨i, hi⟩
        by_cases h : (q : ℝ) < c i
        · have hm : Q z = c i := mem_singleton_iff.mp (by simpa only [B, if_pos h] using hi)
          exact hm ▸ h
        · simp only [B, if_neg h, mem_empty_iff_false] at hi
      · intro hz
        obtain ⟨i, hi⟩ := hvalues z
        exact ⟨i, by
          simpa only [B, if_pos (hi ▸ hz)] using (mem_singleton_iff.mpr hi.symm : z ∈ A i)⟩
    have h := coordinate_isLUB_iUnion β hjoin B hB
    rw [funext hb] at h
    change IsLUB _ (β.value (Q ⁻¹' Ioi (q : ℝ)) (hQ measurableSet_Ioi))
    simpa only [← he] using h

end

end NakanoLattices
