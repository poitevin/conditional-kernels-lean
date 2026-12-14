import NakanoLattices.MeasureAlgebras.BooleanEventDistribution

/-! Piecewise Borel evaluation on a finite partition of the original algebra. -/

namespace NakanoLattices

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {C Z W ι : Type*} [CompleteBooleanAlgebra C] [MeasurableSpace Z]
  [MeasurableSpace W] [Fintype ι]

local notation "joinSeq" => fun a : ℕ → C => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup

/-- Evaluate a Borel map separately on each cell of an original finite
partition, and join the resulting events. -/
def partitionedCoordinateEvaluation
    (β : SigmaBooleanEvaluation Z C joinSeq) (a : ι → C)
    (hd : Pairwise fun i j => Disjoint (a i) (a j)) (htop : (⨆ i, a i) = ⊤)
    (f : ι → Z → W) (hf : ∀ i, Measurable (f i)) : SigmaBooleanEvaluation W C joinSeq where
  value S hS := ⨆ i, a i ⊓ β.value (f i ⁻¹' S) (hf i hS)
  map_empty := by simp [β.map_empty]
  map_compl S hS := by
    have he (i : ι) : β.value (f i ⁻¹' Sᶜ) (hf i hS.compl) =
        (β.value (f i ⁻¹' S) (hf i hS))ᶜ := (β.comap (f i) (hf i)).map_compl S hS
    simp only [he]
    let b i := β.value (f i ⁻¹' S) (hf i hS)
    change (⨆ i, a i ⊓ (b i)ᶜ) = (⨆ i, a i ⊓ b i)ᶜ
    symm
    apply compl_unique
    · apply disjoint_iff.mp
      rw [iSup_disjoint_iff]
      intro i
      rw [disjoint_iSup_iff]
      intro j
      by_cases h : i = j
      · subst j
        exact disjoint_compl_right.mono inf_le_right inf_le_right
      · exact (hd h).mono inf_le_left inf_le_left
    · apply top_unique
      rw [← htop]
      apply iSup_le
      intro i
      have hsplit : a i = (a i ⊓ b i) ⊔ (a i ⊓ (b i)ᶜ) := sup_inf_inf_compl.symm
      rw [hsplit]
      exact sup_le_sup (le_iSup (fun j => a j ⊓ b j) i)
        (le_iSup (fun j => a j ⊓ (b j)ᶜ) i)
  map_iUnion S hS := by
    have he (i : ι) :
        β.value (f i ⁻¹' ⋃ n, S n) (hf i (MeasurableSet.iUnion hS)) =
          ⨆ n, β.value (f i ⁻¹' S n) (hf i (hS n)) :=
      (β.comap (f i) (hf i)).map_iUnion S hS
    simp only [he, inf_iSup_eq]
    exact iSup_comm

private theorem mass_iSup_finite
    (m : BooleanSigmaMeasureData C joinSeq) (a : ι → C)
    (hd : Pairwise fun i j => Disjoint (a i) (a j)) :
    m.mass (⨆ i, a i) = ∑ i, m.mass (a i) := by
  classical
  rw [← Finset.sup_univ_eq_iSup]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simpa only [Finset.sup_empty, Finset.sum_empty] using (m.mass_eq_zero_iff ⊥).mpr rfl
  | @insert i s hi ih =>
    have hdis : Disjoint (a i) (s.sup a) :=
      Finset.disjoint_sup_right.mpr fun j hj => hd (fun hij => hi (hij ▸ hj))
    rw [Finset.sup_insert, Finset.sum_insert hi, booleanMeasureMass_sup_of_disjoint joinSeq joinLUB m hdis, ih]

/-- The distribution of a piecewise Borel evaluation is the sum of the
pushforwards of the original event distributions. -/
theorem coordinateDistribution_partitionedCoordinateEvaluation
    (β : SigmaBooleanEvaluation Z C joinSeq) (m : BooleanSigmaMeasureData C joinSeq) (a : ι → C)
    (hd : Pairwise fun i j => Disjoint (a i) (a j)) (htop : (⨆ i, a i) = ⊤)
    (f : ι → Z → W) (hf : ∀ i, Measurable (f i)) :
    coordinateDistribution (partitionedCoordinateEvaluation β a hd htop f hf) joinLUB m =
      ∑ i, Measure.map (f i) (coordinateEventDistribution β m (a i)) := by
  ext S hS
  rw [coordinateDistribution_apply _ _ _ hS, Measure.finset_sum_apply]
  simp_rw [Measure.map_apply (hf _) hS, coordinateEventDistribution_apply β m _ (hf _ hS)]
  exact mass_iSup_finite m _ (fun i j hij => (hd hij).mono inf_le_left inf_le_left)

end
end NakanoLattices
