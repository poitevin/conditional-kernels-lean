import NakanoLattices.Conditioning.ConditionalEventProbability

/-! The conditional CDF and its order limits on the original events. -/

namespace NakanoLattices

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joinSeq" => fun a : ℕ → C => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤
local notation "unary" => booleanScalarEvaluation joinSeq joinLUB
local notation "constS" => booleanScalarConst joinSeq joinLUB

private theorem value_iInf {X : Type*} [MeasurableSpace X]
    (β : SigmaBooleanEvaluation X C joinSeq) (A : ℕ → Set X) (hA : ∀ n, MeasurableSet (A n)) :
    β.value (⋂ n, A n) (MeasurableSet.iInter hA) = ⨅ n, β.value (A n) (hA n) := by
  calc
    _ = (β.value (⋃ n, (A n)ᶜ) (MeasurableSet.iUnion fun n => (hA n).compl))ᶜ := by
      rw [← β.map_compl]
      congr 1
      simp only [compl_iUnion, compl_compl]
    _ = _ := by
      rw [β.map_iUnion _ (fun n => (hA n).compl), compl_iSup]
      exact congrArg iInf (funext fun n =>
        (congrArg compl (β.map_compl (A n) (hA n))).trans (compl_compl _))

variable (μ : BooleanSigmaMeasureData C (fun a : ℕ → C => ⨆ n, a n))
  (hμ : μ.mass ⊤ ≠ ∞) (H : BooleanSubalgebra C)
  (hH : IsCountableSupClosed (fun a : ℕ → C => ⨆ n, a n) H)
  (Z : IntrinsicRationalScalar C ⊥ ⊤)

/-- The conditional expectation of the indicator of the original event
(Z\le r), for each real threshold (r). -/
def booleanConditionalCDF (r : ℝ) : Scalar :=
  booleanEventProbability μ hμ H hH ((unary Z).value (Iic r) measurableSet_Iic)

local notation "F" => booleanConditionalCDF μ hμ H hH Z

theorem booleanConditionalCDF_bounds (r : ℝ) : constS 0 ≤ F r ∧ F r ≤ constS 1 :=
  booleanEventProbability_bounds μ hμ H hH _

theorem booleanConditionalCDF_measurable (r : ℝ) (q : ℚ) : (F r).cut q ∈ H :=
  (booleanEventProbability_spec μ hμ H hH _).2.1 q

theorem booleanConditionalCDF_eventIntegral (r : ℝ) (c : C) (hc : c ∈ H) :
    booleanSignedEventIntegral μ (F r) c = (μ.mass (c ⊓ (unary Z).value (Iic r) measurableSet_Iic)).toReal :=
  booleanEventProbability_eventIntegral μ hμ H hH _ c hc

theorem booleanConditionalCDF_mono : Monotone F := by
  intro r s hrs
  exact booleanEventProbability_mono μ hμ H hH
    (coordinateValue_mono joinSeq joinLUB (unary Z) measurableSet_Iic measurableSet_Iic (Iic_subset_Iic.mpr hrs))

/-- Decreasing closed rays give the corresponding infimum of conditional
probabilities on the original algebra. -/
theorem booleanConditionalCDF_isGLB_of_antitone (r : ℕ → ℝ) (t : ℝ)
    (hr : Antitone r) (ht : IsGLB (range r) t) : IsGLB (range fun n => F (r n)) (F t) := by
  let A (n : ℕ) := Iic (r n)
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_Iic
  have he : (⋂ n, A n) = Iic t := by
    ext x
    simp only [mem_iInter, A, mem_Iic]
    constructor
    · intro hx
      exact ht.2 (by rintro _ ⟨n, rfl⟩; exact hx n)
    · intro hx n
      exact hx.trans (ht.1 (mem_range_self n))
  have hv : (unary Z).value (⋂ n, A n) (MeasurableSet.iInter hA) =
      (unary Z).value (Iic t) measurableSet_Iic := by congr 1
  have hanti : Antitone (fun n => (unary Z).value (A n) (hA n)) := by
    intro i j hij
    exact coordinateValue_mono joinSeq joinLUB (unary Z) (hA j) (hA i) (Iic_subset_Iic.mpr (hr hij))
  have h := booleanEventProbability_isGLB μ hμ H hH _ hanti
  rw [← value_iInf (unary Z) A hA, hv] at h
  exact h

/-- The CDF tends in the scalar order to one and zero at the respective
integer tails. -/
theorem booleanConditionalCDF_tails :
    IsLUB (range fun n : ℕ => F ((n : ℝ) + 1)) (constS 1) ∧
      IsGLB (range fun n : ℕ => F (-((n : ℝ) + 1))) (constS 0) := by
  constructor
  · let A (n : ℕ) := Iic ((n : ℝ) + 1)
    have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_Iic
    have he : (⋃ n, A n) = univ := by
      apply eq_univ_of_forall
      intro x
      obtain ⟨n, hn⟩ := exists_nat_ge x
      exact mem_iUnion.mpr ⟨n, hn.trans (le_add_of_nonneg_right zero_le_one)⟩
    have hv : (unary Z).value (⋃ n, A n) (MeasurableSet.iUnion hA) = ⊤ :=
      (show _ = (unary Z).value univ MeasurableSet.univ by congr 1).trans (unary Z).map_univ
    have hmono : Monotone (fun n => (unary Z).value (A n) (hA n)) := by
      intro i j hij
      apply coordinateValue_mono joinSeq joinLUB (unary Z) (hA i) (hA j) (Iic_subset_Iic.mpr ?_)
      exact add_le_add (show (i : ℝ) ≤ (j : ℝ) by exact_mod_cast hij) le_rfl
    have h := booleanEventProbability_isLUB μ hμ H hH _ hmono
    rw [← (unary Z).map_iUnion A hA, hv, booleanEventProbability_top] at h
    exact h
  · let A (n : ℕ) := Iic (-((n : ℝ) + 1))
    have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_Iic
    have he : (⋂ n, A n) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨n, hn⟩ := exists_nat_gt (-x)
      have hle : x ≤ -((n : ℝ) + 1) := mem_iInter.mp hx n
      linarith
    have hv : (unary Z).value (⋂ n, A n) (MeasurableSet.iInter hA) = ⊥ :=
      (show _ = (unary Z).value ∅ MeasurableSet.empty by congr 1).trans (unary Z).map_empty
    have hanti : Antitone (fun n => (unary Z).value (A n) (hA n)) := by
      intro i j hij
      apply coordinateValue_mono joinSeq joinLUB (unary Z) (hA j) (hA i) (Iic_subset_Iic.mpr ?_)
      exact neg_le_neg (add_le_add (show (i : ℝ) ≤ (j : ℝ) by exact_mod_cast hij) le_rfl)
    have h := booleanEventProbability_isGLB μ hμ H hH _ hanti
    rw [← value_iInf (unary Z) A hA, hv, booleanEventProbability_bot] at h
    exact h

end
end NakanoLattices
