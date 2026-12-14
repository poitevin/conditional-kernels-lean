import NakanoLattices.ParameterBands.Support

namespace NakanoLattices.BooleanNakanoSpace

open GurarijBanachLattice Set
open scoped BigOperators ENNReal

noncomputable section

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joins" => fun a : ℕ → _ => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup

variable {μ : BooleanSigmaMeasureData C (fun a : ℕ → C => ⨆ n, a n)}
  {p : BooleanNakanoExponent (fun a : ℕ → C => ⨆ n, a n) (fun _ => isLUB_iSup)}

local notation "X" => BooleanNakanoSpace μ p
local notation "σ" => fun x : X => booleanScalarSupport joins joinLUB (BooleanNakanoSpace.scalar x)

/-- Lemma 4.2(i). The Lean summands start at index zero with coefficient 1/2. -/
theorem paper_positive_sum (Y : ClosedBanachSublattice X) (g : ℕ → X) (hg : ∀ j, g j ∈ Y) :
    HasSum (positiveSupportSummand g) (positiveSupportSum g) ∧
    0 ≤ positiveSupportSum g ∧ positiveSupportSum g ∈ Y ∧
    σ (positiveSupportSum g) = ⨆ n, σ (g n) :=
  ⟨(summable_positiveSupportSummand g).hasSum, positiveSupportSum_nonneg g, positiveSupportSum_mem Y g hg,
    booleanScalarSupport_positiveSupportSum joins joinLUB (fun x : X => x.scalar)
      (fun _ _ h => scalar_le_iff.mpr h) scalar_abs eventProjectionMap
      (fun a x => eventProjection_eq_self_iff a x) g⟩

/-- Lemma 4.2(ii). Select indices in the given family, including the empty family. -/
theorem paper_countable_subfamily (S : Set X) (w : X) :
    ∃ J : Set S, J.Countable ∧
      σ w ⊓ (⨆ i : J, σ i.1.1) = σ w ⊓ parameterSupport S := by
  letI : CompleteBooleanAlgebra (Iic (σ w)) := principalIdealCompleteBooleanAlgebra _
  let piece (i : S) : Iic (σ w) := ⟨σ w ⊓ σ i.1, inf_le_left⟩
  obtain ⟨J, hJ, d, hd, hdJ⟩ := exists_countable_isLUB _ (fun _ => isLUB_iSup)
    (conditionalScaleSupportMeasure w)
    (lt_top_iff_ne_top.mpr (conditionalScaleSupportMeasure_finite w)) piece
  refine ⟨J, hJ, ?_⟩
  have hh : range (fun i : J => piece i.1) = piece '' J := by
    exact (range_comp piece (Subtype.val : J → S)).trans (by rw [Subtype.range_coe])
  rw [← hh] at hdJ
  have he : (⨆ i : J, piece i.1) = ⨆ i, piece i :=
    (isLUB_iSup.unique hdJ).trans (hd.unique isLUB_iSup)
  have h := congrArg Subtype.val he
  simp only [Set.Iic.coe_iSup, piece, ← inf_iSup_eq] at h
  exact h

end
end NakanoLattices.BooleanNakanoSpace
