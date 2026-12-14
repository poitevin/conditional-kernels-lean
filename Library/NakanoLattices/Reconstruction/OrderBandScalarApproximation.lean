import NakanoLattices.Reconstruction.OrderBandSimpleApproximation

/-! Lifting simple scalar approximations to the original principal band. -/

namespace NakanoLattices.BandEvents

open Axioms2 ConditionalKernelsNondividing GurarijBanachLattice MeasureTheory Set

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ConditionallyCompleteLattice E] [RealBanachLattice E]

attribute [local instance] orderCompleteBooleanAlgebra

local notation "S" => IntrinsicRationalScalar (BandEvents E) ⊥ ⊤
local notation "joins" => fun a : ℕ → BandEvents E => ⨆ n, a n
local notation "joinsLUB" => fun _ => isLUB_iSup

/-- Every nonnegative scalar below the coordinates of a band vector lifts to
the original band, by taking the supremum of its simple preimages. -/
theorem exists_cutScalar_eq_of_nonnegative_le (u : E) (hu : 0 ≤ u)
    (hweak : ∀ y : E, LatticeDisjoint y u → y = 0) {f : S} {y : E}
    (hf : booleanScalarConst joins joinsLUB 0 ≤ f) (hy : f ≤ cutScalar u hu hweak y) :
    ∃ x : E, 0 ≤ x ∧ x ≤ y ∧ cutScalar u hu hweak x = f := by
  obtain ⟨x, hx, _, hsup⟩ := exists_monotoneSimple_preimages u hu hweak f hf
  have hb : BddAbove (range x) := by
    refine ⟨y, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (cutScalar_le_iff u hu hweak _ _).mp ((hsup.1 (mem_range_self n)).trans hy)
  let v := ⨆ n, x n
  have hv : IsLUB (range x) v := isLUB_ciSup hb
  refine ⟨v, ((hx 0).nonneg hu).trans (hv.1 (mem_range_self 0)), hv.2 ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact (cutScalar_le_iff u hu hweak _ _).mp ((hsup.1 (mem_range_self n)).trans hy)
  · exact (orderCoordinates_isLUB u hu hweak x hv).unique hsup

/-- The image of the cut coordinates contains every scalar between two image
scalars. Translate the lower endpoint to zero and lift the nonnegative difference. -/
theorem exists_cutScalar_eq_of_le_of_le (u : E) (hu : 0 ≤ u)
    (hweak : ∀ w : E, LatticeDisjoint w u → w = 0) {f : S} {x y : E}
    (hlo : cutScalar u hu hweak x ≤ f) (hhi : f ≤ cutScalar u hu hweak y) :
    ∃ z : E, x ≤ z ∧ z ≤ y ∧ cutScalar u hu hweak z = f := by
  let a : Fin 3 → S := ![cutScalar u hu hweak x, f, cutScalar u hu hweak y]
  let β := intrinsicJointBorel joins joinsLUB a
  let X : (Fin 3 → ℝ) → ℝ := Function.eval 0
  let F : (Fin 3 → ℝ) → ℝ := Function.eval 1
  let Y : (Fin 3 → ℝ) → ℝ := Function.eval 2
  have hX : Measurable X := measurable_pi_apply 0
  have hF : Measurable F := measurable_pi_apply 1
  have hY : Measurable Y := measurable_pi_apply 2
  let Q (g : (Fin 3 → ℝ) → ℝ) (hg : Measurable g) := (coordinateScalar β joinsLUB g hg).toRational
  have hx : Q X hX = cutScalar u hu hweak x :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut joins joinsLUB a 0)
  have hf : Q F hF = f :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut joins joinsLUB a 1)
  have hy : Q Y hY = cutScalar u hu hweak y :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut joins joinsLUB a 2)
  have hlow : Q X hX ≤ Q F hF := by rwa [hx, hf]
  have hupp : Q F hF ≤ Q Y hY := by rwa [hf, hy]
  have hnonneg : booleanScalarConst joins joinsLUB 0 ≤ Q (fun z => F z - X z) (hF.sub hX) := by
    rw [booleanScalarConst_coordinate joins joinsLUB β]
    apply (coordinateScalar_le_iff joins joinsLUB β _ _ _ _).mpr
    refine Eq.trans ?_ ((coordinateScalar_le_iff joins joinsLUB β X F hX hF).mp hlow)
    congr 1
    ext z
    change F z - X z < 0 ↔ F z < X z
    exact sub_neg
  have hdiff : Q (fun z => Y z - X z) (hY.sub hX) = cutScalar u hu hweak (y - x) := by
    rw [cutScalar_sub, ← hy, ← hx, booleanScalarSub_coordinate]
  have hbound : Q (fun z => F z - X z) (hF.sub hX) ≤ cutScalar u hu hweak (y - x) := by
    rw [← hdiff]
    apply (coordinateScalar_le_iff joins joinsLUB β _ _ _ _).mpr
    refine Eq.trans ?_ ((coordinateScalar_le_iff joins joinsLUB β F Y hF hY).mp hupp)
    congr 1
    ext z
    change Y z - X z < F z - X z ↔ Y z < F z
    exact sub_lt_sub_iff_right _
  obtain ⟨v, hv, hvle, hvc⟩ := exists_cutScalar_eq_of_nonnegative_le u hu hweak hnonneg hbound
  refine ⟨x + v, le_add_of_nonneg_right hv, ?_, ?_⟩
  · exact (add_comm x v).trans_le (le_sub_iff_add_le.mp hvle)
  · rw [cutScalar_add, ← hx, hvc, booleanScalarAdd_coordinate, ← hf]
    apply IntrinsicRationalScalar.ext
    intro q
    change β.value ((fun z => X z + (F z - X z)) ⁻¹' Ioi (q : ℝ))
        ((hX.add (hF.sub hX)) measurableSet_Ioi) = β.value (F ⁻¹' Ioi (q : ℝ)) (hF measurableSet_Ioi)
    congr 1
    ext z
    have hz : X z + (F z - X z) = F z := by ring
    simp only [mem_preimage, mem_Ioi, hz]

end
end NakanoLattices.BandEvents
