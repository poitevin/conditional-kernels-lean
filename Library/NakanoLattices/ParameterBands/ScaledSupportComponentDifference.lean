import NakanoLattices.ParameterBands.SupportComponents

/-! A scaled signed difference of two components in one exponent band. -/

namespace NakanoLattices.BooleanNakanoSpace

open GurarijBanachLattice MeasureTheory Set
open scoped ENNReal symmDiff

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

variable {C : Type*} [CompleteBooleanAlgebra C]
  {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}

local notation "joins" => fun f : ℕ → _ => ⨆ n, f n
local notation "hjoins" => fun _ => isLUB_iSup
local notation "X" => BooleanNakanoSpace μ p
local notation "σ" => fun x : X => booleanScalarSupport joins hjoins x.scalar
local instance componentDifferenceSupport (e : C) : CompleteBooleanAlgebra (Iic e) :=
  principalIdealCompleteBooleanAlgebra e

/-- The absolute difference is the component on the original Boolean
symmetric difference. -/
theorem abs_sub_supportComponents (a : X) (ha : 0 ≤ a) (b c : Iic (σ a)) :
    |eventProjection b.1 a - eventProjection c.1 a| = eventProjection (b ∆ c).1 a := by
  have hd := sup_sub_inf_eq_abs_sub (eventProjection b.1 a) (eventProjection c.1 a)
  rw [← eventProjection_sup_events ha, ← eventProjection_inf_events ha, abs_sub_comm] at hd
  have hsplit := eventProjection_add_compl (b.1 ⊓ c.1) (eventProjection (b.1 ⊔ c.1) a)
  rw [eventProjection_comp_nonneg ha, eventProjection_comp_nonneg ha,
    inf_eq_left.mpr (inf_le_left.trans le_sup_left)] at hsplit
  have he : (b ∆ c).1 = (b.1 ⊓ c.1)ᶜ ⊓ (b.1 ⊔ c.1) := by
    rw [symmDiff_eq_sup_sdiff_inf, sdiff_eq]
    change (b.1 ⊔ c.1) ⊓ (σ a ⊓ (b.1 ⊓ c.1)ᶜ) = _
    rw [← inf_assoc, inf_eq_left.mpr (sup_le b.2 c.2), inf_comm]
  rw [← hd, he, ← hsplit, add_comm, add_sub_cancel_right]

/-- If the exponent is constant on the symmetric difference, its
weighted mass gives the modular at every positive scale. -/
theorem cutModular_smul_sub_supportComponents_of_exponent
    (a : X) (ha : 0 ≤ a) (b c : Iic (σ a)) (q t : ℝ) (ht : 0 < t)
    (h : b ∆ c ≤
      (booleanScalarEvaluation joins hjoins (conditionalScaleSupportExponent a)).value
        {q} (measurableSet_singleton q)) :
    cutModular (t • (eventProjection b.1 a - eventProjection c.1 a)) =
      ENNReal.ofReal (t ^ q) * (conditionalScaleSupportMeasure a).mass (b ∆ c) := by
  let z := eventProjection b.1 a - eventProjection c.1 a
  have habs : cutModular (t • z) = cutModular |t • z| := by
    rw [cutModular, cutModular, scalar_abs, booleanNakanoModular_abs]
  change cutModular (t • z) = _
  rw [habs, latticeAbs_smul_real, abs_of_pos ht, show |z| = _ from abs_sub_supportComponents a ha b c,
    cutModular_smul_eventProjection_eq_lintegral a (b ∆ c) t ht]
  let β := booleanScalarEvaluation joins hjoins (conditionalScaleSupportExponent a)
  let ν := conditionalScaleSupportMeasure a
  have hae := ae_mem_coordinateEventDistribution β ν (measurableSet_singleton q) h
  have heq : (fun r : ℝ => ENNReal.ofReal (t ^ r)) =ᵐ[coordinateEventDistribution β ν (b ∆ c)]
      fun _ => ENNReal.ofReal (t ^ q) :=
    hae.mono fun r hr => congrArg (fun s : ℝ => ENNReal.ofReal (t ^ s)) (mem_singleton_iff.mp hr)
  rw [lintegral_congr_ae heq, lintegral_const, coordinateEventDistribution_univ]

section CountableJoins

variable {cSup : (ℕ → C) → C} {hSup : ∀ f, IsLUB (range f) (cSup f)}
  {m : BooleanSigmaMeasureData C cSup} {p' : BooleanNakanoExponent cSup hSup}

/-- The scaled difference formula also applies with a prescribed countable
join operation. The exponent condition is stated in the ambient algebra. -/
theorem cutModular_smul_sub_eventProjections_of_exponent
    (a : BooleanNakanoSpace m p') (ha : 0 ≤ a) (b c : C)
    (hb : b ≤ booleanScalarSupport cSup hSup a.scalar)
    (hc : c ≤ booleanScalarSupport cSup hSup a.scalar)
    (q t : ℝ) (ht : 0 < t)
    (h : b ∆ c ≤ (booleanScalarEvaluation cSup hSup p'.scalar).value {q}
      (measurableSet_singleton q)) :
    cutModular (t • (eventProjection b a - eventProjection c a)) =
      ENNReal.ofReal (t ^ q) * booleanWeightedEventMass cSup hSup m
        (booleanNakanoPower cSup hSup a.scalar p'.scalar) (b ∆ c) := by
  have heq : cSup = (fun f : ℕ → C => ⨆ n, f n) :=
    funext fun f => (hSup f).unique isLUB_iSup
  subst cSup
  let e := booleanScalarSupport joins hjoins a.scalar
  let B : Iic e := ⟨b, hb⟩
  let D : Iic e := ⟨c, hc⟩
  have he : (B ∆ D).1 = b ∆ c := by
    rw [symmDiff_eq_sup_sdiff_inf, sdiff_eq]
    change (b ⊔ c) ⊓ (e ⊓ (b ⊓ c)ᶜ) = b ∆ c
    rw [← inf_assoc, inf_eq_left.mpr (sup_le hb hc), symmDiff_eq_sup_sdiff_inf, sdiff_eq]
  have hrel : B ∆ D ≤ (booleanScalarEvaluation joins hjoins (conditionalScaleSupportExponent a)).value
      {q} (measurableSet_singleton q) := by
    change (B ∆ D).1 ≤
      ((booleanScalarEvaluation joins hjoins (booleanScalarRestrict e p'.scalar)).value
        {q} (measurableSet_singleton q)).1
    rw [he, booleanScalarEvaluation_restrict_value joins hjoins e p'.scalar joins hjoins]
    exact le_inf (symmDiff_le_sup.trans (sup_le hb hc)) h
  have hh := cutModular_smul_sub_supportComponents_of_exponent a ha B D q t ht hrel
  rw [← cutModular_supportComponent, he, modular_eventProjection] at hh
  exact hh

end CountableJoins

end
end NakanoLattices.BooleanNakanoSpace
