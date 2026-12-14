import NakanoFoundations.EssentialRange
import NakanoLattices.QuantifierElimination.ModelDecomposition
import NakanoLattices.Reconstruction.ModelOrderBandAtomlessness
import NakanoLattices.Reconstruction

/-! The original Boolean presentation of a complete model of the compact atomless theory. -/

namespace NakanoLattices

open Axioms2 ConditionalKernelsNondividing ContinuousLogic GurarijBanachLattice MeasureTheory
  Nakano.ContinuousLogic Nakano.ContinuousLogic.NakanoTheory
  Nakano.ContinuousLogic.BanachLatticeTheory Set
open scoped ENNReal

noncomputable section

universe v

set_option autoImplicit false
set_option quotPrecheck false

attribute [local instance] modelOrderProductBandAlgebra

/-- A complete model has a many-ball presentation on the product of its
original order-defined principal-band algebras. -/
theorem exists_originalBooleanPresentation
    {K : CompactNakanoRange} {L : LanguageParameters}
    {P : Structure.{0, 0, 0, v} (nakanoSignature L)} [∀ n, CompleteSpace (P.Carrier n)]
    (hP : (atomlessCompactRangeTheory L K).Models P.toPrestructure)
    (hL : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀) :
    ∃ (C : Type v) (inst : CompleteBooleanAlgebra C),
      letI := inst
      ∃ (μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n))
        (p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup))
        (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀),
        (⟨p.lower, p.upper, p.one_le_lower, p.lower_le_upper⟩ :
          WeightedDefect.ExponentInterval) = K.enclosingInterval ∧
        (booleanScalarEvaluation (fun f : ℕ → C => ⨆ n, f n)
          (fun _ => isLUB_iSup) p.scalar).value K.values K.compact.measurableSet = ⊤ ∧
        K.values ⊆ sigmaBooleanEssentialRange
          (booleanScalarEvaluation (fun f : ℕ → C => ⨆ n, f n)
            (fun _ => isLUB_iSup) p.scalar) K.values ∧
        (∀ b : C, b ≠ ⊥ → ∃ c, c ≤ b ∧ c ≠ ⊥ ∧ μ.mass c < ∞) ∧
        (∀ b : C, b ≠ ⊥ → ∃ c, ⊥ < c ∧ c < b) ∧
        Nonempty (Isomorphism P.toPrestructure
          (BooleanNakanoSpace.originalBallStructure (m := μ) L hp).toPrestructure) := by
  let hR := atomlessCompactModel_reconstruction hP
  have hc : (compactContainmentTheory L (CompactContainmentPolynomials.choose K)).Models
      P.toPrestructure := fun φ hφ => hP φ (Or.inl (Or.inl (Or.inr hφ)))
  have hw : (compactWindowTheory L K).Models P.toPrestructure :=
    fun φ hφ => hP φ (Or.inl (Or.inr hφ))
  have hs : (fragmentationTheory L standardFragmentationGuardSchedule).Models P.toPrestructure :=
    fun φ hφ => hP φ (Or.inr hφ)
  let cover := modelOrderProductMaximalCover hR
  let C := ∀ i, modelOrderProductEvent hR cover i
  have hsplit (b : C) (hb : b ≠ ⊥) : ∃ c, ⊥ < c ∧ c < b := by
    classical
    obtain ⟨i, hi⟩ : ∃ i, b i ≠ ⊥ := by
      by_contra! h
      exact hb (funext h)
    obtain ⟨c, hc₀, hcb⟩ := modelOrderBand_exists_nonzero_proper_of_fragmentation hR hs
      (cover.generator i) (cover.nonneg i) (b i) hi
    refine ⟨Function.update b i c, bot_lt_iff_ne_bot.mpr ?_, lt_of_le_of_ne ?_ ?_⟩
    · intro h
      exact hc₀.ne' (by simpa only [Function.update_self] using congrFun h i)
    · intro j
      by_cases hji : j = i
      · subst j
        rw [Function.update_self]
        exact hcb.le
      · rw [Function.update_of_ne hji]
    · intro h
      exact hcb.ne (by simpa only [Function.update_self] using congrFun h i)
  let join : (ℕ → C) → C := booleanProductSup (fun _ f => ⨆ n, f n)
  have hj : ∀ f, IsLUB (range f) (join f) := isLUB_booleanProductSup (fun _ _ => isLUB_iSup)
  let hasPresentation (s : (ℕ → C) → C) : Prop :=
    ∀ hs : ∀ f, IsLUB (range f) (s f),
      ∃ (μ : BooleanSigmaMeasureData C s) (p : BooleanNakanoExponent s hs)
        (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀),
        (⟨p.lower, p.upper, p.one_le_lower, p.lower_le_upper⟩ :
          WeightedDefect.ExponentInterval) = K.enclosingInterval ∧
        (booleanScalarEvaluation s hs p.scalar).value K.values K.compact.measurableSet = ⊤ ∧
        K.values ⊆ sigmaBooleanEssentialRange (booleanScalarEvaluation s hs p.scalar) K.values ∧
        (∀ b : C, b ≠ ⊥ → ∃ c, c ≤ b ∧ c ≠ ⊥ ∧ μ.mass c < ∞) ∧
        (∀ b : C, b ≠ ⊥ → ∃ c, ⊥ < c ∧ c < b) ∧
        Nonempty (Isomorphism P.toPrestructure
          (BooleanNakanoSpace.originalBallStructure (m := μ) L hp).toPrestructure)
  have hhas : hasPresentation join := by
    intro hs
    refine ⟨modelOrderProductMeasure hR cover, modelOrderProductBoundedExponent hR cover,
      hL, rfl, ?_, ?_, modelOrderProductMeasure_semifinite hR cover, hsplit, ?_⟩
    · exact (modelOrderProduct_models_compactContainment_iff hR cover
        (CompactContainmentPolynomials.choose K)).mp hc
    · intro t ht
      exact ⟨ht, fun ε hε =>
        modelOrderProductExponent_ne_bot_of_compactWindow hR cover hw ht hε⟩
    · exact ⟨(reconstructedProductIsomorphism hR cover hL).comp
        (modelReconstructedModularIsomorphism hR)⟩
  have hjoin : join = fun f => ⨆ n, f n := funext fun f => (hj f).unique isLUB_iSup
  exact ⟨C, inferInstance, (hjoin ▸ hhas : hasPresentation (fun f => ⨆ n, f n))
    (fun _ => isLUB_iSup)⟩

end
end NakanoLattices
