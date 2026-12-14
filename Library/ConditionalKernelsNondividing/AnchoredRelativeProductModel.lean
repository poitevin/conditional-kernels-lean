import ConditionalKernelsNondividing.AnchoredExtensionConditioning
import Axioms2.LocalizedNecessity
import ConditionalKernelsNondividing.AnchoredRelativeProduct
import ConditionalKernelsNondividing.LocalizableMeasures
import ConditionalKernelsNondividing.MeasurePreservingBase
import ContinuousLogic.ModelCompletion

/-! Modelhood of the anchored relative product and ratio necessity. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter MeasureTheory Nakano.Analysis Nakano.ContinuousLogic Set
open Axioms2.SigmaMeasure
open scoped ENNReal

universe v

variable {Ω : Type v} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {p : Exponent Ω} {μ : Measure Ω}

variable [StandardBorelSpace Ω] [Nonempty Ω]
  (a : p.Space μ) (hm : m ≤ mΩ)

local instance : IsFiniteMeasure (anchorMeasure μ p a.1) :=
  isFiniteMeasure_anchorMeasure a.property

instance [IsFiniteMeasure μ] : IsFiniteMeasure (anchorProductMeasure a hm) where
  measure_univ_lt_top := by
    rw [anchorProductMeasure, measure_apply _ MeasurableSet.univ, tsum_bool, preimage_univ, preimage_univ]
    have h₀ : anchorProductMeasures a hm false univ < ∞ := by
      change relativeProduct hm (anchorMeasure μ p a.1) (conditionalKernel m (anchorMeasure μ p a.1) id)
        univ < ∞
      exact measure_lt_top _ _
    have h₁ : anchorProductMeasures a hm true univ < ∞ := by
      change anchorComplementMeasure a univ < ∞
      unfold anchorComplementMeasure
      exact measure_lt_top _ _
    exact ENNReal.add_lt_top.mpr ⟨h₀, h₁⟩

/-- The two fibers of the anchored relative product are atomless when
the ambient measure is atomless. -/
theorem isAtomlessMeasure_anchorProductMeasure (hμ : IsAtomlessMeasure μ) :
    IsAtomlessMeasure (anchorProductMeasure a hm) :=
  isAtomlessMeasure_anchorExtension a (anchorProductMeasures a hm false)
    (measurePreserving_relativeProduct_copies (μ := anchorMeasure μ p a.1) hm).1 hμ

/-- The weighted product fiber is finite, and the shared complement
inherits its strict localization from the original measure. -/
noncomputable def anchorProductStrictLocalization (D : Axioms2.StrictLocalization μ) :
    Axioms2.StrictLocalization (anchorProductMeasure a hm) := by
  let ρ : Measure (Ω × Ω) := relativeProduct hm (anchorMeasure μ p a.1)
    (conditionalKernel m (anchorMeasure μ p a.1) id)
  letI : IsFiniteMeasure ρ := by
    dsimp only [ρ]
    infer_instance
  exact anchorExtensionStrictLocalization a ρ D

/-- The anchored product and the ambient space have the same null exponent
events. The weighted part detects the support and the shared fiber detects
its complement. -/
theorem anchorProductMeasure_exponent_preimage_eq_zero_iff {s : Set ℝ} (hs : MeasurableSet s) :
    anchorProductMeasure a hm (anchorProductExponent p ⁻¹' s) = 0 ↔ μ (p ⁻¹' s) = 0 :=
  anchorExtensionMeasure_exponent_preimage_eq_zero_iff a (anchorProductMeasures a hm false)
    (measurePreserving_relativeProduct_copies (μ := anchorMeasure μ p a.1) hm).1 hs

/-- The anchored relative product retains the essential exponent range. -/
theorem hasEssentialRange_anchorProduct_iff (K : Set ℝ) :
    (anchorProductExponent p).HasEssentialRange (anchorProductMeasure a hm) K ↔
      p.HasEssentialRange μ K :=
  hasEssentialRange_anchorExtension_iff a (anchorProductMeasures a hm false)
    (measurePreserving_relativeProduct_copies (μ := anchorMeasure μ p a.1) hm).1 K

variable {parameters : LanguageParameters}
  {interval : WeightedDefect.ExponentInterval}

/-- The glued presentation and the ambient presentation are models of the
same scheduled Nakano theory. -/
theorem anchoredRelativeProduct_standard_models [IsFiniteMeasure μ] (hparameters : parameters.Compatible p)
    (hμ : IsAtomlessMeasure μ) (hinterval : interval.Contains p)
    (hessential : p.HasEssentialRange μ (Icc interval.lower interval.upper)) :
    Theory.Models (Axioms2.theory parameters interval)
        (standardNakanoStructure parameters p μ hparameters).toPrestructure ∧
      Theory.Models (Axioms2.theory parameters interval)
        (standardNakanoStructure parameters (anchorProductExponent p) (anchorProductMeasure a hm)
          hparameters).toPrestructure :=
  ⟨Axioms2.finite_standard_models parameters interval p μ hμ hparameters hinterval hessential,
    Axioms2.finite_standard_models parameters interval (anchorProductExponent p)
      (anchorProductMeasure a hm) (isAtomlessMeasure_anchorProductMeasure a hm hμ)
      hparameters hinterval ((hasEssentialRange_anchorProduct_iff a hm _).mpr hessential)⟩

/-- The anchored relative product over a strictly localizable base
models the same theory as the original presentation. -/
theorem anchoredRelativeProduct_standard_models_of_strictLocalization
    (hparameters : parameters.Compatible p) (D : Axioms2.StrictLocalization μ)
    (hμ : IsAtomlessMeasure μ) (hinterval : interval.Contains p)
    (hessential : p.HasEssentialRange μ (Icc interval.lower interval.upper)) :
    Theory.Models (Axioms2.theory parameters interval)
        (standardNakanoStructure parameters p μ hparameters).toPrestructure ∧
      Theory.Models (Axioms2.theory parameters interval)
        (standardNakanoStructure parameters (anchorProductExponent p) (anchorProductMeasure a hm)
          hparameters).toPrestructure :=
  ⟨Axioms2.strictlyLocalizable_standard_models parameters p μ hparameters D interval hμ hinterval hessential,
    Axioms2.strictlyLocalizable_standard_models parameters (anchorProductExponent p) (anchorProductMeasure a hm)
      hparameters (anchorProductStrictLocalization a hm D) interval
      (isAtomlessMeasure_anchorProductMeasure a hm hμ) hinterval
      ((hasEssentialRange_anchorProduct_iff a hm _).mpr hessential)⟩

private theorem exists_anchoredRelativeProduct_elementaryEmbeddings_of_models
    (hparameters : parameters.Compatible p) (ha : 0 ≤ a)
    (hM : Theory.Models (Axioms2.theory parameters interval)
      (standardNakanoStructure parameters p μ hparameters).toPrestructure)
    (hN : Theory.Models (Axioms2.theory parameters interval)
      (standardNakanoStructure parameters (anchorProductExponent p) (anchorProductMeasure a hm)
        hparameters).toPrestructure)
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (hp : ∃ r : Ω → ℝ, Measurable[m] r ∧ r =ᵐ[anchorMeasure μ p a.1] (p : Ω → ℝ)) :
    let M := standardNakanoStructure parameters p μ hparameters
    let N := standardNakanoStructure parameters (anchorProductExponent p) (anchorProductMeasure a hm)
      hparameters
    ∃ L R : ElementaryEmbedding M.toPrestructure N.toPrestructure,
      ∀ n (f : M.Carrier n), L n f = R n f ↔
        ∃ r : Ω → ℝ, Measurable[m] r ∧ r =ᵐ[anchorMeasure μ p a.1] fun ω => f.1.1 ω / a.1 ω := by
  obtain ⟨L, R, hagree⟩ := exists_anchoredRelativeProduct_embeddings a hm hparameters ha hp
  exact ⟨⟨L, hqe.isElementary hM hN L⟩, ⟨R, hqe.isElementary hM hN R⟩, hagree⟩

/-- With uniform quantifier elimination, the two embeddings into the
anchored relative product are elementary. -/
theorem exists_anchoredRelativeProduct_elementaryEmbeddings [IsFiniteMeasure μ]
    (hparameters : parameters.Compatible p) (ha : 0 ≤ a)
    (hμ : IsAtomlessMeasure μ) (hinterval : interval.Contains p)
    (hessential : p.HasEssentialRange μ (Icc interval.lower interval.upper))
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (hp : ∃ r : Ω → ℝ, Measurable[m] r ∧ r =ᵐ[anchorMeasure μ p a.1] (p : Ω → ℝ)) :
    let M := standardNakanoStructure parameters p μ hparameters
    let N := standardNakanoStructure parameters (anchorProductExponent p) (anchorProductMeasure a hm)
      hparameters
    ∃ L R : ElementaryEmbedding M.toPrestructure N.toPrestructure,
      ∀ n (f : M.Carrier n), L n f = R n f ↔
        ∃ r : Ω → ℝ, Measurable[m] r ∧ r =ᵐ[anchorMeasure μ p a.1] fun ω => f.1.1 ω / a.1 ω := by
  obtain ⟨hM, hN⟩ := anchoredRelativeProduct_standard_models a hm hparameters hμ hinterval hessential
  exact exists_anchoredRelativeProduct_elementaryEmbeddings_of_models a hm hparameters ha hM hN hqe hp

private theorem measurable_ratio_of_mem_definableClosure_of_models
    (hparameters : parameters.Compatible p) (ha : 0 ≤ a)
    (hM : Theory.Models (Axioms2.theory parameters interval)
      (standardNakanoStructure parameters p μ hparameters).toPrestructure)
    (hN : Theory.Models (Axioms2.theory parameters interval)
      (standardNakanoStructure parameters (anchorProductExponent p) (anchorProductMeasure a hm)
        hparameters).toPrestructure)
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (hp : ∃ r : Ω → ℝ, Measurable[m] r ∧ r =ᵐ[anchorMeasure μ p a.1] (p : Ω → ℝ)) :
    let M := standardNakanoStructure parameters p μ hparameters
    ∀ (A : ∀ n, Set (M.Carrier n)),
      (∀ n (x : M.Carrier n), x ∈ A n →
        ∃ r : Ω → ℝ, Measurable[m] r ∧ r =ᵐ[anchorMeasure μ p a.1] fun ω => x.1.1 ω / a.1 ω) →
      ∀ n (f : M.Carrier n), f ∈ definableClosure M A n →
        ∃ r : Ω → ℝ, Measurable[m] r ∧ r =ᵐ[anchorMeasure μ p a.1] fun ω => f.1.1 ω / a.1 ω := by
  dsimp only
  intro A hA n f hf
  obtain ⟨L, R, hagree⟩ :=
    exists_anchoredRelativeProduct_elementaryEmbeddings_of_models a hm hparameters ha hM hN hqe hp
  apply (hagree n f).mp
  exact elementaryEmbeddings_eq_of_mem_definableClosure L R
    (fun k x hx => (hagree k x).mpr (hA k x hx)) hf

include hm in
/-- Uniform quantifier elimination makes the glued copies elementary.
Definability over parameters with measurable ratios supplies the same
weighted ratio measurability in the finite ambient Nakano space. -/
theorem measurable_ratio_of_mem_definableClosure_of_quantifierElimination [IsFiniteMeasure μ]
    (hparameters : parameters.Compatible p) (ha : 0 ≤ a)
    (hμ : IsAtomlessMeasure μ) (hinterval : interval.Contains p)
    (hessential : p.HasEssentialRange μ (Icc interval.lower interval.upper))
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (hp : ∃ r : Ω → ℝ, Measurable[m] r ∧ r =ᵐ[anchorMeasure μ p a.1] (p : Ω → ℝ)) :
    let M := standardNakanoStructure parameters p μ hparameters
    ∀ (A : ∀ n, Set (M.Carrier n)),
      (∀ n (x : M.Carrier n), x ∈ A n →
        ∃ r : Ω → ℝ, Measurable[m] r ∧ r =ᵐ[anchorMeasure μ p a.1] fun ω => x.1.1 ω / a.1 ω) →
      ∀ n (f : M.Carrier n), f ∈ definableClosure M A n →
        ∃ r : Ω → ℝ, Measurable[m] r ∧ r =ᵐ[anchorMeasure μ p a.1] fun ω => f.1.1 ω / a.1 ω := by
  obtain ⟨hM, hN⟩ := anchoredRelativeProduct_standard_models a hm hparameters hμ hinterval hessential
  exact measurable_ratio_of_mem_definableClosure_of_models a hm hparameters ha hM hN hqe hp

include hm in
/-- Ratio necessity over a strictly localizable standard Borel base. The
weighted anchor fiber has finite measure even when the ambient measure is infinite. -/
theorem measurable_ratio_of_mem_definableClosure_of_strictLocalization
    (hparameters : parameters.Compatible p) (D : Axioms2.StrictLocalization μ) (ha : 0 ≤ a)
    (hμ : IsAtomlessMeasure μ) (hinterval : interval.Contains p)
    (hessential : p.HasEssentialRange μ (Icc interval.lower interval.upper))
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (hp : ∃ r : Ω → ℝ, Measurable[m] r ∧ r =ᵐ[anchorMeasure μ p a.1] (p : Ω → ℝ)) :
    let M := standardNakanoStructure parameters p μ hparameters
    ∀ (A : ∀ n, Set (M.Carrier n)),
      (∀ n (x : M.Carrier n), x ∈ A n →
        ∃ r : Ω → ℝ, Measurable[m] r ∧ r =ᵐ[anchorMeasure μ p a.1] fun ω => x.1.1 ω / a.1 ω) →
      ∀ n (f : M.Carrier n), f ∈ definableClosure M A n →
        ∃ r : Ω → ℝ, Measurable[m] r ∧ r =ᵐ[anchorMeasure μ p a.1] fun ω => f.1.1 ω / a.1 ω := by
  obtain ⟨hM, hN⟩ := anchoredRelativeProduct_standard_models_of_strictLocalization
    a hm hparameters D hμ hinterval hessential
  exact measurable_ratio_of_mem_definableClosure_of_models a hm hparameters ha hM hN hqe hp

/-- A definable vector has a measurable ratio over the concrete σ-algebra
generated by the anchor support, exponent trace and named parameter ratios. -/
theorem measurable_ratio_of_mem_definableClosure_anchorConditioning [IsFiniteMeasure μ]
    (hparameters : parameters.Compatible p) (ha : 0 ≤ a)
    (hμ : IsAtomlessMeasure μ) (hinterval : interval.Contains p)
    (hessential : p.HasEssentialRange μ (Icc interval.lower interval.upper))
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (A : ∀ n : BallRadius, Set (ClosedBall (p.Space μ) n))
    {n : BallRadius} {f : ClosedBall (p.Space μ) n}
    (hf : f ∈ definableClosure (standardNakanoStructure parameters p μ hparameters) A n) :
    let b : (Σ k, A k) → Ω → ℝ := fun i ω => i.2.1.1.1 ω
    ∃ r : Ω → ℝ, Measurable[anchorConditioning a.1 p b] r ∧
      r =ᵐ[anchorMeasure μ p a.1] fun ω => f.1.1 ω / a.1 ω := by
  let b : (Σ k, A k) → Ω → ℝ := fun i ω => i.2.1.1.1 ω
  have hle : anchorConditioning a.1 p b ≤ mΩ :=
    anchorConditioning_le_ambient a.1.measurable p.measurable_toFun fun i => i.2.1.1.1.measurable
  have hp := exists_measurable_anchorExponent_ae a ha b
  exact measurable_ratio_of_mem_definableClosure_of_quantifierElimination
    a hle hparameters ha hμ hinterval hessential hqe hp A
    (fun k x hx => ⟨_, measurable_anchorRatio a.1 p b ⟨k, ⟨x, hx⟩⟩, ae_eq_rfl⟩) n f hf

/-- The concrete parameter-ratio algebra on any nonnegative anchor
contains the ratios of definable vectors over a strictly localizable base. -/
theorem measurable_ratio_of_mem_definableClosure_anchorConditioning_of_strictLocalization
    (hparameters : parameters.Compatible p) (D : Axioms2.StrictLocalization μ) (ha : 0 ≤ a)
    (hμ : IsAtomlessMeasure μ) (hinterval : interval.Contains p)
    (hessential : p.HasEssentialRange μ (Icc interval.lower interval.upper))
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (A : ∀ n : BallRadius, Set (ClosedBall (p.Space μ) n))
    {n : BallRadius} {f : ClosedBall (p.Space μ) n}
    (hf : f ∈ definableClosure (standardNakanoStructure parameters p μ hparameters) A n) :
    let b : (Σ k, A k) → Ω → ℝ := fun i ω => i.2.1.1.1 ω
    ∃ r : Ω → ℝ, Measurable[anchorConditioning a.1 p b] r ∧
      r =ᵐ[anchorMeasure μ p a.1] fun ω => f.1.1 ω / a.1 ω := by
  let b : (Σ k, A k) → Ω → ℝ := fun i ω => i.2.1.1.1 ω
  have hle : anchorConditioning a.1 p b ≤ mΩ :=
    anchorConditioning_le_ambient a.1.measurable p.measurable_toFun fun i => i.2.1.1.1.measurable
  exact measurable_ratio_of_mem_definableClosure_of_strictLocalization
    a hle hparameters D ha hμ hinterval hessential hqe (exists_measurable_anchorExponent_ae a ha b) A
    (fun k x hx => ⟨_, measurable_anchorRatio a.1 p b ⟨k, ⟨x, hx⟩⟩, ae_eq_rfl⟩) n f hf

end ConditionalKernelsNondividing
