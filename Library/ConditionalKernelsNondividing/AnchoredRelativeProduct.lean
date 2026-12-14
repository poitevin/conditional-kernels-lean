import ConditionalKernelsNondividing.AnchoredExtension
import ConditionalKernelsNondividing.RelativeProductNakano

/-! The relative product on an anchor, with one common complementary band. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter GurarijBanachLattice MeasureTheory Nakano.Analysis Nakano.ContinuousLogic
open Axioms2.SigmaMeasure
open scoped ENNReal

noncomputable section

/-- The relative-product fiber and the common complementary fiber. -/
abbrev AnchorProductFiber (Ω : Type*) := AnchorExtensionFiber Ω Ω

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {p : Exponent Ω} {μ : Measure Ω}

/-- Use the first pullback exponent on the relative product and the ambient
exponent on the complement. -/
def anchorProductFiberExponent (p : Exponent Ω) : (i : Bool) → Exponent (AnchorProductFiber Ω i) :=
  anchorExtensionFiberExponent p Ω

/-- The exponent on the sum of the product and complement fibers. -/
def anchorProductExponent (p : Exponent Ω) : Exponent (Sigma (AnchorProductFiber Ω)) :=
  anchorExtensionExponent p Ω

variable [StandardBorelSpace Ω] [Nonempty Ω]

local instance (a : p.Space μ) : IsFiniteMeasure (anchorMeasure μ p a.1) :=
  isFiniteMeasure_anchorMeasure a.property

/-- On the anchor take the relative product of its weighted measure. Off the
anchor retain the ambient restriction, shared by both copies. -/
def anchorProductMeasures (a : p.Space μ) (hm : m ≤ mΩ) :
    (i : Bool) → Measure (AnchorProductFiber Ω i) :=
  anchorExtensionMeasures a
    (relativeProduct hm (anchorMeasure μ p a.1) (conditionalKernel m (anchorMeasure μ p a.1) id))

/-- The sum measure of the relative-product fiber and the shared complement. -/
def anchorProductMeasure (a : p.Space μ) (hm : m ≤ mΩ) : Measure (Sigma (AnchorProductFiber Ω)) :=
  measure (anchorProductMeasures a hm)

variable (a : p.Space μ) (hm : m ≤ mΩ)

private abbrev WeightedCopy := AnchorWeightedCopy a (anchorProductMeasures a hm false)

private def joinAnchorProduct (ha : 0 ≤ a) (L : WeightedCopy a hm)
    (hL : ∀ g, (anchorProductFiberExponent p false).modular (anchorProductMeasures a hm false)
      (L g).1 = p.modular (anchorMeasure μ p a.1) g.1) :
    LatticeLinearIsometry (p.Space μ) ((anchorProductExponent p).Space (anchorProductMeasure a hm)) :=
  joinAnchorExtension a (anchorProductMeasures a hm false) ha L hL

section Pullback

variable {π : Ω × Ω → Ω}
  (hπ : MeasurePreserving π (anchorProductMeasures a hm false) (anchorMeasure μ p a.1))
  (hq : (anchorProductFiberExponent p false : Ω × Ω → ℝ) =ᵐ[anchorProductMeasures a hm false]
    (p : Ω → ℝ) ∘ π) (ha : 0 ≤ a)

/-- Glue a measure-preserving pullback of the anchor band to the original
restriction on the complementary fiber. -/
def anchorProductPullback :
    LatticeLinearIsometry (p.Space μ) ((anchorProductExponent p).Space (anchorProductMeasure a hm)) :=
  joinAnchorProduct a hm ha (pullbackNakano hπ hq) (modular_pullbackNakano hπ hq)

theorem modular_anchorProductPullback (f : p.Space μ) :
    (anchorProductExponent p).modular (anchorProductMeasure a hm)
      (anchorProductPullback a hm hπ hq ha f).1 = p.modular μ f.1 :=
  modular_joinAnchorExtension a (anchorProductMeasures a hm false) ha
    (pullbackNakano hπ hq) (modular_pullbackNakano hπ hq) f

/-- The product fiber is represented by the original anchor ratio
pulled back along the chosen projection. -/
theorem ae_anchorProductPullback_product (f : p.Space μ) :
    (fiber (anchorProductMeasures a hm) false (anchorProductPullback a hm hπ hq ha f).1 :
      Ω × Ω → ℝ) =ᵐ[anchorProductMeasures a hm false] fun x => f.1 (π x) / a.1 (π x) := by
  rw [show fiber (anchorProductMeasures a hm) false (anchorProductPullback a hm hπ hq ha f).1 =
      (pullbackNakano hπ hq (anchorRatioLinear a f)).1 from
    fiber_joinAnchorExtension_product a (anchorProductMeasures a hm false) ha
      (pullbackNakano hπ hq) (modular_pullbackNakano hπ hq) f]
  exact (ae_pullbackNakano hπ hq (anchorRatioLinear a f)).trans
    (hπ.quasiMeasurePreserving.ae_eq_comp (ae_anchorRatioLinear a f))

/-- The complementary fiber is the original restriction off the anchor. -/
theorem fiber_anchorProductPullback_complement (f : p.Space μ) :
    fiber (anchorProductMeasures a hm) true (anchorProductPullback a hm hπ hq ha f).1 =
      (anchorComplementLinear a f).1 :=
  fiber_joinAnchorExtension_complement a (anchorProductMeasures a hm false) ha
    (pullbackNakano hπ hq) (modular_pullbackNakano hπ hq) f

end Pullback

private theorem joinAnchorProduct_eq_iff (ha : 0 ≤ a) (L R : WeightedCopy a hm)
    (hL : ∀ g, (anchorProductFiberExponent p false).modular (anchorProductMeasures a hm false)
      (L g).1 = p.modular (anchorMeasure μ p a.1) g.1)
    (hR : ∀ g, (anchorProductFiberExponent p false).modular (anchorProductMeasures a hm false)
      (R g).1 = p.modular (anchorMeasure μ p a.1) g.1) (f : p.Space μ) :
    joinAnchorProduct a hm ha L hL f = joinAnchorProduct a hm ha R hR f ↔
      L (anchorRatioLinear a f) = R (anchorRatioLinear a f) := by
  let ρ := anchorProductMeasures a hm false
  have hLf := fiber_joinAnchorExtension_product a ρ ha L hL f
  have hRf := fiber_joinAnchorExtension_product a ρ ha R hR f
  constructor
  · intro h
    apply Subtype.ext
    exact hLf.symm.trans ((congrArg (fun x => fiber (anchorExtensionMeasures a ρ) false x.1) h).trans hRf)
  · intro h
    apply Subtype.ext
    apply eq_of_fiber_eq (anchorExtensionMeasures a ρ)
    intro i
    cases i
    · exact hLf.trans ((congrArg Subtype.val h).trans hRf.symm)
    · exact (fiber_joinAnchorExtension_complement a ρ ha L hL f).trans
        (fiber_joinAnchorExtension_complement a ρ ha R hR f).symm

/-- Two modular-preserving copies of the ambient space with a shared
complement. They agree on a vector exactly when its weighted ratio by the
anchor has a conditioning-measurable representative. -/
theorem exists_anchoredRelativeProduct_isometries (ha : 0 ≤ a)
    (hp : ∃ r : Ω → ℝ, Measurable[m] r ∧ r =ᵐ[anchorMeasure μ p a.1] (p : Ω → ℝ)) :
    ∃ L R : LatticeLinearIsometry (p.Space μ)
        ((anchorProductExponent p).Space (anchorProductMeasure a hm)),
      (∀ f, (anchorProductExponent p).modular (anchorProductMeasure a hm) (L f).1 =
          p.modular μ f.1 ∧
        (anchorProductExponent p).modular (anchorProductMeasure a hm) (R f).1 =
          p.modular μ f.1) ∧
      ∀ f : p.Space μ, L f = R f ↔
        ∃ r : Ω → ℝ, Measurable[m] r ∧ r =ᵐ[anchorMeasure μ p a.1] fun ω => f.1 ω / a.1 ω := by
  obtain ⟨L, R, hmod, hagree⟩ :=
    exists_relativeProductNakano_isometries (μ := anchorMeasure μ p a.1) p hm hp
  have hL := fun g => (hmod g).1
  have hR := fun g => (hmod g).2
  refine ⟨joinAnchorProduct a hm ha L hL, joinAnchorProduct a hm ha R hR, ?_, ?_⟩
  · exact fun f => ⟨modular_joinAnchorExtension a (anchorProductMeasures a hm false) ha L hL f,
      modular_joinAnchorExtension a (anchorProductMeasures a hm false) ha R hR f⟩
  · intro f
    rw [joinAnchorProduct_eq_iff]
    refine (hagree (anchorRatioLinear a f)).trans ?_
    constructor
    · rintro ⟨r, hr, h⟩
      exact ⟨r, hr, h.trans (ae_anchorRatioLinear a f)⟩
    · rintro ⟨r, hr, h⟩
      exact ⟨r, hr, h.trans (ae_anchorRatioLinear a f).symm⟩

/-- The two glued copies give embeddings of the corresponding many-ball
structures, with the same ratio criterion on every sort. -/
theorem exists_anchoredRelativeProduct_embeddings {parameters : LanguageParameters}
    (hparameters : parameters.Compatible p) (ha : 0 ≤ a)
    (hp : ∃ r : Ω → ℝ, Measurable[m] r ∧ r =ᵐ[anchorMeasure μ p a.1] (p : Ω → ℝ)) :
    let M := standardNakanoStructure parameters p μ hparameters
    let N := standardNakanoStructure parameters (anchorProductExponent p) (anchorProductMeasure a hm)
      hparameters
    ∃ L R : Embedding M.toPrestructure N.toPrestructure,
      ∀ n (f : M.Carrier n), L n f = R n f ↔
        ∃ r : Ω → ℝ, Measurable[m] r ∧ r =ᵐ[anchorMeasure μ p a.1] fun ω => f.1.1 ω / a.1 ω := by
  dsimp only
  obtain ⟨L, R, hmod, hagree⟩ := exists_anchoredRelativeProduct_isometries a hm ha hp
  have hqparameters : parameters.Compatible (anchorProductExponent p) := hparameters
  refine ⟨standardNakanoEmbedding hparameters hqparameters L (fun f => (hmod f).1),
    standardNakanoEmbedding hparameters hqparameters R (fun f => (hmod f).2), ?_⟩
  intro n f
  constructor
  · intro h
    exact (hagree f.1).mp (congrArg Subtype.val h)
  · intro h
    exact Subtype.ext ((hagree f.1).mpr h)

end
end ConditionalKernelsNondividing
