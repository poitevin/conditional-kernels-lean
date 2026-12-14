import ConditionalKernelsNondividing.MeasurePreservingNakano
import ConditionalKernelsNondividing.ProjectiveDefinability
import ConditionalKernelsNondividing.RelativeProductSeparation

/-! The two concrete Nakano copies in a relative product. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter GurarijBanachLattice MeasureTheory Nakano.Analysis Nakano.ContinuousLogic

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  [StandardBorelSpace Ω] [Nonempty Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  (p : Exponent Ω) (hm : m ≤ mΩ)

local notation "P" => relativeProduct hm μ (conditionalKernel m μ id)
local notation "q" => pullbackExponent p (measurable_fst : Measurable (Prod.fst : Ω × Ω → Ω))

/-- Pullback by the two measure-preserving projections yields two
modular-preserving copies of the same Nakano space. The copies agree
on exactly the vectors with conditioning-measurable representatives. -/
theorem exists_relativeProductNakano_isometries
    (hp : ∃ r : Ω → ℝ, Measurable[m] r ∧ r =ᵐ[μ] (p : Ω → ℝ)) :
    ∃ L R : LatticeLinearIsometry (p.Space μ) (Exponent.Space q P),
      (∀ f, Exponent.modular q P (L f).1 = p.modular μ f.1 ∧
        Exponent.modular q P (R f).1 = p.modular μ f.1) ∧
      ∀ f : p.Space μ, L f = R f ↔ ∃ r : Ω → ℝ, Measurable[m] r ∧ r =ᵐ[μ] (f.1 : Ω → ℝ) := by
  obtain ⟨hL, hR⟩ := measurePreserving_relativeProduct_copies (μ := μ) hm
  have hqL : (q : Ω × Ω → ℝ) =ᵐ[P] (p : Ω → ℝ) ∘ Prod.fst := ae_eq_rfl
  have hqR : (q : Ω × Ω → ℝ) =ᵐ[P] (p : Ω → ℝ) ∘ Prod.snd :=
    (relativeProduct_copies_ae_eq_iff (μ := μ) hm p.measurable_toFun).mpr hp
  refine ⟨pullbackNakano hL hqL, pullbackNakano hR hqR, ?_, ?_⟩
  · exact fun f => ⟨modular_pullbackNakano hL hqL f, modular_pullbackNakano hR hqR f⟩
  · intro f
    have hfL := ae_pullbackNakano hL hqL f
    have hfR := ae_pullbackNakano hR hqR f
    rw [← relativeProduct_copies_ae_eq_iff hm f.1.measurable]
    constructor
    · intro h
      rw [h] at hfL
      exact hfL.symm.trans hfR
    · intro h
      apply Subtype.ext
      apply AEEqFun.ext
      exact hfL.trans (h.trans hfR.symm)

/-- The relative-product copies are embeddings of the canonical many-ball
structures, with the same agreement criterion on every sort. -/
theorem exists_relativeProductNakano_embeddings {parameters : LanguageParameters}
    (hparameters : parameters.Compatible p)
    (hp : ∃ r : Ω → ℝ, Measurable[m] r ∧ r =ᵐ[μ] (p : Ω → ℝ)) :
    let M := standardNakanoStructure parameters p μ hparameters
    let N := standardNakanoStructure parameters q P hparameters
    ∃ L R : Embedding M.toPrestructure N.toPrestructure,
      ∀ n (f : M.Carrier n), L n f = R n f ↔
        ∃ r : Ω → ℝ, Measurable[m] r ∧ r =ᵐ[μ] (f.1.1 : Ω → ℝ) := by
  dsimp only
  obtain ⟨L, R, hmod, hagree⟩ := exists_relativeProductNakano_isometries p hm hp
  have hqparameters : parameters.Compatible q := hparameters
  refine ⟨standardNakanoEmbedding hparameters hqparameters L (fun f => (hmod f).1),
    standardNakanoEmbedding hparameters hqparameters R (fun f => (hmod f).2), ?_⟩
  intro n f
  constructor
  · intro h
    exact (hagree f.1).mp (congrArg Subtype.val h)
  · intro h
    apply Subtype.ext
    exact (hagree f.1).mpr h

/-- On the normalized standard Borel base, elementary relative-product
copies force every definable vector to have a conditioning-measurable
representative whenever the named parameters do. -/
theorem measurable_of_mem_definableClosure_relativeProduct {parameters : LanguageParameters}
    (hparameters : parameters.Compatible p)
    (hp : ∃ r : Ω → ℝ, Measurable[m] r ∧ r =ᵐ[μ] (p : Ω → ℝ)) :
    let M := standardNakanoStructure parameters p μ hparameters
    let N := standardNakanoStructure parameters q P hparameters
    (∀ e : Embedding M.toPrestructure N.toPrestructure, e.IsElementary) →
      ∀ (A : ∀ n, Set (M.Carrier n)),
        (∀ n (x : M.Carrier n), x ∈ A n →
          ∃ r : Ω → ℝ, Measurable[m] r ∧ r =ᵐ[μ] (x.1.1 : Ω → ℝ)) →
        ∀ n (f : M.Carrier n), f ∈ definableClosure M A n →
          ∃ r : Ω → ℝ, Measurable[m] r ∧ r =ᵐ[μ] (f.1.1 : Ω → ℝ) := by
  dsimp only
  intro hElementary A hA n f hf
  obtain ⟨L, R, hagree⟩ := exists_relativeProductNakano_embeddings p hm hparameters hp
  let e := (⟨L, hElementary L⟩ : ElementaryEmbedding _ _)
  let j := (⟨R, hElementary R⟩ : ElementaryEmbedding _ _)
  apply (hagree n f).mp
  exact elementaryEmbeddings_eq_of_mem_definableClosure e j
    (fun k x hx => (hagree k x).mpr (hA k x hx)) hf

end ConditionalKernelsNondividing
