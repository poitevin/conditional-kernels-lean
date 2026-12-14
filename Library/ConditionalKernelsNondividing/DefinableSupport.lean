import Axioms2.LocalizedNecessity
import ConditionalKernelsNondividing.MeasurePreservingNakano
import ConditionalKernelsNondividing.NakanoBandDoubling
import ConditionalKernelsNondividing.ProjectiveDefinability
import ContinuousLogic.ModelCompletion

/-! The support requirement for definable vectors from two elementary copies. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter GurarijBanachLattice MeasureTheory Nakano.Analysis Nakano.ContinuousLogic Set
open scoped ENNReal

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}
  {parameters : LanguageParameters} (hparameters : parameters.Compatible p)

local notation "M" => standardNakanoStructure parameters p μ hparameters
local notation "N" => standardNakanoStructure parameters (doubledExponent p) (doubledMeasure μ) hparameters

/-- The split inclusion induces an embedding on the canonical many-ball structures. -/
noncomputable def splitNakanoEmbedding (s : Set Ω) (hs : MeasurableSet s) :
    Embedding (Structure.toPrestructure M) (Structure.toPrestructure N) := by
  have hq : parameters.Compatible (doubledExponent p) := hparameters
  exact standardNakanoEmbedding hparameters hq (splitNakanoIsometry s hs) (modular_splitNakanoIsometry s hs)

/-- In any sort, the two embeddings agree exactly on vectors supported by `s`. -/
theorem splitNakanoEmbedding_eq_iff (s : Set Ω) (hs : MeasurableSet s)
    (n : BallRadius) (f : ClosedBall (p.Space μ) n) :
    splitNakanoEmbedding hparameters univ MeasurableSet.univ n f =
        splitNakanoEmbedding hparameters s hs n f ↔
      ∀ᵐ ω ∂μ, ω ∉ s → f.1.1 ω = 0 := by
  rw [← splitNakanoIsometry_eq_iff s hs f.1]
  exact Subtype.ext_iff

/-- If the two split embeddings are elementary, a vector definable over
parameters supported by `s` is itself supported by `s`. -/
theorem ae_vanishes_off_of_mem_definableClosure
    (s : Set Ω) (hs : MeasurableSet s)
    (hL : (splitNakanoEmbedding (μ := μ) hparameters univ MeasurableSet.univ).IsElementary)
    (hR : (splitNakanoEmbedding (μ := μ) hparameters s hs).IsElementary)
    (A : ∀ n : BallRadius, Set (ClosedBall (p.Space μ) n))
    (hA : ∀ n (b : ClosedBall (p.Space μ) n), b ∈ A n →
      ∀ᵐ ω ∂μ, ω ∉ s → b.1.1 ω = 0)
    {n : BallRadius} {f : ClosedBall (p.Space μ) n} (hf : f ∈ definableClosure M A n) :
    ∀ᵐ ω ∂μ, ω ∉ s → f.1.1 ω = 0 := by
  let L : ElementaryEmbedding (Structure.toPrestructure M) (Structure.toPrestructure N) :=
    ⟨splitNakanoEmbedding hparameters univ MeasurableSet.univ, hL⟩
  let R : ElementaryEmbedding (Structure.toPrestructure M) (Structure.toPrestructure N) :=
    ⟨splitNakanoEmbedding hparameters s hs, hR⟩
  have hagree (r : BallRadius) (b : ClosedBall (p.Space μ) r) (hb : b ∈ A r) : L r b = R r b :=
    (splitNakanoEmbedding_eq_iff hparameters s hs r b).mpr (hA r b hb)
  exact (splitNakanoEmbedding_eq_iff hparameters s hs n f).mp
    (elementaryEmbeddings_eq_of_mem_definableClosure L R hagree hf)

variable {interval : WeightedDefect.ExponentInterval}

private theorem doubled_hasEssentialRange
    (hessential : p.HasEssentialRange μ (Icc interval.lower interval.upper)) :
    (doubledExponent p).HasEssentialRange (doubledMeasure μ) (Icc interval.lower interval.upper) := by
  intro t ht ε hε
  let s := (doubledExponent p) ⁻¹' Metric.ball t ε
  have hs : MeasurableSet s := (doubledExponent p).measurable_toFun measurableSet_ball
  refine (hessential t ht ε hε).trans_le ?_
  change μ (p ⁻¹' Metric.ball t ε) ≤ doubledMeasure μ s
  rw [doubledMeasure, Axioms2.SigmaMeasure.measure_apply _ hs]
  exact ENNReal.le_tsum false

/-- Doubling an atomless finite Nakano presentation preserves modelhood for
the same exponent interval. -/
theorem doubled_standard_models [IsFiniteMeasure μ] (hμ : IsAtomlessMeasure μ)
    (hinterval : interval.Contains p)
    (hessential : p.HasEssentialRange μ (Icc interval.lower interval.upper)) :
    Theory.Models (Axioms2.theory parameters interval) (Structure.toPrestructure N) :=
  Axioms2.finite_standard_models parameters interval (doubledExponent p) (doubledMeasure μ)
    (Axioms2.SigmaMeasure.isAtomlessMeasure (fun _ : Bool => μ) fun _ => hμ) hparameters hinterval
    (doubled_hasEssentialRange hessential)

local instance nakanoRealBanachLatticeForDefinableSupport : RealBanachLattice (p.Space μ) where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

private theorem ae_vanishes_off_of_mem_definableClosure_of_models
    (hM : Theory.Models (Axioms2.theory parameters interval) (Structure.toPrestructure M))
    (hN : Theory.Models (Axioms2.theory parameters interval) (Structure.toPrestructure N))
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (A : ∀ n : BallRadius, Set (ClosedBall (p.Space μ) n))
    (s : Set Ω) (hs : MeasurableSet s)
    (hA : ∀ n (b : ClosedBall (p.Space μ) n), b ∈ A n →
      ∀ᵐ ω ∂μ, ω ∉ s → b.1.1 ω = 0)
    {n : BallRadius} {f : ClosedBall (p.Space μ) n} (hf : f ∈ definableClosure M A n) :
    ∀ᵐ ω ∂μ, ω ∉ s → f.1.1 ω = 0 :=
  ae_vanishes_off_of_mem_definableClosure hparameters s hs
    (hqe.isElementary hM hN _) (hqe.isElementary hM hN _) A hA hf

private theorem mem_parameterBand_of_mem_definableClosure_of_models
    (hM : Theory.Models (Axioms2.theory parameters interval) (Structure.toPrestructure M))
    (hN : Theory.Models (Axioms2.theory parameters interval) (Structure.toPrestructure N))
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (A : ∀ n : BallRadius, Set (ClosedBall (p.Space μ) n))
    {n : BallRadius} {f : ClosedBall (p.Space μ) n} (hf : f ∈ definableClosure M A n) :
    let b : (Σ r, A r) → p.Space μ := fun i => i.2.1.1
    f.1 ∈ latticeDisjointComplement (latticeDisjointComplement
      (ClosedBanachSublattice.generated (range b) : Set (p.Space μ))) := by
  dsimp only
  let b : (Σ r, A r) → p.Space μ := fun i => i.2.1.1
  intro z hz
  let s : Set Ω := {ω | z.1 ω = 0}
  have hs : MeasurableSet s := measurableSet_eq_fun z.1.measurable measurable_const
  have hA (r : BallRadius) (x : ClosedBall (p.Space μ) r) (hx : x ∈ A r) :
      ∀ᵐ ω ∂μ, ω ∉ s → x.1.1 ω = 0 := by
    have hgen := ClosedBanachSublattice.subset_generated (range b) (mem_range_self ⟨r, x, hx⟩)
    filter_upwards [latticeDisjoint_iff_ae_eq_zero_or.mp (hz hgen)] with ω hω hnot
    exact hω.resolve_left hnot
  have hfs := ae_vanishes_off_of_mem_definableClosure_of_models hparameters hM hN hqe A s hs hA hf
  apply latticeDisjoint_iff_ae_eq_zero_or.mpr
  filter_upwards [hfs] with ω hω
  by_cases hzω : z.1 ω = 0
  · exact Or.inr hzω
  · exact Or.inl (hω hzω)

/-- The doubled presentation over a strictly localizable atomless measure
models the same scheduled theory. -/
theorem doubled_standard_models_of_strictLocalization (D : Axioms2.StrictLocalization μ)
    (hμ : IsAtomlessMeasure μ) (hinterval : interval.Contains p)
    (hessential : p.HasEssentialRange μ (Icc interval.lower interval.upper)) :
    Theory.Models (Axioms2.theory parameters interval) (Structure.toPrestructure N) :=
  Axioms2.strictlyLocalizable_standard_models parameters (doubledExponent p) (doubledMeasure μ)
    hparameters (doubledStrictLocalization D) interval
    (Axioms2.SigmaMeasure.isAtomlessMeasure (fun _ : Bool => μ) fun _ => hμ) hinterval
    (doubled_hasEssentialRange hessential)

/-- In a strictly localizable canonical model, definable vectors vanish
off every measurable parameter support under uniform quantifier elimination. -/
theorem ae_vanishes_off_of_mem_definableClosure_of_strictLocalization
    (D : Axioms2.StrictLocalization μ) (hμ : IsAtomlessMeasure μ) (hinterval : interval.Contains p)
    (hessential : p.HasEssentialRange μ (Icc interval.lower interval.upper))
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (A : ∀ n : BallRadius, Set (ClosedBall (p.Space μ) n))
    (s : Set Ω) (hs : MeasurableSet s)
    (hA : ∀ n (b : ClosedBall (p.Space μ) n), b ∈ A n →
      ∀ᵐ ω ∂μ, ω ∉ s → b.1.1 ω = 0)
    {n : BallRadius} {f : ClosedBall (p.Space μ) n} (hf : f ∈ definableClosure M A n) :
    ∀ᵐ ω ∂μ, ω ∉ s → f.1.1 ω = 0 :=
  ae_vanishes_off_of_mem_definableClosure_of_models hparameters
    (Axioms2.strictlyLocalizable_standard_models parameters p μ hparameters D interval hμ hinterval hessential)
    (doubled_standard_models_of_strictLocalization hparameters D hμ hinterval hessential) hqe A s hs hA hf

/-- In a strictly localizable canonical model, definable vectors belong
to the band generated by the parameter lattice under uniform quantifier elimination. -/
theorem mem_parameterBand_of_mem_definableClosure_of_strictLocalization
    (D : Axioms2.StrictLocalization μ) (hμ : IsAtomlessMeasure μ) (hinterval : interval.Contains p)
    (hessential : p.HasEssentialRange μ (Icc interval.lower interval.upper))
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (A : ∀ n : BallRadius, Set (ClosedBall (p.Space μ) n))
    {n : BallRadius} {f : ClosedBall (p.Space μ) n} (hf : f ∈ definableClosure M A n) :
    let b : (Σ r, A r) → p.Space μ := fun i => i.2.1.1
    f.1 ∈ latticeDisjointComplement (latticeDisjointComplement
      (ClosedBanachSublattice.generated (range b) : Set (p.Space μ))) :=
  mem_parameterBand_of_mem_definableClosure_of_models hparameters
    (Axioms2.strictlyLocalizable_standard_models parameters p μ hparameters D interval hμ hinterval hessential)
    (doubled_standard_models_of_strictLocalization hparameters D hμ hinterval hessential) hqe A hf

/-- Uniform quantifier elimination ensures that definable vectors vanish
off every measurable support common to the parameters. -/
theorem ae_vanishes_off_of_mem_definableClosure_of_quantifierElimination [IsFiniteMeasure μ]
    (hμ : IsAtomlessMeasure μ) (hinterval : interval.Contains p)
    (hessential : p.HasEssentialRange μ (Icc interval.lower interval.upper))
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (A : ∀ n : BallRadius, Set (ClosedBall (p.Space μ) n))
    (s : Set Ω) (hs : MeasurableSet s)
    (hA : ∀ n (b : ClosedBall (p.Space μ) n), b ∈ A n →
      ∀ᵐ ω ∂μ, ω ∉ s → b.1.1 ω = 0)
    {n : BallRadius} {f : ClosedBall (p.Space μ) n} (hf : f ∈ definableClosure M A n) :
    ∀ᵐ ω ∂μ, ω ∉ s → f.1.1 ω = 0 :=
  ae_vanishes_off_of_mem_definableClosure_of_models hparameters
    (Axioms2.finite_standard_models parameters interval p μ hμ hparameters hinterval hessential)
    (doubled_standard_models hparameters hμ hinterval hessential) hqe A s hs hA hf

/-- In a finite canonical model, uniform quantifier elimination implies
that every definable vector belongs to the band generated by the parameter lattice. -/
theorem mem_parameterBand_of_mem_definableClosure_of_quantifierElimination [IsFiniteMeasure μ]
    (hμ : IsAtomlessMeasure μ) (hinterval : interval.Contains p)
    (hessential : p.HasEssentialRange μ (Icc interval.lower interval.upper))
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (A : ∀ n : BallRadius, Set (ClosedBall (p.Space μ) n))
    {n : BallRadius} {f : ClosedBall (p.Space μ) n} (hf : f ∈ definableClosure M A n) :
    let b : (Σ r, A r) → p.Space μ := fun i => i.2.1.1
    f.1 ∈ latticeDisjointComplement (latticeDisjointComplement
      (ClosedBanachSublattice.generated (range b) : Set (p.Space μ))) :=
  mem_parameterBand_of_mem_definableClosure_of_models hparameters
    (Axioms2.finite_standard_models parameters interval p μ hμ hparameters hinterval hessential)
    (doubled_standard_models hparameters hμ hinterval hessential) hqe A hf

end ConditionalKernelsNondividing
