import ConditionalKernelsNondividing.PartitionFreshExtension
import ConditionalKernelsNondividing.DominatedPartitionApproximation
import ConditionalKernelsNondividing.PrincipalBandSplit
import ConditionalKernelsNondividing.FinitePartitionTuples
import ConditionalKernelsNondividing.SaturatedFiniteTupleLimits

/-! Full one-vector extension over finite positive disjoint generators.
Supported finite partitions and the exact fresh signed component are
assembled before the fixed-base saturation limit. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter MeasureTheory Nakano.Analysis Nakano.ContinuousLogic Set
open GurarijBanachLattice
open scoped BigOperators Topology

universe u v

variable {Ω : Type u} {Y : Type v} [MeasurableSpace Ω] [MeasurableSpace Y]
  {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}
  {parameters : LanguageParameters} {κ : Cardinal.{v}}

theorem exists_fixedTuple_quantifierFree_eq_of_disjoint_generators_of_isSaturated
    {m : ℕ} {ρ : Fin m → BallRadius} {r : BallRadius}
    (hp : parameters.Compatible p) (hq : parameters.Compatible q)
    (D : Axioms2.StrictLocalization ν) (hν : IsAtomlessMeasure ν)
    {K : Set ℝ} (hessential : q.HasEssentialRange ν K)
    (hsat : IsSaturated (standardNakanoStructure parameters q ν hq).toPrestructure κ)
    (hκ : 1 < κ) (hm : (m : Cardinal) < κ)
    (a : ∀ i, ClosedBall (p.Space μ) (ρ i))
    (b : ∀ i, ClosedBall (q.Space ν) (ρ i))
    (ha : ∀ i, 0 ≤ (a i).1) (hb : ∀ i, 0 ≤ (b i).1)
    (hdisja : Pairwise fun i j => |(a i).1| ⊓ |(a j).1| = 0)
    (hdisjb : Pairwise fun i j => |(b i).1| ⊓ |(b j).1| = 0)
    (hlaw : ∀ i, (p.modularMeasure μ (a i).1 : Measure Ω).map p =
      (q.modularMeasure ν (b i).1 : Measure Y).map q)
    (z : ClosedBall (p.Space μ) r)
    (hsupport : ∀ᵐ ω ∂(p.modularMeasure μ z.1 : Measure Ω), p ω ∈ closure K) :
    ∃ w : ClosedBall (q.Space ν) r,
      ∀ φ : Formula (nakanoSignature parameters) (Context.cons r ρ), φ.IsQuantifierFree →
        φ.realize (Γ := Context.cons r ρ)
            (standardNakanoStructure parameters q ν hq).toPrestructure
            (Fin.cons w b : Assignment (L := nakanoSignature parameters)
              (ClosedBall (q.Space ν)) (Context.cons r ρ)) =
          φ.realize (Γ := Context.cons r ρ)
            (standardNakanoStructure parameters p μ hp).toPrestructure
            (Fin.cons z a : Assignment (L := nakanoSignature parameters)
              (ClosedBall (p.Space μ)) (Context.cons r ρ)) := by
  classical
  obtain ⟨zs, zf, hsplit, hband, hparentfresh, hdisj, _, hdomf⟩ :=
    exists_dominated_generatorBand_split (fun i => (a i).1) ha z.1
  obtain ⟨sizes, f, c, u, hf, hwithin, hsum, hcoeff, hdom, hlim⟩ :=
    exists_dominated_finitePartitionApproximation (fun i => (a i).1) ha zs hband
  have hxfbound : ‖zf‖ ≤ ((r : ℕ) : ℝ) :=
    (norm_le_norm_of_abs_le_abs hdomf).trans z.property
  let x : ClosedBall (p.Space μ) r := ⟨zf, hxfbound⟩
  have hxfSupport : ∀ᵐ ω ∂(p.modularMeasure μ zf : Measure Ω), p ω ∈ closure K :=
    (modularMeasure_absolutelyContinuous_of_abs_le hdomf).ae_le hsupport
  have hsourceBound (n : ℕ) : ‖u n + zf‖ ≤ ((r : ℕ) : ℝ) := by
    have h := norm_add_le_of_abs_le_of_disjoint (hdom n) hdisj
    rw [← hsplit] at h
    exact h.trans z.property
  let source (n : ℕ) : ClosedBall (p.Space μ) r := ⟨u n + zf, hsourceBound n⟩
  have hsourceLim : Tendsto source atTop (𝓝 z) := by
    apply tendsto_subtype_rng.mpr
    have h := hlim.add_const zf
    rw [← hsplit] at h
    exact h
  have hexists (n : ℕ) : ∃ w : ClosedBall (q.Space ν) r,
      ∀ φ : Formula (nakanoSignature parameters) (Context.cons r ρ), φ.IsQuantifierFree →
        φ.realize (Γ := Context.cons r ρ)
            (standardNakanoStructure parameters q ν hq).toPrestructure
            (Fin.cons w b : Assignment (L := nakanoSignature parameters)
              (ClosedBall (q.Space ν)) (Context.cons r ρ)) =
          φ.realize (Γ := Context.cons r ρ)
            (standardNakanoStructure parameters p μ hp).toPrestructure
            (Fin.cons (source n) a : Assignment (L := nakanoSignature parameters)
              (ClosedBall (p.Space μ)) (Context.cons r ρ)) := by
    exact exists_fixedTuple_partitionFreshExtension_of_isSaturated
      hp hq D hν hessential hsat hκ a b ha hb hdisja hdisjb hlaw
      (f n) (hf n) (hwithin n) (hsum n) x hparentfresh hxfSupport (source n) (c n)
      (by change u n + zf = _; rw [hcoeff n])
  choose target htarget using hexists
  exact exists_fixedTuple_quantifierFree_of_source_tendsto
    (M := (standardNakanoStructure parameters p μ hp).toPrestructure)
    (N := (standardNakanoStructure parameters q ν hq).toPrestructure)
    (Γ := ρ) (l := atTop)
    hsat hm r a z b source hsourceLim target htarget

end ConditionalKernelsNondividing
