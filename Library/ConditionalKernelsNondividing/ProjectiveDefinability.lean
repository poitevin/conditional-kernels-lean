import ConditionalKernelsNondividing.ProjectiveMultiples
import ContinuousLogic.Types.DefinableElementaryExtension
import Nakano.ContinuousLogic.StandardModel

/-! Definability under anchored approximation and comparison of elementary copies. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter GurarijBanachLattice MeasureTheory Nakano.Analysis Nakano.ContinuousLogic
open scoped Topology

universe u v w x y

/-- Two elementary copies that agree on the parameters agree on every
element definable over those parameters. -/
theorem elementaryEmbeddings_eq_of_mem_definableClosure {L : Signature.{u, v, w}}
    {M : Structure.{u, v, w, x} L} {N : Structure.{u, v, w, y} L}
    (e j : ElementaryEmbedding M.toPrestructure N.toPrestructure)
    {A : ∀ sort, Set (M.Carrier sort)}
    (hA : ∀ sort (b : M.Carrier sort), b ∈ A sort → e sort b = j sort b)
    {sort : L.SortType} {f : M.Carrier sort} (hf : f ∈ definableClosure M A sort) :
    e sort f = j sort f := by
  obtain ⟨predicate, hpredicate⟩ := hf
  have hnames : (fun s (name : A s) => e s name.val) = fun s (name : A s) => j s name.val := by
    funext s name
    exact hA s name.val name.property
  have htype (tuple : N.toPrestructure.Assignment (Context.singleton sort)) :
      CompleteTypeSpace.typeOfElementaryExtension (parameter := fun s (name : A s) => name.val)
        e tuple =
      CompleteTypeSpace.typeOfElementaryExtension (parameter := fun s (name : A s) => name.val)
        j tuple := by
    apply Subtype.ext
    funext formula
    simp only [CompleteTypeSpace.typeOfElementaryExtension_apply]
    rw [hnames]
  have hext : (predicate.extend e).toFun = (predicate.extend j).toFun := by
    funext tuple
    change predicate.extend e tuple = predicate.extend j tuple
    rw [predicate.extend_apply, predicate.extend_apply, htype tuple]
  rw [predicate.extend_eq_pointDistancePredicate f hpredicate e,
    predicate.extend_eq_pointDistancePredicate f hpredicate j] at hext
  let t := N.toPrestructure.singletonAssignment sort (e sort f)
  apply (pointDistancePredicate_eq_trueValue_iff N sort (j sort f) (e sort f)).mp
  exact (congrFun hext t).symm.trans
    ((pointDistancePredicate_eq_trueValue_iff N sort (e sort f) (e sort f)).mpr rfl)

/-- Once the bounded measurable multiples in a ball are definable over
the base, every supported vector in that ball with a measurable ratio is
definable over the same base. -/
theorem mem_definableClosure_of_measurable_anchorRatio
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}
    {parameters : LanguageParameters} (hparameters : parameters.Compatible p)
    {a : p.Space μ} {s : BallRadius} {f : ClosedBall (p.Space μ) s}
    (A : ∀ r : BallRadius, Set (ClosedBall (p.Space μ) r))
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) (ha : ∀ᵐ ω ∂μ, 0 ≤ a.1 ω)
    (hf : f.1 ∈ principalBand a) {r : Ω → ℝ} (hr : Measurable[m] r)
    (hratio : r =ᵐ[anchorMeasure μ p a.1] fun ω => f.1.1 ω / a.1 ω)
    (hbounded : ∀ g : ClosedBall (@Exponent.Space Ω mΩ p μ) s,
      g.1 ∈ boundedAnchorMultiples (mΩ := mΩ) a m →
        g ∈ definableClosure (@standardNakanoStructure Ω mΩ parameters p μ hparameters) A s) :
    f ∈ definableClosure (@standardNakanoStructure Ω mΩ parameters p μ hparameters) A s := by
  letI : MeasurableSpace Ω := mΩ
  let M := standardNakanoStructure parameters p μ hparameters
  obtain ⟨u, hu, hnorm, hlim⟩ := exists_tendsto_boundedAnchorMultiples hm ha hf hr hratio
  let v (n : ℕ) : ClosedBall (p.Space μ) s := ⟨u n, (hnorm n).trans f.property⟩
  have hlim' : Tendsto v atTop (𝓝 f) := tendsto_subtype_rng.mpr hlim
  exact (isClosed_definableClosure M A s).mem_of_tendsto hlim'
    (Eventually.of_forall fun n => hbounded (v n) (hu n))

end ConditionalKernelsNondividing
