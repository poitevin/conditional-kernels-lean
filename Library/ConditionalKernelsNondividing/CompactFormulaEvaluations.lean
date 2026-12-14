import ConditionalKernelsNondividing.CompactIndiscernibleBlocks
import ContinuousLogic.Types.DefinablePredicates
import ContinuousLogic.Types.DefinableAutomorphism

/-! Formula evaluations on compact object sets.

The syntactic continuity control is independent of the interpretation of the
parameter names. Consequently, varying all parameters of one formula gives
an equicontinuous family, precompact for the uniform metric on every compact
object set. This is the formula-level input for adjoining algebraic parameters
to an indiscernible sequence.
-/

namespace ContinuousLogic

open Set
open scoped BoundedContinuousFunction NNReal

noncomputable section

universe u v w x y z t

namespace DistanceControl

/-- One common syntactic distance control gives uniform equicontinuity of
an arbitrarily indexed family. -/
theorem uniformEquicontinuous_of_controls
    {X : Type u} {Y : Type v} {J : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (ω : DistanceControl) (F : J → X → Y)
    (hcontrol : ∀ j, ω.Controls (F j)) : UniformEquicontinuous F := by
  rw [Metric.uniformEquicontinuous_iff]
  intro ε hε
  have hzero : ContinuousAt ω.toFun 0 := by
    simpa [ContinuousAt, ω.map_zero'] using ω.tendsto_zero'
  rw [Metric.continuousAt_iff] at hzero
  obtain ⟨δ, hδ, hω⟩ := hzero ε hε
  refine ⟨δ, hδ, fun a b hab j => ?_⟩
  have hinput : dist (nndist a b) (0 : ℝ≥0) < δ := by
    change dist (nndist a b : ℝ) 0 < δ
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)]
    simpa using hab
  have hbound := hω hinput
  rw [ω.map_zero] at hbound
  change dist (ω (nndist a b) : ℝ) 0 < ε at hbound
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)] at hbound
  exact lt_of_le_of_lt (show dist (F j a) (F j b) ≤ (ω (nndist a b) : ℝ) by
    exact_mod_cast hcontrol j a b) hbound

end DistanceControl

namespace ParameterizedFormula

variable {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
  {arity : ℕ} {domain : Context L arity}

/-- The same modulus works while every interpretation of the parameter
names varies. There is no cardinality or saturation assumption. -/
theorem uniformEquicontinuous_value
    (formula : ParameterizedFormula L Parameters domain)
    (M : Prestructure.{u, v, w, x} L) :
    UniformEquicontinuous (fun parameter : (∀ sort, Parameters sort → M.Carrier sort) =>
      formula.value M parameter) := by
  apply formula.formula.modulus.uniformEquicontinuous_of_controls
  intro parameter first second
  simpa only [tupleNNDist, nndist_pi_def] using
    formula.nndist_value_le M parameter first second

/-- Restrict one formula evaluation to a compact set of object tuples. -/
def compactEvaluation
    (formula : ParameterizedFormula L Parameters domain)
    (M : Prestructure.{u, v, w, x} L)
    (K : Set (M.Assignment domain)) [CompactSpace K]
    (parameter : ∀ sort, Parameters sort → M.Carrier sort) : K →ᵇ TruthValue :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun tuple => formula.value M parameter tuple.val,
      (StructureDefinablePredicate.uniformContinuous_formulaValue
        (M := M) (parameter := parameter) formula).continuous.comp continuous_subtype_val⟩

@[simp]
theorem compactEvaluation_apply
    (formula : ParameterizedFormula L Parameters domain)
    (M : Prestructure.{u, v, w, x} L)
    (K : Set (M.Assignment domain)) [CompactSpace K]
    (parameter : ∀ sort, Parameters sort → M.Carrier sort) (tuple : K) :
    formula.compactEvaluation M K parameter tuple = formula.value M parameter tuple.val := rfl

/-- All parameter instances of a fixed formula, restricted to any compact
object set, form a totally bounded family for the uniform metric. -/
theorem totallyBounded_range_compactEvaluation
    (formula : ParameterizedFormula L Parameters domain)
    (M : Prestructure.{u, v, w, x} L)
    (K : Set (M.Assignment domain)) [CompactSpace K] :
    TotallyBounded (range (formula.compactEvaluation M K)) := by
  apply totallyBounded_range_of_compact_equicontinuous
  intro tuple
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hcontrol⟩ := Metric.uniformEquicontinuous_iff.mp
    (formula.uniformEquicontinuous_value M) ε hε
  refine ⟨δ, hδ, fun other hdist parameter => ?_⟩
  exact hcontrol tuple.val other.val (by simpa [dist_comm] using hdist) parameter

/-- An isomorphism carrying one compact object set onto another preserves
the uniform distance between two formula evaluations while moving both
parameter interpretations. No nonemptiness assumption is needed. -/
theorem dist_compactEvaluation_eq_of_isomorphism
    (formula : ParameterizedFormula L Parameters domain)
    {M : Prestructure.{u, v, w, x} L} {N : Prestructure.{u, v, w, y} L}
    (σ : Isomorphism M N)
    (K : Set (M.Assignment domain)) (H : Set (N.Assignment domain))
    [CompactSpace K] [CompactSpace H]
    (hmaps : MapsTo σ.toEmbedding.mapAssignment K H)
    (honto : SurjOn σ.toEmbedding.mapAssignment K H)
    (first second : ∀ sort, Parameters sort → M.Carrier sort)
    (first' second' : ∀ sort, Parameters sort → N.Carrier sort)
    (hfirst : ∀ sort name, σ sort (first sort name) = first' sort name)
    (hsecond : ∀ sort name, σ sort (second sort name) = second' sort name) :
    dist (formula.compactEvaluation M K first) (formula.compactEvaluation M K second) =
      dist (formula.compactEvaluation N H first') (formula.compactEvaluation N H second') := by
  have hpoint (tuple : M.Assignment domain) :
      dist (formula.value M first tuple) (formula.value M second tuple) =
        dist (formula.value N first' (σ.toEmbedding.mapAssignment tuple))
          (formula.value N second' (σ.toEmbedding.mapAssignment tuple)) := by
    rw [formula.value_isomorphism σ first first' hfirst,
      formula.value_isomorphism σ second second' hsecond]
  apply le_antisymm
  · apply (BoundedContinuousFunction.dist_le dist_nonneg).mpr
    intro tuple
    change dist (formula.value M first tuple.val) (formula.value M second tuple.val) ≤ _
    rw [hpoint]
    exact BoundedContinuousFunction.dist_coe_le_dist
      (f := formula.compactEvaluation N H first')
      (g := formula.compactEvaluation N H second') ⟨_, hmaps tuple.property⟩
  · apply (BoundedContinuousFunction.dist_le dist_nonneg).mpr
    intro tuple
    obtain ⟨source, hsource, heq⟩ := honto tuple.property
    change dist (formula.value N first' tuple.val) (formula.value N second' tuple.val) ≤ _
    rw [← heq, ← hpoint]
    exact BoundedContinuousFunction.dist_coe_le_dist
      (f := formula.compactEvaluation M K first)
      (g := formula.compactEvaluation M K second) ⟨source, hsource⟩

/-- Ordered block symmetry forces equality of formula evaluations on a
compact object set. The block interpretations may be completely arbitrary;
only their common ordered-disjoint-block distance must be supplied. -/
theorem value_eq_of_compact_block_distance
    (formula : ParameterizedFormula L Parameters domain)
    (M : Prestructure.{u, v, w, x} L)
    (K : Set (M.Assignment domain)) [CompactSpace K]
    {k : ℕ} (parameter : (Fin k → ℕ) → ∀ sort, Parameters sort → M.Carrier sort)
    (d : ℝ)
    (hblock : ∀ first second, StrictMono first → StrictMono second →
      (∀ i j, first i < second j) →
      dist (formula.compactEvaluation M K (parameter first))
        (formula.compactEvaluation M K (parameter second)) = d)
    (first second : Fin k → ℕ) (hfirst : StrictMono first) (hsecond : StrictMono second)
    {tuple : M.Assignment domain} (htuple : tuple ∈ K) :
    formula.value M (parameter first) tuple = formula.value M (parameter second) tuple := by
  have htotal : TotallyBounded (range (fun block =>
      formula.compactEvaluation M K (parameter block))) :=
    (formula.totallyBounded_range_compactEvaluation M K).subset
      (by rintro _ ⟨block, rfl⟩; exact mem_range_self _)
  have heq := eq_on_strictMono_of_totallyBounded_block_distance
    (fun block => formula.compactEvaluation M K (parameter block)) htotal d hblock
      first second hfirst hsecond
  exact congrArg (fun f : K →ᵇ TruthValue => f ⟨tuple, htuple⟩) heq

end ParameterizedFormula

namespace Isomorphism

/-- An automorphism fixing the defining parameters preserves the product
of closed definable coordinate sets. -/
theorem mapsTo_pi_of_isDefinableSetOver
    {L : Signature.{u, v, w}} {U : Structure.{u, v, w, x} L}
    {A : ∀ sort, Set (U.Carrier sort)} {arity : ℕ} {domain : Context L arity}
    (σ : Isomorphism U.toPrestructure U.toPrestructure) (hfix : σ.Fixes A)
    (sets : ∀ i, Set (U.Carrier (domain i)))
    (hclosed : ∀ i, IsClosed (sets i))
    (hdef : ∀ i, IsDefinableSetOver U A (sets i)) :
    MapsTo σ.toEmbedding.mapAssignment (pi univ sets) (pi univ sets) := by
  intro tuple htuple i hi
  exact σ.mem_image_of_isDefinableSetOver hfix (hdef i) (hclosed i) (htuple i hi)

/-- The same action is onto: the inverse automorphism also fixes the
defining parameters. Compactness is only needed later for evaluations. -/
theorem surjOn_pi_of_isDefinableSetOver
    {L : Signature.{u, v, w}} {U : Structure.{u, v, w, x} L}
    {A : ∀ sort, Set (U.Carrier sort)} {arity : ℕ} {domain : Context L arity}
    (σ : Isomorphism U.toPrestructure U.toPrestructure) (hfix : σ.Fixes A)
    (sets : ∀ i, Set (U.Carrier (domain i)))
    (hclosed : ∀ i, IsClosed (sets i))
    (hdef : ∀ i, IsDefinableSetOver U A (sets i)) :
    SurjOn σ.toEmbedding.mapAssignment (pi univ sets) (pi univ sets) := by
  have hfixSymm : σ.symm.Fixes A := by
    intro sort point hpoint
    change (σ.toEquiv sort).symm point = point
    apply (σ.toEquiv sort).injective
    change σ sort ((σ.toEquiv sort).symm point) = σ sort point
    rw [show σ sort ((σ.toEquiv sort).symm point) = point from
      (σ.toEquiv sort).apply_symm_apply point, hfix sort point hpoint]
  intro tuple htuple
  refine ⟨σ.symm.toEmbedding.mapAssignment tuple,
    σ.symm.mapsTo_pi_of_isDefinableSetOver hfixSymm sets hclosed hdef htuple, ?_⟩
  funext i
  exact (σ.toEquiv (domain i)).apply_symm_apply (tuple i)

end Isomorphism

namespace ParameterizedFormula

/-- Over a compact product of closed `A`-definable coordinate sets,
simultaneously moving two parameter interpretations by an `A`-fixing
automorphism preserves the uniform distance of their evaluations. -/
theorem dist_compactEvaluation_pi_eq_of_fixes
    {L : Signature.{u, v, w}} {Parameters : L.SortType → Type z}
    {U : Structure.{u, v, w, x} L} {arity : ℕ} {domain : Context L arity}
    (formula : ParameterizedFormula L Parameters domain)
    {A : ∀ sort, Set (U.Carrier sort)}
    (σ : Isomorphism U.toPrestructure U.toPrestructure) (hfix : σ.Fixes A)
    (sets : ∀ i, Set (U.Carrier (domain i)))
    (hclosed : ∀ i, IsClosed (sets i))
    (hdef : ∀ i, IsDefinableSetOver U A (sets i))
    [CompactSpace (pi univ sets)]
    (first second first' second' : ∀ sort, Parameters sort → U.Carrier sort)
    (hfirst : ∀ sort name, σ sort (first sort name) = first' sort name)
    (hsecond : ∀ sort name, σ sort (second sort name) = second' sort name) :
    dist (formula.compactEvaluation U.toPrestructure (pi univ sets) first)
        (formula.compactEvaluation U.toPrestructure (pi univ sets) second) =
      dist (formula.compactEvaluation U.toPrestructure (pi univ sets) first')
        (formula.compactEvaluation U.toPrestructure (pi univ sets) second') :=
  formula.dist_compactEvaluation_eq_of_isomorphism σ (pi univ sets) (pi univ sets)
    (σ.mapsTo_pi_of_isDefinableSetOver hfix sets hclosed hdef)
    (σ.surjOn_pi_of_isDefinableSetOver hfix sets hclosed hdef)
    first second first' second' hfirst hsecond

end ParameterizedFormula

end

end ContinuousLogic
