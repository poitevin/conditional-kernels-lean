import ConditionalKernelsNondividing.StableTypeDefinability
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-! The separately continuous pairing of stable global types.

Stable symmetry extends formula evaluation to two complete global types.
Its sections vary continuously in the pointwise topology. This does not
assert continuity in the uniform metric; instead, logical compactness makes
their images closed for that metric, supplying the completeness step for a
later fragmentation argument.
-/

namespace ContinuousLogic

open Set
open scoped BoundedContinuousFunction

noncomputable section

universe u v w x y z

namespace ParameterizedFormula

theorem reindexParameters_id
    {L : Signature.{u, v, w}} {Parameters : L.SortType → Type*}
    {n : ℕ} {Γ : Context L n} (formula : ParameterizedFormula L Parameters Γ) :
    formula.reindexParameters (fun _ name => name) = formula := by
  cases formula with
  | mk arity domain source formula =>
    simp only [reindexParameters]
    congr 1
    funext i
    cases source i <;> rfl

end ParameterizedFormula

namespace CompleteTypeSpace

variable {L : Signature.{u, v, w}} {M : Prestructure.{u, v, w, x} L}

theorem parameterRestriction_id
    {Parameters : L.SortType → Type*} (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    {n : ℕ} {Γ : Context L n} (q : CompleteTypeSpace M parameter Γ) :
    parameterRestriction (fun _ name => name) M parameter q = q := by
  apply CompleteTypeSpace.ext
  intro formula
  exact congrArg q.1 formula.reindexParameters_id

/-- A family continuous pointwise on a compact parameter set has closed
image in the uniform metric on bounded continuous functions. -/
theorem isClosed_image_boundedContinuousFunction_of_compact_pointwise
    {A : Type u} [TopologicalSpace A] {B : Type v} [TopologicalSpace B]
    {Y : Type w} [MetricSpace Y] (F : A → B →ᵇ Y)
    (hpointwise : Continuous (fun a => fun b => F a b))
    (K : Set A) (hK : IsCompact K) : IsClosed (F '' K) := by
  have heq : F '' K =
      (fun g : B →ᵇ Y => fun b => g b) ⁻¹' ((fun a => fun b => F a b) '' K) := by
    ext g
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, heq⟩
      exact ⟨a, ha, BoundedContinuousFunction.ext (fun b => congrFun heq b)⟩
  rw [heq]
  exact (hK.image hpointwise).isClosed.preimage BoundedContinuousFunction.continuous_coe

namespace FormulaSchema

variable {n : ℕ} {Γ : Context L n}

/-- Evaluate a formula schema on two global types using the stable
definition of the first type. -/
def stablePairing (θ : FormulaSchema Γ) (hstable : HasStableFormulas M)
    (p : OverModel M Γ) (q : OverModel M θ.domain) : TruthValue :=
  (θ.sectionDefinition p (hasDefinableFormulaSections_of_stable hstable p)).toContinuousMap q

/-- Stable symmetry exchanges the two type arguments and transposes the formula. -/
theorem stablePairing_commute (θ : FormulaSchema Γ) (hstable : HasStableFormulas M)
    (p : OverModel M Γ) (q : OverModel M θ.domain) :
    θ.stablePairing hstable p q = θ.transpose.stablePairing hstable q p := by
  simpa only [stablePairing, parameterRestriction_id] using
    (θ.commute_sectionDefinitions (hstable n Γ θ) p q
      (hasDefinableFormulaSections_of_stable hstable p)
      (hasDefinableFormulaSections_of_stable hstable q)).symm

@[simp]
theorem stablePairing_realized_right (θ : FormulaSchema Γ) (hstable : HasStableFormulas M)
    (p : OverModel M Γ) (b : M.Assignment θ.domain) :
    θ.stablePairing hstable p (realizedType M (fun _ a => a) b) = θ.sectionValue p b :=
  StructureDefinablePredicate.toContinuousMap_realizedType _ b

@[simp]
theorem stablePairing_realized_left (θ : FormulaSchema Γ) (hstable : HasStableFormulas M)
    (a : M.Assignment Γ) (q : OverModel M θ.domain) :
    θ.stablePairing hstable (realizedType M (fun _ b => b) a) q = θ.transpose.sectionValue q a := by
  exact (θ.stablePairing_commute hstable (realizedType M (fun _ b => b) a) q).trans
    (θ.transpose.stablePairing_realized_right hstable q a)

theorem continuous_stablePairing_right (θ : FormulaSchema Γ) (hstable : HasStableFormulas M)
    (p : OverModel M Γ) : Continuous (θ.stablePairing hstable p) :=
  (θ.sectionDefinition p (hasDefinableFormulaSections_of_stable hstable p)).toContinuousMap.continuous

theorem continuous_stablePairing_left (θ : FormulaSchema Γ) (hstable : HasStableFormulas M)
    (q : OverModel M θ.domain) : Continuous (fun p => θ.stablePairing hstable p q) := by
  have heq : (fun p => θ.stablePairing hstable p q) = θ.transpose.stablePairing hstable q := by
    funext p
    exact θ.stablePairing_commute hstable p q
  rw [heq]
  exact θ.transpose.continuous_stablePairing_right hstable q

/-- The stable section as a bounded continuous function on the other type space. -/
def stableSection (θ : FormulaSchema Γ) (hstable : HasStableFormulas M) (p : OverModel M Γ) :
    OverModel M θ.domain →ᵇ TruthValue :=
  BoundedContinuousFunction.mkOfCompact
    (θ.sectionDefinition p (hasDefinableFormulaSections_of_stable hstable p)).toContinuousMap

@[simp]
theorem stableSection_apply (θ : FormulaSchema Γ) (hstable : HasStableFormulas M)
    (p : OverModel M Γ) (q : OverModel M θ.domain) :
    θ.stableSection hstable p q = θ.stablePairing hstable p q := rfl

/-- The family is continuous for pointwise evaluation, with no norm-continuity claim. -/
theorem continuous_stableSection_pointwise (θ : FormulaSchema Γ) (hstable : HasStableFormulas M) :
    Continuous (fun p => fun q => θ.stableSection hstable p q) := by
  apply continuous_pi
  intro q
  exact θ.continuous_stablePairing_left hstable q

theorem isCompact_range_stableSection_pointwise (θ : FormulaSchema Γ)
    (hstable : HasStableFormulas M) :
    IsCompact (range (fun p => fun q => θ.stableSection hstable p q)) :=
  isCompact_range (θ.continuous_stableSection_pointwise hstable)

/-- Logical closedness of a set of types makes its stable sections closed
for the uniform metric, even though the section map need not be norm-continuous. -/
theorem isClosed_image_stableSection (θ : FormulaSchema Γ) (hstable : HasStableFormulas M)
    (K : Set (OverModel M Γ)) (hK : IsClosed K) : IsClosed (θ.stableSection hstable '' K) :=
  isClosed_image_boundedContinuousFunction_of_compact_pointwise
    (θ.stableSection hstable) (θ.continuous_stableSection_pointwise hstable) K hK.isCompact

/-- For such section families, precompactness is enough for actual metric compactness. -/
theorem isCompact_image_stableSection_of_totallyBounded (θ : FormulaSchema Γ)
    (hstable : HasStableFormulas M) (K : Set (OverModel M Γ)) (hK : IsClosed K)
    (htotal : TotallyBounded (θ.stableSection hstable '' K)) :
    IsCompact (θ.stableSection hstable '' K) :=
  isCompact_iff_totallyBounded_isComplete.mpr
    ⟨htotal, (θ.isClosed_image_stableSection hstable K hK).isComplete⟩

end FormulaSchema

end CompleteTypeSpace

end

end ContinuousLogic
