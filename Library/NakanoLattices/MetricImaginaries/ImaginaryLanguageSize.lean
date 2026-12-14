import NakanoLattices.MetricImaginaries.ApproximateRepresentatives
import ConditionalKernelsNondividing.PointWeakRealCodes

/-! Choose the monster size before choosing its quotient points.
The apparently model-dependent indices are determined by their syntax,
since the same sequence of finite formulas has only one uniform limit. -/

namespace NakanoLattices.MetricImaginaries.Approximate

open ContinuousLogic ContinuousLogic.CompleteTypeSpace Filter Set
open ContinuousLogic.CountableImaginaryFamily (QuotientData family distances approximates isPseudometric expansion)
open ContinuousLogic.CountableDefinableMetricQuotient
  (Tuple ProfileSpace profileCode truncate mapTuple prefixEvaluation)
open ContinuousLogic.CountableDefinableMetricQuotientFamily
open scoped Topology

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
universe v w

variable {L : Signature.{0,0,0}} {U : Structure.{0,0,0,v} L}
local notation "P" => U.toPrestructure
local notation "F" => family P
local notation "V" => expandStructure F U (distances P) (approximates P)
local notation "W" => expansion P

open Cardinal

abbrev Presentation (S : Signature.{0,0,0}) :=
  Σ Γ : ℕ → S.SortType, CountableDefinableMetricQuotient.Schema Γ

def presentation (i : QuotientData P) : Presentation L := ⟨i.context, i.schema⟩

theorem presentation_injective :
    Function.Injective (presentation (U := U)) := by
  rintro ⟨Γ, α, d, h, hd⟩ ⟨Δ, β, d', h', hd'⟩ he
  change (⟨Γ, α⟩ : Presentation L) = ⟨Δ, β⟩ at he
  cases he
  have eq : d = d' := by
    funext a b
    exact tendsto_nhds_unique
      (CountableDefinableMetricQuotient.tendsto_stageValue α h a b)
      (CountableDefinableMetricQuotient.tendsto_stageValue α h' a b)
  cases eq
  rfl

/-- A quotient index contributes one sort and one predicate for each
prefix length. The original function and predicate symbols remain. -/
abbrev Symbols (S : Signature.{0,0,0}) :=
  SignatureCardinal.Alphabet S ⊕ (Presentation S × Option ℕ)

def languageBound (S : Signature.{0,0,0}) : Cardinal.{v} :=
  max ℵ₀ #(ULift.{v} (Symbols S))

theorem alphabet_bound (i : QuotientData P) :
    #(WitnessIndexing.LiftedSignatureAlphabet V) ≤ languageBound.{v} L := by
  letI : Nonempty (QuotientData P) := ⟨i⟩
  let read := Function.invFun (presentation (U := U))
  have hi : Function.LeftInverse read (presentation (U := U)) :=
    Function.leftInverse_invFun presentation_injective
  let send : Symbols L → SignatureCardinal.Alphabet (signature F)
    | .inl (.sort s) => .sort (.inl s)
    | .inl (.function ⟨n, Γ, r, f⟩) => .function ⟨n, Sum.inl ∘ Γ, .inl r, .real f⟩
    | .inl (.predicate ⟨n, Γ, r⟩) => .predicate ⟨n, Sum.inl ∘ Γ, .real r⟩
    | .inr (c, none) => .sort (.inr (read c))
    | .inr (c, some n) => .predicate ⟨_, _, .evaluate (read c) n⟩
  have onto : Function.Surjective send := by
    rintro (s | ⟨n, Γ, r, f⟩ | ⟨n, Γ, r⟩)
    · cases s with
      | inl a => exact ⟨.inl (.sort a), rfl⟩
      | inr a =>
        refine ⟨.inr (presentation a, none), ?_⟩
        change SignatureCardinal.Alphabet.sort (L := signature F) (.inr (read (presentation a))) = _
        rw [hi a]
    · cases f with
      | real g => exact ⟨.inl (.function ⟨_, _, _, g⟩), rfl⟩
    · cases r with
      | real p => exact ⟨.inl (.predicate ⟨_, _, p⟩), rfl⟩
      | evaluate a m =>
        refine ⟨.inr (presentation a, some m), ?_⟩
        dsimp only [send]
        rw [hi a]
  let lift : ULift.{v} (Symbols L) → WitnessIndexing.LiftedSignatureAlphabet V :=
    fun a => ULift.up (send a.down)
  refine (Cardinal.mk_le_of_surjective (f := lift) ?_).trans (le_max_right _ _)
  rintro ⟨y⟩
  obtain ⟨x, rfl⟩ := onto y
  exact ⟨ULift.up x, rfl⟩

/-- A single cardinal bound, independent of the model, works for every e. -/
theorem point_bound (i : QuotientData P) (e : ProfileSpace P i.distance) :
    closureParameterBound V (pointParameterFamily V (s := .inr i) e) ≤
      languageBound.{v} L ^ ℵ₀ := by
  let E := pointParameterFamily V (s := .inr i) e
  have hω : ℵ₀ ≤ languageBound.{v} L := le_max_left _ _
  have hn : #(WitnessIndexing.TotalParameter (LiftedSubsetNames V E)) ≤ languageBound.{v} L :=
    (Cardinal.mk_le_aleph0_iff.mpr (countable_liftedPointParameterNames V (s := .inr i) e)).trans hω
  have ha := alphabet_bound i
  exact Cardinal.power_le_power_right (max_le hω (CardinalBounds.mk_sum_le hω ha hn))

end
end NakanoLattices.MetricImaginaries.Approximate
