import NakanoLattices.MetricImaginaries.SubmodelExpansion
import ConditionalKernelsNondividing.RealFormulaSections
import ConditionalKernelsNondividing.UniversalCanonicalSections
import ConditionalKernelsNondividing.ImaginaryAlgebraicBaseDescent

/-! The two uses of invariance in Lemma 11.12. First use automorphisms
fixing the small model, then all automorphisms fixing acl(e). -/

namespace NakanoLattices.MetricImaginaries.Submodel

open ContinuousLogic ContinuousLogic.CompleteTypeSpace Set
open ContinuousLogic.CountableDefinableMetricQuotientFamily
open ContinuousLogic.CountableDefinableMetricQuotient (Tuple mapTuple profileCode ProfileSpace)
open ContinuousLogic.CountableImaginaryFamily (QuotientData family distances approximates isPseudometric expansion)

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
universe v w z

variable {L : Signature.{0,0,0}} {U : Structure.{0,0,0,v} L}
  {M : Structure.{0,0,0,w} L} (j : ElementaryEmbedding M.toPrestructure U.toPrestructure)
local notation "P" => U.toPrestructure
local notation "F" => family P
local notation "δ" => distances P
local notation "ha" => approximates P
local notation "hd" => isPseudometric P
local notation "V" => expandStructure F U δ ha
local notation "W" => expansion P
local notation "B" => elementaryModelBase j

local notation "res(" g ")" => restrictAutomorphism F δ ha g
local notation "real(" R ")" => restrictRealIndexedType F δ ha hd R
local notation "acl(" e ")" => algebraicClosure V (pointParameterFamily V e)
local notation "named(" A ")" => liftedSubsetParameter V A

variable {I : Type z} (sorts : I → L.SortType)

theorem fixed_real_values (R : IndexedGlobalType W (Sum.inl ∘ sorts))
    (A : ∀ s, Set ((V).Carrier s))
    (hinv : ∀ n indices, IsInvariantOver (named(A)) (R.finiteType n indices))
    (τ : Isomorphism W W) (hτ : τ.Fixes A) :
    ∀ n indices (φ : ParameterizedFormula L (P).Carrier (sorts ∘ indices)),
      ((real(R)).finiteType n indices).1 (φ.reindexParameters (fun r x => res(τ) r x)) =
        ((real(R)).finiteType n indices).1 φ := by
  apply ((real(R)).pullback_eq_iff_formulas (res(τ))).mp
  apply (restrictRealIndexedType_fixed_iff F δ ha hd R τ).mp
  apply (R.pullback_eq_iff_formulas τ).mpr
  exact fun n indices => hinv n indices τ (fun s a => hτ s a.down.1 a.down.2)

variable {κ : Cardinal.{v}}
    (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
    (hκ : Cardinal.aleph0 < κ)

include hsat hκ in
/-- Invariance over acl(e) passes to the real type over M. -/
theorem model_invariant [∀ r, CompleteSpace (M.Carrier r)]
    {s : (signature F).SortType} {e : (V).Carrier s} (he : e ∈ image j s)
    (R : IndexedGlobalType W (Sum.inl ∘ sorts))
    (hinv : ∀ n indices, IsInvariantOver (named(acl(e))) (R.finiteType n indices)) :
    ∀ n indices, IsInvariantOver (liftedSubsetParameter U B) ((real(R)).finiteType n indices) := by
  letI : ∀ r, CompleteSpace ((V).Carrier r) :=
    (CountableImaginaryFamily.isSaturated_expansion hsat hκ).completeSpace_carrier
      (Cardinal.aleph0_lt_iff_aleph_one_le.mp hκ)
  have hsub := acl_subset j he
  intro n indices g hg φ
  have hfix := fixes_image j g (fun r x hx => hg r (ULift.up ⟨x, hx⟩))
  let τ := mapAutomorphism F δ ha hd g
  have hτ : τ.Fixes (acl(e)) := fun t x hx => hfix t x (hsub t hx)
  have hval := fixed_real_values sorts R (acl(e)) hinv τ hτ n indices φ
  have hlift : (fun r x => res(τ) r x) = (fun r x => g r x) :=
    funext fun r => funext ((mapAutomorphism_isCodeLift F δ ha hd g).1 r)
  rw [hlift] at hval
  exact hval

include hsat hhom hκ in
/-- If every automorphism fixing the real restriction fixes the family
pointwise, all its entries belong to acl(e) in the same expansion. -/
theorem algebraic_of_fixed {s : (signature F).SortType} (e : (V).Carrier s)
    (hsmall : Cardinal.mk (Σ t, LiftedSubsetNames V (acl(e)) t) < κ)
    (R : IndexedGlobalType W (Sum.inl ∘ sorts))
    (hinv : ∀ n indices, IsInvariantOver (named(acl(e))) (R.finiteType n indices))
    (C : ∀ r, Set (U.Carrier r))
    (hC : ∀ g : Isomorphism P P, (∀ n indices (φ : ParameterizedFormula L (P).Carrier (sorts ∘ indices)),
      ((real(R)).finiteType n indices).1 (φ.reindexParameters (fun r x => g r x)) =
        ((real(R)).finiteType n indices).1 φ) → g.Fixes C) :
    ∀ r, C r ⊆ acl(e) (.inl r) := by
  have hs := CountableImaginaryFamily.isSaturated_expansion hsat hκ
  have hh := CountableImaginaryFamily.isStronglyHomogeneous_expansion hsat hhom hκ
  letI : ∀ r, CompleteSpace ((V).Carrier r) :=
    hs.completeSpace_carrier (Cardinal.aleph0_lt_iff_aleph_one_le.mp hκ)
  intro r x hx
  rw [← definableClosure_algebraicClosure_eq, definableClosure_eq_automorphismFixedPoints
    hs hh hκ.le _ _ hsmall]
  intro τ hτ
  exact hC (res(τ)) (fixed_real_values sorts R (acl(e)) hinv τ hτ) r x hx

end
end NakanoLattices.MetricImaginaries.Submodel
