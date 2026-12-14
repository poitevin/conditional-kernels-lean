import ConditionalKernelsNondividing.IndexedRationalCanonicalParameters
import Mathlib.Data.List.OfFn
import Mathlib.SetTheory.Cardinal.Arithmetic

/-! Dense rational indexed canonical families are small whenever the tuple index is small. -/

namespace ContinuousLogic.CompleteTypeSpace

noncomputable section

universe u v w x z

namespace IndexedRationalFormulaSchema

variable {L : Signature.{u, v, w}} {I : Type z} (sorts : I → L.SortType)
    [Countable L.SortType] [Countable L.FunctionSymbol] [Countable L.PredicateSymbol]

private def schemaNatCode {n : ℕ} {Γ : Context L n} (θ : RationalFormulaSchema Γ) : ℕ :=
  @Encodable.encode _ (Encodable.ofCountable _) θ

private theorem schemaNatCode_injective {n : ℕ} {Γ : Context L n} :
    Function.Injective (schemaNatCode (Γ := Γ)) :=
  @Encodable.encode_injective _ (Encodable.ofCountable _)

/-- A coordinate list determines the object context; one natural number then
codes the rational schema in that context. -/
def encode (θ : IndexedRationalFormulaSchema sorts) : List I × ℕ :=
  (List.ofFn θ.indices, schemaNatCode θ.formula)

theorem encode_injective : Function.Injective (encode sorts) := by
  rintro ⟨m, f, φ⟩ ⟨n, g, ψ⟩ heq
  have hmn : m = n := by
    simpa only [encode, List.length_ofFn] using congrArg (fun p : List I × ℕ => p.1.length) heq
  subst n
  have hfg : f = g := List.ofFn_injective (congrArg Prod.fst heq)
  subst g
  have hφ : φ = ψ := schemaNatCode_injective (congrArg Prod.snd heq)
  subst ψ
  rfl

instance [Countable I] : Countable (IndexedRationalFormulaSchema sorts) :=
  (encode_injective sorts).countable

/-- The language contributes only an aleph-zero factor, even though its full
semantic connective syntax can be uncountable. -/
theorem mk_le_list_mul_aleph0 :
    Cardinal.mk (IndexedRationalFormulaSchema sorts) ≤
      Cardinal.lift.{max u v w} (Cardinal.mk (List I)) * Cardinal.aleph0 := by
  let liftEncode (θ : IndexedRationalFormulaSchema sorts) : ULift.{max u v w} (List I × ℕ) :=
    ULift.up (encode sorts θ)
  have hinj : Function.Injective liftEncode := by
    intro first second heq
    exact encode_injective sorts (congrArg ULift.down heq)
  have h := Cardinal.mk_le_of_injective hinj
  simpa only [Cardinal.mk_uLift, Cardinal.mk_prod, Cardinal.lift_mul, Cardinal.lift_lift,
    Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_uzero] using h

end IndexedRationalFormulaSchema

end

end ContinuousLogic.CompleteTypeSpace

namespace ContinuousLogic.CompleteTypeSpace.IndexedRationalCanonicalBaseRepresentation

open CountableDefinableMetricQuotientFamily

noncomputable section

universe u v w x z

variable {L : Signature.{u, v, w}} {U : Structure.{u, v, w, x} L}
  {I : Type z} {sorts : I → L.SortType} {q : IndexedGlobalType U.toPrestructure sorts}
  (R : IndexedRationalCanonicalBaseRepresentation q)

local notation "V" => expandStructure R.schema U R.distances R.approximates

/-- Exactly one canonical-parameter name occurs in each imaginary formula-schema sort,
while every original real sort contributes no names. -/
def canonicalParameterNamesEquiv :
    (Σ s, LiftedSubsetNames V R.canonicalParameterFamily s) ≃
      ULift.{max u v w x} (IndexedRationalFormulaSchema sorts) where
  toFun i := match i with
    | ⟨.inl _, a⟩ => False.elim a.down.2
    | ⟨.inr θ, _⟩ => ULift.up θ
  invFun θ := ⟨.inr θ.down, ULift.up ⟨R.canonicalParameter θ.down, Set.mem_singleton _⟩⟩
  left_inv := by
    rintro ⟨s, a⟩
    cases s with
    | inl r => exact False.elim a.down.2
    | inr θ =>
      refine Sigma.ext rfl (heq_of_eq ?_)
      apply ULift.ext
      apply Subtype.ext
      exact (show a.down.1 = R.canonicalParameter θ from a.down.2).symm
  right_inv := by
    rintro ⟨θ⟩
    rfl

/-- The canonical family has the lifted cardinality of the formula-schema index set. -/
theorem mk_liftedCanonicalParameterFamily :
    Cardinal.mk (Σ s, LiftedSubsetNames V R.canonicalParameterFamily s) =
      Cardinal.lift.{max u v w x} (Cardinal.mk (IndexedRationalFormulaSchema sorts)) := by
  simpa only [Cardinal.mk_uLift] using Cardinal.mk_congr R.canonicalParameterNamesEquiv

/-- Canonical-family smallness is an explicit bound on the finite-selection schema index. -/
theorem canonicalParameterFamily_small_iff {κ : Cardinal.{max u v w x z}} :
    Cardinal.mk (Σ s, LiftedSubsetNames V R.canonicalParameterFamily s) < κ ↔
      Cardinal.lift.{max u v w x} (Cardinal.mk (IndexedRationalFormulaSchema sorts)) < κ := by
  rw [R.mk_liftedCanonicalParameterFamily]

/-- For a countable signature, only the tuple index needs a size bound. No
full semantic-schema bound or regularity assumption is required. -/
theorem canonicalParameterFamily_small_of_smallIndex
    [Countable L.SortType] [Countable L.FunctionSymbol] [Countable L.PredicateSymbol]
    {κ : Cardinal.{max u v w x z}} (hκ : Cardinal.aleph0 < κ)
    (hI : Cardinal.lift.{max u v w x} (Cardinal.mk I) < κ) :
    Cardinal.mk (Σ s, LiftedSubsetNames V R.canonicalParameterFamily s) < κ := by
  have hlist : Cardinal.lift.{max u v w x} (Cardinal.mk (List I)) < κ :=
    (Cardinal.lift_le.2 (Cardinal.mk_list_le_max I)).trans_lt (by
      simpa only [Cardinal.lift_max, Cardinal.lift_aleph0] using max_lt hκ hI)
  have hbound : Cardinal.lift.{max u v w x} (Cardinal.mk (IndexedRationalFormulaSchema sorts)) ≤
      Cardinal.lift.{max u v w x} (Cardinal.mk (List I)) * Cardinal.aleph0 := by
    simpa only [Cardinal.lift_mul, Cardinal.lift_lift, Cardinal.lift_aleph0] using
      (Cardinal.lift_le.2 (IndexedRationalFormulaSchema.mk_le_list_mul_aleph0 sorts) :
        Cardinal.lift.{max u v w x} (Cardinal.mk (IndexedRationalFormulaSchema sorts)) ≤
          Cardinal.lift.{max u v w x}
            (Cardinal.lift.{max u v w} (Cardinal.mk (List I)) * Cardinal.aleph0))
  rw [R.mk_liftedCanonicalParameterFamily]
  exact hbound.trans_lt (Cardinal.mul_lt_of_lt hκ.le hlist hκ)

end

end ContinuousLogic.CompleteTypeSpace.IndexedRationalCanonicalBaseRepresentation
