import ConditionalKernelsNondividing.CountableDefinableMetricQuotientFamily
import ContinuousLogic.Syntax.CountableEncoding

/-! Countable families of completed quotient sorts preserve a countable total signature. -/

namespace ContinuousLogic.CountableDefinableMetricQuotientFamily

noncomputable section

universe u v w a

variable {L : Signature.{u, v, w}} {ι : Type a} (F : Schema L ι)

instance countableExpandedSorts [Countable L.SortType] [Countable ι] :
    Countable (signature F).SortType := by
  change Countable (L.SortType ⊕ ι)
  infer_instance

/-- No new function symbols are added: only the real symbols are lifted. -/
instance countableExpandedFunctionSymbols [Countable L.FunctionSymbol] :
    Countable (signature F).FunctionSymbol := by
  let embed : L.FunctionSymbol → (signature F).FunctionSymbol := fun ⟨arity, domain, codomain, symbol⟩ =>
    ⟨arity, Sum.inl ∘ domain, .inl codomain, .real symbol⟩
  have hsurj : Function.Surjective embed := by
    rintro ⟨arity, domain, codomain, symbol⟩
    cases symbol with
    | real symbol => exact ⟨⟨_, _, _, symbol⟩, rfl⟩
  exact hsurj.countable

/-- The new predicate symbols are indexed by a quotient sort and a finite
prefix length, so a countable quotient family adds only countably many. -/
instance countableExpandedPredicateSymbols [Countable L.PredicateSymbol] [Countable ι] :
    Countable (signature F).PredicateSymbol := by
  let embed : L.PredicateSymbol ⊕ (ι × ℕ) → (signature F).PredicateSymbol := fun
    | .inl ⟨arity, domain, symbol⟩ => ⟨arity, Sum.inl ∘ domain, .real symbol⟩
    | .inr ⟨i, n⟩ => ⟨_, _, .evaluate i n⟩
  have hsurj : Function.Surjective embed := by
    rintro ⟨arity, domain, symbol⟩
    cases symbol with
    | real symbol => exact ⟨.inl ⟨_, _, symbol⟩, rfl⟩
    | evaluate i n => exact ⟨.inr ⟨i, n⟩, rfl⟩
  exact hsurj.countable

end

end ContinuousLogic.CountableDefinableMetricQuotientFamily
