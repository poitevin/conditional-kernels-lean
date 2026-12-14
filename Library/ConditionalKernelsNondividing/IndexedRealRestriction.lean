import ConditionalKernelsNondividing.IndexedQuotientTypes

/-! Real restriction of arbitrary coherent indexed types in quotient expansions.

Real restriction commutes with every finite coordinate selection. It is inverse
to interpretation, so a real stabilizer base controls all imaginary-parameter
formula values of the original indexed type.
-/

namespace ContinuousLogic.CountableDefinableMetricQuotientFamily

open CompleteTypeSpace

noncomputable section

universe u v w a x z

variable {L : Signature.{u, v, w}} {ι : Type a}
    {M : Prestructure.{u, v, w, x} L}
    (F : Schema L ι) (δ : Distances F M) (h : Approximates F δ) (hδ : IsPseudometric F δ)

include hδ in
/-- Restricting the language commutes with all finite variable selections. -/
theorem restrictRealType_variableRestriction
    {m n : ℕ} {Γ : Context L m} {Δ : Context L n}
    (rename : Context.Renaming Γ Δ)
    (q : OverModel (expand F δ h) (Sum.inl ∘ Δ)) :
    restrictRealType F δ h
      (variableRestriction (realRenaming F rename) (expand F δ h) (fun _ p => p) q) =
      variableRestriction rename M (fun _ p => p) (restrictRealType F δ h q) := by
  have hinj : Function.Injective (interpretType (Ω := Γ) F δ h hδ) :=
    (show Function.LeftInverse (restrictRealType F δ h) (interpretType F δ h hδ) from
      restrictRealType_interpretType F δ h hδ).injective
  apply hinj
  rw [interpretType_restrictRealType, ← interpretType_variableRestriction,
    interpretType_restrictRealType]

/-- Forget imaginary symbols and parameters in every finite restriction of an
indexed global type whose object variables are real. -/
def restrictRealIndexedType {I : Type z} {sorts : I → L.SortType}
    (q : IndexedGlobalType (expand F δ h) (Sum.inl ∘ sorts)) : IndexedGlobalType M sorts where
  finiteType n indices := restrictRealType F δ h (q.finiteType n indices)
  coherent indices select := by
    rw [← restrictRealType_variableRestriction F δ h hδ]
    congr 1
    rw [realRenaming_indexedRenaming]
    exact q.coherent indices select

@[simp]
theorem restrictRealIndexedType_interpretIndexedType {I : Type z} {sorts : I → L.SortType}
    (q : IndexedGlobalType M sorts) :
    restrictRealIndexedType F δ h hδ (interpretIndexedType F δ h hδ q) = q := by
  apply IndexedGlobalType.ext sorts
  intro n indices
  exact restrictRealType_interpretType F δ h hδ (q.finiteType n indices)

@[simp]
theorem interpretIndexedType_restrictRealIndexedType {I : Type z} {sorts : I → L.SortType}
    (q : IndexedGlobalType (expand F δ h) (Sum.inl ∘ sorts)) :
    interpretIndexedType F δ h hδ (restrictRealIndexedType F δ h hδ q) = q := by
  apply IndexedGlobalType.ext (M := expand F δ h) (Sum.inl ∘ sorts)
  intro n indices
  exact interpretType_restrictRealType F δ h hδ (q.finiteType n indices)

/-- Every mixed indexed global type in real variables is exactly the
interpretation of its real restriction, without cardinality assumptions. -/
def realIndexedTypeEquiv {I : Type z} (sorts : I → L.SortType) :
    IndexedGlobalType (expand F δ h) (Sum.inl ∘ sorts) ≃ IndexedGlobalType M sorts where
  toFun := restrictRealIndexedType F δ h hδ
  invFun := interpretIndexedType F δ h hδ
  left_inv := interpretIndexedType_restrictRealIndexedType F δ h hδ
  right_inv := restrictRealIndexedType_interpretIndexedType F δ h hδ

/-- An exact stabilizer base for the real restriction is also an exact base
for the original indexed type over all completed imaginary parameters. -/
theorem restrictRealIndexedType_stabilizer_iff {I : Type z} {sorts : I → L.SortType}
    (q : IndexedGlobalType (expand F δ h) (Sum.inl ∘ sorts))
    (C : ∀ s, Set (M.Carrier s))
    (hC : ∀ σ : Isomorphism M M,
      (∀ n indices (φ : ParameterizedFormula L M.Carrier (sorts ∘ indices)),
        ((restrictRealIndexedType F δ h hδ q).finiteType n indices).1
          (φ.reindexParameters (fun s p => σ s p)) =
        ((restrictRealIndexedType F δ h hδ q).finiteType n indices).1 φ) ↔ σ.Fixes C)
    (τ : Isomorphism (expand F δ h) (expand F δ h)) :
    (∀ n indices (φ : ParameterizedFormula (signature F) (expand F δ h).Carrier
        ((Sum.inl ∘ sorts) ∘ indices)),
      (q.finiteType n indices).1 (φ.reindexParameters (fun s p => τ s p)) =
        (q.finiteType n indices).1 φ) ↔ τ.Fixes (realBase F δ h C) := by
  simpa only [interpretIndexedType_restrictRealIndexedType] using
    interpretIndexedType_stabilizer_iff F δ h hδ (restrictRealIndexedType F δ h hδ q) C hC τ

end

end ContinuousLogic.CountableDefinableMetricQuotientFamily
