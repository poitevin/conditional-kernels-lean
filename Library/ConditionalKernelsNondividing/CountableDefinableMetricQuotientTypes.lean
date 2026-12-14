import ConditionalKernelsNondividing.CountableDefinableMetricQuotientProfiles
import ConditionalKernelsNondividing.PredicateParameterFamilyTypes

/-! Interpreting complete real types over the finitary countable quotient expansion. -/

namespace ContinuousLogic.CountableDefinableMetricQuotient

open CompleteTypeSpace Filter

noncomputable section

universe u v w x y

variable {L : Signature.{u, v, w}} {Γ : RealContext L} {d : ℕ} {Ω : Context L d}
  {M : Prestructure.{u, v, w, x} L} {N : Prestructure.{u, v, w, y} L}
  (F : Schema Γ) (δ : DistancePredicate Γ M) (h : Approximates F δ) (hδ : IsPseudometric M δ)

/-- The type of a real tuple over the countable quotient expansion of its base. -/
def typeOverQuotientInExtension (e : ElementaryEmbedding M N) (a : N.Assignment Ω) :
    OverModel (expandQuotient F δ h) (some ∘ Ω) :=
  typeOfElementaryExtension (parameter := fun _ p => p) (elementaryEmbedQuotient F δ h e hδ)
    (realAssignment F (extendDistance F h e) (Approximates.extend F h e) a)

/-- Interpret a complete real type over the countable quotient expansion of its base. -/
def interpretType (q : OverModel M Ω) : OverModel (expandQuotient F δ h) (some ∘ Ω) :=
  typeOverQuotientInExtension F δ h hδ (ultrapowerElementaryEmbedding q) (ultrapowerTuple q)

/-- Any realizing elementary extension yields the same interpretation. -/
theorem interpretType_typeOfElementaryExtension (e : ElementaryEmbedding M N) (a : N.Assignment Ω) :
    interpretType F δ h hδ (typeOfElementaryExtension (parameter := fun _ p => p) e a) =
      typeOverQuotientInExtension F δ h hδ e a := by
  let q := typeOfElementaryExtension (parameter := fun _ p => p) e a
  apply Subtype.ext
  exact realizedCompleteTypeProfile_expandQuotient_eq F δ h (ultrapowerElementaryEmbedding q) hδ e
    (ultrapowerTuple q) a (realizedCompleteTypeProfile_ultrapowerTuple q)

/-- Interpretation commutes with pullback along an elementary lift preserving the real codes. -/
theorem interpretType_pullbackAlong_of_isCodeLift
    {δN : DistancePredicate Γ N} {hN : Approximates F δN} (hδN : IsPseudometric N δN)
    (e : ElementaryEmbedding M N)
    (E : ElementaryEmbedding (expandQuotient F δ h) (expandQuotient F δN hN))
    (he : IsCodeLift e E.toEmbedding) (q : OverModel N Ω) :
    interpretType F δ h hδ (pullbackAlong e q) = pullbackAlong E (interpretType F δN hN hδN q) := by
  let g := ultrapowerElementaryEmbedding q
  let a := ultrapowerTuple q
  let G := elementaryEmbedQuotient F δN hN g hδN
  change interpretType F δ h hδ (typeOfElementaryExtension (parameter := fun _ p => p) (g.comp e) a) =
    pullbackAlong E (typeOverQuotientInExtension F δN hN hδN g a)
  rw [interpretType_typeOfElementaryExtension]
  apply Subtype.ext
  rw [pullbackAlong_val]
  change realizedCompleteTypeProfile _ (fun s p => embedQuotient F δ h hδ (g.comp e) s p)
      (realAssignment F (extendDistance F h (g.comp e)) (Approximates.extend F h (g.comp e)) a) =
    CompleteTypeProfile.restrictParameters (fun s p => E s p)
      (realizedCompleteTypeProfile _ (fun s p => G s p)
        (realAssignment F (extendDistance F hN g) (Approximates.extend F hN g) a))
  rw [CompleteTypeProfile.restrictParameters_realizedCompleteTypeProfile]
  exact realizedCompleteTypeProfile_expandQuotient_eq_of_isCodeLift F δ h (g.comp e)
    (hδ.extend F h (g.comp e)) (hδN.extend F hN g) (g.comp e) (embedQuotient F δ h hδ (g.comp e))
    (G.toEmbedding.comp E.toEmbedding) (embedQuotient_isCodeLift hδ (g.comp e))
    ((embedQuotient_isCodeLift hδN g).comp he) a a rfl

/-- Interpretation commutes with changing the base along a real elementary embedding. -/
theorem interpretType_pullbackAlong (e : ElementaryEmbedding M N) (q : OverModel N Ω) :
    interpretType F δ h hδ (pullbackAlong e q) =
      pullbackAlong (elementaryEmbedQuotient F δ h e hδ)
        (interpretType F (extendDistance F h e) (Approximates.extend F h e) (hδ.extend F h e) q) :=
  interpretType_pullbackAlong_of_isCodeLift F δ h hδ (hδ.extend F h e) e
    (elementaryEmbedQuotient F δ h e hδ) (embedQuotient_isCodeLift hδ e) q

private theorem approximates_unique {δ₁ δ₂ : DistancePredicate Γ M}
    (h₁ : Approximates F δ₁) (h₂ : Approximates F δ₂) : δ₁ = δ₂ := by
  funext a b
  exact tendsto_nhds_unique (tendsto_stageValue F h₁ a b) (tendsto_stageValue F h₂ a b)

private def elementaryEmbedQuotientTo {δN : DistancePredicate Γ N} (hN : Approximates F δN)
    (e : ElementaryEmbedding M N) : ElementaryEmbedding (expandQuotient F δ h) (expandQuotient F δN hN) := by
  have heq : δN = extendDistance F h e := approximates_unique F hN (Approximates.extend F h e)
  subst δN
  exact elementaryEmbedQuotient F δ h e hδ

private theorem elementaryEmbedQuotientTo_isCodeLift {δN : DistancePredicate Γ N}
    (hN : Approximates F δN) (e : ElementaryEmbedding M N) :
    IsCodeLift e (elementaryEmbedQuotientTo F δ h hδ hN e).toEmbedding := by
  have heq : δN = extendDistance F h e := approximates_unique F hN (Approximates.extend F h e)
  subst δN
  exact embedQuotient_isCodeLift hδ e

/-- A real automorphism lifts to an automorphism of the countable quotient expansion. -/
def mapQuotientAutomorphism (σ : Isomorphism M M) :
    Isomorphism (expandQuotient F δ h) (expandQuotient F δ h) where
  toEmbedding := (elementaryEmbedQuotientTo F δ h hδ h (ElementaryEmbedding.ofIsomorphism σ)).toEmbedding
  bijective := by
    let e := ElementaryEmbedding.ofIsomorphism σ
    let E := (elementaryEmbedQuotientTo F δ h hδ h e).toEmbedding
    have he : IsCodeLift e E := elementaryEmbedQuotientTo_isCodeLift F δ h hδ h e
    intro s
    cases s with
    | some r =>
      change Function.Bijective (E (some r))
      rw [funext (he.1 r)]
      exact σ.bijective r
    | none =>
      let f : ProfileSpace M δ → ProfileSpace M δ := E none
      have hf : Isometry f := E.isometry none
      have hrange : Set.range (profileCode M δ) ⊆ Set.range f := by
        rintro _ ⟨a, rfl⟩
        let b : Tuple Γ M := fun i => (σ.toEquiv (Γ i)).symm (a i)
        have hb : mapTuple e.toEmbedding b = a := by
          funext i
          exact (σ.toEquiv (Γ i)).apply_symm_apply (a i)
        exact ⟨profileCode M δ b, (he.2 b).trans (congrArg (profileCode M δ) hb)⟩
      have hd : DenseRange f := (denseRange_profileCode M δ).mono hrange
      have hsurj : Function.Surjective f := by
        rw [← Set.range_eq_univ, ← hf.isClosedEmbedding.isClosed_range.closure_eq]
        exact dense_iff_closure_eq.mp hd
      exact ⟨hf.injective, hsurj⟩

theorem mapQuotientAutomorphism_isCodeLift (σ : Isomorphism M M) :
    IsCodeLift (ElementaryEmbedding.ofIsomorphism σ) (mapQuotientAutomorphism F δ h hδ σ).toEmbedding :=
  elementaryEmbedQuotientTo_isCodeLift F δ h hδ h (ElementaryEmbedding.ofIsomorphism σ)

/-- Interpretation commutes with the action of real automorphisms. -/
theorem interpretType_pullbackAlong_automorphism (σ : Isomorphism M M) (q : OverModel M Ω) :
    interpretType F δ h hδ (pullbackAlong (ElementaryEmbedding.ofIsomorphism σ) q) =
      pullbackAlong (ElementaryEmbedding.ofIsomorphism (mapQuotientAutomorphism F δ h hδ σ))
        (interpretType F δ h hδ q) :=
  interpretType_pullbackAlong_of_isCodeLift F δ h hδ hδ (ElementaryEmbedding.ofIsomorphism σ)
    (ElementaryEmbedding.ofIsomorphism (mapQuotientAutomorphism F δ h hδ σ))
    (mapQuotientAutomorphism_isCodeLift F δ h hδ σ) q

/-- A real automorphism fixing a type also fixes its countable quotient interpretation. -/
theorem interpretType_fixed_of_fixed (σ : Isomorphism M M) (q : OverModel M Ω)
    (hq : pullbackAlong (ElementaryEmbedding.ofIsomorphism σ) q = q) :
    pullbackAlong (ElementaryEmbedding.ofIsomorphism (mapQuotientAutomorphism F δ h hδ σ))
      (interpretType F δ h hδ q) = interpretType F δ h hδ q := by
  rw [← interpretType_pullbackAlong_automorphism, hq]

end

end ContinuousLogic.CountableDefinableMetricQuotient
