import ConditionalKernelsNondividing.CountableDefinableMetricQuotientFamilyProfiles
import ConditionalKernelsNondividing.PredicateParameterFamilyTypes

/-! Interpreting complete real types over simultaneous countable quotient expansions. -/

namespace ContinuousLogic.CountableDefinableMetricQuotientFamily

open CompleteTypeSpace Filter
open CountableDefinableMetricQuotient (Tuple ProfileSpace profileCode mapTuple denseRange_profileCode)

noncomputable section

universe u v w a x y

variable {L : Signature.{u, v, w}} {ι : Type a} {d : ℕ} {Ω : Context L d}
  {M : Prestructure.{u, v, w, x} L} {N : Prestructure.{u, v, w, y} L}
  (F : Schema L ι) (δ : Distances F M) (h : Approximates F δ) (hδ : IsPseudometric F δ)

/-- The type of a real tuple over the simultaneous countable quotient expansion of its base. -/
def typeOverExpansionInExtension (e : ElementaryEmbedding M N) (a : N.Assignment Ω) :
    OverModel (expand F δ h) (Sum.inl ∘ Ω) :=
  typeOfElementaryExtension (parameter := fun _ p => p) (elementaryEmbed F δ h e hδ)
    (realAssignment F (extendDistances F δ h e) (h.extend e) a)

/-- Interpret a complete real type over the simultaneous countable quotient expansion of its base. -/
def interpretType (q : OverModel M Ω) : OverModel (expand F δ h) (Sum.inl ∘ Ω) :=
  typeOverExpansionInExtension F δ h hδ (ultrapowerElementaryEmbedding q) (ultrapowerTuple q)

/-- Any realizing elementary extension yields the same interpretation. -/
theorem interpretType_typeOfElementaryExtension (e : ElementaryEmbedding M N) (a : N.Assignment Ω) :
    interpretType F δ h hδ (typeOfElementaryExtension (parameter := fun _ p => p) e a) =
      typeOverExpansionInExtension F δ h hδ e a := by
  let q := typeOfElementaryExtension (parameter := fun _ p => p) e a
  apply Subtype.ext
  exact realizedCompleteTypeProfile_expand_eq F δ h (ultrapowerElementaryEmbedding q) hδ e
    (ultrapowerTuple q) a (realizedCompleteTypeProfile_ultrapowerTuple q)

/-- Interpretation commutes with pullback along an elementary lift preserving the real codes. -/
theorem interpretType_pullbackAlong_of_isCodeLift
    {δN : Distances F N} {hN : Approximates F δN} (hδN : IsPseudometric F δN)
    (e : ElementaryEmbedding M N)
    (E : ElementaryEmbedding (expand F δ h) (expand F δN hN))
    (he : IsCodeLift e E.toEmbedding) (q : OverModel N Ω) :
    interpretType F δ h hδ (pullbackAlong e q) = pullbackAlong E (interpretType F δN hN hδN q) := by
  let g := ultrapowerElementaryEmbedding q
  let a := ultrapowerTuple q
  let G := elementaryEmbed F δN hN g hδN
  change interpretType F δ h hδ (typeOfElementaryExtension (parameter := fun _ p => p) (g.comp e) a) =
    pullbackAlong E (typeOverExpansionInExtension F δN hN hδN g a)
  rw [interpretType_typeOfElementaryExtension]
  apply Subtype.ext
  rw [pullbackAlong_val]
  change realizedCompleteTypeProfile _ (fun s p => embed F δ h hδ (g.comp e) s p)
      (realAssignment F (extendDistances F δ h (g.comp e)) (h.extend (g.comp e)) a) =
    CompleteTypeProfile.restrictParameters (fun s p => E s p)
      (realizedCompleteTypeProfile _ (fun s p => G s p)
        (realAssignment F (extendDistances F δN hN g) (hN.extend g) a))
  rw [CompleteTypeProfile.restrictParameters_realizedCompleteTypeProfile]
  exact realizedCompleteTypeProfile_expand_eq_of_isCodeLift F δ h (g.comp e)
    (hδ.extend h (g.comp e)) (hδN.extend hN g) (g.comp e) (embed F δ h hδ (g.comp e))
    (G.toEmbedding.comp E.toEmbedding) (embed_isCodeLift hδ (g.comp e))
    ((embed_isCodeLift hδN g).comp he) a a rfl

/-- Interpretation commutes with changing the base along a real elementary embedding. -/
theorem interpretType_pullbackAlong (e : ElementaryEmbedding M N) (q : OverModel N Ω) :
    interpretType F δ h hδ (pullbackAlong e q) =
      pullbackAlong (elementaryEmbed F δ h e hδ)
        (interpretType F (extendDistances F δ h e) (h.extend e) (hδ.extend h e) q) :=
  interpretType_pullbackAlong_of_isCodeLift F δ h hδ (hδ.extend h e) e
    (elementaryEmbed F δ h e hδ) (embed_isCodeLift hδ e) q

private theorem approximates_unique {δ₁ δ₂ : Distances F M}
    (h₁ : Approximates F δ₁) (h₂ : Approximates F δ₂) : δ₁ = δ₂ := by
  funext i a b
  exact tendsto_nhds_unique (CountableDefinableMetricQuotient.tendsto_stageValue (F.distances i) (h₁ i) a b)
    (CountableDefinableMetricQuotient.tendsto_stageValue (F.distances i) (h₂ i) a b)

private def elementaryEmbedTo {δN : Distances F N} (hN : Approximates F δN)
    (e : ElementaryEmbedding M N) : ElementaryEmbedding (expand F δ h) (expand F δN hN) := by
  have heq : δN = extendDistances F δ h e := approximates_unique F hN (h.extend e)
  subst δN
  exact elementaryEmbed F δ h e hδ

private theorem elementaryEmbedTo_isCodeLift {δN : Distances F N}
    (hN : Approximates F δN) (e : ElementaryEmbedding M N) :
    IsCodeLift e (elementaryEmbedTo F δ h hδ hN e).toEmbedding := by
  have heq : δN = extendDistances F δ h e := approximates_unique F hN (h.extend e)
  subst δN
  exact embed_isCodeLift hδ e

/-- A real automorphism lifts to an automorphism of the simultaneous countable quotient expansion. -/
def mapAutomorphism (σ : Isomorphism M M) :
    Isomorphism (expand F δ h) (expand F δ h) where
  toEmbedding := (elementaryEmbedTo F δ h hδ h (ElementaryEmbedding.ofIsomorphism σ)).toEmbedding
  bijective := by
    let e := ElementaryEmbedding.ofIsomorphism σ
    let E := (elementaryEmbedTo F δ h hδ h e).toEmbedding
    have he : IsCodeLift e E := elementaryEmbedTo_isCodeLift F δ h hδ h e
    intro s
    cases s with
    | inl r =>
      change Function.Bijective (E (.inl r))
      rw [funext (he.1 r)]
      exact σ.bijective r
    | inr i =>
      let f : ProfileSpace M (δ i) → ProfileSpace M (δ i) := E (.inr i)
      have hf : Isometry f := E.isometry (.inr i)
      have hrange : Set.range (profileCode M (δ i)) ⊆ Set.range f := by
        rintro _ ⟨a, rfl⟩
        let b : Tuple (F.domain i) M := fun j => (σ.toEquiv (F.domain i j)).symm (a j)
        have hb : mapTuple e.toEmbedding b = a := by
          funext j
          exact (σ.toEquiv (F.domain i j)).apply_symm_apply (a j)
        exact ⟨profileCode M (δ i) b, (he.2 i b).trans (congrArg (profileCode M (δ i)) hb)⟩
      have hd : DenseRange f := (denseRange_profileCode M (δ i)).mono hrange
      have hsurj : Function.Surjective f := by
        rw [← Set.range_eq_univ, ← hf.isClosedEmbedding.isClosed_range.closure_eq]
        exact dense_iff_closure_eq.mp hd
      exact ⟨hf.injective, hsurj⟩

theorem mapAutomorphism_isCodeLift (σ : Isomorphism M M) :
    IsCodeLift (ElementaryEmbedding.ofIsomorphism σ) (mapAutomorphism F δ h hδ σ).toEmbedding :=
  elementaryEmbedTo_isCodeLift F δ h hδ h (ElementaryEmbedding.ofIsomorphism σ)

/-- Interpretation commutes with the action of real automorphisms. -/
theorem interpretType_pullbackAlong_automorphism (σ : Isomorphism M M) (q : OverModel M Ω) :
    interpretType F δ h hδ (pullbackAlong (ElementaryEmbedding.ofIsomorphism σ) q) =
      pullbackAlong (ElementaryEmbedding.ofIsomorphism (mapAutomorphism F δ h hδ σ))
        (interpretType F δ h hδ q) :=
  interpretType_pullbackAlong_of_isCodeLift F δ h hδ hδ (ElementaryEmbedding.ofIsomorphism σ)
    (ElementaryEmbedding.ofIsomorphism (mapAutomorphism F δ h hδ σ))
    (mapAutomorphism_isCodeLift F δ h hδ σ) q

/-- A real automorphism fixing a type also fixes its simultaneous quotient interpretation. -/
theorem interpretType_fixed_of_fixed (σ : Isomorphism M M) (q : OverModel M Ω)
    (hq : pullbackAlong (ElementaryEmbedding.ofIsomorphism σ) q = q) :
    pullbackAlong (ElementaryEmbedding.ofIsomorphism (mapAutomorphism F δ h hδ σ))
      (interpretType F δ h hδ q) = interpretType F δ h hδ q := by
  rw [← interpretType_pullbackAlong_automorphism, hq]

end

end ContinuousLogic.CountableDefinableMetricQuotientFamily
