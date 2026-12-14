import ConditionalKernelsNondividing.PredicateParameterFamilyTranslation
import ContinuousLogic.Types.Realization

/-! Interpreting complete real types over simultaneous fixed-formula parameter sorts. -/

namespace ContinuousLogic

noncomputable section

universe u v w a x y z t

namespace CompleteTypeSpace

variable {L : Signature.{u, v, w}} {d : ℕ} {Ω : Context L d}
  {M : Prestructure.{u, v, w, x} L} {N : Prestructure.{u, v, w, y} L}

/-- Complete types over all the elements of a prestructure. -/
abbrev OverModel (M : Prestructure.{u, v, w, x} L) (Ω : Context L d) :=
  CompleteTypeSpace M (fun _ p => p) Ω

/-- Restrict the parameter names of a model-based type along an elementary embedding. -/
def pullbackAlong (e : ElementaryEmbedding M N) (q : OverModel N Ω) : OverModel M Ω :=
  typeOfElementaryExtension (parameter := fun _ p => p)
    ((ultrapowerElementaryEmbedding q).comp e) (ultrapowerTuple q)

@[simp]
theorem pullbackAlong_val (e : ElementaryEmbedding M N) (q : OverModel N Ω) :
    (pullbackAlong e q).1 = CompleteTypeProfile.restrictParameters (fun s p => e s p) q.1 := by
  rw [← realizedCompleteTypeProfile_ultrapowerTuple q,
    CompleteTypeProfile.restrictParameters_realizedCompleteTypeProfile]
  rfl

end CompleteTypeSpace

namespace PredicateParameterFamilyExpansion

variable {L : Signature.{u, v, w}} {ι : Type a} {arity : ι → ℕ}
  {domain : (i : ι) → Context L (arity i)} {Names : ι → L.SortType → Type z}
  (formula : (i : ι) → ParameterizedFormula L (Names i) (domain i))
  {d : ℕ} {Ω : Context L d}
  {M : Prestructure.{u, v, w, x} L} {N : Prestructure.{u, v, w, y} L}
  {P : Prestructure.{u, v, w, t} L}

open CompleteTypeSpace

/-- Regard a tuple of real elements as a tuple in the expanded real sorts. -/
def realAssignment (a : M.Assignment Ω) :
    (expandFormulas M formula).Assignment (Sum.inl ∘ Ω) :=
  fun j => a j

/-- The type of a real tuple over the expanded copy of its base model. -/
def typeOverExpansionInExtension (e : ElementaryEmbedding M N) (a : N.Assignment Ω) :
    OverModel (expandFormulas M formula) (Sum.inl ∘ Ω) :=
  typeOfElementaryExtension (parameter := fun _ p => p)
    (elementaryEmbedFormulas formula M e) (realAssignment formula a)

/-- Interpret a complete real type over the simultaneous fixed-formula
expansion using an elementary extension that realizes it. -/
def interpretType (q : OverModel M Ω) : OverModel (expandFormulas M formula) (Sum.inl ∘ Ω) :=
  typeOverExpansionInExtension formula (ultrapowerElementaryEmbedding q) (ultrapowerTuple q)

/-- Every realizing elementary extension yields the same interpreted type. -/
theorem interpretType_typeOfElementaryExtension (e : ElementaryEmbedding M N)
    (a : N.Assignment Ω) :
    interpretType formula (typeOfElementaryExtension (parameter := fun _ p => p) e a) =
      typeOverExpansionInExtension formula e a := by
  let q := typeOfElementaryExtension (parameter := fun _ p => p) e a
  apply Subtype.ext
  exact realizedCompleteTypeProfile_expandFormulas_eq formula M
    (ultrapowerElementaryEmbedding q) e (ultrapowerTuple q) a
    (realizedCompleteTypeProfile_ultrapowerTuple q)

theorem embedFormulas_comp_apply (g : ElementaryEmbedding N P) (e : ElementaryEmbedding M N)
    (s : L.SortType ⊕ ι) (p : (expandFormulas M formula).Carrier s) :
    embedFormulas formula (g.comp e) s p =
      embedFormulas formula g s (embedFormulas formula e s p) := by
  cases s with
  | inl s => rfl
  | inr i => exact (PredicateCanonicalParameterSpace.embed_comp g e p).symm

/-- Interpretation commutes with changing the base along an elementary embedding. -/
theorem interpretType_pullbackAlong (e : ElementaryEmbedding M N) (q : OverModel N Ω) :
    interpretType formula (pullbackAlong e q) =
      pullbackAlong (elementaryEmbedFormulas formula M e) (interpretType formula q) := by
  let g := ultrapowerElementaryEmbedding q
  let a := ultrapowerTuple q
  change interpretType formula
      (typeOfElementaryExtension (parameter := fun _ p => p) (g.comp e) a) = _
  rw [interpretType_typeOfElementaryExtension]
  apply Subtype.ext
  rw [pullbackAlong_val]
  change realizedCompleteTypeProfile _ (fun s p => embedFormulas formula (g.comp e) s p)
      (realAssignment formula a) =
    CompleteTypeProfile.restrictParameters (fun s p => embedFormulas formula e s p)
      (realizedCompleteTypeProfile _ (fun s p => embedFormulas formula g s p)
        (realAssignment formula a))
  rw [CompleteTypeProfile.restrictParameters_realizedCompleteTypeProfile]
  congr 1
  funext s p
  exact embedFormulas_comp_apply formula g e s p

/-- Lift a real isomorphism to the simultaneous expansion by fixed formulas. -/
def mapFormulaIsomorphism (σ : Isomorphism M N) :
    Isomorphism (expandFormulas M formula) (expandFormulas N formula) :=
  mapIsomorphism (Family.ofFormulas formula) σ
    (fun i => (expandFormulas M formula).carrierNonempty (.inr i))
    (fun i => (expandFormulas N formula).carrierNonempty (.inr i))

/-- Interpreting a real type commutes with the action of isomorphisms,
including automorphisms of its base model. -/
theorem interpretType_pullbackAlong_isomorphism (σ : Isomorphism M N) (q : OverModel N Ω) :
    interpretType formula (pullbackAlong (ElementaryEmbedding.ofIsomorphism σ) q) =
      pullbackAlong (ElementaryEmbedding.ofIsomorphism (mapFormulaIsomorphism formula σ))
        (interpretType formula q) := by
  have h : elementaryEmbedFormulas formula M (ElementaryEmbedding.ofIsomorphism σ) =
      ElementaryEmbedding.ofIsomorphism (mapFormulaIsomorphism formula σ) := by
    apply ElementaryEmbedding.ext
    intro s p
    rfl
  rw [interpretType_pullbackAlong, h]

/-- Any real automorphism fixing the type also fixes its interpretation
under the induced automorphism of the expansion. -/
theorem interpretType_fixed_of_fixed (σ : Isomorphism M M) (q : OverModel M Ω)
    (h : pullbackAlong (ElementaryEmbedding.ofIsomorphism σ) q = q) :
    pullbackAlong (ElementaryEmbedding.ofIsomorphism (mapFormulaIsomorphism formula σ))
        (interpretType formula q) = interpretType formula q := by
  rw [← interpretType_pullbackAlong_isomorphism, h]

end PredicateParameterFamilyExpansion

end

end ContinuousLogic
