import ContinuousLogic.Types.QuantifierFreeAmalgamation

/-!
# Amalgamation over common substructures with possibly empty sorts

The ordinary structure interface has nonempty carriers in each sort.
A common function-closed family inside two models can have empty sorts.
Its induced interpretations are specified by the two inclusions.
-/

namespace ContinuousLogic

noncomputable section

universe u v w x

variable {L : Signature.{u, v, w}}

/-- A common substructure with possibly empty sorts, given by its two
inclusions. Function values must belong to the common carriers and have the
same representative on both sides. -/
structure PartialCommonSubstructure
    (M N : Prestructure.{u, v, w, x} L) where
  Carrier : L.SortType → Type x
  left : ∀ sort, Carrier sort → M.Carrier sort
  right : ∀ sort, Carrier sort → N.Carrier sort
  left_injective : ∀ sort, Function.Injective (left sort)
  nndist_eq : ∀ sort (a b : Carrier sort),
    nndist (left sort a) (left sort b) = nndist (right sort a) (right sort b)
  function_closed : ∀ {k : ℕ} {domain : Context L k} {sort : L.SortType}
    (symbol : L.Function domain sort) (args : ∀ i, Carrier (domain i)),
    ∃ result : Carrier sort,
      left sort result = M.functionInterpretation symbol (fun i ↦ left (domain i) (args i)) ∧
      right sort result = N.functionInterpretation symbol (fun i ↦ right (domain i) (args i))
  predicate_eq : ∀ {k : ℕ} {domain : Context L k} (symbol : L.Predicate domain)
    (args : ∀ i, Carrier (domain i)),
    M.predicateInterpretation symbol (fun i ↦ left (domain i) (args i)) =
      N.predicateInterpretation symbol (fun i ↦ right (domain i) (args i))

namespace Theory

variable {T : Theory L}

/-- Amalgamation over every common function-closed family, including one
with empty sorts. -/
def HasPartialAmalgamation (T : Theory L) : Prop :=
  ∀ {M N : CompleteModel.{u, v, w, x} T}
    (A : PartialCommonSubstructure M.model.toPrestructure N.model.toPrestructure),
    ∃ P : CompleteModel.{u, v, w, x} T,
      ∃ f : Embedding M.model.toPrestructure P.model.toPrestructure,
        ∃ g : Embedding N.model.toPrestructure P.model.toPrestructure,
          ∀ sort (a : A.Carrier sort), f sort (A.left sort a) = g sort (A.right sort a)

/-- Amalgamation over partial common substructures implies ordinary amalgamation. -/
theorem HasPartialAmalgamation.hasAmalgamation
    (amalgamation : HasPartialAmalgamation.{u, v, w, x} T) :
    HasAmalgamation.{u, v, w, x} T := by
  intro A M N left right
  let common : PartialCommonSubstructure M.model.toPrestructure N.model.toPrestructure :=
    { Carrier := A.Carrier
      left := left
      right := right
      left_injective := left.injective (M := A) (N := M.model)
      nndist_eq := fun sort a b ↦
        ((left.isometry sort).nndist_eq a b).trans ((right.isometry sort).nndist_eq a b).symm
      function_closed := fun symbol args ↦
        ⟨A.toPrestructure.functionInterpretation symbol args,
          left.map_function symbol args, right.map_function symbol args⟩
      predicate_eq := fun symbol args ↦
        (left.map_predicate symbol args).symm.trans (right.map_predicate symbol args) }
  exact amalgamation common

/-- Amalgamating the common term values aligns tuples even when some sorts
of their generated substructures have no terms. -/
theorem HasPartialAmalgamation.hasQuantifierFreeAmalgamation
    (amalgamation : HasPartialAmalgamation.{u, v, w, x} T) :
    ∀ {n : ℕ} (Γ : Context L n), HasQuantifierFreeAmalgamation.{u, v, w, x} T Γ := by
  intro n Γ M N a b same
  let A := M.model.toPrestructure
  let B := N.model.toPrestructure
  let carrier (sort : L.SortType) : Type x := {p : A.Carrier sort //
    Substructure.GeneratedCarrier A (Substructure.tupleSeeds a) sort p}
  let value {sort : L.SortType} (term : Term L Γ sort) : carrier sort :=
    ⟨term.realize A a, (Substructure.generatedCarrier_tupleSeeds_iff a).2 ⟨term, rfl⟩⟩
  have onto (sort : L.SortType) : Function.Surjective (value (sort := sort)) := by
    intro p
    obtain ⟨term, ht⟩ := (Substructure.generatedCarrier_tupleSeeds_iff a).1 p.2
    exact ⟨term, Subtype.ext ht⟩
  let repr (sort : L.SortType) (p : carrier sort) : Term L Γ sort := (onto sort p).choose
  have value_repr (sort : L.SortType) (p : carrier sort) : value (repr sort p) = p :=
    (onto sort p).choose_spec
  let send (sort : L.SortType) (p : carrier sort) : B.Carrier sort :=
    (repr sort p).realize B b
  have equal := quantifierFreeValues_eq_of_profile_eq same
  have distance (sort : L.SortType) (s t : Term L Γ sort) :
      nndist (s.realize A a) (t.realize A a) = nndist (s.realize B b) (t.realize B b) :=
    (normalizedDistance_eq_iff_nndist_eq A B sort _ _ _ _).1
      (equal (.distance s t) (.distance s t))
  have send_value (sort : L.SortType) (term : Term L Γ sort) :
      send sort (value term) = term.realize B b := by
    apply N.model.eq_of_nndist_eq_zero
    change nndist ((repr sort (value term)).realize B b) (term.realize B b) = 0
    rw [← distance, show (repr sort (value term)).realize A a = term.realize A a from
      congrArg Subtype.val (value_repr sort (value term)), nndist_self]
  let common : PartialCommonSubstructure A B :=
    { Carrier := carrier
      left := fun _ ↦ Subtype.val
      right := send
      left_injective := fun _ ↦ Subtype.val_injective
      nndist_eq := fun sort p q ↦ by
        have hp := congrArg Subtype.val (value_repr sort p)
        have hq := congrArg Subtype.val (value_repr sort q)
        change (repr sort p).realize A a = p.val at hp
        change (repr sort q).realize A a = q.val at hq
        simpa only [send, hp, hq] using distance sort (repr sort p) (repr sort q)
      function_closed := by
        intro k domain sort symbol args
        let ts (i : Fin k) : Term L Γ (domain i) := repr (domain i) (args i)
        refine ⟨value (.func symbol ts), ?_, send_value sort (.func symbol ts)⟩
        apply congrArg (A.functionInterpretation symbol)
        funext i
        exact congrArg Subtype.val (value_repr (domain i) (args i))
      predicate_eq := by
        intro k domain symbol args
        let ts (i : Fin k) : Term L Γ (domain i) := repr (domain i) (args i)
        have source : (fun i ↦ (ts i).realize A a) = fun i ↦ (args i).val :=
          funext fun i ↦ congrArg Subtype.val (value_repr (domain i) (args i))
        have h := equal (.predicate symbol ts) (.predicate symbol ts)
        change A.predicateInterpretation symbol (fun i ↦ (ts i).realize A a) =
          B.predicateInterpretation symbol (fun i ↦ (ts i).realize B b) at h
        rwa [source] at h }
  obtain ⟨P, f, g, agree⟩ := amalgamation common
  refine ⟨P, f, g, funext fun i ↦ ?_⟩
  have h := agree (Γ i) (value (.variable (.ofIndex i)))
  change f (Γ i) (a i) = g (Γ i) (send (Γ i) (value (.variable (.ofIndex i)))) at h
  rw [send_value] at h
  exact h

end Theory

end

end ContinuousLogic
