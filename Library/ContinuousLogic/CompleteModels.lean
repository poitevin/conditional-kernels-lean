import ContinuousLogic.Theory

/-!
# Complete models and amalgamation

A complete model packages theory satisfaction and sortwise completeness.
Amalgamation asks for commuting structure embeddings into another complete
model over a common substructure.
-/

namespace ContinuousLogic.Theory

universe u v w x

variable {L : Signature.{u, v, w}}

/-- A separated model with complete carriers in each sort. -/
structure CompleteModel (T : Theory L) where
  model : Structure.{u, v, w, x} L
  models : T.Models model.toPrestructure
  complete : ∀ sort, CompleteSpace (model.Carrier sort)

/-- Exact amalgamation of complete models over a common substructure.
The common substructure can be incomplete and need not model the theory. -/
def HasAmalgamation (T : Theory L) : Prop :=
  ∀ {A : Structure.{u, v, w, x} L} {M N : CompleteModel.{u, v, w, x} T}
    (left : Embedding A.toPrestructure M.model.toPrestructure)
    (right : Embedding A.toPrestructure N.model.toPrestructure),
    ∃ P : CompleteModel.{u, v, w, x} T,
      ∃ f : Embedding M.model.toPrestructure P.model.toPrestructure,
        ∃ g : Embedding N.model.toPrestructure P.model.toPrestructure,
          ∀ sort value, f sort (left sort value) = g sort (right sort value)

end ContinuousLogic.Theory
