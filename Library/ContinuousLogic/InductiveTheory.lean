import ContinuousLogic.DirectedUnions
import ContinuousLogic.CompleteModels

/-!
# Inductive theories and sequences of embeddings

Inductivity expresses closure of complete models under completed directed
unions along ordinary embeddings. A sequence of successor embeddings
supplies the coherent transition maps needed for countable iteration.
-/

namespace ContinuousLogic

noncomputable section

universe u v w x κ

namespace DirectedEmbeddingSystem

variable {L : Signature.{u, v, w}} {model : ℕ → Structure.{u, v, w, x} L}
  (step : ∀ i, Embedding (model i).toPrestructure (model (i + 1)).toPrestructure)

private def sequenceMap {i j : ℕ} (h : i ≤ j) :
    Embedding (model i).toPrestructure (model j).toPrestructure :=
  Nat.leRecOn h (fun {k} f ↦ (step k).comp f) (Embedding.id (model i).toPrestructure)

private theorem sequenceMap_map {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k)
    (sort : L.SortType) (a : (model i).Carrier sort) :
    sequenceMap step hjk sort (sequenceMap step hij sort a) =
      sequenceMap step (hij.trans hjk) sort a := by
  induction hjk with
  | refl =>
      rw [show sequenceMap step (le_refl j) = Embedding.id (model j).toPrestructure from
        Nat.leRecOn_self _]
      rfl
  | @step k hjk ih =>
      have advance {n : ℕ} (h : n ≤ k) :
          sequenceMap step (Nat.le.step h) = (step k).comp (sequenceMap step h) :=
        Nat.leRecOn_succ h _
      rw [advance hjk, advance (hij.trans hjk)]
      exact congrArg (step k sort) ih

/-- Iterate a sequence of successive exact structure embeddings. -/
def ofSequence : DirectedEmbeddingSystem.{u, v, w, x, 0} L ℕ where
  model := model
  map h := sequenceMap step h
  map_self i sort a := by
    change sequenceMap step (le_refl i) sort a = _
    rw [show sequenceMap step (le_refl i) = Embedding.id (model i).toPrestructure from
      Nat.leRecOn_self _]
    rfl
  map_map := sequenceMap_map step

/-- The transition to the immediate successor is the original embedding. -/
theorem ofSequence_map_succ (i : ℕ) :
    (ofSequence step).map (Nat.le_succ i) = step i := by
  change sequenceMap step (Nat.le_succ i) = step i
  rw [sequenceMap, Nat.leRecOn_succ']
  rfl

end DirectedEmbeddingSystem

namespace Theory

variable {L : Signature.{u, v, w}}

/-- A theory is inductive at the given universe levels when completed
directed unions of its complete models still satisfy the theory. -/
def IsInductive (T : Theory L) : Prop :=
  ∀ {ι : Type κ} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (C : DirectedEmbeddingSystem.{u, v, w, x, κ} L ι),
    (∀ i, T.Models (C.model i).toPrestructure) →
    (∀ i sort, CompleteSpace ((C.model i).Carrier sort)) →
    T.Models C.completedUnion.toPrestructure

/-- The completed union of a directed system of complete models, bundled
as a complete model using inductivity. -/
def IsInductive.completedUnionModel {T : Theory L}
    (inductiveTheory : IsInductive.{u, v, w, x, κ} T)
    {ι : Type κ} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (C : DirectedEmbeddingSystem.{u, v, w, x, κ} L ι)
    (models : ∀ i, T.Models (C.model i).toPrestructure)
    (complete : ∀ i sort, CompleteSpace ((C.model i).Carrier sort)) :
    CompleteModel.{u, v, w, max x κ} T where
  model := C.completedUnion
  models := inductiveTheory C models complete
  complete := C.completedUnion_completeSpace

end Theory

end

end ContinuousLogic
