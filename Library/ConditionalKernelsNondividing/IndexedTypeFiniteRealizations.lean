import ConditionalKernelsNondividing.IndexedStationaryTypes

/-! Realizing all coordinates from a prescribed finite index set in one extension. -/

namespace ContinuousLogic.CompleteTypeSpace.IndexedGlobalType

noncomputable section

universe u v w x z

variable {L : Signature.{u, v, w}} {M : Prestructure.{u, v, w, x} L}
    {I : Type z} {sorts : I → L.SortType} (q : IndexedGlobalType M sorts)

/-- Enumerate a finite set of tuple indices without repeating coordinates. -/
def finiteIndices (S : Finset I) : Fin (Fintype.card S) → I :=
  fun j => ((Fintype.equivFin S).symm j).1

/-- One completed elementary extension realizing the finite restriction on `S`. -/
def finiteModel (S : Finset I) : Structure.{u, v, w, max u v w x} L :=
  ReducedProduct.completedReducedProduct
    (realizingUltrafilter (q.finiteType _ (finiteIndices S))) (fun _ => M)

def finiteEmbedding (S : Finset I) : ElementaryEmbedding M (q.finiteModel S).toPrestructure :=
  ultrapowerElementaryEmbedding (q.finiteType _ (finiteIndices S))

def finiteTuple (S : Finset I) : (q.finiteModel S).toPrestructure.Assignment (sorts ∘ finiteIndices S) :=
  ultrapowerTuple (q.finiteType _ (finiteIndices S))

theorem finite_type (S : Finset I) :
    typeOfElementaryExtension (parameter := fun _ a => a) (q.finiteEmbedding S) (q.finiteTuple S) =
      q.finiteType _ (finiteIndices S) := by
  apply Subtype.ext
  exact realizedCompleteTypeProfile_ultrapowerTuple (q.finiteType _ (finiteIndices S))

private def assignmentEquiv (S : Finset I) :
    (∀ i : S, (q.finiteModel S).Carrier (sorts i.1)) ≃
      (q.finiteModel S).toPrestructure.Assignment (sorts ∘ finiteIndices S) :=
  Equiv.piCongrLeft' (fun i : S => (q.finiteModel S).Carrier (sorts i.1)) (Fintype.equivFin S)

/-- Fill unused indices arbitrarily after realizing the entire finite set `S`.
The enumeration of `S` is injective, so repeated occurrences share one value. -/
def finiteTotalTuple (S : Finset I) : ∀ i, (q.finiteModel S).Carrier (sorts i) := by
  classical
  exact fun i => if hi : i ∈ S then
    (q.assignmentEquiv S).symm (q.finiteTuple S) ⟨i, hi⟩
  else Classical.choice ((q.finiteModel S).toPrestructure.carrierNonempty (sorts i))

theorem finiteTotalTuple_finiteIndices (S : Finset I) :
    (fun j => q.finiteTotalTuple S (finiteIndices S j)) = q.finiteTuple S := by
  classical
  calc
    _ = q.assignmentEquiv S ((q.assignmentEquiv S).symm (q.finiteTuple S)) := by
      change q.assignmentEquiv S (fun i : S => q.finiteTotalTuple S i.1) = _
      apply congrArg (q.assignmentEquiv S)
      funext i
      exact dif_pos i.2
    _ = _ := (q.assignmentEquiv S).apply_symm_apply _

/-- The same chosen extension realizes every ordered subtuple whose indices belong
to `S`, including repeated coordinates, with all source parameters fixed. -/
theorem finiteTotalTuple_type (S : Finset I) {n : ℕ} (indices : Fin n → I)
    (hindices : ∀ j, indices j ∈ S) :
    typeOfElementaryExtension (parameter := fun _ a => a) (q.finiteEmbedding S)
      (fun j => q.finiteTotalTuple S (indices j)) = q.finiteType n indices := by
  let select : Fin n → Fin (Fintype.card S) :=
    fun j => Fintype.equivFin S ⟨indices j, hindices j⟩
  have hselect : finiteIndices S ∘ select = indices := by
    funext j
    exact congrArg Subtype.val ((Fintype.equivFin S).symm_apply_apply ⟨indices j, hindices j⟩)
  rw [← hselect, ← q.coherent (finiteIndices S) select, ← q.finite_type S,
    variableRestriction_typeOfElementaryExtension]
  congr 1
  funext j
  exact congrFun (q.finiteTotalTuple_finiteIndices S) (select j)

end

end ContinuousLogic.CompleteTypeSpace.IndexedGlobalType
