import ConditionalKernelsNondividing.IndexedTypeFiniteRealizations
import ConditionalKernelsNondividing.FamilyElementaryProduct

/-! Every coherent indexed global type is realized in one elementary extension. -/

namespace ContinuousLogic.CompleteTypeSpace.IndexedGlobalType

open Filter
open scoped Topology

noncomputable section

universe u v w x z

variable {L : Signature.{u, v, w}} {M : Prestructure.{u, v, w, x} L}
    {I : Type z} {sorts : I → L.SortType} (q : IndexedGlobalType M sorts)

/-- An ultrafilter eventually containing every finite coordinate support. -/
def realizationFilter : Ultrafilter (Finset I) := by
  classical
  exact Ultrafilter.of atTop

theorem realizationFilter_le_atTop :
    (realizationFilter (I := I) : Filter (Finset I)) ≤ atTop := by
  classical
  exact Ultrafilter.of_le atTop

/-- The product of the chosen finite-coordinate realizations. -/
def realizationModel : Structure.{u, v, w, max u v w x z} L :=
  ReducedProduct.completedReducedProduct (realizationFilter (I := I))
    (fun S => (q.finiteModel S).toPrestructure)

/-- All finite factors are extensions of the same source, so their product is too. -/
def realizationEmbedding : ElementaryEmbedding M q.realizationModel.toPrestructure :=
  ReducedProduct.familyCompletedElementaryEmbedding (realizationFilter (I := I))
    (fun S => (q.finiteModel S).toPrestructure) q.finiteEmbedding

/-- One tuple realizing all the finite restrictions, with its coordinate indices fixed. -/
def realizationTuple : ∀ i, q.realizationModel.Carrier (sorts i) :=
  fun i => (ReducedProduct.rawPrestructure (realizationFilter (I := I))
    (fun S => (q.finiteModel S).toPrestructure)).completionEmbedding (sorts i)
      (fun S => q.finiteTotalTuple S i)

/-- Every finite restriction of the one product tuple realizes the prescribed type
over all source parameters. There are no stability or saturation hypotheses. -/
theorem realization_type (n : ℕ) (indices : Fin n → I) :
    typeOfElementaryExtension (parameter := fun _ a => a) q.realizationEmbedding
      (fun j => q.realizationTuple (indices j)) = q.finiteType n indices := by
  classical
  apply Subtype.ext
  funext φ
  change φ.value q.realizationModel.toPrestructure
    (fun s a => (ReducedProduct.rawPrestructure (realizationFilter (I := I))
      (fun S => (q.finiteModel S).toPrestructure)).completionEmbedding s
        (fun S => q.finiteEmbedding S s a))
    ((ReducedProduct.rawPrestructure (realizationFilter (I := I))
      (fun S => (q.finiteModel S).toPrestructure)).completionEmbedding.mapAssignment
        (fun j S => q.finiteTotalTuple S (indices j))) = (q.finiteType n indices).1 φ
  dsimp only [realizationModel]
  rw [ParameterizedFormula.value_familyCompletedReducedProduct (realizationFilter (I := I))
    (fun S => (q.finiteModel S).toPrestructure) (fun S s a => q.finiteEmbedding S s a)
    φ (fun S j => q.finiteTotalTuple S (indices j))]
  apply Ultralimit.eq_of_tendsto
  have hevent :
      (fun S => φ.value (q.finiteModel S).toPrestructure
        (fun s a => q.finiteEmbedding S s a) (fun j => q.finiteTotalTuple S (indices j)))
        =ᶠ[realizationFilter (I := I)] fun _ => (q.finiteType n indices).1 φ := by
    have htail : ∀ᶠ S : Finset I in atTop, Finset.univ.image indices ⊆ S :=
      eventually_ge_atTop (Finset.univ.image indices)
    filter_upwards [realizationFilter_le_atTop (I := I) htail] with S hS
    exact congrFun (congrArg Subtype.val (q.finiteTotalTuple_type S indices
      (fun j => hS (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)))) φ
  exact tendsto_const_nhds.congr' hevent.symm

/-- Coherent finite types have a simultaneous semantic realization in a separated
complete elementary extension. This includes empty tuples and arbitrary index sets. -/
theorem exists_elementaryRealization :
    ∃ N : Structure.{u, v, w, max u v w x z} L,
      ∃ e : ElementaryEmbedding M N.toPrestructure,
      ∃ tuple : ∀ i, N.Carrier (sorts i),
      ∀ n indices, typeOfElementaryExtension (parameter := fun _ a => a) e
        (fun j => tuple (indices j)) = q.finiteType n indices :=
  ⟨q.realizationModel, q.realizationEmbedding, q.realizationTuple, q.realization_type⟩

end

end ContinuousLogic.CompleteTypeSpace.IndexedGlobalType
