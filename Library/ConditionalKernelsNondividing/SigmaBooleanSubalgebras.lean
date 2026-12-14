import NakanoFoundations.PrincipalIdeal
import NakanoFoundations.CutOperations
import ConditionalKernelsNondividing.BooleanSubalgebraStructures
import ConditionalKernelsNondividing.BooleanStoneMeasure
import Mathlib.Order.BooleanSubalgebra

/-! ORIGINAL sigma Boolean subalgebras and relative event algebras.
Countable joins are the ORIGINAL ambient joins; global Dedekind
completeness is required only in the explicitly complete section. -/

namespace ConditionalKernelsNondividing

open Set
open scoped ENNReal

noncomputable section

variable {C : Type*} [BooleanAlgebra C]

export NakanoLattices (IsCountableSupClosed sigmaBooleanSubalgebraSup sigmaBooleanSubalgebraSup_isLUB
  sigmaBooleanSubalgebraSup_coe sigmaBooleanSubalgebraMeasureData)

export NakanoLattices (principalIdealBooleanAlgebra principalIdealBoolean_top principalIdealBoolean_compl
  principalIdealCountableSup principalIdealCountableSup_isLUB principalIdealSigmaMeasureData)

end

noncomputable section

variable {C : Type*} [CompleteBooleanAlgebra C] (S : BooleanSubalgebra C)
  (hS : ∀ T : Set C, T ⊆ S → sSup T ∈ S)

/-- Closure under ORIGINAL ambient arbitrary suprema supplies the actual
complete sublattice on the SAME Boolean-subalgebra event carrier. -/
def completeSublatticeOfBooleanSubalgebra : CompleteSublattice C := by
  refine CompleteSublattice.mk' (S : Set C) (fun {T} hT => hS T hT) ?_
  intro T hT
  have hc : Compl.compl '' T ⊆ S := by
    rintro _ ⟨a, ha, rfl⟩
    exact S.compl_mem (hT ha)
  have h := S.compl_mem (hS _ hc)
  have heq : (sSup (Compl.compl '' T))ᶜ = sInf T := by
    rw [sSup_image, ← compl_sInf, compl_compl]
  rwa [heq] at h

theorem completeSublatticeOfBooleanSubalgebra_mem_iff (a : C) :
    a ∈ completeSublatticeOfBooleanSubalgebra S hS ↔ a ∈ S := Iff.rfl

include hS in
/-- Complete subalgebras are sigma subalgebras with the SAME ambient joins. -/
theorem completeBooleanSubalgebra_isCountableSupClosed :
    IsCountableSupClosed (fun f : ℕ → C => ⨆ n, f n) S := by
  intro f hf
  change sSup (range f) ∈ S
  exact hS _ (by rintro _ ⟨n, rfl⟩; exact hf n)

end
end ConditionalKernelsNondividing
