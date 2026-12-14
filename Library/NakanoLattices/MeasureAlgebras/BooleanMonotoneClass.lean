import NakanoFoundations.CutOperations
import Mathlib.Data.Finset.Range

/-! The monotone-class theorem on the original Boolean algebra. -/

namespace NakanoLattices

open Set

variable {C : Type*} [CompleteBooleanAlgebra C]

/-- The least Boolean subalgebra containing a set and closed under the
original countable joins. -/
def booleanSigmaClosure (s : Set C) : BooleanSubalgebra C :=
  sInf {A | IsCountableSupClosed (fun a : ℕ → C => ⨆ n, a n) A ∧ s ⊆ A}

theorem subset_booleanSigmaClosure {s : Set C} : s ⊆ booleanSigmaClosure s := by
  intro a ha
  exact BooleanSubalgebra.mem_sInf.mpr fun _ h => h.2 ha

theorem booleanSigmaClosure_le {s : Set C} {A : BooleanSubalgebra C}
    (hA : IsCountableSupClosed (fun a : ℕ → C => ⨆ n, a n) A) (hs : s ⊆ A) :
    booleanSigmaClosure s ≤ A :=
  sInf_le ⟨hA, hs⟩

theorem booleanSigmaClosure_countableSupClosed (s : Set C) :
    IsCountableSupClosed (fun a : ℕ → C => ⨆ n, a n) (booleanSigmaClosure s) := by
  intro f hf
  apply BooleanSubalgebra.mem_sInf.mpr
  intro A hA
  exact hA.1 f (fun n => BooleanSubalgebra.mem_sInf.mp (hf n) A hA)

/-- A class containing the unit and closed under nested differences and
increasing countable joins. -/
structure IsBooleanMonotoneClass (s : Set C) : Prop where
  top_mem : ⊤ ∈ s
  sdiff_mem : ∀ ⦃a b : C⦄, a ∈ s → b ∈ s → b ≤ a → a \ b ∈ s
  iSup_mem : ∀ f : ℕ → C, Monotone f → (∀ n, f n ∈ s) → (⨆ n, f n) ∈ s

/-- A monotone class containing a meet-closed family contains the
original sigma subalgebra it generates. -/
theorem booleanSigmaClosure_subset_of_monotoneClass {s D : Set C}
    (hs : ∀ ⦃a b : C⦄, a ∈ s → b ∈ s → a ⊓ b ∈ s)
    (hD : IsBooleanMonotoneClass D) (hsD : s ⊆ D) : (booleanSigmaClosure s : Set C) ⊆ D := by
  let M : Set C := {a | ∀ K : Set C, IsBooleanMonotoneClass K → s ⊆ K → a ∈ K}
  have hsM : s ⊆ M := fun _ ha _ _ h => h ha
  have hM : IsBooleanMonotoneClass M := by
    constructor
    · exact fun _ hK _ => hK.top_mem
    · intro a b ha hb hba K hK hSK
      exact hK.sdiff_mem (ha K hK hSK) (hb K hK hSK) hba
    · intro f hf hm K hK hSK
      exact hK.iSup_mem f hf (fun n => hm n K hK hSK)
  have hmeetClass (a : C) (ha : a ∈ M) :
      IsBooleanMonotoneClass {b | a ⊓ b ∈ M} := by
    constructor
    · change a ⊓ ⊤ ∈ M
      simpa only [inf_top_eq] using ha
    · intro b d hb hd hdb
      change a ⊓ (b \ d) ∈ M
      rw [inf_sdiff_distrib_left]
      exact hM.sdiff_mem hb hd (inf_le_inf_left a hdb)
    · intro f hf hm
      change a ⊓ (⨆ n, f n) ∈ M
      rw [inf_iSup_eq]
      exact hM.iSup_mem _ (fun _ _ hij => inf_le_inf_left a (hf hij)) hm
  have hmeetGen {a b : C} (ha : a ∈ s) (hb : b ∈ M) : a ⊓ b ∈ M :=
    hb _ (hmeetClass a (hsM ha)) (fun _ hd => hsM (hs ha hd))
  have hmeet {a b : C} (ha : a ∈ M) (hb : b ∈ M) : a ⊓ b ∈ M :=
    hb _ (hmeetClass a ha) (fun d hd => by
      change a ⊓ d ∈ M
      rw [inf_comm]
      exact hmeetGen hd ha)
  have hcompl {a : C} (ha : a ∈ M) : aᶜ ∈ M := by
    simpa only [top_sdiff] using hM.sdiff_mem hM.top_mem ha le_top
  let A : BooleanSubalgebra C := {
    carrier := M
    infClosed' := fun {_} ha {_} hb => hmeet ha hb
    supClosed' := fun {_} ha {_} hb => by
      simpa only [compl_inf, compl_compl] using hcompl (hmeet (hcompl ha) (hcompl hb))
    compl_mem' := fun ha => hcompl ha
    bot_mem' := by simpa only [compl_top] using hcompl hM.top_mem }
  have hA : IsCountableSupClosed (fun a : ℕ → C => ⨆ n, a n) A := by
    intro f hf
    let u (n : ℕ) := (Finset.range n).sup f
    have hu (s : Finset ℕ) : s.sup f ∈ A := by
      classical
      induction s using Finset.induction_on with
      | empty => exact A.bot_mem
      | insert n s _ ih => simpa only [Finset.sup_insert] using A.sup_mem (hf n) ih
    have hjoin : (⨆ n, u n) = ⨆ n, f n := by
      refine le_antisymm (iSup_le fun n => Finset.sup_le fun _ _ => le_iSup f _) (iSup_le fun n => ?_)
      exact (Finset.le_sup (f := f) (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans
        (le_iSup u (n + 1))
    change (⨆ n, f n) ∈ A
    rw [← hjoin]
    exact hM.iSup_mem u (fun _ _ hij => Finset.sup_mono (Finset.range_mono hij)) (fun n => hu (Finset.range n))
  intro a ha
  have haM : a ∈ M := booleanSigmaClosure_le hA hsM ha
  exact haM D hD hsD

end NakanoLattices
