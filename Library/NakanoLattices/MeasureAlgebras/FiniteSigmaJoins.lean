import NakanoLattices.MeasureAlgebras.FiniteBooleanJoins

/-! In finite mass a Boolean σ-subalgebra is closed under all ambient joins and meets. -/

namespace NakanoLattices

open Set
open scoped ENNReal

section

variable {C : Type*} [BooleanAlgebra C]
  (cSup : (ℕ → C) → C) (hcSup : ∀ a, IsLUB (range a) (cSup a))
  (m : BooleanSigmaMeasureData C cSup) (hfin : m.mass ⊤ < ∞)

include hcSup m hfin in
/-- Each family in a finite measure algebra has a countable subfamily with the very same join. -/
theorem exists_countable_isLUB {ι : Type*} (a : ι → C) :
    ∃ (J : Set ι) (_ : J.Countable) (b : C),
      IsLUB (range a) b ∧ IsLUB (a '' J) b := by
  obtain ⟨F, _, hF⟩ := finiteBoolean_exists_increasing_isLUB cSup hcSup m hfin.ne (range a)
  let pick (x : range a) : ι := x.2.choose
  have hp (x : range a) : a (pick x) = x.val := x.2.choose_spec
  let J : Set ι := ⋃ n, pick '' (F n : Set (range a))
  have hJ : J.Countable := countable_iUnion fun n => (F n).finite_toSet.countable.image pick
  refine ⟨J, hJ, _, hF, ⟨fun _ hx => hF.1 (image_subset_range _ _ hx), ?_⟩⟩
  intro d hd
  apply (hcSup _).2
  rintro _ ⟨n, rfl⟩
  apply Finset.sup_le
  intro x hx
  rw [← hp x]
  exact hd (mem_image_of_mem a (mem_iUnion.mpr ⟨n, mem_image_of_mem pick hx⟩))

section OrderClosed

variable (S : BooleanSubalgebra C) (hS : IsCountableSupClosed cSup S)

include hcSup m hfin hS in
/-- Every family in a sigma-subalgebra of a finite measure algebra has a join
in the original algebra, and the join belongs to the subalgebra. -/
theorem finiteSigmaSubalgebra_exists_isLUB {T : Set C} (hT : T ⊆ S) :
    ∃ b ∈ S, IsLUB T b := by
  obtain ⟨J, hJ, b, hb, hsub⟩ :=
    exists_countable_isLUB cSup hcSup m hfin (Subtype.val : T → C)
  have hsubset : (Subtype.val : T → C) '' J ⊆ T := by
    rintro _ ⟨x, -, rfl⟩
    exact x.property
  refine ⟨b, ?_, by simpa only [Subtype.range_coe] using hb⟩
  rcases ((Subtype.val : T → C) '' J).eq_empty_or_nonempty with hempty | hnonempty
  · rw [hempty] at hsub
    rw [hsub.unique isLUB_empty]
    exact S.bot_mem
  · obtain ⟨u, hu⟩ := (hJ.image (Subtype.val : T → C)).exists_eq_range hnonempty
    rw [hu] at hsub
    rw [hsub.unique (hcSup u)]
    apply hS u
    intro n
    apply hT (hsubset ?_)
    rw [hu]
    exact mem_range_self n

include hcSup m hfin hS in
/-- Arbitrary meets also belong to the sigma-subalgebra, by complementing
the corresponding ambient joins. -/
theorem finiteSigmaSubalgebra_exists_isGLB {T : Set C} (hT : T ⊆ S) :
    ∃ b ∈ S, IsGLB T b := by
  have hcompl : Compl.compl '' T ⊆ S := by
    rintro _ ⟨x, hx, rfl⟩
    exact S.compl_mem (hT hx)
  obtain ⟨b, hb, hlub⟩ := finiteSigmaSubalgebra_exists_isLUB cSup hcSup m hfin S hS hcompl
  refine ⟨bᶜ, S.compl_mem hb, ?_⟩
  constructor
  · intro x hx
    simpa only [compl_compl] using compl_le_compl (hlub.1 (mem_image_of_mem Compl.compl hx))
  · intro x hx
    have hle : b ≤ xᶜ := hlub.2 (by
      rintro _ ⟨y, hy, rfl⟩
      exact compl_le_compl (hx hy))
    simpa only [compl_compl] using compl_le_compl hle

end OrderClosed

end

section CompleteAlgebra

variable {D : Type*} [CompleteBooleanAlgebra D]
  (m : BooleanSigmaMeasureData D (fun f : ℕ → D => ⨆ n, f n)) (hfin : m.mass ⊤ < ∞)
  (S : BooleanSubalgebra D) (hS : IsCountableSupClosed (fun f : ℕ → D => ⨆ n, f n) S)

include m hfin hS

/-- Closure under `sSup` in the original complete Boolean algebra. -/
theorem finiteSigmaSubalgebra_sSup_mem {T : Set D} (hT : T ⊆ S) : sSup T ∈ S := by
  obtain ⟨b, hb, hlub⟩ := finiteSigmaSubalgebra_exists_isLUB _ (fun _ => isLUB_iSup) m hfin S hS hT
  exact hlub.unique (isLUB_sSup T) ▸ hb

/-- Closure under `sInf` in the original complete Boolean algebra. -/
theorem finiteSigmaSubalgebra_sInf_mem {T : Set D} (hT : T ⊆ S) : sInf T ∈ S := by
  obtain ⟨b, hb, hglb⟩ := finiteSigmaSubalgebra_exists_isGLB _ (fun _ => isLUB_iSup) m hfin S hS hT
  exact hglb.unique (isGLB_sInf T) ▸ hb

end CompleteAlgebra

end NakanoLattices
