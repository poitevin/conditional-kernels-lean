import NakanoLattices.Conditioning.RelativeGridBooleanAlgebra

/-! The finite mass laws and the measure metric on the completed relative grids. -/

namespace NakanoLattices.RelativeGridCompletion

open UniformSpace Set
open scoped Classical ENNReal symmDiff

noncomputable section

variable {C : Type*} [CompleteBooleanAlgebra C]
  (μ : BooleanSigmaMeasureData C (fun a : ℕ → C => ⨆ n, a n)) (hμ : μ.mass ⊤ ≠ ∞)
  (H : BooleanSubalgebra C) (hH : IsCountableSupClosed (fun a : ℕ → C => ⨆ n, a n) H)

local notation "P" => RelativeGridCompletion μ hμ H hH
local notation "put" => ofGrid μ hμ H hH
local notation "m" => mass μ hμ H hH

theorem mass_sameGrid (L R : Finpartition (⊤ : C)) (A : RelativeGridEvent L R) :
    m (put ⟨L, R, A⟩) = booleanRelativeGridMass μ hμ H hH L R A :=
  mass_ofGrid μ hμ H hH _

@[simp] theorem mass_bot : m (⊥ : P) = 0 :=
  (mass_sameGrid μ hμ H hH ⊤ ⊤ ∅).trans (booleanRelativeGridMass_empty μ hμ H hH ⊤ ⊤)

@[simp] theorem mass_top : m (⊤ : P) = (μ.mass ⊤).toReal := by
  have h := mass_add_complement μ hμ H hH (⊥ : P)
  change m (⊥ : P) + m (⊤ : P) = _ at h
  simpa only [mass_bot, zero_add] using h

private theorem gridMass_union_add_inter (L R : Finpartition (⊤ : C))
    (A B : RelativeGridEvent L R) :
    booleanRelativeGridMass μ hμ H hH L R (A ∪ B) +
      booleanRelativeGridMass μ hμ H hH L R (A ∩ B) =
    booleanRelativeGridMass μ hμ H hH L R A + booleanRelativeGridMass μ hμ H hH L R B := by
  unfold booleanRelativeGridMass
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases hx : (x, y) ∈ A <;> by_cases hy : (x, y) ∈ B <;> simp [hx, hy]

/-- Counted with the intersection on the left, finite additivity passes through
completion without choosing disjoint representatives. -/
theorem mass_sup_add_inf (a b : P) : m (a ⊔ b) + m (a ⊓ b) = m a + m b := by
  refine induction_on_common_grid μ hμ H hH
    (r := fun x y => m (x ⊔ y) + m (x ⊓ y) = m x + m y) a b ?_ ?_
  · exact isClosed_eq
      (((continuous_mass μ hμ H hH).comp (continuous_union μ hμ H hH)).add
        ((continuous_mass μ hμ H hH).comp (continuous_intersection μ hμ H hH)))
      (((continuous_mass μ hμ H hH).comp continuous_fst).add
        ((continuous_mass μ hμ H hH).comp continuous_snd))
  · intro L R A B
    rw [union_sameGrid]
    change m (put ⟨L, R, A ∪ B⟩) +
      m (intersection μ hμ H hH (put ⟨L, R, A⟩) (put ⟨L, R, B⟩)) = _
    rw [intersection_sameGrid]
    simp only [mass_sameGrid]
    exact gridMass_union_add_inter μ hμ H hH L R A B

theorem mass_sup_of_disjoint {a b : P} (h : Disjoint a b) : m (a ⊔ b) = m a + m b := by
  simpa only [h.eq_bot, mass_bot, add_zero] using mass_sup_add_inf μ hμ H hH a b

theorem continuous_symmDiff : Continuous (fun x : P × P => x.1 ∆ x.2) := by
  let meet := continuous_intersection μ hμ H hH
  let compl := continuous_complement μ hμ H hH
  exact (continuous_union μ hμ H hH).comp
    ((meet.comp (continuous_fst.prodMk (compl.comp continuous_snd))).prodMk
      (meet.comp (continuous_snd.prodMk (compl.comp continuous_fst))))

theorem symmDiff_sameGrid (L R : Finpartition (⊤ : C)) (A B : RelativeGridEvent L R) :
    put ⟨L, R, A⟩ ∆ put ⟨L, R, B⟩ = put ⟨L, R, A ∆ B⟩ := by
  change intersection μ hμ H hH (put ⟨L, R, A⟩) (complement μ hμ H hH (put ⟨L, R, B⟩)) ⊔
    intersection μ hμ H hH (put ⟨L, R, B⟩) (complement μ hμ H hH (put ⟨L, R, A⟩)) = _
  simp only [complement_ofGrid, RelativeGridPresentation.complement, intersection_sameGrid, union_sameGrid]
  rfl

theorem dist_eq_mass_symmDiff (a b : P) : dist a b = m (a ∆ b) := by
  refine induction_on_common_grid μ hμ H hH
    (r := fun x y => dist x y = m (x ∆ y)) a b ?_ ?_
  · exact isClosed_eq (continuous_fst.dist continuous_snd)
      ((continuous_mass μ hμ H hH).comp (continuous_symmDiff μ hμ H hH))
  · intro L R A B
    rw [symmDiff_sameGrid, mass_sameGrid, dist_ofGrid,
      RelativeGridPresentation.distance_eq_refinement μ hμ H hH
        ⟨L, R, A⟩ ⟨L, R, B⟩ L R le_rfl le_rfl le_rfl le_rfl]
    simp only [relativeGridRefine_id]

theorem mass_eq_zero_iff (a : P) : m a = 0 ↔ a = ⊥ := by
  rw [← dist_eq_zero (x := a) (y := (⊥ : P)), dist_eq_mass_symmDiff, symmDiff_bot]

theorem dist_eq_mass_sub {a b : P} (hab : a ≤ b) : dist a b = m b - m a := by
  have hd : Disjoint (b \ a) a := disjoint_sdiff_self_left
  have he : b \ a ⊔ a = b := sdiff_sup_cancel hab
  have h := mass_sup_of_disjoint μ hμ H hH hd
  rw [he] at h
  rw [dist_eq_mass_symmDiff, symmDiff_of_le hab]
  linarith

theorem mass_mono : Monotone m := by
  intro a b hab
  have hd := dist_nonneg (x := a) (y := b)
  rw [dist_eq_mass_sub μ hμ H hH hab] at hd
  exact sub_nonneg.mp hd

theorem mass_strictMono : StrictMono m := by
  intro a b hab
  have hd := dist_pos.mpr (ne_of_lt hab)
  rw [dist_eq_mass_sub μ hμ H hH hab.le] at hd
  exact sub_pos.mp hd

theorem isClosed_order : IsClosed {x : P × P | x.1 ≤ x.2} :=
  isClosed_eq (continuous_intersection μ hμ H hH) continuous_fst

end

end NakanoLattices.RelativeGridCompletion
