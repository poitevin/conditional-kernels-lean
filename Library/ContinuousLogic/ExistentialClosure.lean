import ContinuousLogic.InductiveTheory
import ContinuousLogic.Syntax.FiniteQuantification
import ContinuousLogic.Elementary.TarskiVaught

/-!
# Existential closure from an iterated witness construction

A witness extension approximates every quantifier-free finite-block
infimum attainable in an extension of its source. Iterating this step
and completing the union gives an existentially closed extension of
each model of an inductive theory.
-/

namespace ContinuousLogic

noncomputable section

open scoped NNReal

universe u v w x

/-- The syntactic iterated infimum over a finite witness block is the
infimum over all assignments to that block. -/
theorem Formula.realize_iInfList_eq_iInf {L : Signature.{u, v, w}}
    {n m : ℕ} {Γ : Context L n} (Δ : Context L m)
    (body : Formula L (Context.prepend (Context.sorts Δ) Γ))
    (M : Prestructure.{u, v, w, x} L) (a : M.Assignment Γ) :
    (body.iInfList (Context.sorts Δ) Γ).realize M a =
      ⨅ b : M.Assignment Δ, body.realize M (Context.prependSortsAssignment M Δ b Γ a) := by
  let values (b : M.Assignment Δ) :=
    body.realize M (Context.prependSortsAssignment M Δ b Γ a)
  change (body.iInfList (Context.sorts Δ) Γ).realize M a = ⨅ b, values b
  apply le_antisymm
  · apply le_iInf
    intro b
    simpa only [Context.dropPrepend_prependSortsAssignment] using
      (body.iInfList_realize_le (Context.sorts Δ) Γ M
        (Context.prependSortsAssignment M Δ b Γ a))
  · by_contra! greater
    let ε := (↑(⨅ b, values b) : ℝ) -
      ((body.iInfList (Context.sorts Δ) Γ).realize M a : ℝ)
    have positive : 0 < ε := sub_pos.mpr greater
    obtain ⟨z, suffix, close⟩ :=
      body.exists_realize_lt_iInfList_add (Context.sorts Δ) Γ M a ε positive
    have reconstruct :
        Context.prependSortsAssignment M Δ (Context.takeSortsPrepend M Δ z) Γ a = z := by
      rw [← suffix]
      exact Context.prependSortsAssignment_take_drop M Δ Γ z
    have lower : (↑(⨅ b, values b) : ℝ) ≤ (body.realize M z : ℝ) := by
      change (⨅ b, values b) ≤ body.realize M z
      simpa only [values, reconstruct] using (iInf_le values (Context.takeSortsPrepend M Δ z))
    dsimp [ε] at close
    linarith

namespace Theory.CompleteModel

variable {L : Signature.{u, v, w}} {T : Theory L}

/-- Quantifier-free existential infima over all finite witness blocks
are preserved by embeddings into other complete models of the theory. -/
def IsExistentiallyClosed (M : CompleteModel.{u, v, w, x} T) : Prop :=
  ∀ (P : CompleteModel.{u, v, w, x} T)
    (f : Embedding M.model.toPrestructure P.model.toPrestructure)
    {n m : ℕ} {Γ : Context L n} (Δ : Context L m)
    (body : Formula L (Context.prepend (Context.sorts Δ) Γ)), body.IsQuantifierFree →
    ∀ a : M.model.toPrestructure.Assignment Γ,
      (body.iInfList (Context.sorts Δ) Γ).realize M.model.toPrestructure a =
      (body.iInfList (Context.sorts Δ) Γ).realize P.model.toPrestructure (f.mapAssignment a)

/-- One extension meeting all approximate quantifier-free witness requests
over the source model, with respect to other extensions of that model. -/
structure WitnessExtension (M : CompleteModel.{u, v, w, x} T) where
  target : CompleteModel.{u, v, w, x} T
  embedding : Embedding M.model.toPrestructure target.model.toPrestructure
  approximate : ∀ (P : CompleteModel.{u, v, w, x} T)
    (f : Embedding M.model.toPrestructure P.model.toPrestructure)
    {n m : ℕ} {Γ : Context L n} (Δ : Context L m)
    (body : Formula L (Context.prepend (Context.sorts Δ) Γ)), body.IsQuantifierFree →
    ∀ (a : M.model.toPrestructure.Assignment Γ) (b : P.model.toPrestructure.Assignment Δ)
      (ε : ℝ), 0 < ε →
        ∃ c : target.model.toPrestructure.Assignment Δ,
          (body.realize target.model.toPrestructure
            (Context.prependSortsAssignment target.model.toPrestructure Δ c Γ
              (embedding.mapAssignment a)) : ℝ) <
          (body.realize P.model.toPrestructure
            (Context.prependSortsAssignment P.model.toPrestructure Δ b Γ (f.mapAssignment a)) :
              ℝ) + ε

private theorem assignment_isometry {M N : Prestructure.{u, v, w, x} L}
    (f : Embedding M N) {n : ℕ} {Γ : Context L n} :
    Isometry (f.mapAssignment (Γ := Γ)) := by
  apply Isometry.of_nndist_eq
  intro a b
  simp only [nndist_pi_def, Embedding.mapAssignment]
  exact Finset.sup_congr rfl fun i _ ↦ (f.isometry (Γ i)).nndist_eq (a i) (b i)

/-- Mapping a concatenated assignment maps both blocks separately. -/
theorem mapAssignment_prepend {M N : Prestructure.{u, v, w, x} L}
    (f : Embedding M N) {n m : ℕ} {Γ : Context L n}
    (Δ : Context L m) (b : M.Assignment Δ) (a : M.Assignment Γ) :
    f.mapAssignment (Context.prependSortsAssignment M Δ b Γ a) =
      Context.prependSortsAssignment N Δ (f.mapAssignment b) Γ (f.mapAssignment a) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      let tail : Context L m := fun i ↦ Δ i.succ
      let head := b 0
      let rest : M.Assignment tail := fun i ↦ b i.succ
      let joined := Context.cons (Δ 0) (Context.prepend (Context.sorts tail) Γ)
      change f.mapAssignment (Γ := joined)
          (Fin.cons head (Context.prependSortsAssignment M tail rest Γ a)) =
        (Fin.cons (f (Δ 0) head)
          (Context.prependSortsAssignment N tail (f.mapAssignment (Γ := tail) rest) Γ
            (f.mapAssignment a)) : N.Assignment joined)
      exact (Embedding.mapAssignment_cons f (sort := Δ 0) head
          (Context.prependSortsAssignment M tail rest Γ a)).trans
        (congrArg (fun t : N.Assignment (Context.prepend (Context.sorts tail) Γ) ↦
          (Fin.cons (f (Δ 0) head) t :
            N.Assignment (Context.cons (Δ 0) (Context.prepend (Context.sorts tail) Γ))))
          (ih tail rest))

private theorem nndist_prepend_le (M : Prestructure.{u, v, w, x} L)
    {n m : ℕ} {Γ : Context L n}
    (Δ : Context L m) (b : M.Assignment Δ) (a a' : M.Assignment Γ) :
    nndist (Context.prependSortsAssignment M Δ b Γ a)
      (Context.prependSortsAssignment M Δ b Γ a') ≤ nndist a a' := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
      let tail : Context L m := fun i ↦ Δ i.succ
      let rest : M.Assignment tail := fun i ↦ b i.succ
      exact (nndist_cons_assignment_le M (Δ 0) (b 0)
        (Context.prependSortsAssignment M tail rest Γ a)
        (Context.prependSortsAssignment M tail rest Γ a')).trans (ih tail rest)

private theorem exists_close_stageAssignment
    (C : DirectedEmbeddingSystem.{u, v, w, x, 0} L ℕ)
    {n : ℕ} {Γ : Context L n} (a : C.completedUnion.toPrestructure.Assignment Γ)
    {δ : ℝ} (positive : 0 < δ) :
    ∃ (i : ℕ) (b : (C.model i).toPrestructure.Assignment Γ),
      dist ((C.stageEmbeddingToCompletedUnion i).mapAssignment b) a < δ := by
  obtain ⟨a', near, ⟨i, b, rfl⟩⟩ :=
    Metric.dense_iff.mp (C.dense_stageAssignments Γ) a δ positive
  exact ⟨i, b, near⟩

/-- Successive witness extensions give an existentially closed complete
extension of any complete model of an inductive theory. -/
theorem exists_isExistentiallyClosed_extension_of_witnessExtensions
    (inductiveTheory : Theory.IsInductive.{u, v, w, x, 0} T)
    (witnesses : ∀ M : CompleteModel.{u, v, w, x} T, Nonempty (WitnessExtension M))
    (M : CompleteModel.{u, v, w, x} T) :
    ∃ E : CompleteModel.{u, v, w, x} T,
      E.IsExistentiallyClosed ∧ Nonempty (Embedding M.model.toPrestructure E.model.toPrestructure) := by
  let witness (B : CompleteModel.{u, v, w, x} T) := Classical.choice (witnesses B)
  let models : ℕ → CompleteModel.{u, v, w, x} T :=
    Nat.rec M (fun _ B ↦ (witness B).target)
  let step (i : ℕ) : Embedding (models i).model.toPrestructure
      (models (i + 1)).model.toPrestructure :=
    (witness (models i)).embedding
  let C := DirectedEmbeddingSystem.ofSequence step
  let E := inductiveTheory.completedUnionModel C (fun i ↦ (models i).models)
    (fun i ↦ (models i).complete)
  let into (i : ℕ) := C.stageEmbeddingToCompletedUnion i
  refine ⟨E, ?_, ⟨into 0⟩⟩
  intro P f n m Γ Δ body qf a
  rw [body.realize_iInfList_eq_iInf Δ E.model.toPrestructure a,
    body.realize_iInfList_eq_iInf Δ P.model.toPrestructure (f.mapAssignment a)]
  apply ContinuousLogic.iInf_eq_of_approximate_image (f.mapAssignment (Γ := Δ))
  · intro b
    have preserved := Formula.realize_embedding_of_quantifierFree f qf
      (Context.prependSortsAssignment E.model.toPrestructure Δ b Γ a)
    rwa [mapAssignment_prepend f Δ b a] at preserved
  intro ε positive
  have quarter : 0 < ε / 4 := by positivity
  let value (b : P.model.toPrestructure.Assignment Δ) (a : P.model.toPrestructure.Assignment Γ) :=
    body.realize P.model.toPrestructure
      (Context.prependSortsAssignment P.model.toPrestructure Δ b Γ a)
  obtain ⟨b, hb⟩ := exists_lt_iInf_add (fun b ↦ value b (f.mapAssignment a)) (ε / 4) quarter
  obtain ⟨δ, hδ, continuity⟩ := Metric.uniformContinuous_iff.mp
    (body.realize_uniformContinuous P.model.toPrestructure) (ε / 4) quarter
  obtain ⟨i, ai, hai⟩ := exists_close_stageAssignment C a hδ
  let a' := (into i).mapAssignment ai
  let fi := f.comp (into i)
  have close (b : P.model.toPrestructure.Assignment Δ) :
      |(value b (f.mapAssignment a) : ℝ) - value b (f.mapAssignment a')| < ε / 4 := by
    have tailClose : dist (f.mapAssignment a) (f.mapAssignment a') < δ := by
      rw [(assignment_isometry f).dist_eq, dist_comm]
      exact hai
    have prefixBound :
        dist (Context.prependSortsAssignment P.model.toPrestructure Δ b Γ (f.mapAssignment a))
          (Context.prependSortsAssignment P.model.toPrestructure Δ b Γ (f.mapAssignment a')) ≤
          dist (f.mapAssignment a) (f.mapAssignment a') := by
      exact_mod_cast nndist_prepend_le P.model.toPrestructure Δ b
        (f.mapAssignment a) (f.mapAssignment a')
    have near := continuity (prefixBound.trans_lt tailClose)
    change dist (value b (f.mapAssignment a) : ℝ) (value b (f.mapAssignment a') : ℝ) <
      ε / 4 at near
    simpa only [Real.dist_eq] using near
  obtain ⟨c, hc⟩ := (witness (models i)).approximate P fi Δ body qf ai b (ε / 4) quarter
  let point := (into (i + 1)).mapAssignment c
  have alignment : (into (i + 1)).mapAssignment ((step i).mapAssignment ai) = a' := by
    funext j
    have eq := C.stageEmbeddingToCompletedUnion_map (Nat.le_succ i) (Γ j) (ai j)
    rw [show C.map (Nat.le_succ i) = step i from DirectedEmbeddingSystem.ofSequence_map_succ step i]
      at eq
    exact eq
  let source := Context.prependSortsAssignment (models (i + 1)).model.toPrestructure Δ c Γ
    ((step i).mapAssignment ai)
  have mapped :
      (f.comp (into (i + 1))).mapAssignment source =
        Context.prependSortsAssignment P.model.toPrestructure Δ (f.mapAssignment point) Γ
          (f.mapAssignment a') := by
    change (f.comp (into (i + 1))).mapAssignment
      (Context.prependSortsAssignment (models (i + 1)).model.toPrestructure Δ c Γ
        ((step i).mapAssignment ai)) = _
    refine (mapAssignment_prepend (f.comp (into (i + 1))) Δ c
      ((step i).mapAssignment ai)).trans ?_
    exact congrArg
      (Context.prependSortsAssignment P.model.toPrestructure Δ (f.mapAssignment point) Γ)
      ((Embedding.mapAssignment_comp f (into (i + 1)) ((step i).mapAssignment ai)).trans
        (congrArg (f.mapAssignment (Γ := Γ)) alignment))
  have transport := congrArg Subtype.val
    (Formula.realize_embedding_of_quantifierFree (f.comp (into (i + 1))) qf source)
  rw [mapped] at transport
  change (body.realize (models (i + 1)).model.toPrestructure source : ℝ) =
    value (f.mapAssignment point) (f.mapAssignment a') at transport
  change (body.realize (models (i + 1)).model.toPrestructure source : ℝ) <
    (value b (f.mapAssignment a') : ℝ) + ε / 4 at hc
  rw [transport] at hc
  refine ⟨point, ?_⟩
  change (value (f.mapAssignment point) (f.mapAssignment a) : ℝ) <
    (↑(⨅ b, value b (f.mapAssignment a)) : ℝ) + ε
  linarith [(abs_lt.mp (close (f.mapAssignment point))).2, (abs_lt.mp (close b)).1]

end Theory.CompleteModel

end

end ContinuousLogic
