import ContinuousLogic.ExistentialClosure
import ContinuousLogic.Types.Theory

/-!
# Simultaneous witness extensions from amalgamation

A finite batch of requests is realized by amalgamating the extensions that
supply its witnesses over the same source. The completed reduced product of
these finite amalgams supplies every request. The index type records only
formulas, source assignments, and bounds, so naming all requests stays in
the carrier universe.
-/

namespace ContinuousLogic.Theory.CompleteModel

noncomputable section

open Filter
open scoped NNReal

universe u v w x κ

variable {L : Signature.{u, v, w}} {T : Theory L}

private theorem exists_finiteAmalgam {ι : Type κ}
    (amalgamation : Theory.HasAmalgamation.{u, v, w, x} T)
    (M : CompleteModel.{u, v, w, x} T)
    (models : ι → CompleteModel.{u, v, w, x} T)
    (embeds : ∀ i, Embedding M.model.toPrestructure (models i).model.toPrestructure)
    (s : Finset ι) :
    ∃ P : CompleteModel.{u, v, w, x} T,
      ∃ base : Embedding M.model.toPrestructure P.model.toPrestructure,
        ∃ maps : ∀ i ∈ s, Embedding (models i).model.toPrestructure P.model.toPrestructure,
          ∀ i (hi : i ∈ s) sort value,
            maps i hi sort (embeds i sort value) = base sort value := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      exact ⟨M, Embedding.id _, fun _ hi ↦ (Finset.notMem_empty _ hi).elim,
        fun _ hi ↦ (Finset.notMem_empty _ hi).elim⟩
  | @insert i s _ ih =>
      obtain ⟨P, base, maps, commute⟩ := ih
      obtain ⟨Q, left, right, align⟩ := amalgamation (A := M.model) base (embeds i)
      let combined (j : ι) (hj : j ∈ insert i s) :
          Embedding (models j).model.toPrestructure Q.model.toPrestructure :=
        if h : j = i then h.symm ▸ right
        else left.comp (maps j ((Finset.mem_insert.mp hj).resolve_left h))
      refine ⟨Q, left.comp base, combined, ?_⟩
      intro j hj sort value
      by_cases eq : j = i
      · subst j
        simpa [combined, Embedding.comp] using (align sort value).symm
      · simpa [combined, eq, Embedding.comp] using
          congrArg (left sort) (commute j ((Finset.mem_insert.mp hj).resolve_left eq) sort value)

private def rawEmbeddingOfFamily {ι : Type κ} (U : Ultrafilter ι)
    (models : ι → Prestructure.{u, v, w, x} L) (M : Prestructure.{u, v, w, x} L)
    (embeds : ∀ i, Embedding M (models i)) :
    Embedding M (ReducedProduct.rawPrestructure U models) where
  toFun := fun sort value i ↦ embeds i sort value
  isometry sort := Isometry.of_nndist_eq fun a b ↦ by
    change ReducedProduct.representativeNNDist U models sort
      (fun i ↦ embeds i sort a) (fun i ↦ embeds i sort b) = nndist a b
    rw [ReducedProduct.representativeNNDist]
    calc
      _ = BoundedNNRealUltralimit.lim U (L.metricBound sort) (fun _ ↦ nndist a b)
          (fun _ ↦ M.diameter_le sort a b) := by
        apply BoundedNNRealUltralimit.congr
        exact Filter.Eventually.of_forall fun i ↦ ((embeds i).isometry sort).nndist_eq a b
      _ = _ := BoundedNNRealUltralimit.const U (L.metricBound sort) _ (M.diameter_le sort a b)
  map_function := by
    intro arity domain codomain symbol a
    funext i
    exact (embeds i).map_function symbol a
  map_predicate := by
    intro arity domain symbol a
    change M.predicateInterpretation symbol a =
      TruthValue.ultralimit U (fun i ↦
        (models i).predicateInterpretation symbol ((embeds i).mapAssignment a))
    rw [show (fun i ↦ (models i).predicateInterpretation symbol ((embeds i).mapAssignment a)) =
      (fun _ ↦ M.predicateInterpretation symbol a) from
      funext fun i ↦ ((embeds i).map_predicate symbol a).symm]
    exact (Ultralimit.const U _).symm

private theorem coordinateAssignment_prepend {ι : Type κ} (U : Ultrafilter ι)
    (models : ι → Prestructure.{u, v, w, x} L)
    {n m : ℕ} {Γ : Context L n} (Δ : Context L m)
    (b : (ReducedProduct.rawPrestructure U models).Assignment Δ)
    (a : (ReducedProduct.rawPrestructure U models).Assignment Γ)
    (i : ι) :
    ReducedProduct.coordinateAssignment U models
        (Context.prependSortsAssignment (ReducedProduct.rawPrestructure U models) Δ b Γ a) i =
      Context.prependSortsAssignment (models i) Δ
        (ReducedProduct.coordinateAssignment U models b i) Γ
        (ReducedProduct.coordinateAssignment U models a i) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      let tail : Context L m := fun j ↦ Δ j.succ
      let rest : (ReducedProduct.rawPrestructure U models).Assignment tail := fun j ↦ b j.succ
      let joined := Context.prepend (Context.sorts tail) Γ
      let head := b 0
      change ReducedProduct.coordinateAssignment U models (domain := Context.cons (Δ 0) joined)
          (Fin.cons head (Context.prependSortsAssignment
            (ReducedProduct.rawPrestructure U models) tail rest Γ a)) i =
        (Fin.cons (head i)
          (Context.prependSortsAssignment (models i) tail
            (ReducedProduct.coordinateAssignment U models rest i) Γ
            (ReducedProduct.coordinateAssignment U models a i)) :
              (models i).Assignment (Context.cons (Δ 0) joined))
      refine (ReducedProduct.coordinateAssignment_cons U models (domain := joined)
        (sort := Δ 0) head _ i).trans ?_
      exact congrArg (fun t : (models i).Assignment joined ↦
        (Fin.cons (head i) t : (models i).Assignment (Context.cons (Δ 0) joined))) (ih tail rest)

private structure WitnessDemand (M : CompleteModel.{u, v, w, x} T) where
  n : ℕ
  m : ℕ
  parameters : Context L n
  witnesses : Context L m
  body : Formula L (Context.prepend (Context.sorts witnesses) parameters)
  qf : body.IsQuantifierFree
  tuple : M.model.toPrestructure.Assignment parameters
  cutoff : ℝ
  attainable : ∃ P : CompleteModel.{u, v, w, x} T,
    ∃ e : Embedding M.model.toPrestructure P.model.toPrestructure,
      ∃ b : P.model.toPrestructure.Assignment witnesses,
        (body.realize P.model.toPrestructure
          (Context.prependSortsAssignment P.model.toPrestructure witnesses b parameters
            (e.mapAssignment tuple)) : ℝ) < cutoff

/-- Amalgamation gives one complete extension meeting all witness requests.
The carrier universe is taken large enough to contain the language. -/
theorem nonempty_witnessExtension_of_amalgamation
    (amalgamation : Theory.HasAmalgamation.{u, v, w, max u v w x} T)
    (M : CompleteModel.{u, v, w, max u v w x} T) :
    Nonempty (WitnessExtension M) := by
  classical
  choose factor embeds found bound using fun d : WitnessDemand M ↦ d.attainable
  choose models base maps commute using
    fun s : Finset (WitnessDemand M) ↦ exists_finiteAmalgam amalgamation M factor embeds s
  let U : Ultrafilter (Finset (WitnessDemand M)) := Ultrafilter.of atTop
  let factors (s : Finset (WitnessDemand M)) := (models s).model.toPrestructure
  let raw := ReducedProduct.rawPrestructure U factors
  let intoRaw : Embedding M.model.toPrestructure raw := rawEmbeddingOfFamily U factors _ base
  let target : CompleteModel.{u, v, w, max u v w x} T :=
    ⟨ReducedProduct.completedReducedProduct U factors,
      Theory.models_completedReducedProduct U factors (fun s ↦ (models s).models),
      ReducedProduct.completedReducedProductCompleteSpace U factors⟩
  let into : Embedding M.model.toPrestructure target.model.toPrestructure :=
    raw.completionEmbedding.comp intoRaw
  refine ⟨⟨target, into, ?_⟩⟩
  intro P e n m Γ Δ body qf a b ε positive
  let cutoff := (body.realize P.model.toPrestructure
    (Context.prependSortsAssignment P.model.toPrestructure Δ b Γ (e.mapAssignment a)) :
      ℝ) + ε / 2
  let req : WitnessDemand M :=
    ⟨n, m, Γ, Δ, body, qf, a, cutoff, ⟨P, e, b, lt_add_of_pos_right _ (half_pos positive)⟩⟩
  let rawWitness : raw.Assignment Δ := fun j s ↦
    if h : req ∈ s then maps s req h (Δ j) (found req j) else Classical.arbitrary _
  let c := raw.completionEmbedding.mapAssignment rawWitness
  refine ⟨c, ?_⟩
  have eventuallyMem : ∀ᶠ s in (U : Filter (Finset (WitnessDemand M))), req ∈ s := by
    have tail := (eventually_ge_atTop ({req} : Finset (WitnessDemand M))).filter_mono
      (show (U : Filter (Finset (WitnessDemand M))) ≤ atTop from Ultrafilter.of_le atTop)
    filter_upwards [tail] with s hs
    exact hs (Finset.mem_singleton_self req)
  let aRaw := intoRaw.mapAssignment a
  have assembled :
      raw.completionEmbedding.mapAssignment
        (Context.prependSortsAssignment raw Δ rawWitness Γ aRaw) =
      Context.prependSortsAssignment target.model.toPrestructure Δ c Γ
        (into.mapAssignment a) :=
    mapAssignment_prepend raw.completionEmbedding Δ rawWitness aRaw
  have valueBound : (body.realize target.model.toPrestructure
      (Context.prependSortsAssignment target.model.toPrestructure Δ c Γ
        (into.mapAssignment a)) : ℝ) ≤ cutoff := by
    have los := ReducedProduct.formula_realize_completed U factors body
      (Context.prependSortsAssignment raw Δ rawWitness Γ aRaw)
    rw [assembled] at los
    rw [los]
    apply TruthValue.ultralimit_coe_le_of_eventually_le
    filter_upwards [eventuallyMem] with s hs
    rw [coordinateAssignment_prepend]
    have witnessEq : ReducedProduct.coordinateAssignment U factors rawWitness s =
        (maps s req hs).mapAssignment (found req) := by
      funext j
      change (if h : req ∈ s then maps s req h (Δ j) (found req j) else
        Classical.arbitrary _) = maps s req hs (Δ j) (found req j)
      rw [dif_pos hs]
    have parameterEq : ReducedProduct.coordinateAssignment U factors aRaw s =
        (maps s req hs).mapAssignment ((embeds req).mapAssignment a) := by
      funext j
      exact (commute s req hs (Γ j) (a j)).symm
    rw [witnessEq, parameterEq]
    have transported := Formula.realize_embedding_of_quantifierFree
      (maps s req hs) qf
      (Context.prependSortsAssignment (factor req).model.toPrestructure Δ (found req)
        Γ ((embeds req).mapAssignment a))
    rw [mapAssignment_prepend (maps s req hs) Δ (found req) ((embeds req).mapAssignment a)]
      at transported
    rw [← transported]
    exact (bound req).le
  exact valueBound.trans_lt (by dsimp [cutoff]; linarith)

/-- Every complete model of an inductive theory with amalgamation embeds
into an existentially closed complete model. -/
theorem exists_isExistentiallyClosed_extension_of_amalgamation
    (inductiveTheory : Theory.IsInductive.{u, v, w, max u v w x, 0} T)
    (amalgamation : Theory.HasAmalgamation.{u, v, w, max u v w x} T)
    (M : CompleteModel.{u, v, w, max u v w x} T) :
    ∃ P : CompleteModel.{u, v, w, max u v w x} T,
      P.IsExistentiallyClosed ∧ Nonempty (Embedding M.model.toPrestructure P.model.toPrestructure) :=
  exists_isExistentiallyClosed_extension_of_witnessExtensions inductiveTheory
    (nonempty_witnessExtension_of_amalgamation amalgamation) M

end

end ContinuousLogic.Theory.CompleteModel
