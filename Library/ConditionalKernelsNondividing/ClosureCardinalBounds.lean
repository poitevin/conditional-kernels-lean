import ConditionalKernelsNondividing.FreshTupleHull
import ConditionalKernelsNondividing.ElementaryModelClosures

/-! Actual algebraic and definable closures fit inside a CONSTRUCTED complete
elementary hull. Their cardinal bound depends only on the signature and the
original parameters, for arbitrary real or imaginary signatures and bases. -/

namespace ContinuousLogic

open Cardinal Set

noncomputable section

universe u v w x

variable {L : Signature.{u, v, w}} {N M : Structure.{u, v, w, x} L}

/-- Completeness of the submodel, rather than saturation, gives containment. -/
theorem ElementaryEmbedding.definableClosure_subset_range
    (e : ElementaryEmbedding N.toPrestructure M.toPrestructure)
    [∀ s, CompleteSpace (N.Carrier s)] (A : ∀ s, Set (M.Carrier s))
    (hA : ∀ s, A s ⊆ range (e s)) (s : L.SortType) :
    definableClosure M A s ⊆ range (e s) := by
  have h := definableClosure_mono M hA s
  have he : definableClosure M (fun r => range (e r)) s = range (e s) := by
    simpa only [← e.parameterImage_univ] using e.definableClosure_parameterImage_univ s
  exact h.trans he.le

theorem ElementaryEmbedding.algebraicClosure_subset_range
    (e : ElementaryEmbedding N.toPrestructure M.toPrestructure)
    [∀ s, CompleteSpace (N.Carrier s)] [∀ s, CompleteSpace (M.Carrier s)]
    (A : ∀ s, Set (M.Carrier s)) (hA : ∀ s, A s ⊆ range (e s)) (s : L.SortType) :
    algebraicClosure M A s ⊆ range (e s) := by
  have h := algebraicClosure_mono M hA s
  have he : algebraicClosure M (fun r => range (e r)) s = range (e s) := by
    exact congrFun (CompleteTypeSpace.algebraicClosure_elementaryModelBase e) s
  exact h.trans he.le

/-- Any sorted subset of an elementary image has at most the source's names. -/
theorem ElementaryEmbedding.cardinal_liftedSubsetNames_le_source
    (e : ElementaryEmbedding N.toPrestructure M.toPrestructure)
    (A : ∀ s, Set (M.Carrier s)) (hA : ∀ s, A s ⊆ range (e s)) :
    #(Σ s, LiftedSubsetNames M A s) ≤
      #(Σ s, ElementaryEmbedding.LiftedSourceNames.{u, v, w, x, x} N.toPrestructure s) := by
  choose preimage hp using fun s (a : A s) => hA s a.2
  let code (a : Σ s, LiftedSubsetNames M A s) :
      Σ s, ElementaryEmbedding.LiftedSourceNames.{u, v, w, x, x} N.toPrestructure s :=
    ⟨a.1, ULift.up (preimage a.1 a.2.down)⟩
  apply Cardinal.mk_le_of_injective (f := code)
  rintro ⟨s, a⟩ ⟨t, b⟩ hab
  have hst : s = t := congrArg Sigma.fst hab
  subst t
  have he : preimage s a.down = preimage s b.down :=
    congrArg ULift.down (eq_of_heq (Sigma.ext_iff.mp hab).2)
  have hpoints : a.down.1 = b.down.1 := (hp s a.down).symm.trans
    ((congrArg (e s) he).trans (hp s b.down))
  exact congrArg (Sigma.mk s) (ULift.ext a b (Subtype.ext hpoints))

variable (M) [∀ s, CompleteSpace (M.Carrier s)] (A : ∀ s, Set (M.Carrier s))

/-- An explicit bound using only ORIGINAL names and the language alphabet. -/
def closureParameterBound : Cardinal.{max u v w x} :=
  WitnessIndexing.parameterHullCardinal (liftedSubsetParameter M A) ^ ℵ₀

/-- Full algebraic closure, for any base and signature, has the hull bound. -/
theorem cardinal_liftedNames_algebraicClosure_le_parameterBound :
    #(Σ s, LiftedSubsetNames M (algebraicClosure M A) s) ≤ closureParameterBound M A := by
  let parameter := liftedSubsetParameter M A
  let H := WitnessIndexing.parameterHull parameter
  letI : ∀ s, CompleteSpace (H.Carrier s) := WitnessIndexing.parameterHullCompleteSpace parameter
  let e : ElementaryEmbedding H.toPrestructure M.toPrestructure :=
    WitnessIndexing.parameterHullElementaryEmbedding parameter
  have hA : ∀ s, A s ⊆ range (e s) := by
    intro s a ha
    exact ⟨WitnessIndexing.parameterHullPoint parameter s (ULift.up ⟨a, ha⟩), rfl⟩
  exact (e.cardinal_liftedSubsetNames_le_source (algebraicClosure M A)
    (e.algebraicClosure_subset_range A hA)).trans
      (ConditionalKernelsNondividing.parameterHull_liftedSourceNames_card_le parameter)

theorem cardinal_liftedNames_definableClosure_le_parameterBound :
    #(Σ s, LiftedSubsetNames M (definableClosure M A) s) ≤ closureParameterBound M A :=
  (CompleteTypeSpace.cardinal_liftedSubsetNames_mono
    (definableClosure_subset_algebraicClosure M A)).trans
      (cardinal_liftedNames_algebraicClosure_le_parameterBound M A)

/-- Smallness of both closures is DERIVED from an explicit syntax/parameter
bound; the desired closure cardinalities are not supplied as hypotheses. -/
theorem closures_small_of_parameterBound {κ : Cardinal.{max u v w x}}
    (hκ : closureParameterBound M A < κ) :
    #(Σ s, LiftedSubsetNames M (definableClosure M A) s) < κ ∧
      #(Σ s, LiftedSubsetNames M (algebraicClosure M A) s) < κ :=
  ⟨(cardinal_liftedNames_definableClosure_le_parameterBound M A).trans_lt hκ,
    (cardinal_liftedNames_algebraicClosure_le_parameterBound M A).trans_lt hκ⟩

/-- There is always an uncountable cardinal controlling the original base
and BOTH actual closures. This applies unchanged in completed imaginary sorts. -/
theorem exists_cardinal_original_and_closures_small :
    ∃ κ : Cardinal.{max u v w x}, ℵ₀ < κ ∧
      #(Σ s, LiftedSubsetNames M A s) < κ ∧
      #(Σ s, LiftedSubsetNames M (definableClosure M A) s) < κ ∧
      #(Σ s, LiftedSubsetNames M (algebraicClosure M A) s) < κ := by
  let κ := Order.succ (max ℵ₀ (closureParameterBound M A))
  have hκ : closureParameterBound M A < κ :=
    (le_max_right _ _).trans_lt (Order.lt_succ _)
  have hclosures := closures_small_of_parameterBound M A hκ
  exact ⟨κ, (le_max_left _ _).trans_lt (Order.lt_succ _),
    (CompleteTypeSpace.cardinal_liftedSubsetNames_mono (subset_definableClosure M A)).trans_lt
      hclosures.1, hclosures⟩

end
end ContinuousLogic
