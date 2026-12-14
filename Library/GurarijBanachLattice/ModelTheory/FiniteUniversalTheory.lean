import GurarijBanachLattice.ModelTheory.FiniteBlockDirectedSemantics

/-!
# The finite-universal rational Banach-lattice theory

This file extracts from the semantic theory of all concrete real Banach
lattices the sentences that are finite universal closures of rational
quantifier-free formulas.  It proves all consequences available inside the
bundled `RealBanachLattice` semantics and isolates, without asserting, the
remaining external axiomatization problem for arbitrary metric structures.
-/

namespace GurarijBanachLattice

noncomputable section

universe u v

namespace BoundedUnitBall

/-- The explicit rational finite-universal subtheory: its axioms are exactly
the finite universal quantifier-free sentences that vanish in every bundled
real Banach-lattice unit-ball structure in universe `u`. -/
def finiteUniversalRealBanachLatticeTheory : Theory :=
  {sentence | ∃ (arity : ℕ) (body : RationalQFFormula arity),
    sentence = RationalFormula.universalQFSentence body ∧
      sentence ∈ realBanachLatticeTheory.{u}}

/-- Membership records both the finite-universal syntactic presentation and
validity in every bundled real Banach lattice. -/
theorem mem_finiteUniversalRealBanachLatticeTheory_iff
    {sentence : RationalFormula.Sentence} :
    sentence ∈ finiteUniversalRealBanachLatticeTheory.{u} ↔
      ∃ (arity : ℕ) (body : RationalQFFormula arity),
        sentence = RationalFormula.universalQFSentence body ∧
          sentence ∈ realBanachLatticeTheory.{u} :=
  Iff.rfl

/-- The finite-universal theory is a subtheory of the full semantic rational
theory of bundled real Banach lattices. -/
theorem finiteUniversalRealBanachLatticeTheory_subset_realBanachLatticeTheory :
    finiteUniversalRealBanachLatticeTheory.{u} ⊆
      realBanachLatticeTheory.{u} := by
  intro sentence sentenceMem
  obtain ⟨_, _, _, sentenceValid⟩ := sentenceMem
  exact sentenceValid

/-- Every axiom of the explicit subtheory has the required finite universal
quantifier-free form. -/
theorem finiteUniversalRealBanachLatticeTheory_isFiniteUniversalQFTheory :
    IsFiniteUniversalQFTheory
      finiteUniversalRealBanachLatticeTheory.{u} := by
  intro sentence sentenceMem
  obtain ⟨arity, body, sentence_eq, _⟩ := sentenceMem
  exact ⟨arity, body, sentence_eq⟩

/-- The explicit theory is the largest finite-universal quantifier-free
subtheory of the full semantic rational theory. -/
theorem subset_finiteUniversalRealBanachLatticeTheory_iff
    (theory : Theory) :
    theory ⊆ finiteUniversalRealBanachLatticeTheory.{u} ↔
      IsFiniteUniversalQFTheory theory ∧
        theory ⊆ realBanachLatticeTheory.{u} := by
  constructor
  · intro subset
    constructor
    · intro sentence sentenceMem
      obtain ⟨arity, body, sentence_eq, _⟩ := subset sentenceMem
      exact ⟨arity, body, sentence_eq⟩
    · intro sentence sentenceMem
      obtain ⟨_, _, _, sentenceValid⟩ := subset sentenceMem
      exact sentenceValid
  · rintro ⟨fragment, subset⟩ sentence sentenceMem
    obtain ⟨arity, body, sentence_eq⟩ := fragment sentence sentenceMem
    exact ⟨arity, body, sentence_eq, subset sentenceMem⟩

/-- Every bundled real Banach-lattice unit-ball structure is a concrete model
of the explicit finite-universal theory. -/
theorem Structure.isModel_finiteUniversalRealBanachLatticeTheory
    (model : Structure.{u}) :
    model.IsModel finiteUniversalRealBanachLatticeTheory.{u} := by
  intro sentence sentenceMem
  exact
    (finiteUniversalRealBanachLatticeTheory_subset_realBanachLatticeTheory
      sentenceMem) model

/-- Directed-colimit closure now follows from the finite-block semantics,
rather than merely from the fact that every constructed target is already a
bundled real Banach lattice. -/
theorem finiteUniversalRealBanachLatticeTheory_closedUnderUnitBallDirectedColimits :
    IsClosedUnderUnitBallDirectedColimits.{u}
      finiteUniversalRealBanachLatticeTheory.{u} :=
  isClosedUnderUnitBallDirectedColimits_of_finiteUniversalQF
    finiteUniversalRealBanachLatticeTheory_isFiniteUniversalQFTheory

/-- Abstract external semantics for the same bounded language.  The internal
`Structure` type already contains a real Banach lattice, so it cannot express
the converse axiomatization question.  An external semantics must instead
supply arbitrary metric structures, their satisfaction relation, the
predicate of being an intended real-Banach-lattice unit ball, and compatibility
with the bundled semantics developed in this repository. -/
structure ExternalMetricSemantics where
  MetricStructure : Type v
  models : MetricStructure → Theory → Prop
  isRealBanachLatticeUnitBall : MetricStructure → Prop
  ofBundled : Structure.{u} → MetricStructure
  models_ofBundled_iff :
    ∀ (model : Structure.{u}) (theory : Theory),
      models (ofBundled model) theory ↔ model.IsModel theory
  isRealBanachLatticeUnitBall_ofBundled :
    ∀ model : Structure.{u},
      isRealBanachLatticeUnitBall (ofBundled model)

namespace ExternalMetricSemantics

/-- Compatibility alone transports the already-proved concrete model theorem
to the external representative of every bundled real Banach lattice. -/
theorem ofBundled_models_finiteUniversalRealBanachLatticeTheory
    (semantics : ExternalMetricSemantics.{u, v})
    (model : Structure.{u}) :
    semantics.models (semantics.ofBundled model)
      finiteUniversalRealBanachLatticeTheory.{u} :=
  (semantics.models_ofBundled_iff model
    finiteUniversalRealBanachLatticeTheory.{u}).2
      (model.isModel_finiteUniversalRealBanachLatticeTheory)

end ExternalMetricSemantics

/-- The precise remaining axiomatization interface.  Constructing a value of
this proposition for a genuine semantics of arbitrary metric structures is
exactly the assertion that the explicit finite-universal rational theory has
no unintended models.  No value is postulated or constructed here. -/
structure IdentifiesFiniteUniversalRealBanachLatticeTheory
    (semantics : ExternalMetricSemantics.{u, v}) : Prop where
  models_iff : ∀ model : semantics.MetricStructure,
    semantics.models model finiteUniversalRealBanachLatticeTheory.{u} ↔
      semantics.isRealBanachLatticeUnitBall model

end BoundedUnitBall

end

end GurarijBanachLattice
