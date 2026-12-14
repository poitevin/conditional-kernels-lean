import ConditionalKernelsNondividing.GlobalGeometricExtension

/-! Invariant types and the nondividing direction of the geometric criterion. -/

namespace ContinuousLogic

universe u v w x z z'

variable {L : Signature.{u, v, w}}
  {M : Prestructure.{u, v, w, x} L}
  {Base : L.SortType → Type z} {Names : L.SortType → Type z'}
  {n : ℕ} {Γ : Context L n}

/-- A sequence of named parameter families is indiscernible over a base if
increasing finite selections of the same length have the same type there. -/
def IsIndiscernibleOver (base : ∀ r, Base r → M.Carrier r)
    (copies : ℕ → ∀ r, Names r → M.Carrier r) : Prop :=
  ∀ (k : ℕ) (first second : Fin k → ℕ), StrictMono first → StrictMono second →
    ParameterInterpretationsHaveSameType (Parameters := fun r => Base r ⊕ (Fin k × Names r)) M M
      (fun r => Sum.elim (base r) (fun i => copies (first i.1) r i.2))
      (fun r => Sum.elim (base r) (fun i => copies (second i.1) r i.2))

/-- Any two members of an indiscernible sequence have the same type over
the named base. -/
theorem IsIndiscernibleOver.sameTypeAt
    {base : ∀ r, Base r → M.Carrier r} {copies : ℕ → ∀ r, Names r → M.Carrier r}
    (h : IsIndiscernibleOver base copies) (i j : ℕ) :
    ParameterInterpretationsHaveSameType (Parameters := fun r => Base r ⊕ Names r) M M
      (fun r => Sum.elim (base r) (copies i r)) (fun r => Sum.elim (base r) (copies j r)) := by
  have hmono (k : ℕ) : StrictMono (fun _ : Fin 1 => k) := by
    intro a b hab
    exact (hab.ne (Subsingleton.elim a b)).elim
  have hjoin (k : ℕ) (r : L.SortType) (a : Base r ⊕ Names r) :
      Sum.elim (base r) (fun i' : Fin 1 × Names r => copies k r i'.2)
        (Sum.map id (fun a => ((0 : Fin 1), a)) a) = Sum.elim (base r) (copies k r) a := by
    cases a <;> rfl
  intro k Δ φ names
  exact (by
    simpa only [hjoin] using
      h 1 (fun _ => i) (fun _ => j) (hmono i) (hmono j) φ
        (fun s => Sum.map id (fun a => ((0 : Fin 1), a)) (names s)))

namespace CompleteTypeSpace

/-- A global type is invariant over the base when base-fixing automorphisms
preserve its formula values. -/
def IsInvariantOver (base : ∀ r, Base r → M.Carrier r)
    (q : CompleteTypeSpace M (fun _ a => a) Γ) : Prop :=
  ∀ σ : Isomorphism M M, (∀ r a, σ r (base r a) = base r a) →
    ∀ φ : ParameterizedFormula L M.Carrier Γ,
      q.1 (φ.reindexParameters (fun r a => σ r a)) = q.1 φ

/-- Invariance is a closed condition in the logic topology. -/
theorem isClosed_setOf_isInvariantOver (base : ∀ r, Base r → M.Carrier r) :
    IsClosed {q : CompleteTypeSpace M (fun _ a => a) Γ | IsInvariantOver base q} := by
  have hset : {q : CompleteTypeSpace M (fun _ a => a) Γ | IsInvariantOver base q} =
      ⋂ (σ : Isomorphism M M), ⋂ (_ : ∀ r a, σ r (base r a) = base r a),
        ⋂ (φ : ParameterizedFormula L M.Carrier Γ),
          {q | q.1 (φ.reindexParameters (fun r a => σ r a)) = q.1 φ} := by
    ext q
    simp only [Set.mem_setOf_eq, Set.mem_iInter, IsInvariantOver]
  rw [hset]
  exact isClosed_iInter fun σ => isClosed_iInter fun _ => isClosed_iInter fun φ =>
    isClosed_eq (continuous_evaluation (φ.reindexParameters (fun r a => σ r a))) (continuous_evaluation φ)

/-- Nondividing for sequences in the ambient model. Each sequence of
indiscernible copies starting at the original parameters admits one tuple
in an elementary extension realizing the type at every copy. -/
def DoesNotDivideOver (base : ∀ r, Base r → M.Carrier r)
    {parameter : ∀ r, Names r → M.Carrier r} (p : CompleteTypeSpace M parameter Γ) : Prop :=
  ∀ copies : ℕ → ∀ r, Names r → M.Carrier r, copies 0 = parameter → IsIndiscernibleOver base copies →
    ∃ (N : Prestructure.{u, v, w, max u v w x} L) (e : ElementaryEmbedding M N) (a : N.Assignment Γ),
      ∀ i, realizedCompleteTypeProfile N (fun r b => e r (copies i r b)) a = p.1

/-- A restriction of an invariant global type is nondividing in the
strongly homogeneous ambient model. Its single ultrapower realization
realizes all copies at once. -/
theorem IsInvariantOver.restriction_doesNotDivideOver
    {U : Structure.{u, v, w, x} L} {κ : Cardinal.{max u v w x}}
    {Base Names : L.SortType → Type (max u v w x)}
    (hhom : IsStronglyHomogeneous U κ) (hinfinite : Cardinal.aleph0 ≤ κ)
    (hbase : Cardinal.mk (Σ r, Base r) < κ) (hnames : Cardinal.mk (Σ r, Names r) < κ)
    {base : ∀ r, Base r → U.Carrier r} (parameter : ∀ r, Names r → U.Carrier r)
    {q : CompleteTypeSpace U.toPrestructure (fun _ a => a) Γ}
    (hq : IsInvariantOver base q) :
    DoesNotDivideOver base (parameterRestriction parameter U.toPrestructure (fun _ a => a) q) := by
  intro copies hzero hind
  have hsmall : Cardinal.mk (Σ r, Base r ⊕ Names r) < κ := by
    rw [Cardinal.mk_congr (Equiv.sigmaSumDistrib Base Names), Cardinal.mk_sum]
    simpa only [Cardinal.lift_id] using Cardinal.add_lt_of_lt hinfinite hbase hnames
  refine ⟨_, ultrapowerElementaryEmbedding q, ultrapowerTuple q, ?_⟩
  intro i
  have htype : ParameterInterpretationsHaveSameType (Parameters := fun r => Base r ⊕ Names r)
      U.toPrestructure U.toPrestructure
      (fun r => Sum.elim (base r) (copies 0 r)) (fun r => Sum.elim (base r) (copies i r)) :=
    hind.sameTypeAt 0 i
  rw [hzero] at htype
  obtain ⟨σ, hσ⟩ := hhom (fun r => Base r ⊕ Names r) hsmall
    (fun r => Sum.elim (base r) (parameter r)) (fun r => Sum.elim (base r) (copies i r)) htype
  have hfix (r : L.SortType) (a : Base r) : σ r (base r a) = base r a := hσ r (.inl a)
  have hcopy : (fun r b => ultrapowerElementaryEmbedding q r (σ r (parameter r b))) =
      (fun r b => ultrapowerElementaryEmbedding q r (copies i r b)) :=
    funext fun r => funext fun b => congrArg (ultrapowerElementaryEmbedding q r) (hσ r (.inr b))
  funext φ
  have hvalue := congrFun (realizedCompleteTypeProfile_ultrapowerTuple q)
    ((φ.reindexParameters parameter).reindexParameters (fun r a => σ r a))
  simp only [realizedCompleteTypeProfile_apply, ParameterizedFormula.value_reindexParameters] at hvalue
  change φ.value _ (fun r b => ultrapowerElementaryEmbedding q r (σ r (parameter r b)))
    (ultrapowerTuple q) = _ at hvalue
  rw [hcopy] at hvalue
  exact hvalue.trans (hq σ hfix (φ.reindexParameters parameter))

end CompleteTypeSpace
end ContinuousLogic

namespace ConditionalKernelsNondividing

open ContinuousLogic GurarijBanachLattice MeasureTheory Nakano.Analysis Nakano.ContinuousLogic

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}
  {parameters : LanguageParameters} {interval : WeightedDefect.ExponentInterval}
  {n : ℕ} {Γ : Context (nakanoSignature parameters) n}

variable (hp : parameters.Compatible p)

local notation "Model" => standardNakanoStructure parameters p μ hp
local notation "M₀" => Structure.toPrestructure Model
local notation "Assignments" => Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ
local notation "latticeOf(" param ")" => parameterLatticeCarrier (namedVectors param)

/-- The geometric extension over a small enlargement is nondividing over
the original family for sequences in the ambient Nakano model. -/
theorem realizedType_of_isGeometricExtension_doesNotDivideOver {Names More : BallRadius → Type v}
    (base : ∀ r : BallRadius, Names r → ClosedBall (p.Space μ) r)
    (large : ∀ r : BallRadius, More r → ClosedBall (p.Space μ) r)
    (inc : ∀ r, Names r → More r) (hinc : ∀ r x, base r x = large r (inc r x))
    {κ : Cardinal.{v}} (hhom : IsStronglyHomogeneous Model κ) (hinfinite : Cardinal.aleph0 ≤ κ)
    (hsmall : Cardinal.mk (Σ r, Names r) < κ) (hlarge : Cardinal.mk (Σ r, More r) < κ)
    (hM : Theory.Models (Axioms2.theory parameters interval) M₀)
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (a : p.Space μ) (ha : 0 ≤ a) (haS : a ∈ latticeOf(base))
    (u : Assignments) (hua : ∀ i, (assignmentParameterBandPart latticeOf(base) u i).1 ∈ principalBand a)
    (hex : ∀ F : Finset (Σ r, (M₀).Carrier r), ∃ w : Assignments,
      IsGeometricExtension hp base (supplementParameter (M := M₀) base F) a u w)
    (w : Assignments) (hw : IsGeometricExtension hp base large a u w) :
    CompleteTypeSpace.DoesNotDivideOver base (CompleteTypeSpace.realizedType M₀ large w) := by
  obtain ⟨q, hq, _⟩ :=
    existsUnique_globalType_of_geometricExtensions hp base hhom hinfinite hsmall hM hqe a ha haS u hua hex
  have hinv : CompleteTypeSpace.IsInvariantOver base q := fun σ hfix φ =>
    globalType_of_geometricExtensions_invariant hp base hhom hinfinite hsmall hM hqe a ha haS u hua hex q hq
      σ hfix φ
  rw [← HasGeometricSupplementRestrictions.parameterRestriction_realizedType hp large inc hinc hq hw]
  exact CompleteTypeSpace.IsInvariantOver.restriction_doesNotDivideOver hhom hinfinite hsmall hlarge large hinv

end ConditionalKernelsNondividing
