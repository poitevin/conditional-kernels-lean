import ConditionalKernelsNondividing.FreshCopy
import ConditionalKernelsNondividing.ProjectiveClosurePreservation
import ContinuousLogic.Elementary.LowenheimSkolemCardinal

/-! Small complete elementary hulls for fresh disjoint tuples. -/

namespace ConditionalKernelsNondividing

open Cardinal ContinuousLogic Filter GurarijBanachLattice MeasureTheory Nakano.Analysis Nakano.ContinuousLogic Set
open scoped ENNReal Topology

noncomputable section

universe u v w x

/-- The full carrier of a closed parameter hull has cardinal at most the
countable power of its dense-presentation bound. Each point is coded by
a sequence from the witness stages, with the sort included in every code. -/
theorem parameterHull_liftedSourceNames_card_le
    {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
    {Names : L.SortType → Type (max u v w x)}
    (parameter : ∀ r, Names r → M.Carrier r) :
    Cardinal.mk (Σ r, ElementaryEmbedding.LiftedSourceNames.{u, v, w, x, x}
      (WitnessIndexing.parameterHull parameter).toPrestructure r) ≤
      (WitnessIndexing.parameterHullCardinal parameter) ^ Cardinal.aleph0 := by
  let I := WitnessIndexing.ofParameters parameter
  let H := WitnessIndexing.parameterHull parameter
  let B := Σ r, ElementaryEmbedding.LiftedSourceNames.{u, v, w, x, x} H.toPrestructure r
  have happrox (r : L.SortType) (y : H.Carrier r) :
      ∃ seq : ℕ → I.LimitIndex r, Tendsto (fun n => I.closedLimitPoint r (seq n)) atTop (𝓝 y) := by
    obtain ⟨seq, hseq, ht⟩ :=
      mem_closure_iff_seq_limit.mp (I.denseRange_closedLimitPoint r y)
    choose j hj using hseq
    exact ⟨j, ht.congr fun n => (hj n).symm⟩
  choose seq ht using happrox
  let code (y : B) (n : ℕ) : I.AllStageIndex :=
    I.limitIndexToAllStage y.1 (seq y.1 y.2.down n)
  have hcode : Function.Injective code := by
    rintro ⟨r, a⟩ ⟨s, b⟩ hab
    have hrs : r = s := congrArg (fun f : ℕ → I.AllStageIndex => (f 0).2.1) hab
    subst s
    have hj (n : ℕ) : seq r a.down n = seq r b.down n :=
      I.limitIndexToAllStage_injective r (congrFun hab n)
    have hta : Tendsto (fun n => I.closedLimitPoint r (seq r a.down n)) atTop (𝓝 b.down) :=
      (ht r b.down).congr fun n => congrArg (I.closedLimitPoint r) (hj n).symm
    have heq : a.down = b.down := H.eq_of_nndist_eq_zero <| NNReal.coe_eq_zero.mp <| by
      rw [← dist_nndist]
      exact tendsto_nhds_unique_dist (ht r a.down) hta
    exact congrArg (Sigma.mk r) (ULift.ext a b heq)
  calc
    Cardinal.mk B ≤ Cardinal.mk (ℕ → I.AllStageIndex) := Cardinal.mk_le_of_injective hcode
    _ = Cardinal.mk I.AllStageIndex ^ Cardinal.aleph0 := by
      simp only [Cardinal.mk_arrow, Cardinal.lift_uzero, Cardinal.mk_nat, Cardinal.lift_aleph0]
    _ ≤ (WitnessIndexing.parameterHullCardinal parameter) ^ Cardinal.aleph0 :=
      Cardinal.power_le_power_right (I.allStageIndex_card_le_hullCardinal.trans
        (WitnessIndexing.ofParameters_hullCardinal_le_parameterHullCardinal parameter))

/-- A sortwise parameter family augmented by all coordinates of a tuple. -/
def tupleAndParameters
    {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
    {Names : L.SortType → Type (max u v w x)}
    (parameter : ∀ r, Names r → M.Carrier r)
    {n : ℕ} {Γ : Context L n} (tuple : M.toPrestructure.Assignment Γ)
    (r : L.SortType) : Names r ⊕ {i : Fin n // Γ i = r} → M.Carrier r
  | .inl name => parameter r name
  | .inr ⟨i, hi⟩ => hi ▸ tuple i

/-- Adding a finite tuple keeps the infinite cardinal bound for the
dense presentation of the parameter hull. -/
theorem parameterHullCardinal_tupleAndParameters_le
    {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
    {Names : L.SortType → Type (max u v w x)}
    (parameter : ∀ r, Names r → M.Carrier r)
    {n : ℕ} {Γ : Context L n} (tuple : M.toPrestructure.Assignment Γ) :
    WitnessIndexing.parameterHullCardinal (tupleAndParameters parameter tuple) ≤
      WitnessIndexing.parameterHullCardinal parameter := by
  let β := WitnessIndexing.parameterHullCardinal parameter
  have hβ : Cardinal.aleph0 ≤ β := WitnessIndexing.aleph0_le_parameterHullCardinal parameter
  have hNames : Cardinal.mk (WitnessIndexing.TotalParameter Names) ≤ β :=
    (Cardinal.mk_le_of_injective
      (f := fun y : WitnessIndexing.TotalParameter Names =>
        (Sum.inr y : WitnessIndexing.ParameterHullAlphabet M Names))
      (fun _ _ h => Sum.inr.inj h)).trans (le_max_right _ _)
  have hFin : Cardinal.mk (ULift.{max u v w x} (Fin n)) ≤ β :=
    (Cardinal.lt_aleph0_of_finite _).le.trans hβ
  let e : (Σ r, Names r ⊕ {i : Fin n // Γ i = r}) ≃
      WitnessIndexing.TotalParameter Names ⊕ ULift.{max u v w x} (Fin n) :=
    (Equiv.sigmaSumDistrib Names (fun r => {i : Fin n // Γ i = r})).trans
      (Equiv.sumCongr (Equiv.refl _) ((Equiv.sigmaFiberEquiv Γ).trans Equiv.ulift.symm))
  have hExt : Cardinal.mk (Σ r, Names r ⊕ {i : Fin n // Γ i = r}) ≤ β :=
    (Cardinal.mk_congr e).trans_le (CardinalBounds.mk_sum_le hβ hNames hFin)
  exact max_le hβ (CardinalBounds.mk_sum_le hβ
    (WitnessIndexing.liftedSignatureAlphabet_card_le_parameterHullCardinal parameter) hExt)

variable {Ω : Type v} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}
  {parameters : LanguageParameters} {interval : WeightedDefect.ExponentInterval}
  (hp : parameters.Compatible p)

local notation "Target" => standardNakanoStructure parameters p μ hp
local notation "T" => Structure.toPrestructure Target

local instance nakanoRealBanachLatticeForFreshTupleHull : RealBanachLattice (p.Space μ) where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

/-- A tuple in a saturated concrete model has a fresh realization
disjoint from the parameter band. The complete elementary hull is
constructed from the parameters and the tuple. Smallness follows from
the countable power of its dense-presentation bound. -/
theorem exists_fresh_tuple_off_parameterBand_of_parameterHull
    (hT : Theory.Models (Axioms2.theory parameters interval) T)
    (hbound : (2 : ℝ≥0∞) ^ interval.upper ≤ (parameters.k₀ : ℝ≥0∞))
    {κ : Cardinal.{v}} (hsat : IsSaturated T κ)
    (hinfinite : Cardinal.aleph0 ≤ κ)
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    {Names : BallRadius → Type v} (parameter : ∀ r, Names r → ClosedBall (p.Space μ) r)
    {n : ℕ} {Γ : Context (nakanoSignature parameters) n}
    (tuple : (T).Assignment Γ)
    (hsmall : (WitnessIndexing.parameterHullCardinal (M := Target) parameter) ^ Cardinal.aleph0 < κ) :
    let b : (Σ r, Names r) → p.Space μ := fun i => (parameter i.1 i.2).1
    ∃ fresh : (T).Assignment Γ,
      realizedCompleteTypeProfile T (parameterFreeInterpretation T) fresh =
        realizedCompleteTypeProfile T (parameterFreeInterpretation T) tuple ∧
      ∀ i, (fresh i).1 ∈ latticeDisjointComplement (latticeDisjointComplement (latticeDisjointComplement
        (ClosedBanachSublattice.generated (range b) : Set (p.Space μ)))) := by
  let param := tupleAndParameters (M := Target) parameter tuple
  let H := WitnessIndexing.parameterHull param
  letI : ∀ r, CompleteSpace ((T).Carrier r) := fun r => by
    change CompleteSpace (ClosedBall (p.Space μ) r)
    exact (isClosed_le continuous_norm continuous_const).completeSpace_coe
  letI : ∀ r, CompleteSpace (H.Carrier r) := WitnessIndexing.parameterHullCompleteSpace param
  let j := WitnessIndexing.parameterHullElementaryEmbedding param
  have hH := (j.models_iff (Axioms2.theory parameters interval)).mpr hT
  let u : H.toPrestructure.Assignment Γ :=
    fun i => WitnessIndexing.parameterHullPoint param (Γ i) (.inr ⟨i, rfl⟩)
  have hu : j.toEmbedding.mapAssignment u = tuple := by
    funext i
    rfl
  have hparam : (WitnessIndexing.parameterHullCardinal param) ^ Cardinal.aleph0 < κ :=
    (Cardinal.power_le_power_right (parameterHullCardinal_tupleAndParameters_le
      (M := Target) parameter tuple)).trans_lt hsmall
  obtain ⟨fresh, hfresh, hdis⟩ := exists_fresh_disjoint_tuple_in_saturatedModel_of_completeModel
    hp H hH hbound j hsat hinfinite
    ((parameterHull_liftedSourceNames_card_le param).trans_lt hparam) hqe u
  have hprofile := parameterFreeProfile_mapAssignment j u
  rw [hu] at hprofile
  refine ⟨fresh, hfresh.trans hprofile.symm, ?_⟩
  intro i
  rw [latticeDisjointComplement_triple, latticeDisjointComplement_generated]
  rintro _ ⟨⟨r, name⟩, rfl⟩
  exact hdis i r (WitnessIndexing.parameterHullPoint param r (.inl name))

end

end ConditionalKernelsNondividing
