import Axioms2.Characterization
import ConditionalKernelsNondividing.DefinableSupport
import ConditionalKernelsNondividing.StandardNakanoMorphism
import ContinuousLogic.Elementary.StrongHomogeneity
import ContinuousLogic.Types.DefinableRepresentation

/-! Disjoint elementary copies over a fixed concrete Nakano model. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter GurarijBanachLattice MeasureTheory Nakano.Analysis Nakano.ContinuousLogic Set
open scoped ENNReal

universe v

variable {Ω Y : Type v} [MeasurableSpace Ω] [MeasurableSpace Y]
  {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}
  {parameters : LanguageParameters} {interval : WeightedDefect.ExponentInterval}
  (hp : parameters.Compatible p) (hq : parameters.Compatible q)

local notation "Base" => standardNakanoStructure parameters p μ hp
local notation "Doubled" => standardNakanoStructure parameters (doubledExponent p) (doubledMeasure μ) hp
local notation "Target" => standardNakanoStructure parameters q ν hq

private theorem exists_disjoint_elementaryCopy_of_models
    (inclusion : ElementaryEmbedding (Structure.toPrestructure Base) (Structure.toPrestructure Target))
    {κ : Cardinal.{v}} (hsat : IsSaturated (Structure.toPrestructure Target) κ)
    (hsmall : Cardinal.mk (Σ r, ElementaryEmbedding.LiftedSourceNames.{0, 0, 0, v, v}
      (Structure.toPrestructure Doubled) r) < κ)
    (hM : Theory.Models (Axioms2.theory parameters interval) (Structure.toPrestructure Base))
    (hN : Theory.Models (Axioms2.theory parameters interval) (Structure.toPrestructure Doubled))
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval)) :
    ∃ (returnMap : ElementaryEmbedding (Structure.toPrestructure Doubled) (Structure.toPrestructure Target))
      (fresh : ElementaryEmbedding (Structure.toPrestructure Base) (Structure.toPrestructure Target)),
      (∀ r x, returnMap r (splitNakanoEmbedding hp univ MeasurableSet.univ r x) = inclusion r x) ∧
      ∀ r s (x : ClosedBall (p.Space μ) r) (y : ClosedBall (p.Space μ) s),
        LatticeDisjoint (inclusion r x).1 (fresh s y).1 := by
  let eL := splitNakanoEmbedding (μ := μ) hp univ MeasurableSet.univ
  let eR := splitNakanoEmbedding (μ := μ) hp ∅ MeasurableSet.empty
  let base : ElementaryEmbedding (Structure.toPrestructure Base) (Structure.toPrestructure Doubled) :=
    ⟨eL, hqe.isElementary hM hN eL⟩
  let other : ElementaryEmbedding (Structure.toPrestructure Base) (Structure.toPrestructure Doubled) :=
    ⟨eR, hqe.isElementary hM hN eR⟩
  have hsame : ParameterInterpretationsHaveSameType
      (Structure.toPrestructure Doubled) (Structure.toPrestructure Target)
      (fun r (x : ClosedBall (p.Space μ) r) => base r x) (fun r x => inclusion r x) := by
    intro k Δ φ x
    exact (base.map_formula φ x).symm.trans (inclusion.map_formula φ x)
  obtain ⟨returnMap, hagree⟩ := CarrierSubsetPartialMap.exists_elementaryEmbedding_of_parameterSameType
    hsat hsmall (fun r (x : ClosedBall (p.Space μ) r) => base r x) (fun r x => inclusion r x) hsame
  let J := latticeIsometryOfStandardNakanoEmbedding (p := doubledExponent p) (q := q)
    (μ := doubledMeasure μ) (ν := ν) returnMap.toEmbedding
  have hJ (r : BallRadius) (x : ClosedBall ((doubledExponent p).Space (doubledMeasure μ)) r) :
      J x.1 = (returnMap r x).1 :=
    latticeIsometryOfStandardNakanoEmbedding_apply_ball (p := doubledExponent p) (q := q)
      (μ := doubledMeasure μ) (ν := ν) returnMap.toEmbedding r x
  refine ⟨returnMap, returnMap.comp other, hagree, ?_⟩
  intro r s x y
  have hdis : LatticeDisjoint (base r x).1 (other s y).1 :=
    splitNakanoIsometry_univ_disjoint_empty x.1 y.1
  rw [← hagree r x]
  change LatticeDisjoint (returnMap r (base r x)).1 (returnMap s (other s y)).1
  rw [← hJ, ← hJ]
  unfold LatticeDisjoint at hdis ⊢
  rw [← J.map_latticeAbs, ← J.map_latticeAbs, ← J.map_inf, hdis, J.map_zero]

/-- Smallness of the original carrier gives smallness of the doubled
carrier for any infinite saturation cardinal. A doubled name is coded by
its radius and by its two fiber values, all as original names. -/
theorem doubledLiftedSourceNames_small
    {κ : Cardinal.{v}} (hinfinite : Cardinal.aleph0 ≤ κ)
    (hsmall : Cardinal.mk (Σ r, ElementaryEmbedding.LiftedSourceNames.{0, 0, 0, v, v}
      (Structure.toPrestructure Base) r) < κ) :
    Cardinal.mk (Σ r, ElementaryEmbedding.LiftedSourceNames.{0, 0, 0, v, v}
      (Structure.toPrestructure Doubled) r) < κ := by
  let B := (Σ r, ElementaryEmbedding.LiftedSourceNames.{0, 0, 0, v, v}
    (Structure.toPrestructure Base) r)
  let C := (Σ r, ElementaryEmbedding.LiftedSourceNames.{0, 0, 0, v, v}
    (Structure.toPrestructure Doubled) r)
  let name (x : p.Space μ) : B :=
    ⟨Classical.choose (exists_ballRadius_ge ‖x‖),
      ULift.up ⟨x, Classical.choose_spec (exists_ballRadius_ge ‖x‖)⟩⟩
  have hname : Function.Injective name := by
    intro x y hxy
    exact congrArg (fun t : B => t.2.down.1) hxy
  let coordinate (f : (doubledExponent p).Space (doubledMeasure μ)) (i : Bool) : p.Space μ :=
    ⟨Axioms2.SigmaMeasure.fiber (fun _ : Bool => μ) i f.1,
      Axioms2.SigmaMeasure.fiber_memFinite (fun _ : Bool => μ)
        (p := doubledExponent p) (q := fun _ => p) (fun _ _ => rfl) f i⟩
  let code (t : C) : B × B × B :=
    (⟨t.1, ULift.up (⟨0, by simp⟩ : ClosedBall (p.Space μ) t.1)⟩,
      name (coordinate t.2.down.1 false), name (coordinate t.2.down.1 true))
  have hcode : Function.Injective code := by
    rintro ⟨r, x⟩ ⟨s, y⟩ hxy
    have hrs : r = s := congrArg (fun t : B × B × B => t.1.1) hxy
    subst s
    have hvalues : x.down.1 = y.down.1 := by
      apply Subtype.ext
      apply Axioms2.SigmaMeasure.eq_of_fiber_eq (fun _ : Bool => μ)
      intro i
      cases i
      · exact congrArg Subtype.val (hname (congrArg (fun t : B × B × B => t.2.1) hxy))
      · exact congrArg Subtype.val (hname (congrArg (fun t : B × B × B => t.2.2) hxy))
    have hball : x.down = y.down := Subtype.ext hvalues
    exact congrArg (Sigma.mk r) (ULift.ext x y hball)
  have hprod : Cardinal.mk (B × B × B) < κ := by
    simp only [Cardinal.mk_prod, Cardinal.lift_id]
    exact Cardinal.mul_lt_of_lt hinfinite hsmall (Cardinal.mul_lt_of_lt hinfinite hsmall hsmall)
  exact (Cardinal.mk_le_of_injective hcode).trans_lt hprod

/-- An atomless strictly localizable concrete base has a fresh elementary
copy disjoint from the included model in a sufficiently saturated target. -/
theorem exists_disjoint_elementaryCopy_in_saturatedModel_of_strictLocalization
    (D : Axioms2.StrictLocalization μ)
    (inclusion : ElementaryEmbedding (Structure.toPrestructure Base) (Structure.toPrestructure Target))
    {κ : Cardinal.{v}} (hsat : IsSaturated (Structure.toPrestructure Target) κ)
    (hinfinite : Cardinal.aleph0 ≤ κ)
    (hsmall : Cardinal.mk (Σ r, ElementaryEmbedding.LiftedSourceNames.{0, 0, 0, v, v}
      (Structure.toPrestructure Base) r) < κ)
    (hμ : IsAtomlessMeasure μ) (hinterval : interval.Contains p)
    (hessential : p.HasEssentialRange μ (Icc interval.lower interval.upper))
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval)) :
    ∃ (returnMap : ElementaryEmbedding (Structure.toPrestructure Doubled) (Structure.toPrestructure Target))
      (fresh : ElementaryEmbedding (Structure.toPrestructure Base) (Structure.toPrestructure Target)),
      (∀ r x, returnMap r (splitNakanoEmbedding hp univ MeasurableSet.univ r x) = inclusion r x) ∧
      ∀ r s (x : ClosedBall (p.Space μ) r) (y : ClosedBall (p.Space μ) s),
        LatticeDisjoint (inclusion r x).1 (fresh s y).1 :=
  exists_disjoint_elementaryCopy_of_models hp hq inclusion hsat
    (doubledLiftedSourceNames_small hp hinfinite hsmall)
    (Axioms2.strictlyLocalizable_standard_models parameters p μ hp D interval hμ hinterval hessential)
    (doubled_standard_models_of_strictLocalization hp D hμ hinterval hessential) hqe

/-- An elementary embedding transports the joint empty-set profile of an assignment. -/
theorem parameterFreeProfile_mapAssignment
    {M N : Prestructure.{0, 0, 0, v} (nakanoSignature parameters)} (e : ElementaryEmbedding M N)
    {n : ℕ} {Γ : Context (nakanoSignature parameters) n}
    (u : M.Assignment Γ) :
    realizedCompleteTypeProfile N (parameterFreeInterpretation N) (e.toEmbedding.mapAssignment u) =
      realizedCompleteTypeProfile M (parameterFreeInterpretation M) u := by
  have he := congrArg Subtype.val (CompleteTypeSpace.typeOfElementaryExtension_mapAssignment
    (parameter := parameterFreeInterpretation M) e u)
  have hnames : (fun r b => e r (parameterFreeInterpretation M r b)) = parameterFreeInterpretation N := by
    funext r b
    exact PEmpty.elim b
  change realizedCompleteTypeProfile N (fun r b => e r (parameterFreeInterpretation M r b))
    (e.toEmbedding.mapAssignment u) = _ at he
  rw [hnames] at he
  exact he

private theorem exists_fresh_disjoint_tuple_of_elementaryCopy
    (inclusion fresh : ElementaryEmbedding (Structure.toPrestructure Base) (Structure.toPrestructure Target))
    (hdis : ∀ r s (x : ClosedBall (p.Space μ) r) (y : ClosedBall (p.Space μ) s),
      LatticeDisjoint (inclusion r x).1 (fresh s y).1)
    {n : ℕ} {Γ : Context (nakanoSignature parameters) n}
    (u : (Structure.toPrestructure Base).Assignment Γ) :
    ∃ w : (Structure.toPrestructure Target).Assignment Γ,
      realizedCompleteTypeProfile (Structure.toPrestructure Target)
          (parameterFreeInterpretation (Structure.toPrestructure Target)) w =
        realizedCompleteTypeProfile (Structure.toPrestructure Base)
          (parameterFreeInterpretation (Structure.toPrestructure Base)) u ∧
      ∀ i r (x : ClosedBall (p.Space μ) r), LatticeDisjoint (w i).1 (inclusion r x).1 :=
  ⟨fresh.toEmbedding.mapAssignment u, parameterFreeProfile_mapAssignment fresh u,
    fun i r x => (hdis r (Γ i) x (u i)).symm⟩

/-- A joint empty-set type from the original strictly localizable model
has a realization disjoint from that entire model in the saturated target. -/
theorem exists_fresh_disjoint_tuple_in_saturatedModel_of_strictLocalization
    (D : Axioms2.StrictLocalization μ)
    (inclusion : ElementaryEmbedding (Structure.toPrestructure Base) (Structure.toPrestructure Target))
    {κ : Cardinal.{v}} (hsat : IsSaturated (Structure.toPrestructure Target) κ)
    (hinfinite : Cardinal.aleph0 ≤ κ)
    (hsmall : Cardinal.mk (Σ r, ElementaryEmbedding.LiftedSourceNames.{0, 0, 0, v, v}
      (Structure.toPrestructure Base) r) < κ)
    (hμ : IsAtomlessMeasure μ) (hinterval : interval.Contains p)
    (hessential : p.HasEssentialRange μ (Icc interval.lower interval.upper))
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    {n : ℕ} {Γ : Context (nakanoSignature parameters) n}
    (u : (Structure.toPrestructure Base).Assignment Γ) :
    ∃ w : (Structure.toPrestructure Target).Assignment Γ,
      realizedCompleteTypeProfile (Structure.toPrestructure Target)
          (parameterFreeInterpretation (Structure.toPrestructure Target)) w =
        realizedCompleteTypeProfile (Structure.toPrestructure Base)
          (parameterFreeInterpretation (Structure.toPrestructure Base)) u ∧
      ∀ i r (x : ClosedBall (p.Space μ) r), LatticeDisjoint (w i).1 (inclusion r x).1 := by
  obtain ⟨_, fresh, _, hdis⟩ := exists_disjoint_elementaryCopy_in_saturatedModel_of_strictLocalization
    hp hq D inclusion hsat hinfinite hsmall hμ hinterval hessential hqe
  exact exists_fresh_disjoint_tuple_of_elementaryCopy hp hq inclusion fresh hdis u

/-- A finite concrete base model has a fresh elementary copy in a
saturated concrete target. The return map extends the original inclusion. -/
theorem exists_disjoint_elementaryCopy_in_saturatedModel [IsFiniteMeasure μ]
    (inclusion : ElementaryEmbedding (Structure.toPrestructure Base) (Structure.toPrestructure Target))
    {κ : Cardinal.{v}} (hsat : IsSaturated (Structure.toPrestructure Target) κ)
    (hsmall : Cardinal.mk (Σ r, ElementaryEmbedding.LiftedSourceNames.{0, 0, 0, v, v}
      (Structure.toPrestructure Doubled) r) < κ)
    (hμ : IsAtomlessMeasure μ) (hinterval : interval.Contains p)
    (hessential : p.HasEssentialRange μ (Icc interval.lower interval.upper))
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval)) :
    ∃ (returnMap : ElementaryEmbedding (Structure.toPrestructure Doubled) (Structure.toPrestructure Target))
      (fresh : ElementaryEmbedding (Structure.toPrestructure Base) (Structure.toPrestructure Target)),
      (∀ r x, returnMap r (splitNakanoEmbedding hp univ MeasurableSet.univ r x) = inclusion r x) ∧
      ∀ r s (x : ClosedBall (p.Space μ) r) (y : ClosedBall (p.Space μ) s),
        LatticeDisjoint (inclusion r x).1 (fresh s y).1 :=
  exists_disjoint_elementaryCopy_of_models hp hq inclusion hsat hsmall
    (Axioms2.finite_standard_models parameters interval p μ hμ hp hinterval hessential)
    (doubled_standard_models hp hμ hinterval hessential) hqe


/-- A joint empty-set type has a copy disjoint from the source model when
the original and doubled presentations both model the scheduled theory. -/
theorem exists_fresh_disjoint_tuple_in_saturatedModel_of_models
    (inclusion : ElementaryEmbedding (Structure.toPrestructure Base) (Structure.toPrestructure Target))
    {κ : Cardinal.{v}} (hsat : IsSaturated (Structure.toPrestructure Target) κ)
    (hsmall : Cardinal.mk (Σ r, ElementaryEmbedding.LiftedSourceNames.{0, 0, 0, v, v}
      (Structure.toPrestructure Doubled) r) < κ)
    (hM : Theory.Models (Axioms2.theory parameters interval) (Structure.toPrestructure Base))
    (hN : Theory.Models (Axioms2.theory parameters interval) (Structure.toPrestructure Doubled))
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    {n : ℕ} {Γ : Context (nakanoSignature parameters) n}
    (u : (Structure.toPrestructure Base).Assignment Γ) :
    ∃ w : (Structure.toPrestructure Target).Assignment Γ,
      realizedCompleteTypeProfile (Structure.toPrestructure Target)
          (parameterFreeInterpretation (Structure.toPrestructure Target)) w =
        realizedCompleteTypeProfile (Structure.toPrestructure Base)
          (parameterFreeInterpretation (Structure.toPrestructure Base)) u ∧
      ∀ i r (x : ClosedBall (p.Space μ) r), LatticeDisjoint (w i).1 (inclusion r x).1 := by
  obtain ⟨_, fresh, _, hdis⟩ := exists_disjoint_elementaryCopy_of_models hp hq inclusion
    hsat hsmall hM hN hqe
  exact exists_fresh_disjoint_tuple_of_elementaryCopy hp hq inclusion fresh hdis u

/-- The fresh summand preserves the joint empty-set type of a whole tuple
and makes every coordinate disjoint from the fixed finite base model. -/
theorem exists_fresh_disjoint_tuple_in_saturatedModel [IsFiniteMeasure μ]
    (inclusion : ElementaryEmbedding (Structure.toPrestructure Base) (Structure.toPrestructure Target))
    {κ : Cardinal.{v}} (hsat : IsSaturated (Structure.toPrestructure Target) κ)
    (hsmall : Cardinal.mk (Σ r, ElementaryEmbedding.LiftedSourceNames.{0, 0, 0, v, v}
      (Structure.toPrestructure Doubled) r) < κ)
    (hμ : IsAtomlessMeasure μ) (hinterval : interval.Contains p)
    (hessential : p.HasEssentialRange μ (Icc interval.lower interval.upper))
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    {n : ℕ} {Γ : Context (nakanoSignature parameters) n}
    (u : (Structure.toPrestructure Base).Assignment Γ) :
    ∃ w : (Structure.toPrestructure Target).Assignment Γ,
      realizedCompleteTypeProfile (Structure.toPrestructure Target)
          (parameterFreeInterpretation (Structure.toPrestructure Target)) w =
        realizedCompleteTypeProfile (Structure.toPrestructure Base)
          (parameterFreeInterpretation (Structure.toPrestructure Base)) u ∧
      ∀ i r (x : ClosedBall (p.Space μ) r), LatticeDisjoint (w i).1 (inclusion r x).1 :=
  exists_fresh_disjoint_tuple_in_saturatedModel_of_models hp hq inclusion hsat hsmall
    (Axioms2.finite_standard_models parameters interval p μ hμ hp hinterval hessential)
    (doubled_standard_models hp hμ hinterval hessential) hqe u

local instance nakanoRealBanachLatticeForFreshCopy : RealBanachLattice (q.Space ν) where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

/-- A vector disjoint from the included model is disjoint from the band
of any parameter set contained in that model. -/
theorem mem_disjointComplement_parameterBand_of_disjoint_model
    (inclusion : ElementaryEmbedding (Structure.toPrestructure Base) (Structure.toPrestructure Target))
    (S : Set (q.Space ν)) (hS : ∀ x ∈ S,
      ∃ (r : BallRadius) (y : ClosedBall (p.Space μ) r), (inclusion r y).1 = x)
    (f : q.Space ν) (hf : ∀ r (x : ClosedBall (p.Space μ) r), LatticeDisjoint f (inclusion r x).1) :
    f ∈ latticeDisjointComplement (latticeDisjointComplement (latticeDisjointComplement
      (ClosedBanachSublattice.generated S : Set (q.Space ν)))) := by
  rw [latticeDisjointComplement_triple]
  let J := latticeIsometryOfStandardNakanoEmbedding (p := p) (q := q) (μ := μ) (ν := ν)
    inclusion.toEmbedding
  let R : ClosedBanachSublattice (q.Space ν) :=
    { toClosedSubmodule :=
        { toSubmodule := J.toLinearIsometry.toLinearMap.range
          isClosed' := J.toLinearIsometry.isometry.isClosedEmbedding.isClosed_range }
      latticeAbs_mem' := by
        rintro _ ⟨y, rfl⟩
        exact ⟨|y|, J.map_latticeAbs y⟩ }
  have hball (r : BallRadius) (x : ClosedBall (p.Space μ) r) : J x.1 = (inclusion r x).1 :=
    latticeIsometryOfStandardNakanoEmbedding_apply_ball (p := p) (q := q) (μ := μ) (ν := ν)
      inclusion.toEmbedding r x
  have hSR : S ⊆ R := by
    intro x hx
    obtain ⟨r, y, hxy⟩ := hS x hx
    exact ⟨y.1, (hball r y).trans hxy⟩
  intro x hx
  obtain ⟨y, rfl⟩ := ClosedBanachSublattice.generated_minimal R hSR hx
  obtain ⟨r, hr⟩ := exists_ballRadius_ge ‖y‖
  let yr : ClosedBall (p.Space μ) r := ⟨y, hr⟩
  have he : J y = (inclusion r yr).1 := hball r yr
  change LatticeDisjoint f (J y)
  rw [he]
  exact hf r yr

/-- A finite tuple from a small strictly localizable base has a joint
empty-set copy in the disjoint complement of the band of any parameters
in the included model. -/
theorem exists_fresh_tuple_off_parameterBand_of_strictLocalization
    (D : Axioms2.StrictLocalization μ)
    (inclusion : ElementaryEmbedding (Structure.toPrestructure Base) (Structure.toPrestructure Target))
    {κ : Cardinal.{v}} (hsat : IsSaturated (Structure.toPrestructure Target) κ)
    (hinfinite : Cardinal.aleph0 ≤ κ)
    (hsmall : Cardinal.mk (Σ r, ElementaryEmbedding.LiftedSourceNames.{0, 0, 0, v, v}
      (Structure.toPrestructure Base) r) < κ)
    (hμ : IsAtomlessMeasure μ) (hinterval : interval.Contains p)
    (hessential : p.HasEssentialRange μ (Icc interval.lower interval.upper))
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (S : Set (q.Space ν)) (hS : ∀ x ∈ S,
      ∃ (r : BallRadius) (y : ClosedBall (p.Space μ) r), (inclusion r y).1 = x)
    {n : ℕ} {Γ : Context (nakanoSignature parameters) n}
    (u : (Structure.toPrestructure Base).Assignment Γ) :
    ∃ w : (Structure.toPrestructure Target).Assignment Γ,
      realizedCompleteTypeProfile (Structure.toPrestructure Target)
          (parameterFreeInterpretation (Structure.toPrestructure Target)) w =
        realizedCompleteTypeProfile (Structure.toPrestructure Base)
          (parameterFreeInterpretation (Structure.toPrestructure Base)) u ∧
      ∀ i, (w i).1 ∈ latticeDisjointComplement (latticeDisjointComplement (latticeDisjointComplement
        (ClosedBanachSublattice.generated S : Set (q.Space ν)))) := by
  obtain ⟨w, hw, hdis⟩ := exists_fresh_disjoint_tuple_in_saturatedModel_of_strictLocalization
    hp hq D inclusion hsat hinfinite hsmall hμ hinterval hessential hqe u
  exact ⟨w, hw, fun i =>
    mem_disjointComplement_parameterBand_of_disjoint_model hp hq inclusion S hS (w i).1 (hdis i)⟩

/-- A small complete elementary submodel can be used directly as the
source of a fresh tuple. Its strictly localizable presentation is
supplied by the characterization theorem of the scheduled axioms. -/
theorem exists_fresh_disjoint_tuple_in_saturatedModel_of_completeModel
    (Source : Structure.{0, 0, 0, v} (nakanoSignature parameters))
    [∀ r, CompleteSpace (Source.Carrier r)]
    (hSource : Theory.Models (Axioms2.theory parameters interval) Source.toPrestructure)
    (hbound : (2 : ℝ≥0∞) ^ interval.upper ≤ (parameters.k₀ : ℝ≥0∞))
    (inclusion : ElementaryEmbedding Source.toPrestructure (Structure.toPrestructure Target))
    {κ : Cardinal.{v}} (hsat : IsSaturated (Structure.toPrestructure Target) κ)
    (hinfinite : Cardinal.aleph0 ≤ κ)
    (hsmall : Cardinal.mk (Σ r, ElementaryEmbedding.LiftedSourceNames.{0, 0, 0, v, v}
      Source.toPrestructure r) < κ)
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    {n : ℕ} {Γ : Context (nakanoSignature parameters) n}
    (u : Source.toPrestructure.Assignment Γ) :
    ∃ w : (Structure.toPrestructure Target).Assignment Γ,
      realizedCompleteTypeProfile (Structure.toPrestructure Target)
          (parameterFreeInterpretation (Structure.toPrestructure Target)) w =
        realizedCompleteTypeProfile Source.toPrestructure (parameterFreeInterpretation Source.toPrestructure) u ∧
      ∀ i r (x : Source.Carrier r), LatticeDisjoint (w i).1 (inclusion r x).1 := by
  obtain ⟨X, m, ρ, p', D, hp', hρ, hi, he, ⟨iso⟩⟩ :=
    (Axioms2.models_iff_hasAtomlessNakanoPresentation hbound Source).mp hSource
  letI : MeasurableSpace X := m
  let B := standardNakanoStructure parameters p' ρ hp'
  let e := ElementaryEmbedding.ofIsomorphism iso
  let j := inclusion.comp (ElementaryEmbedding.ofIsomorphism iso.symm)
  let nameEquiv : (Σ r, ElementaryEmbedding.LiftedSourceNames.{0, 0, 0, v, v} B.toPrestructure r) ≃
      (Σ r, ElementaryEmbedding.LiftedSourceNames.{0, 0, 0, v, v} Source.toPrestructure r) :=
    Equiv.sigmaCongrRight fun r => Equiv.ulift.trans ((iso.toEquiv r).symm.trans Equiv.ulift.symm)
  obtain ⟨w, hw, hdis⟩ := exists_fresh_disjoint_tuple_in_saturatedModel_of_strictLocalization
    hp' hq D j hsat hinfinite ((Cardinal.mk_congr nameEquiv).trans_lt hsmall)
    hρ hi he hqe (e.toEmbedding.mapAssignment u)
  refine ⟨w, hw.trans (parameterFreeProfile_mapAssignment e u), ?_⟩
  intro i r x
  have hx : j r (e r x) = inclusion r x :=
    congrArg (inclusion r) ((iso.toEquiv r).symm_apply_apply x)
  simpa only [hx] using hdis i r (e r x)

end ConditionalKernelsNondividing
