import ConditionalKernelsNondividing.SaturatedFiniteTupleLimits
import NakanoLattices.ParameterBands.SmallElementaryReturn

/-! Return over the second copy while transporting the first copy of a point. -/

namespace ContinuousLogic

open ConditionalKernelsNondividing

noncomputable section

set_option autoImplicit false

universe v

variable {L : Signature.{0, 0, 0}}
  {Base Extension Monster : Structure.{0, 0, 0, v} L}
  [Countable L.SortType] [Countable L.FunctionSymbol] [Countable L.PredicateSymbol]
  [∀ r, CompleteSpace (Extension.Carrier r)] [∀ r, CompleteSpace (Monster.Carrier r)]

/-- Returning over the right copy preserves the pair distance and the
formulas involving the returned point and a base point in the same ball,
while the first point retains its type over the
parameters on which the copies agree. -/
theorem exists_realization_with_copyData_of_agreeing_elementaryEmbeddings
    (inclusion : ElementaryEmbedding Base.toPrestructure Monster.toPrestructure)
    (left right : ElementaryEmbedding Base.toPrestructure Extension.toPrestructure)
    {κ : Cardinal.{v}} (hsat : IsSaturated Monster.toPrestructure κ)
    (hκ : Cardinal.aleph0 < κ) {DenseNames : L.SortType → Type v}
    (dense : ∀ r, DenseNames r → Base.Carrier r) (hdense : ∀ r, DenseRange (dense r))
    (hsmall : Cardinal.mk (Σ r, DenseNames r) < κ)
    {Names : L.SortType → Type v} (parameter : ∀ r, Names r → Base.Carrier r)
    (hagree : ∀ r name, left r (parameter r name) = right r (parameter r name))
    {r : L.SortType} (x : Base.Carrier r) :
    ∃ y : Monster.Carrier r, dist y (inclusion r x) = dist (left r x) (right r x) ∧
      ParameterizedTuplesHaveSameType Monster.toPrestructure Monster.toPrestructure
        (fun s name => inclusion s (parameter s name)) (fun s name => inclusion s (parameter s name))
        (Monster.toPrestructure.singletonAssignment r (inclusion r x))
        (Monster.toPrestructure.singletonAssignment r y) ∧
      ∀ (w : Base.Carrier r) (φ : Formula L (fun _ : Fin 2 => r)),
        φ.realize Monster.toPrestructure ![y, inclusion r w] =
          φ.realize Extension.toPrestructure ![left r x, right r w] := by
  let names := fixedTupleNames.{0, 0, 0, v} (Context.singleton r)
  let prescribed : ∀ s, names s → Extension.Carrier s :=
    fixedTupleParameter (Extension.toPrestructure.singletonAssignment r (left r x))
  have hnames : Cardinal.mk (Σ s, names s) < κ := by
    rw [show Cardinal.mk (Σ s, names s) = 1 from mk_fixedTupleNames (Context.singleton r)]
    exact (Cardinal.natCast_lt_aleph0 (n := 1)).trans hκ
  obtain ⟨H, intoExtension, factor, back, _, _, hfactor, hback, hprescribed⟩ :=
    exists_small_elementaryHull_return_over_embedding inclusion right hsat hκ
      dense hdense hsmall prescribed hnames
  obtain ⟨z, hz⟩ := hprescribed r ⟨.ofIndex 0⟩
  change intoExtension r z = left r x at hz
  let y := back r z
  have hdist : dist y (inclusion r x) = dist (left r x) (right r x) := by
    rw [← hback r x]
    change dist (back r z) (back r (factor r x)) = _
    rw [(back.toEmbedding.isometry r).dist_eq, ← (intoExtension.toEmbedding.isometry r).dist_eq,
      hz, hfactor]
  refine ⟨y, hdist, ?_, ?_⟩
  · let paramsH : ∀ s, Names s → H.Carrier s := fun s name => factor s (parameter s name)
    have hext : (fun s name => intoExtension s (paramsH s name)) =
        (fun s name => left s (parameter s name)) := by
      funext s name
      exact (hfactor s (parameter s name)).trans (hagree s name).symm
    have hret : (fun s name => back s (paramsH s name)) =
        (fun s name => inclusion s (parameter s name)) := by
      funext s name
      exact hback s (parameter s name)
    intro condition
    have hleft := condition.satisfiedBy_iff_elementaryEmbedding left parameter
      (Base.toPrestructure.singletonAssignment r x)
    have hinc := condition.satisfiedBy_iff_elementaryEmbedding inclusion parameter
      (Base.toPrestructure.singletonAssignment r x)
    have hinto := condition.satisfiedBy_iff_elementaryEmbedding intoExtension paramsH
      (H.toPrestructure.singletonAssignment r z)
    change _ ↔ condition.SatisfiedBy Extension.toPrestructure
      (fun s name => intoExtension s (paramsH s name))
      (Extension.toPrestructure.singletonAssignment r (intoExtension r z)) at hinto
    rw [hext, hz] at hinto
    have hreturn := condition.satisfiedBy_iff_elementaryEmbedding back paramsH
      (H.toPrestructure.singletonAssignment r z)
    change _ ↔ condition.SatisfiedBy Monster.toPrestructure
      (fun s name => back s (paramsH s name)) (Monster.toPrestructure.singletonAssignment r y) at hreturn
    rw [hret] at hreturn
    exact hinc.symm.trans (hleft.trans (hinto.symm.trans hreturn))
  · intro w φ
    let assignment : H.toPrestructure.Assignment (fun _ : Fin 2 => r) := ![z, factor r w]
    have hbackPair : (fun i => back r (assignment i)) = ![y, inclusion r w] := by
      funext i
      fin_cases i
      · rfl
      · exact hback r w
    have hintoPair : (fun i => intoExtension r (assignment i)) = ![left r x, right r w] := by
      funext i
      fin_cases i
      · exact hz
      · exact hfactor r w
    have hh := (back.map_formula φ assignment).symm.trans (intoExtension.map_formula φ assignment)
    change φ.realize Monster.toPrestructure (fun i => back r (assignment i)) =
      φ.realize Extension.toPrestructure (fun i => intoExtension r (assignment i)) at hh
    rwa [hbackPair, hintoPair] at hh

/-- Two elementary copies that agree on the named parameters and separate one
point yield distinct realizations of its type over those parameters in the monster. -/
theorem exists_distinct_realization_of_agreeing_elementaryEmbeddings
    (inclusion : ElementaryEmbedding Base.toPrestructure Monster.toPrestructure)
    (left right : ElementaryEmbedding Base.toPrestructure Extension.toPrestructure)
    {κ : Cardinal.{v}} (hsat : IsSaturated Monster.toPrestructure κ)
    (hκ : Cardinal.aleph0 < κ) {DenseNames : L.SortType → Type v}
    (dense : ∀ r, DenseNames r → Base.Carrier r) (hdense : ∀ r, DenseRange (dense r))
    (hsmall : Cardinal.mk (Σ r, DenseNames r) < κ)
    {Names : L.SortType → Type v} (parameter : ∀ r, Names r → Base.Carrier r)
    (hagree : ∀ r name, left r (parameter r name) = right r (parameter r name))
    {r : L.SortType} (x : Base.Carrier r) (hneq : left r x ≠ right r x) :
    ∃ y : Monster.Carrier r, y ≠ inclusion r x ∧
      ParameterizedTuplesHaveSameType Monster.toPrestructure Monster.toPrestructure
        (fun s name => inclusion s (parameter s name)) (fun s name => inclusion s (parameter s name))
        (Monster.toPrestructure.singletonAssignment r (inclusion r x))
        (Monster.toPrestructure.singletonAssignment r y) := by
  obtain ⟨y, hd, htype, _⟩ := exists_realization_with_copyData_of_agreeing_elementaryEmbeddings
    inclusion left right hsat hκ dense hdense hsmall parameter hagree x
  refine ⟨y, ?_, htype⟩
  intro he
  apply hneq (Extension.eq_of_nndist_eq_zero ?_)
  apply NNReal.coe_eq_zero.mp
  rw [← dist_nndist]
  simpa [he] using hd.symm

end
end ContinuousLogic
