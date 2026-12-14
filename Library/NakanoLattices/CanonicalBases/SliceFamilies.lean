import NakanoLattices.CanonicalBases.SliceCriterion
import NakanoLattices.CanonicalBases.SliceNaturality
import ConditionalKernelsNondividing.NakanoCountableSignature

/-! The countable families of slices that serve as real canonical bases. -/

namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing ContinuousLogic GurarijBanachLattice MeasureTheory
  Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

universe u

variable {C : Type u} [CompleteBooleanAlgebra C]
  {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}
  {L : LanguageParameters} (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)
  {n : ℕ} {Γ : Context (nakanoSignature L) n}

local notation "X" => BooleanNakanoSpace μ p
local notation "M" => originalBallStructure (m := μ) L hp
local notation "P" => (M).toPrestructure
local notation "Aut" => Isomorphism P P
local notation "Family" => (∀ r, Set (ClosedBall X r))
local notation "Names[" A "]" => LiftedSubsetNames M A
local notation "Θ" => cutModular (m := μ) (p := p)
local notation "bound" => cutModular_toReal_le_modularBound (m := μ) L hp
local notation "diffBound" => abs_cutModular_toReal_sub_le_on_ball (m := μ) L hp
local notation "dcl[" A "]" => realDefinableClosure («Θ» := Θ) (hbound := bound) (hdiff := diffBound) A
local notation "J[" g "]" =>
  latticeIsometryOfModularBallEmbedding Θ Θ bound bound diffBound diffBound (g : Aut).toEmbedding
local notation "Levels" => {t : ℚ // 0 < (t : ℝ) ∧ (t : ℝ) < 1}
local notation "slice[" A "," f "," t "]" =>
  conditionalSlice (realBallParameters A) f (t.1 : ℝ) t.2.1 t.2.2
local notation "TermIndex" => ((Σ r : BallRadius, Term (nakanoSignature L) Γ r) × Levels)

/-- Name a real parameter in every ball containing it. -/
def ballParametersOfVectors (V : Set X) : ∀ r, Set (ClosedBall X r) :=
  fun _ => {x | x.1 ∈ V}

@[simp] theorem realBallParameters_ballParametersOfVectors (V : Set X) :
    realBallParameters (ballParametersOfVectors V) = V := by
  ext x
  constructor
  · rintro ⟨⟨r, y⟩, rfl⟩
    exact y.2
  · intro hx
    obtain ⟨r, hr⟩ := exists_ballRadius_ge ‖x‖
    exact ⟨⟨r, ⟨⟨x, hr⟩, hx⟩⟩, rfl⟩

theorem countable_liftedNames_ballParametersOfVectors (V : Set X) (hV : V.Countable) :
    Countable (Σ r, Names[ballParametersOfVectors V] r) := by
  letI := hV.to_subtype
  let code (x : Σ r, Names[ballParametersOfVectors V] r) : BallRadius × V :=
    ⟨x.1, ⟨x.2.down.1.1, x.2.down.2⟩⟩
  apply Function.Injective.countable (f := code)
  rintro ⟨r, x⟩ ⟨s, y⟩ hxy
  have hrs : r = s := congrArg Prod.fst hxy
  subst s
  apply congrArg (Sigma.mk r)
  apply ULift.ext
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun a : BallRadius × V => a.2.1) hxy

/-- One entry of the full term family, with its term and rational level retained. -/
def fullTermSlice (A : Family) (v : (P).Assignment Γ) (i : TermIndex) : X :=
  slice[A,(i.1.2.realize P v).1,i.2]

/-- One entry of the rational linear family. -/
def rationalLinearSlice (A : Family) (v : (P).Assignment Γ) (i : (Fin n → ℚ) × Levels) : X :=
  slice[A,rationalLinearVector i.1 (fun j => (v j).1),i.2]

def fullTermSliceParameters (A : Family) (v : (P).Assignment Γ) : Family :=
  ballParametersOfVectors (range (fullTermSlice hp A v))

def rationalLinearSliceParameters (A : Family) (v : (P).Assignment Γ) : Family :=
  ballParametersOfVectors (range (rationalLinearSlice hp A v))

def identitySliceParameters (A : Family) (f : X) : Family :=
  ballParametersOfVectors (range (fun t : Levels => slice[A,f,t]))

theorem countable_fullTermSliceNames (A : Family) (v : (P).Assignment Γ) :
    Countable (Σ r, Names[fullTermSliceParameters hp A v] r) :=
  countable_liftedNames_ballParametersOfVectors hp _ (countable_range _)

theorem countable_rationalLinearSliceNames (A : Family) (v : (P).Assignment Γ) :
    Countable (Σ r, Names[rationalLinearSliceParameters hp A v] r) :=
  countable_liftedNames_ballParametersOfVectors hp _ (countable_range _)

theorem countable_identitySliceNames (A : Family) (f : X) :
    Countable (Σ r, Names[identitySliceParameters A f] r) :=
  countable_liftedNames_ballParametersOfVectors hp _ (countable_range _)

theorem rationalLinearSliceParameters_subset_fullTerm (A : Family) (v : (P).Assignment Γ) :
    ∀ r, rationalLinearSliceParameters hp A v r ⊆ fullTermSliceParameters hp A v r := by
  rintro r x ⟨⟨q, t⟩, h⟩
  obtain ⟨s, τ, hτ⟩ := exists_term_realize_eq_rationalLinearVector hp q v
  exact ⟨(⟨s, τ⟩, t), (congrArg (fun y => slice[A,y,t]) hτ).trans h⟩

theorem identitySliceParameters_subset_rationalLinear (A : Family)
    {Δ : Context (nakanoSignature L) 1} (v : (P).Assignment Δ) :
    ∀ r, identitySliceParameters A (v 0).1 r ⊆ rationalLinearSliceParameters hp A v r := by
  rintro r x ⟨t, ht⟩
  refine ⟨(Pi.single 0 1, t), ?_⟩
  unfold rationalLinearSlice
  rwa [rationalLinearVector_single]

variable {K : CompactNakanoRange} (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
  (hM : (atomlessCompactRangeTheory L K).Models (originalBallStructure (m := μ) L hp).toPrestructure)
  (hfull : (booleanScalarEvaluation (fun f : ℕ → C => ⨆ j, f j) (fun _ => isLUB_iSup)
    p.scalar).value K.values K.compact.measurableSet = ⊤)
  {κ : Cardinal.{u}} (hsat : IsSaturated (originalBallStructure (m := μ) L hp).toPrestructure κ)
  (hκ : Cardinal.aleph0 < κ) (hhom : IsStronglyHomogeneous (originalBallStructure (m := μ) L hp) κ)
  {A : ∀ r, Set (ClosedBall (BooleanNakanoSpace μ p) r)}
  (hA : Cardinal.mk (Σ r, LiftedSubsetNames (originalBallStructure (m := μ) L hp) A r) < κ)

include hK hM hfull hsat hκ hhom hA

omit hK hM hfull in
theorem mem_ball_definableClosure_of_mem_realDefinableClosure
    {r : BallRadius} (x : ClosedBall (BooleanNakanoSpace μ p) r) (hx : x.1 ∈ dcl[A]) :
    x ∈ definableClosure M A r := by
  rw [realDefinableClosure_eq_fixedRealSublattice hsat hhom hκ.le A hA] at hx
  exact (ball_mem_definableClosure_iff_mem_fixedRealSublattice hsat hhom hκ.le A hA x).mpr hx

theorem fullTermSliceParameters_subset_definableClosure (v : (P).Assignment Γ) :
    ∀ r, fullTermSliceParameters hp A v r ⊆ definableClosure M A r := by
  rintro r x ⟨i, hi⟩
  apply mem_ball_definableClosure_of_mem_realDefinableClosure hp hsat hκ hhom hA x
  rw [← hi]
  exact conditionalSlice_mem_realDefinableClosure hp A hK hM hfull hsat hhom hκ hA
    (i.1.2.realize P v).1 (i.2.1 : ℝ) i.2.2.1 i.2.2.2

theorem rationalLinearSliceParameters_subset_definableClosure (v : (P).Assignment Γ) :
    ∀ r, rationalLinearSliceParameters hp A v r ⊆ definableClosure M A r :=
  fun r => (rationalLinearSliceParameters_subset_fullTerm hp A v r).trans
    (fullTermSliceParameters_subset_definableClosure hp hK hM hfull hsat hκ hhom hA v r)

set_option maxHeartbeats 850000 in
/-- Automorphisms carry each indexed term slice to the same term and level
on the image tuple over the image base. -/
theorem fullTermSlice_map_automorphism (g : Aut) (v : (P).Assignment Γ) (i : TermIndex) :
    J[g] (fullTermSlice hp A v i) =
      fullTermSlice hp (fun r => g r '' A r) (g.toEmbedding.mapAssignment v) i := by
  have hterm : J[g] (i.1.2.realize P v).1 = (i.1.2.realize P (g.toEmbedding.mapAssignment v)).1 :=
    (latticeIsometryOfModularBallEmbedding_apply_ball Θ Θ bound bound diffBound diffBound
      g.toEmbedding i.1.1 (i.1.2.realize P v)).trans
      (congrArg Subtype.val (g.toEmbedding.realize_term i.1.2 v))
  unfold fullTermSlice
  rw [conditionalSlice_map_automorphism hp A hK hM hfull hsat hhom hκ hA g,
    hterm]

set_option maxHeartbeats 850000 in
/-- Rational linear slices have the corresponding transport at each index. -/
theorem rationalLinearSlice_map_automorphism (g : Aut) (v : (P).Assignment Γ) (i : (Fin n → ℚ) × Levels) :
    J[g] (rationalLinearSlice hp A v i) =
      rationalLinearSlice hp (fun r => g r '' A r) (g.toEmbedding.mapAssignment v) i := by
  let f (j : Fin n) := (v j).1
  let w (j : Fin n) := (g.toEmbedding.mapAssignment v j).1
  have hw (j : Fin n) : J[g] (f j) = w j :=
    latticeIsometryOfModularBallEmbedding_apply_ball Θ Θ bound bound diffBound diffBound
      g.toEmbedding (Γ j) (v j)
  have hlinear : J[g] (rationalLinearVector i.1 f) = rationalLinearVector i.1 w := by
    change (J[g]).toLinearIsometry (∑ j, (i.1 j : ℝ) • f j) = ∑ j, (i.1 j : ℝ) • w j
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul]
    change (i.1 j : ℝ) • J[g] (f j) = _
    rw [hw]
  unfold rationalLinearSlice
  rw [conditionalSlice_map_automorphism hp A hK hM hfull hsat hhom hκ hA g, hlinear]

set_option maxHeartbeats 1000000 in
/-- Equal tuple types give equal slice values, index by index in both families. -/
theorem sliceFamilies_eq_of_sameType (v w : (P).Assignment Γ)
    (htype : ParameterizedTuplesHaveSameType P P (liftedSubsetParameter M A)
      (liftedSubsetParameter M A) v w) :
    fullTermSlice hp A v = fullTermSlice hp A w ∧
    rationalLinearSlice hp A v = rationalLinearSlice hp A w := by
  obtain ⟨g, hg, hv⟩ := (parameterizedSameType_iff_exists_automorphism hhom hκ.le A hA v w).mp htype
  have hmap : g.toEmbedding.mapAssignment v = w := funext hv
  have himage : (fun r => g r '' A r) = A := by
    funext r
    ext x
    exact ⟨by rintro ⟨y, hy, rfl⟩; rwa [hg r y hy], fun hx => ⟨x, hx, hg r x hx⟩⟩
  have hfix (f : X) (t : Levels) : J[g] (slice[A,f,t]) = slice[A,f,t] :=
    conditionalSlice_fixed_of_fixes hp A hK hM hfull hsat hhom hκ hA
      g hg f (t.1 : ℝ) t.2.1 t.2.2
  constructor
  · funext i
    exact (hfix (i.1.2.realize P v).1 i.2).symm.trans
      ((fullTermSlice_map_automorphism hp hK hM hfull hsat hκ hhom hA g v i).trans
        (congrArg₂ (fun B z => fullTermSlice hp B z i) himage hmap))
  · funext i
    exact (hfix (rationalLinearVector i.1 (fun j => (v j).1)) i.2).symm.trans
      ((rationalLinearSlice_map_automorphism hp hK hM hfull hsat hκ hhom hA g v i).trans
        (congrArg₂ (fun B z => rationalLinearSlice hp B z i) himage hmap))

set_option maxHeartbeats 1100000 in
/-- The rational slice names already give a nondividing base for the tuple
over the definable closure of the original parameters. -/
theorem realizedType_doesNotDivide_over_rationalLinearSliceParameters
    (hD : Cardinal.mk (Σ r, Names[definableClosure M A] r) < κ) (v : (P).Assignment Γ) :
    CompleteTypeSpace.DoesNotDivideOverInExtensions
      (liftedSubsetParameter M (rationalLinearSliceParameters hp A v))
      (CompleteTypeSpace.realizedType P (liftedSubsetParameter M (definableClosure M A)) v) := by
  let T := rationalLinearSliceParameters hp A v
  have hT : Cardinal.mk (Σ r, Names[T] r) < κ :=
    (Cardinal.mk_le_aleph0_iff.mpr (countable_rationalLinearSliceNames hp A v)).trans_lt hκ
  apply realizedType_doesNotDivide_of_definable_rationalLinearSlices
    hp hK hM hfull hsat hκ hhom (rationalLinearSliceParameters_subset_definableClosure hp hK hM hfull
      hsat hκ hhom hA v) hT hD v
  intro q t
  have he := conditionalSlice_realDefinableClosure hp A hK hM hfull hsat hhom hκ hA
    (rationalLinearVector q (fun i => (v i).1)) (t.1 : ℝ) t.2.1 t.2.2
  change slice[definableClosure M A,rationalLinearVector q (fun i => (v i).1),t] = _ at he
  change slice[definableClosure M A,rationalLinearVector q (fun i => (v i).1),t] ∈ dcl[T]
  rw [he]
  let f := rationalLinearSlice hp A v (q, t)
  obtain ⟨r, hr⟩ := exists_ballRadius_ge ‖f‖
  let x : ClosedBall X r := ⟨f, hr⟩
  have hx : x ∈ T r := ⟨(q, t), rfl⟩
  exact ⟨⟨r, ⟨x, subset_definableClosure M T r hx⟩⟩, rfl⟩

set_option maxHeartbeats 1100000 in
/-- The equality of the two definable closures in Theorem 10.7.
The slice criterion is applied over the linear family inside the closed base. -/
theorem definableClosure_fullTermSliceParameters_eq_rationalLinear
    (hD : Cardinal.mk (Σ r, Names[definableClosure M A] r) < κ) (v : (P).Assignment Γ) :
    definableClosure M (fullTermSliceParameters hp A v) =
      definableClosure M (rationalLinearSliceParameters hp A v) := by
  let T := rationalLinearSliceParameters hp A v
  let D := definableClosure M A
  have hT : Cardinal.mk (Σ r, Names[T] r) < κ :=
    (Cardinal.mk_le_aleph0_iff.mpr (countable_rationalLinearSliceNames hp A v)).trans_lt hκ
  have hTD : ∀ r, T r ⊆ D r :=
    rationalLinearSliceParameters_subset_definableClosure hp hK hM hfull hsat hκ hhom hA v
  have hnd := realizedType_doesNotDivide_over_rationalLinearSliceParameters hp hK hM hfull hsat hκ hhom hA hD v
  funext r
  apply le_antisymm
  · apply definableClosure_mono_of_subset_definableClosure M
    rintro s x ⟨i, hi⟩
    obtain ⟨⟨k, τ⟩, t⟩ := i
    have hterm := latticeTermSlices_eq_of_realizedType_doesNotDivide hp hK hM hfull hsat hκ hhom
      hTD hT hD v hnd τ (t.1 : ℝ) t.2.1 t.2.2
    have he := conditionalSlice_realDefinableClosure hp A hK hM hfull hsat hhom hκ hA
      (τ.realize P v).1 (t.1 : ℝ) t.2.1 t.2.2
    have hx : slice[T,(τ.realize P v).1,t] = x.1 := hterm.symm.trans (he.trans hi)
    apply mem_ball_definableClosure_of_mem_realDefinableClosure hp hsat hκ hhom hT x
    rw [← hx]
    exact conditionalSlice_mem_realDefinableClosure hp T hK hM hfull hsat hhom hκ hT
      (τ.realize P v).1 (t.1 : ℝ) t.2.1 t.2.2
  · exact definableClosure_mono M (rationalLinearSliceParameters_subset_fullTerm hp A v) r

theorem realDefinableClosure_fullTermSliceParameters_eq_rationalLinear
    (hD : Cardinal.mk (Σ r, Names[definableClosure M A] r) < κ) (v : (P).Assignment Γ) :
    dcl[fullTermSliceParameters hp A v] = dcl[rationalLinearSliceParameters hp A v] :=
  congrArg realBallParameters
    (definableClosure_fullTermSliceParameters_eq_rationalLinear hp hK hM hfull hsat hκ hhom hA hD v)

set_option maxHeartbeats 1300000 in
/-- In one variable the identity family already generates the linear family. -/
theorem definableClosure_rationalLinearSliceParameters_eq_identity
    (hD : Cardinal.mk (Σ r, Names[definableClosure M A] r) < κ)
    {Δ : Context (nakanoSignature L) 1} (v : (P).Assignment Δ) :
    definableClosure M (rationalLinearSliceParameters hp A v) =
      definableClosure M (identitySliceParameters A (v 0).1) := by
  let T := identitySliceParameters A (v 0).1
  let D := definableClosure M A
  have hT : Cardinal.mk (Σ r, Names[T] r) < κ :=
    (Cardinal.mk_le_aleph0_iff.mpr (countable_identitySliceNames hp A (v 0).1)).trans_lt hκ
  have hsub := identitySliceParameters_subset_rationalLinear hp A v
  have hTD (r : BallRadius) : T r ⊆ D r := (hsub r).trans
    (rationalLinearSliceParameters_subset_definableClosure hp hK hM hfull hsat hκ hhom hA v r)
  have hnd : CompleteTypeSpace.DoesNotDivideOverInExtensions (liftedSubsetParameter M T)
      (CompleteTypeSpace.realizedType P (liftedSubsetParameter M D) v) := by
    apply realizedType_doesNotDivide_of_definable_identitySlices hp hK hM hfull hsat hκ hhom hTD hT hD v
    intro t
    have he := conditionalSlice_realDefinableClosure hp A hK hM hfull hsat hhom hκ hA
      (v 0).1 (t.1 : ℝ) t.2.1 t.2.2
    change slice[D,(v 0).1,t] = _ at he
    rw [he]
    obtain ⟨r, hr⟩ := exists_ballRadius_ge ‖slice[A,(v 0).1,t]‖
    let x : ClosedBall X r := ⟨slice[A,(v 0).1,t], hr⟩
    have hx : x ∈ T r := ⟨t, rfl⟩
    exact ⟨⟨r, ⟨x, subset_definableClosure M T r hx⟩⟩, rfl⟩
  funext r
  apply le_antisymm
  · apply definableClosure_mono_of_subset_definableClosure M
    rintro s x ⟨⟨q, t⟩, hx⟩
    let f := rationalLinearVector q (fun j => (v j).1)
    have hterm := rationalLinearSlices_eq_of_realizedType_doesNotDivide hp hK hM hfull hsat hκ hhom
      hTD hT hD v hnd q (t.1 : ℝ) t.2.1 t.2.2
    have he := conditionalSlice_realDefinableClosure hp A hK hM hfull hsat hhom hκ hA f (t.1 : ℝ) t.2.1 t.2.2
    have hx' : slice[T,f,t] = x.1 := hterm.symm.trans (he.trans hx)
    apply mem_ball_definableClosure_of_mem_realDefinableClosure hp hsat hκ hhom hT x
    rw [← hx']
    exact conditionalSlice_mem_realDefinableClosure hp T hK hM hfull hsat hhom hκ hT f (t.1 : ℝ) t.2.1 t.2.2
  · exact definableClosure_mono M hsub r

end
end NakanoLattices.BooleanNakanoSpace
