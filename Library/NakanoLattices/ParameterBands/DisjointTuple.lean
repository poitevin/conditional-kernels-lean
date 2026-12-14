import NakanoLattices.ParameterBands.DisjointSumModel
import NakanoLattices.ParameterBands.SmallElementaryReturn
import NakanoLattices.Reconstruction.OriginalBooleanPresentation
import ConditionalKernelsNondividing.NamedLatticeDisjointness
import ConditionalKernelsNondividing.NakanoCountableSignature
import ConditionalKernelsNondividing.SaturatedFiniteTupleLimits

/-! Returning a disjoint tuple to the monster in the original many-ball language. -/

namespace NakanoLattices.BooleanNakanoSpace

open Axioms2 ConditionalKernelsNondividing ContinuousLogic GurarijBanachLattice MeasureTheory Set
  Nakano.ContinuousLogic Nakano.ContinuousLogic.NakanoTheory
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

universe v

variable {L : LanguageParameters}

private def pairAssignment {P : Prestructure.{0, 0, 0, v} (nakanoSignature L)}
    {r s : BallRadius} (x : P.Carrier r) (y : P.Carrier s) :
    P.Assignment (disjointnessContext r s) :=
  Fin.cons x (fun _ => y)

variable {C : Type v} [BooleanAlgebra C]
  {cSup : (ℕ → C) → C} {hcSup : ∀ f, IsLUB (range f) (cSup f)}
  {μ : BooleanSigmaMeasureData C cSup} {p : BooleanNakanoExponent cSup hcSup}
  (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)

private theorem disjointnessFormula_eq_zero_iff {r s : BallRadius}
    (x : ClosedBall (BooleanNakanoSpace μ p) r) (y : ClosedBall (BooleanNakanoSpace μ p) s) :
    (latticeDisjointnessFormula L r s).realize
      (originalBallStructure (m := μ) L hp).toPrestructure (pairAssignment x y) = 0 ↔
      LatticeDisjoint x.1 y.1 := by
  have hden : ((((r + s) + (r + s) : BallRadius) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast ((r + s) + (r + s)).pos.ne'
  rw [← Subtype.coe_inj]
  change ‖|x.1| ⊓ |y.1|‖ / ((((r + s) + (r + s) : BallRadius) : ℕ) : ℝ) = 0 ↔ _
  rw [div_eq_zero_iff, or_iff_left hden, norm_eq_zero]
  rfl

private theorem exists_elementaryDisjointSum
    {K : CompactNakanoRange} {P₀ P₁ : Structure.{0, 0, 0, v} (nakanoSignature L)}
    [∀ r, CompleteSpace (P₀.Carrier r)] [∀ r, CompleteSpace (P₁.Carrier r)]
    (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    (h₀ : (atomlessCompactRangeTheory L K).Models P₀.toPrestructure)
    (h₁ : (atomlessCompactRangeTheory L K).Models P₁.toPrestructure) :
    ∃ (N : Structure.{0, 0, 0, v} (nakanoSignature L))
      (left : ElementaryEmbedding P₀.toPrestructure N.toPrestructure)
      (right : ElementaryEmbedding P₁.toPrestructure N.toPrestructure),
      (∀ r, CompleteSpace (N.Carrier r)) ∧
      ∀ r s (x : P₀.Carrier r) (y : P₁.Carrier s),
        (latticeDisjointnessFormula L r s).realize N.toPrestructure
          (pairAssignment (left r x) (right s y)) = 0 := by
  obtain ⟨C₀, inst₀, μ₀, p₀, hp₀, _, hfull₀, hrange₀, hsemi₀, hsplit₀, ⟨iso₀⟩⟩ :=
    exists_originalBooleanPresentation h₀ hK
  obtain ⟨C₁, inst₁, μ₁, p₁, hp₁, _, hfull₁, hrange₁, hsemi₁, hsplit₁, ⟨iso₁⟩⟩ :=
    exists_originalBooleanPresentation h₁ hK
  let C : Bool → Type v
    | false => C₀
    | true => C₁
  letI inst (i : Bool) : CompleteBooleanAlgebra (C i) := by
    cases i
    · exact inst₀
    · exact inst₁
  let μ (i : Bool) : BooleanSigmaMeasureData (C i) (fun f : ℕ → C i => ⨆ n, f n) := by
    cases i
    · exact μ₀
    · exact μ₁
  let p (i : Bool) : BooleanNakanoExponent (fun f : ℕ → C i => ⨆ n, f n)
      (fun _ => isLUB_iSup) := by
    cases i
    · exact p₀
    · exact p₁
  let β (i : Bool) := booleanScalarEvaluation (fun f : ℕ → C i => ⨆ n, f n)
    (fun _ => isLUB_iSup) (p i).scalar
  have hfull (i : Bool) : (β i).value K.values K.compact.measurableSet = ⊤ := by
    cases i
    · exact hfull₀
    · exact hfull₁
  have hrange (i : Bool) : K.values ⊆ sigmaBooleanEssentialRange (β i) K.values := by
    cases i
    · exact hrange₀
    · exact hrange₁
  have hsemi (i : Bool) (b : C i) (hb : b ≠ ⊥) :
      ∃ c, c ≤ b ∧ c ≠ ⊥ ∧ (μ i).mass c < ∞ := by
    cases i
    · exact hsemi₀ b hb
    · exact hsemi₁ b hb
  have hsplit (i : Bool) (b : C i) (hb : b ≠ ⊥) : ∃ c, ⊥ < c ∧ c < b := by
    cases i
    · exact hsplit₀ b hb
    · exact hsplit₁ b hb
  let q := disjointSumExponent p K.enclosingInterval.one_le_lower K.enclosingInterval.lower_le_upper
    (disjointSumExponent_enclosingInterval_full p K hfull)
  let N := originalBallStructure (m := booleanProductMeasure μ) (p := q) L hK
  let e₀ := ElementaryEmbedding.ofIsomorphism iso₀
  let e₁ := ElementaryEmbedding.ofIsomorphism iso₁
  let l := disjointSumBallEmbedding μ p L K hK hfull false hp₀
  let r := disjointSumBallEmbedding μ p L K hK hfull true hp₁
  have hl : l.IsElementary := disjointSumBallEmbedding_isElementary μ p L K hK hfull false hp₀
    ((e₀.models_iff _).mp h₀) hrange hsemi hsplit
  have hr : r.IsElementary := disjointSumBallEmbedding_isElementary μ p L K hK hfull true hp₁
    ((e₁.models_iff _).mp h₁) hrange hsemi hsplit
  refine ⟨N, (show ElementaryEmbedding _ _ from ⟨l, hl⟩).comp e₀,
    (show ElementaryEmbedding _ _ from ⟨r, hr⟩).comp e₁, ?_, ?_⟩
  · intro t
    change CompleteSpace (ClosedBall (BooleanNakanoSpace (booleanProductMeasure μ) q) t)
    exact (isClosed_le continuous_norm continuous_const).completeSpace_coe
  · intro a b x y
    change (latticeDisjointnessFormula L a b).realize N.toPrestructure
      (pairAssignment (l a (iso₀ a x)) (r b (iso₁ b y))) = 0
    exact (disjointnessFormula_eq_zero_iff (μ := booleanProductMeasure μ) (p := q) hK _ _).mpr
      (disjointSumBallEmbedding_disjoint μ p L K hK hfull false hp₀ (j := true)
        hp₁ (by decide) a b (iso₀ a x) (iso₁ b y))

/-- A finite tuple in the saturated monster has a copy of its joint empty-set
type disjoint from all vectors in a small elementary submodel. -/
theorem exists_disjointTuple_over_small_elementaryModel
    {K : CompactNakanoRange} {Base : Structure.{0, 0, 0, v} (nakanoSignature L)}
    [∀ r, CompleteSpace (Base.Carrier r)]
    (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    (hM : (atomlessCompactRangeTheory L K).Models (originalBallStructure (m := μ) L hp).toPrestructure)
    (inclusion : ElementaryEmbedding Base.toPrestructure
      (originalBallStructure (m := μ) L hp).toPrestructure)
    {κ : Cardinal.{v}} (hsat : IsSaturated (originalBallStructure (m := μ) L hp).toPrestructure κ)
    (hκ : Cardinal.aleph0 < κ) {BaseNames : BallRadius → Type v}
    (base : ∀ r, BaseNames r → Base.Carrier r) (hbaseDense : ∀ r, DenseRange (base r))
    (hbase : Cardinal.mk (Σ r, BaseNames r) < κ)
    {n : ℕ} {Γ : Context (nakanoSignature L) n}
    (h : (originalBallStructure (m := μ) L hp).toPrestructure.Assignment Γ) :
    ∃ h' : (originalBallStructure (m := μ) L hp).toPrestructure.Assignment Γ,
      (∀ φ : Formula (nakanoSignature L) Γ,
        φ.realize (originalBallStructure (m := μ) L hp).toPrestructure h' =
          φ.realize (originalBallStructure (m := μ) L hp).toPrestructure h) ∧
      ∀ i r (x : Base.Carrier r), LatticeDisjoint (h' i).1 (inclusion r x).1 := by
  classical
  let M := originalBallStructure (m := μ) L hp
  letI (t : BallRadius) : CompleteSpace (M.Carrier t) := by
    change CompleteSpace (ClosedBall (BooleanNakanoSpace μ p) t)
    exact (isClosed_le continuous_norm continuous_const).completeSpace_coe
  let names := fixedTupleNames.{0, 0, 0, v} Γ
  let parameter : ∀ r, names r → M.Carrier r := fixedTupleParameter h
  let Copy := WitnessIndexing.parameterHull parameter
  let intoM := WitnessIndexing.parameterHullElementaryEmbedding parameter
  letI (t : BallRadius) : CompleteSpace (Copy.Carrier t) :=
    WitnessIndexing.parameterHullCompleteSpace parameter t
  let copyTuple : Copy.toPrestructure.Assignment Γ :=
    fun i => WitnessIndexing.parameterHullPoint parameter (Γ i) ⟨.ofIndex i⟩
  have htuple : intoM.toEmbedding.mapAssignment copyTuple = h := rfl
  obtain ⟨N, left, right, hcomplete, hdisjoint⟩ := exists_elementaryDisjointSum hK
    ((inclusion.models_iff _).mpr hM) ((intoM.models_iff _).mpr hM)
  letI : ∀ t, CompleteSpace (N.Carrier t) := hcomplete
  let prescribed : ∀ r, names r → N.Carrier r :=
    fun r a => right r (WitnessIndexing.parameterHullPoint parameter r a)
  have hnames : Cardinal.mk (Σ r, names r) < κ := by
    rw [show Cardinal.mk (Σ r, names r) = n from mk_fixedTupleNames Γ]
    exact (Cardinal.natCast_lt_aleph0 (n := n)).trans hκ
  obtain ⟨Hull, intoN, factor, back, _, _, hfactor, hback, hcontains⟩ :=
    exists_small_elementaryHull_return_over_embedding inclusion left hsat hκ
      base hbaseDense hbase prescribed hnames
  let returnTuple : Hull.toPrestructure.Assignment Γ := fun i =>
    Classical.choose (hcontains (Γ i) ⟨.ofIndex i⟩)
  have hreturn (i : Fin n) : intoN (Γ i) (returnTuple i) = right (Γ i) (copyTuple i) :=
    Classical.choose_spec (hcontains (Γ i) ⟨.ofIndex i⟩)
  let h' := back.toEmbedding.mapAssignment returnTuple
  have hreturnAll : intoN.toEmbedding.mapAssignment returnTuple =
      right.toEmbedding.mapAssignment copyTuple := funext hreturn
  refine ⟨h', ?_, ?_⟩
  · intro φ
    calc
      φ.realize M.toPrestructure h' = φ.realize Hull.toPrestructure returnTuple :=
        (back.map_formula φ returnTuple).symm
      _ = φ.realize N.toPrestructure (right.toEmbedding.mapAssignment copyTuple) := by
        rw [intoN.map_formula, hreturnAll]
      _ = φ.realize Copy.toPrestructure copyTuple := (right.map_formula φ copyTuple).symm
      _ = φ.realize M.toPrestructure h := by rw [intoM.map_formula, htuple]
  · intro i r x
    have hpair : (latticeDisjointnessFormula L r (Γ i)).realize Hull.toPrestructure
        (pairAssignment (factor r x) (returnTuple i)) = 0 := by
      rw [intoN.map_formula]
      have heq : intoN.toEmbedding.mapAssignment (pairAssignment (factor r x) (returnTuple i)) =
          pairAssignment (left r x) (right (Γ i) (copyTuple i)) := by
        funext j
        exact Fin.cases (hfactor r x) (fun _ => hreturn i) j
      rw [heq]
      exact hdisjoint r (Γ i) x (copyTuple i)
    have hp' : back.toEmbedding.mapAssignment
        (pairAssignment (factor r x) (returnTuple i)) =
          pairAssignment (inclusion r x) (h' i) := by
      funext j
      exact Fin.cases (hback r x) (fun _ => rfl) j
    rw [back.map_formula, hp'] at hpair
    exact ((disjointnessFormula_eq_zero_iff hp _ _).mp hpair).symm

end
end NakanoLattices.BooleanNakanoSpace
