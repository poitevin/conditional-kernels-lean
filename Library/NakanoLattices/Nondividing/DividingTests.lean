import NakanoLattices.Nondividing.GlobalBandLaw
import ConditionalKernelsNondividing.ArbitraryNondividing
import ConditionalKernelsNondividing.FiniteNondividingTests

/-! Closed-condition dividing and its comparison with complete-type tests. -/

set_option autoImplicit false

namespace ContinuousLogic

universe u v w x

variable {L : Signature.{u, v, w}} {U : Structure.{u, v, w, x} L}
  {Base Names : L.SortType → Type (max u v w x)} {n : ℕ} {Γ : Context L n}

/-- A closed value condition does not divide if every indiscernible sequence
in the monster admits a simultaneous realization in an elementary extension. -/
def ParameterizedFormula.ValueDoesNotDivideOverInModel
    (base : ∀ r, Base r → U.Carrier r) (parameter : ∀ r, Names r → U.Carrier r)
    (φ : ParameterizedFormula L Names Γ) (value : TruthValue) : Prop :=
  ∀ (copies : ℕ → ∀ r, Names r → U.Carrier r), copies 0 = parameter →
    IsIndiscernibleOver base copies →
    ∃ (W : Prestructure.{u, v, w, max u v w x} L)
      (f : ElementaryEmbedding U.toPrestructure W) (a : W.Assignment Γ),
      ∀ i, φ.value W (fun r b => f r (copies i r b)) a = value

/-- A dividing witness is an indiscernible sequence of parameter copies
whose closed conditions have no common realization. -/
theorem ParameterizedFormula.not_valueDoesNotDivideOverInModel_iff
    (base : ∀ r, Base r → U.Carrier r) (parameter : ∀ r, Names r → U.Carrier r)
    (φ : ParameterizedFormula L Names Γ) (value : TruthValue) :
    ¬ φ.ValueDoesNotDivideOverInModel base parameter value ↔
    ∃ (copies : ℕ → ∀ r, Names r → U.Carrier r), copies 0 = parameter ∧
      IsIndiscernibleOver base copies ∧
      ¬ ∃ (W : Prestructure.{u, v, w, max u v w x} L)
        (f : ElementaryEmbedding U.toPrestructure W) (a : W.Assignment Γ),
        ∀ i, φ.value W (fun r b => f r (copies i r b)) a = value := by
  classical
  simp only [ValueDoesNotDivideOverInModel, not_forall, exists_prop]

namespace CompleteTypeSpace

/-- The closed-condition definition of nondividing. Each conjunction is
tested on its own finite parameter family, using sequences in the monster. -/
def PassesAmbientFiniteClosedConjunctionTests
    (base : ∀ r, Base r → U.Carrier r) {parameter : ∀ r, Names r → U.Carrier r}
    (p : CompleteTypeSpace U.toPrestructure parameter Γ) : Prop :=
  ∀ (Family : L.SortType → Type (max u v w x)) (inc : ∀ r, Family r → Names r),
    Finite (Σ r, Family r) → ∀ (k : ℕ) (conditions : Fin k → ParameterizedFormulaCondition L Family Γ),
    p.1 ((ParameterizedFormula.finiteConjunction conditions).reindexParameters inc) = trueValue →
    (ParameterizedFormula.finiteConjunction conditions).ValueDoesNotDivideOverInModel base
      (fun r a => parameter r (inc r a)) trueValue

/-- Lemma 9.6. Testing finite closed conjunctions is equivalent to requiring
that all copies of the complete type along each indiscernible sequence of
the full parameter enumeration have a common realization. -/
theorem passesAmbientFiniteClosedConjunctionTests_iff_doesNotDivideOver
    {κ : Cardinal.{max u v w x}}
    (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
    (hκ : Cardinal.aleph0 < κ)
    (hbase : Cardinal.mk (Σ r, Base r) < κ) (hnames : Cardinal.mk (Σ r, Names r) < κ)
    (base : ∀ r, Base r → U.Carrier r) {parameter : ∀ r, Names r → U.Carrier r}
    (p : CompleteTypeSpace U.toPrestructure parameter Γ) :
    PassesAmbientFiniteClosedConjunctionTests base p ↔ DoesNotDivideOver base p := by
  classical
  constructor
  · intro htests
    apply (doesNotDivideOver_iff_finiteFormulaTests base p).mpr
    intro copies hfirst hind F
    let enumeration := Fintype.equivFin (↥F)
    let formulas (j : Fin (Fintype.card (↥F))) := (enumeration.symm j).1
    let θ := ParameterizedFormula.finiteValueTest formulas (fun j => p.1 (formulas j))
    obtain ⟨Family, inc, ψ, hfinite, hψ⟩ := θ.exists_finite_parameterization
    let smaller (i : ℕ) (r : L.SortType) (b : Family r) := copies i r (inc r b)
    have hzero : smaller 0 = fun r b => parameter r (inc r b) :=
      funext fun r => funext fun b => congrFun (congrFun hfirst r) (inc r b)
    let restricted := parameterRestriction inc U.toPrestructure parameter p
    let test (_ : Fin 1) := ψ
    let conditions (j : Fin 1) := ((test j).distanceFrom (restricted.1 (test j))).exact
    have hentail : p.1 ((ParameterizedFormula.finiteConjunction conditions).reindexParameters inc) =
        trueValue := finiteValueTest_self_eq_trueValue restricted test
    obtain ⟨W, f, a, ha⟩ := htests Family inc hfinite 1 conditions hentail smaller hzero
      (hind.reindex_names inc)
    have hconj (i : ℕ) : θ.value W (fun r b => f r (copies i r b)) a = trueValue := by
      rw [← hψ, ParameterizedFormula.value_reindexParameters]
      refine ((ParameterizedFormula.finiteValueTest_value_eq_trueValue_iff test
        (fun j => restricted.1 (test j)) W _ a).mp (ha i) 0).trans ?_
      exact (congrArg p.1 hψ).trans (finiteValueTest_self_eq_trueValue p formulas)
    refine ⟨W, f, a, fun i φ hφ => ?_⟩
    have hvalues := (ParameterizedFormula.finiteValueTest_value_eq_trueValue_iff formulas
      (fun j => p.1 (formulas j)) W (fun r b => f r (copies i r b)) a).mp (hconj i)
    simpa only [formulas, Equiv.symm_apply_apply] using hvalues (enumeration ⟨φ, hφ⟩)
  · intro hp Family inc hfinite k conditions hentail copies hfirst hind
    letI : Finite (Σ r, Family r) := hfinite
    have hrestricted := hp.parameterRestriction hsat hhom hκ hbase
      (Cardinal.mk_lt_aleph0.trans hκ) hnames inc
    obtain ⟨W, f, a, ha⟩ := hrestricted copies hfirst hind
    exact ⟨W, f, a, fun i =>
      (congrFun (ha i) (ParameterizedFormula.finiteConjunction conditions)).trans hentail⟩

/-- In a monster the closed-condition definition also agrees with the
test that allows the indiscernible sequence itself in an elementary extension. -/
theorem passesAmbientFiniteClosedConjunctionTests_iff_inExtensions
    {κ : Cardinal.{max u v w x}}
    (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
    (hκ : Cardinal.aleph0 < κ)
    (hbase : Cardinal.mk (Σ r, Base r) < κ) (hnames : Cardinal.mk (Σ r, Names r) < κ)
    (base : ∀ r, Base r → U.Carrier r) {parameter : ∀ r, Names r → U.Carrier r}
    (p : CompleteTypeSpace U.toPrestructure parameter Γ) :
    PassesAmbientFiniteClosedConjunctionTests base p ↔ DoesNotDivideOverInExtensions base p :=
  (passesAmbientFiniteClosedConjunctionTests_iff_doesNotDivideOver hsat hhom hκ hbase hnames base p).trans
    (doesNotDivideOver_iff_inExtensions hsat hκ.le
      (indiscernibleTestNames_small hκ hbase hnames) base p)

/-- Lemma 9.7 in the closed-condition formulation. An invariant global type
realizes all the copies of its restriction in a single elementary extension. -/
theorem IsInvariantOver.restriction_passesAmbientFiniteClosedConjunctionTests
    {κ : Cardinal.{max u v w x}}
    (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
    (hκ : Cardinal.aleph0 < κ)
    (hbase : Cardinal.mk (Σ r, Base r) < κ) (hnames : Cardinal.mk (Σ r, Names r) < κ)
    {base : ∀ r, Base r → U.Carrier r} (parameter : ∀ r, Names r → U.Carrier r)
    {q : CompleteTypeSpace U.toPrestructure (fun _ a => a) Γ} (hq : IsInvariantOver base q) :
    PassesAmbientFiniteClosedConjunctionTests base
      (parameterRestriction parameter U.toPrestructure (fun _ a => a) q) :=
  (passesAmbientFiniteClosedConjunctionTests_iff_doesNotDivideOver hsat hhom hκ hbase hnames base _).mpr
    (hq.restriction_doesNotDivideOver hhom hκ.le hbase hnames parameter)

end CompleteTypeSpace

/-- The closed-condition definition for a named family of objects agrees
with the complete-type test on its whole enumeration. -/
theorem familyDoesNotDivideOverInExtensions_iff_finiteClosedConjunctionTests
    {Left : L.SortType → Type (max u v w x)} {κ : Cardinal.{max u v w x}}
    (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
    (hκ : Cardinal.aleph0 < κ)
    (hbase : Cardinal.mk (Σ r, Base r) < κ) (hnames : Cardinal.mk (Σ r, Names r) < κ)
    (base : ∀ r, Base r → U.Carrier r) (parameter : ∀ r, Names r → U.Carrier r)
    (objects : ∀ r, Left r → U.Carrier r) :
    FamilyDoesNotDivideOverInExtensions base parameter objects ↔
      ∀ {m : ℕ} {Δ : Context L m} (selected : Assignment Left Δ),
        CompleteTypeSpace.PassesAmbientFiniteClosedConjunctionTests base
          (CompleteTypeSpace.realizedType U.toPrestructure parameter
            (fun i => objects (Δ i) (selected i))) := by
  rw [familyDoesNotDivideOverInExtensions_iff_finiteSelection]
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    (CompleteTypeSpace.passesAmbientFiniteClosedConjunctionTests_iff_inExtensions
      hsat hhom hκ hbase hnames base _).symm

end ContinuousLogic

namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing ContinuousLogic GurarijBanachLattice MeasureTheory Nakano.ContinuousLogic
open scoped ENNReal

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
local notation "Names[" A "]" => LiftedSubsetNames M A
local notation "param[" A "]" => liftedSubsetParameter M A
local notation "s[" A "]" => parameterSupport (realBallParameters A)
local notation "σ" => fun x : X => booleanScalarSupport (fun f : ℕ → C => ⨆ n, f n)
  (fun _ => isLUB_iSup) x.scalar
local notation "eval" => booleanScalarEvaluation (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)

/-- The band-and-law extension over the larger base does not divide over
the smaller base. This is the existence direction used in Theorem 9.11. -/
theorem IsBandLawExtension.doesNotDivideOverInExtensions
    {K : CompactNakanoRange} (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    (hM : (atomlessCompactRangeTheory L K).Models P)
    (hfull : (eval p.scalar).value K.values K.compact.measurableSet = ⊤)
    {κ : Cardinal.{u}} (hsat : IsSaturated P κ) (hκ : Cardinal.aleph0 < κ)
    (hhom : IsStronglyHomogeneous M κ) {A B : ∀ r, Set (ClosedBall X r)}
    (hA : Cardinal.mk (Σ r, Names[A] r) < κ) (hB : Cardinal.mk (Σ r, Names[B] r) < κ)
    (hAB : ∀ r, A r ⊆ B r) {a : X} (ha : 0 ≤ a)
    (haA : a ∈ ClosedBanachSublattice.generated (realBallParameters A))
    {v w : (P).Assignment Γ} (hcover : ∀ i, σ (projectBall (s[A]) (v i)).1 ≤ σ a)
    (hw : IsBandLawExtension hp A B a v w) :
    CompleteTypeSpace.DoesNotDivideOverInExtensions (param[A])
      (CompleteTypeSpace.realizedType P (param[B]) w) := by
  obtain ⟨q, hq⟩ := exists_globalBandLawType hp hK hM hsat hκ hhom A hA a ha haA v hcover
  rw [← hq B hAB hB w hw]
  have hinvariant := hq.isInvariantOver hp hK hM hfull hsat hκ hhom A hA a ha haA v hcover
  exact (CompleteTypeSpace.doesNotDivideOver_iff_inExtensions hsat hκ.le
    (CompleteTypeSpace.indiscernibleTestNames_small hκ hA hB) (param[A]) _).mp
    (hinvariant.restriction_doesNotDivideOver hhom hκ.le hA hB (param[B]))

end NakanoLattices.BooleanNakanoSpace
