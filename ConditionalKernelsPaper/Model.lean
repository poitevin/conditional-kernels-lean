import ConditionalKernelsNondividing.DenseElementaryReturn
import NakanoLattices.ParameterBands.RelativeProductModel

namespace NakanoLattices.BooleanNakanoSpace

open Axioms2 ConditionalKernelsNondividing ContinuousLogic GurarijBanachLattice MeasureTheory
  Nakano.ContinuousLogic Nakano.ContinuousLogic.NakanoTheory RelativeGridCompletion Set
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

universe u

variable {C : Type u} [CompleteBooleanAlgebra C]

local notation "joins" => fun f : ℕ → _ => ⨆ n, f n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "unary" => booleanScalarEvaluation joins joinLUB
variable {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}
  {L : LanguageParameters} (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)
local notation "interval" => (⟨p.lower, p.upper, p.one_le_lower, p.lower_le_upper⟩ :
  WeightedDefect.ExponentInterval)

/-- Appendix A.3. Verify the model axioms on the original algebra.
The four parts are the core theory, containment of the values, occurrence
of each exponent window, and atomless fragmentation. -/
theorem paper_boolean_model (K : CompactNakanoRange)
    (hinterval : interval = K.enclosingInterval)
    (hfull : (unary p.scalar).value K.values K.compact.measurableSet = ⊤)
    (hrange : K.values ⊆ sigmaBooleanEssentialRange (unary p.scalar) K.values)
    (hsemi : ∀ b : C, b ≠ ⊥ → ∃ c, c ≤ b ∧ c ≠ ⊥ ∧ μ.mass c < ∞)
    (hsplit : ∀ b : C, b ≠ ⊥ → ∃ c, ⊥ < c ∧ c < b) :
    Theory.Models (atomlessCompactRangeTheory L K)
      (originalBallStructure (m := μ) L hp).toPrestructure := by
  have hcore : Theory.Models (reconstructionTheory L interval)
      (originalBallStructure (m := μ) L hp).toPrestructure :=
    models_reconstructionTheory_iff.mpr
      ⟨originalBallStructure_models_orliczCore L hp,
        originalBallStructure_models_logConvexityTheory L hp,
        originalBallStructure_models_partitionTheory L hp⟩
  rw [hinterval] at hcore
  rintro φ (((hφ | hφ) | hφ) | hφ)
  · exact hcore _ hφ
  · exact originalBallStructure_models_compactContainmentTheory (m := μ) L hp hfull
      (CompactContainmentPolynomials.choose K) _ hφ
  · exact originalBallStructure_models_compactWindowTheory (m := μ) L hp K hsemi hrange _ hφ
  · exact originalBallStructure_models_fragmentationTheory (m := μ) L hp hsplit _ hφ

/-- The Lebesgue interval and the weighted product both have separable
ball sorts. Embed either model using countable dense sets in those sorts. -/
theorem separable_model_embedding {B : Type} [CompleteBooleanAlgebra B]
    {m : BooleanSigmaMeasureData B (fun f : ℕ → B => ⨆ n, f n)}
    {q : BooleanNakanoExponent (fun f : ℕ → B => ⨆ n, f n) (fun _ => isLUB_iSup)}
    {K : CompactNakanoRange} (hq : (2 : ℝ≥0∞) ^ q.upper ≤ L.k₀)
    (hsource : (atomlessCompactRangeTheory L K).Models (originalBallStructure (m := m) L hq).toPrestructure)
    (hsep : TopologicalSpace.SeparableSpace (BooleanNakanoSpace m q))
    {N : Structure.{0,0,0,0} (nakanoSignature L)} [∀ r, CompleteSpace (N.Carrier r)]
    {κ : Cardinal.{0}} (hN : (atomlessCompactRangeTheory L K).Models N.toPrestructure)
    (hsat : IsSaturated N.toPrestructure κ) (hκ : Cardinal.aleph0 < κ) :
    Nonempty (ElementaryEmbedding (originalBallStructure (m := m) L hq).toPrestructure N.toPrestructure) := by
  let S := originalBallStructure (m := m) L hq
  letI : SecondCountableTopology (BooleanNakanoSpace m q) := UniformSpace.secondCountable_of_separable _
  letI (r : BallRadius) : TopologicalSpace.SeparableSpace (S.Carrier r) := by
    change TopologicalSpace.SeparableSpace (ClosedBall (BooleanNakanoSpace m q) r)
    infer_instance
  letI (r : BallRadius) : Nonempty (S.Carrier r) := ⟨⟨0, by simp⟩⟩
  let f := InjectivelyNamedPartialMap.empty
    (atomlessCompact_elementarilyEquivalent hsource hN)
  have hnames : Cardinal.mk (Σ r, f.Names r) < κ := by
    change Cardinal.mk (Σ _ : BallRadius, ULift.{0} Empty) < κ
    exact (Cardinal.mk_le_aleph0_iff.mpr inferInstance).trans_lt hκ
  have hsmall : Cardinal.mk (Σ _ : BallRadius, ℕ) < κ :=
    (Cardinal.mk_le_aleph0_iff.mpr inferInstance).trans_lt hκ
  obtain ⟨e,_⟩ := CarrierSubsetPartialMap.exists_elementaryEmbedding_of_small_dense_presentation
    hsat hκ.le f.source f.target f.sameType hnames
    (fun r => TopologicalSpace.denseSeq (S.Carrier r))
    (fun _ => TopologicalSpace.denseRange_denseSeq _) hsmall
  exact ⟨e⟩

end
end NakanoLattices.BooleanNakanoSpace
