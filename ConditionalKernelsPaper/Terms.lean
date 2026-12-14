import NakanoLattices.ConditionalLaws.ConditionalLawTypes
import ConditionalKernelsNondividing.DyadicModularNorm

namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing ContinuousLogic GurarijBanachLattice MeasureTheory
  Nakano.ContinuousLogic Set
open scoped ENNReal NNReal

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

universe u

variable {C : Type u} [CompleteBooleanAlgebra C]
  {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}
  {Lang : LanguageParameters} (hp : (2 : ℝ≥0∞) ^ p.upper ≤ Lang.k₀)

local notation "joins" => fun f : ℕ → C => ⨆ n, f n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "X" => BooleanNakanoSpace μ p
local notation "σ" => fun x : X => booleanScalarSupport joins joinLUB x.scalar
local notation "eval" => booleanScalarEvaluation joins joinLUB
local notation "Model" => originalBallStructure (m := μ) Lang hp
local notation "P" => (Model).toPrestructure
local notation "Θ" => cutModular (m := μ) (p := p)
local notation "bound" => cutModular_toReal_le_modularBound (m := μ) Lang hp
local notation "diffBound" => abs_cutModular_toReal_sub_le_on_ball (m := μ) Lang hp
variable (A : ∀ r, Set (ClosedBall (BooleanNakanoSpace μ p) r))
  {n : ℕ} {Γ : Context (nakanoSignature Lang) n}

local notation "S" => realBallParameters A
local notation "Names" => LiftedSubsetNames (Model) A
local notation "param" => liftedSubsetParameter (Model) A
local notation "dcl" => realDefinableClosure («Θ» := Θ) (hbound := bound) (hdiff := diffBound) A
local notation "TypeEq" => ParameterizedTuplesHaveSameType P P param param

/-- Lemma 2.3. The last coordinate is the exponent. Only the term
coordinates are rescaled. The finite integral is the modular of the term. -/
theorem paper_term_power {r : BallRadius} (t : Term (nakanoSignature Lang) Γ r)
    (x : (P).Assignment Γ) :
    Measurable (fun z : (Fin n → ℝ) × ℝ => |termRealizer t z.1| ^ z.2) ∧
    (∀ (v : Fin n → ℝ) (q c : ℝ), 0 < c →
      |termRealizer t (c • v)| ^ q = c ^ q * |termRealizer t v| ^ q) ∧
    Θ (t.realize P x).1 < ∞ := by
  refine ⟨((continuous_termRealizer t).measurable.comp measurable_fst).abs.pow measurable_snd,
    ?_, (t.realize P x).1.finite_modular⟩
  intro v q c hc
  rw [termRealizer_smul t v hc.le, abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg _)]

/-- Lemma 2.4, with the reciprocal taken in the extended nonnegative reals. -/
theorem paper_dyadic_norm (f : X) :
    ENNReal.ofReal ‖f‖ =
      (sSup (ENNReal.ofReal '' {c : ℝ | IsPositiveDyadic c ∧ Θ (c • f) ≤ 1}))⁻¹ := by
  rw [sSup_positiveDyadic_sublevels Θ norm_le_one_iff_modular_le_one, inv_inv]

set_option maxHeartbeats 1500000 in
/-- Lemma 2.4. The parameter family is arbitrary. Each source selects
variables and named parameters in a single finite context. -/
theorem paper_type_of_dyadic_modulars {K : CompactNakanoRange}
    (hM : (atomlessCompactRangeTheory Lang K).Models P)
    (x y : (P).Assignment Γ)
    (he : ∀ {m : ℕ} {Δ : Context (nakanoSignature Lang) m}
      (src : ∀ i, TupleVariableSource Γ Names (Δ i)) {r : BallRadius}
      (t : Term (nakanoSignature Lang) Δ r), IsDyadicTerm t →
        Θ (t.realize P (fun i => (src i).value P param x)).1 =
        Θ (t.realize P (fun i => (src i).value P param y)).1) :
    TypeEq x y := by
  have hvalue (φ : ParameterizedFormula (nakanoSignature Lang) Names Γ) :
      φ.formula.realize P (fun i => (φ.source i).value P param x) =
        φ.formula.realize P (fun i => (φ.source i).value P param y) := by
    let assign (v : (P).Assignment Γ) : (P).Assignment φ.formulaDomain :=
      fun i => (φ.source i).value P param v
    symm
    apply atomlessCompact_realize_eq_of_quantifierFree_eq hM hM (assign x) (assign y) _ φ.formula
    apply (originalBallStructure_quantifierFree_eq_iff_termModular_eq hp (assign x) (assign y)).mpr
    intro r t
    exact modularLatticeStructure_term_modular_eq_of_dyadic Θ Θ bound bound diffBound diffBound
      (fun x => x.finite_modular.ne) (fun x => x.finite_modular.ne)
      (assign x) (assign y) (he φ.source) t
  intro condition
  cases h : condition.condition with
  | upper φ threshold =>
    have hφ := hvalue ⟨condition.formulaArity, condition.formulaDomain, condition.source, φ⟩
    change φ.realize P (condition.assignment P param x) = φ.realize P (condition.assignment P param y) at hφ
    simp only [ParameterizedFormulaCondition.SatisfiedBy, FormulaCondition.SatisfiedBy, h, hφ]
  | lower φ threshold =>
    have hφ := hvalue ⟨condition.formulaArity, condition.formulaDomain, condition.source, φ⟩
    change φ.realize P (condition.assignment P param x) = φ.realize P (condition.assignment P param y) at hφ
    simp only [ParameterizedFormulaCondition.SatisfiedBy, FormulaCondition.SatisfiedBy, h, hφ]
end
end NakanoLattices.BooleanNakanoSpace
