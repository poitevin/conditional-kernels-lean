import NakanoLattices.ParameterBands.DefinableProjections
import NakanoLattices.ParameterBands.RestrictedSummand
import NakanoLattices.QuantifierElimination.CompactQuantifierElimination
import NakanoLattices.Signatures.QuantifierFreeTerms

/-! Determining a type from its band and disjoint components (Lemma 7.12). -/

namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing ContinuousLogic MeasureTheory Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

universe v

variable {C : Type v} [CompleteBooleanAlgebra C]
  {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}
  {L : LanguageParameters} (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)

local notation "M" => originalBallStructure (m := μ) L hp
local notation "P" => (M).toPrestructure
local notation "Θ" => cutModular (m := μ) (p := p)
local notation "bd" => cutModular_toReal_le_modularBound (m := μ) L hp
local notation "diff" => abs_cutModular_toReal_sub_le_on_ball (m := μ) L hp

variable (A : ∀ r, Set (ClosedBall (BooleanNakanoSpace μ p) r))
  {n : ℕ} {Γ : Context (nakanoSignature L) n}

local notation "Names" => LiftedSubsetNames (M) A
local notation "param" => liftedSubsetParameter (M) A
local notation "sA" => parameterSupport (realBallParameters A)

/-- The quantifier-free type on the original Boolean balls determines the modular of every term. -/
theorem originalBallStructure_quantifierFree_eq_iff_termModular_eq
    (a b : (P).Assignment Γ) :
    (∀ φ : Formula (nakanoSignature L) Γ, φ.IsQuantifierFree → φ.realize P b = φ.realize P a) ↔
      ∀ {r : BallRadius} (t : Term (nakanoSignature L) Γ r),
        Θ (t.realize P a).1 = Θ (t.realize P b).1 :=
  modularLatticeStructure_quantifierFree_eq_iff_term_modular_eq Θ Θ bd bd diff diff
    norm_le_one_iff_modular_le_one norm_le_one_iff_modular_le_one
    (fun x => x.finite_modular.ne) (fun x => x.finite_modular.ne) a b

private theorem projectBall_parameter (r : BallRadius) (b : Names r) :
    projectBall (sA) (param r b) = param r b ∧
      projectBall (sA)ᶜ (param r b) = ballZero r := by
  have h := support_le_parameterSupport (μ := μ) (p := p)
    (show (param r b).1 ∈ realBallParameters A from ⟨⟨r, b.down⟩, rfl⟩)
  constructor
  · exact Subtype.ext ((eventProjection_eq_self_iff _ _).mpr h)
  · apply Subtype.ext
    apply eventProjection_eq_zero_iff.mpr
    exact bot_unique ((inf_le_inf_left _ h).trans_eq (compl_inf_eq_bot))

variable {m : ℕ} {Δ : Context (nakanoSignature L) m}

private def zeroParameterSubstitution
    (src : ∀ i, TupleVariableSource Γ Names (Δ i)) : Term.Substitution Δ Γ
  | _, .ofIndex i =>
      match src i with
      | .variable x => .variable x
      | .parameter _ => .func (.zero (Δ i)) nofun

/-- A parameterized term splits into the term on the band tuple with its
parameters and the term on the disjoint tuple with zero for each parameter. -/
private theorem term_cutModular_split_parameterBand
    (src : ∀ i, TupleVariableSource Γ Names (Δ i)) {r : BallRadius}
    (t : Term (nakanoSignature L) Δ r) (v : (P).Assignment Γ) :
    Θ (t.realize P (fun i => (src i).value P param v)).1 =
      Θ (t.realize P (fun i => (src i).value P param (fun j => projectBall (sA) (v j)))).1 +
      Θ ((t.substitute (zeroParameterSubstitution hp A src)).realize P
        (fun j => projectBall (sA)ᶜ (v j))).1 := by
  let a : (P).Assignment Δ := fun i => (src i).value P param v
  let sub : Term.Substitution Δ Γ := fun {_} x => zeroParameterSubstitution hp A src x
  have mapLookup (e : C) : ∀ {s : (nakanoSignature L).SortType} (x : Context.Variable Γ s),
      projectBall e (x.lookup v) = x.lookup (fun j => projectBall e (v j))
    | _, .ofIndex _ => rfl
  have hband : (fun i => projectBall (sA) (a i)) =
      (fun i => (src i).value P param (fun j => projectBall (sA) (v j))) := by
    funext i
    cases h : src i with
    | «variable» x => simpa only [a, h, TupleVariableSource.value] using mapLookup (sA) x
    | parameter b => simpa only [a, h, TupleVariableSource.value] using
        (projectBall_parameter hp A (Δ i) b).1
  have hresidual : (fun i => projectBall (sA)ᶜ (a i)) =
      (fun i => (sub (.ofIndex i)).realize P (fun j => projectBall (sA)ᶜ (v j))) := by
    funext i
    cases h : src i with
    | «variable» x =>
      simpa only [a, sub, zeroParameterSubstitution, h, TupleVariableSource.value,
        Term.realize_variable] using mapLookup (sA)ᶜ x
    | parameter b =>
      simpa only [a, sub, zeroParameterSubstitution, h, TupleVariableSource.value] using
        (projectBall_parameter hp A (Δ i) b).2
  change Θ (t.realize P a).1 = _
  rw [cutModular_split_eventCompl (sA), eventProjection_realize hp, eventProjection_realize hp,
    hband, hresidual, ← Term.realize_substitute]

variable {K : CompactNakanoRange}

/-- The two projected types suffice to recover the tuple type over the parameters. -/
theorem parameterizedSameType_of_parameterBandProjections
    (hM : (atomlessCompactRangeTheory L K).Models P) (a b : (P).Assignment Γ)
    (hband : ParameterizedTuplesHaveSameType P P param param
      (fun i => projectBall (sA) (a i)) (fun i => projectBall (sA) (b i)))
    (hresidual : ∀ φ : Formula (nakanoSignature L) Γ,
      φ.realize P (fun i => projectBall (sA)ᶜ (a i)) =
        φ.realize P (fun i => projectBall (sA)ᶜ (b i))) :
    ParameterizedTuplesHaveSameType P P param param a b := by
  let a₀ : (P).Assignment Γ := fun i => projectBall (sA) (a i)
  let b₀ : (P).Assignment Γ := fun i => projectBall (sA) (b i)
  let a₁ : (P).Assignment Γ := fun i => projectBall (sA)ᶜ (a i)
  let b₁ : (P).Assignment Γ := fun i => projectBall (sA)ᶜ (b i)
  have hres {r : BallRadius} (t : Term (nakanoSignature L) Γ r) :
      Θ (t.realize P a₁).1 = Θ (t.realize P b₁).1 :=
    (originalBallStructure_quantifierFree_eq_iff_termModular_eq hp a₁ b₁).mp
      (fun φ _ => (hresidual φ).symm) t
  have hvalue (φ : ParameterizedFormula (nakanoSignature L) Names Γ) :
      φ.formula.realize P (fun i => (φ.source i).value P param a) =
        φ.formula.realize P (fun i => (φ.source i).value P param b) := by
    let assign (v : (P).Assignment Γ) : (P).Assignment φ.formulaDomain :=
      fun i => (φ.source i).value P param v
    symm
    apply atomlessCompact_realize_eq_of_quantifierFree_eq hM hM (assign a) (assign b) _ φ.formula
    apply (originalBallStructure_quantifierFree_eq_iff_termModular_eq hp (assign a) (assign b)).mpr
    intro r t
    have hterm := (originalBallStructure_quantifierFree_eq_iff_termModular_eq hp
      (assign a₀) (assign b₀)).mp
      (fun ψ _ => (hband.formulaValue_eq ⟨φ.formulaArity, φ.formulaDomain, φ.source, ψ⟩).symm) t
    have hs := hres (t.substitute (zeroParameterSubstitution hp A φ.source))
    change Θ (t.realize P (fun i => (φ.source i).value P param a)).1 =
      Θ (t.realize P (fun i => (φ.source i).value P param b)).1
    rw [term_cutModular_split_parameterBand hp A φ.source t a,
      term_cutModular_split_parameterBand hp A φ.source t b]
    exact congrArg₂ (· + ·) hterm hs
  intro condition
  cases h : condition.condition with
  | upper φ threshold =>
    have hφ := hvalue ⟨condition.formulaArity, condition.formulaDomain, condition.source, φ⟩
    change φ.realize P (condition.assignment P param a) =
      φ.realize P (condition.assignment P param b) at hφ
    simp only [ParameterizedFormulaCondition.SatisfiedBy, FormulaCondition.SatisfiedBy, h, hφ]
  | lower φ threshold =>
    have hφ := hvalue ⟨condition.formulaArity, condition.formulaDomain, condition.source, φ⟩
    change φ.realize P (condition.assignment P param a) =
      φ.realize P (condition.assignment P param b) at hφ
    simp only [ParameterizedFormulaCondition.SatisfiedBy, FormulaCondition.SatisfiedBy, h, hφ]

/-- A type over the parameters is equivalent to the type of its band projection
over those parameters together with the joint empty-set type off the band. -/
theorem parameterizedSameType_iff_parameterBandProjections
    (hM : (atomlessCompactRangeTheory L K).Models P)
    {κ : Cardinal.{v}} (hhom : IsStronglyHomogeneous M κ)
    (hκ : Cardinal.aleph0 ≤ κ) (hA : Cardinal.mk (Σ r, Names r) < κ)
    (a b : (P).Assignment Γ) :
    ParameterizedTuplesHaveSameType P P param param a b ↔
      ParameterizedTuplesHaveSameType P P param param
        (fun i => projectBall (sA) (a i)) (fun i => projectBall (sA) (b i)) ∧
      (∀ φ : Formula (nakanoSignature L) Γ,
        φ.realize P (fun i => projectBall (sA)ᶜ (a i)) =
          φ.realize P (fun i => projectBall (sA)ᶜ (b i))) := by
  constructor
  · intro hab
    obtain ⟨f, hf, hmap⟩ :=
      (parameterizedSameType_iff_exists_automorphism hhom hκ A hA a b).mp hab
    have hfix : (fun r => f r '' A r) = A := by
      funext r
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        rwa [hf r y hy]
      · intro hx
        exact ⟨x, hx, hf r x hx⟩
    have hcomponents (i : Fin n) :
        f (Γ i) (projectBall (sA) (a i)) = projectBall (sA) (b i) ∧
        f (Γ i) (projectBall (sA)ᶜ (a i)) = projectBall (sA)ᶜ (b i) := by
      have h := parameterProjectionBalls_natural hp A f (a i)
      have hsupport : parameterSupport (realBallParameters (fun r => f r '' A r)) = sA :=
        congrArg (fun B => parameterSupport (realBallParameters B)) hfix
      rwa [hsupport, hmap i] at h
    refine ⟨(parameterizedSameType_iff_exists_automorphism hhom hκ A hA _ _).mpr
      ⟨f, hf, fun i => (hcomponents i).1⟩, ?_⟩
    intro φ
    have hres : f.toEmbedding.mapAssignment (fun i => projectBall (sA)ᶜ (a i)) =
        (fun i => projectBall (sA)ᶜ (b i)) :=
      funext fun i => (hcomponents i).2
    exact ((ElementaryEmbedding.ofIsomorphism f).map_formula φ _).trans
      (congrArg (φ.realize P) hres)
  · rintro ⟨hband, hresidual⟩
    exact parameterizedSameType_of_parameterBandProjections hp A hM a b hband hresidual

end
end NakanoLattices.BooleanNakanoSpace
