import ConditionalKernelsNondividing.GlobalTypeCanonicalBase
import ContinuousLogic.FormulaDensity
import ContinuousLogic.Syntax.CountableEncoding
import ContinuousLogic.Types.DenseParameters

/-! Countable dense rational formula sections detect the stabilizer of a global type. -/

namespace ContinuousLogic.CompleteTypeSpace

noncomputable section

universe u v w x

variable {L : Signature.{u, v, w}} {n : ℕ} {Γ : Context L n}

private instance countableVariable {m : ℕ} (Δ : Context L m) (s : L.SortType) :
    Countable (Context.Variable Δ s) := by
  let encode (v : Context.Variable Δ s) : Term.VariableSymbol Δ := ⟨s, v⟩
  apply Function.Injective.countable (f := encode)
  intro a b heq
  exact eq_of_heq (Sigma.mk.inj heq).2

private instance countableSource {m : ℕ} (Δ : Context L m) (s : L.SortType) :
    Countable (TupleVariableSource Γ (Context.Variable Δ) s) := by
  let e : TupleVariableSource Γ (Context.Variable Δ) s ≃
      Context.Variable Γ s ⊕ Context.Variable Δ s :=
    { toFun := fun v => match v with
        | .variable a => .inl a
        | .parameter b => .inr b
      invFun := fun v => match v with
        | .inl a => .variable a
        | .inr b => .parameter b
      left_inv := by intro v; cases v <;> rfl
      right_inv := by intro v; cases v <;> rfl }
  exact Countable.of_equiv _ e.symm

/-- A finite-parameter formula schema with rational connective syntax.
Object and parameter coordinates retain the ordinary typed source map. -/
structure RationalFormulaSchema (Γ : Context L n) where
  arity : ℕ
  domain : Context L arity
  formulaArity : ℕ
  formulaDomain : Context L formulaArity
  source : ∀ j, TupleVariableSource Γ (Context.Variable domain) (formulaDomain j)
  formula : RationalFormula L formulaDomain

namespace RationalFormulaSchema

def toFormulaSchema (θ : RationalFormulaSchema Γ) : FormulaSchema Γ :=
  ⟨θ.arity, θ.domain, ⟨θ.formulaArity, θ.formulaDomain, θ.source, θ.formula.toFormula⟩⟩

instance [Countable L.SortType] [Countable L.FunctionSymbol] [Countable L.PredicateSymbol] :
    Countable (RationalFormulaSchema Γ) := by
  let Data := Σ m : ℕ, Σ Δ : Context L m, Σ k : ℕ, Σ Ξ : Context L k,
    (∀ j, TupleVariableSource Γ (Context.Variable Δ) (Ξ j)) × RationalFormula L Ξ
  let e : Data ≃ RationalFormulaSchema Γ :=
    { toFun := fun θ => ⟨θ.1, θ.2.1, θ.2.2.1, θ.2.2.2.1, θ.2.2.2.2.1, θ.2.2.2.2.2⟩
      invFun := fun θ => ⟨θ.arity, θ.domain, θ.formulaArity, θ.formulaDomain, θ.source, θ.formula⟩
      left_inv := by rintro ⟨m, Δ, k, Ξ, sources, formula⟩; rfl
      right_inv := by intro θ; cases θ; rfl }
  exact Countable.of_equiv Data e

end RationalFormulaSchema

variable {M : Prestructure.{u, v, w, x} L}

private theorem rational_section_close
    (q : OverModel M Γ) (θ : FormulaSchema Γ)
    (rational : RationalFormula L θ.formula.formulaDomain) {ε : ℝ}
    (hclose : ∀ a : M.Assignment θ.formula.formulaDomain,
      |(rational.toFormula.realize M a : ℝ) - (θ.formula.formula.realize M a : ℝ)| < ε)
    (b : M.Assignment θ.domain) :
    let η : RationalFormulaSchema Γ :=
      ⟨θ.arity, θ.domain, θ.formula.formulaArity, θ.formula.formulaDomain, θ.formula.source, rational⟩
    dist (η.toFormulaSchema.sectionValue q b) (θ.sectionValue q b) ≤ ε := by
  dsimp only
  apply evaluation_dist_le_of_realized
  intro a
  change |(rational.toFormula.realize M
    ((θ.formula.reindexParameters (fun _ v => v.lookup b)).assignment M (fun _ x => x) a) : ℝ) -
    (θ.formula.formula.realize M
      ((θ.formula.reindexParameters (fun _ v => v.lookup b)).assignment M (fun _ x => x) a) : ℝ)| ≤ ε
  exact (hclose _).le

/-- Preserving the countable dense rational section tests is equivalent to
preserving every value of a global type. No stability, saturation, or countable
signature assumption is needed for this density implication. -/
theorem preserves_rationalFormulaSections_iff (q : OverModel M Γ) (σ : Isomorphism M M) :
    (∀ (θ : RationalFormulaSchema Γ) b,
      θ.toFormulaSchema.sectionValue q (σ.toEmbedding.mapAssignment b) =
        θ.toFormulaSchema.sectionValue q b) ↔
      ∀ φ : ParameterizedFormula L M.Carrier Γ,
        q.1 (φ.reindexParameters (fun s p => σ s p)) = q.1 φ := by
  constructor
  · intro hfix
    apply (preserves_formulaSections_iff q σ).mp
    intro θ b
    apply eq_of_forall_dist_le
    intro ε hε
    obtain ⟨rational, hclose⟩ := θ.formula.formula.exists_rationalFormula_uniformly_close (half_pos hε)
    let η : RationalFormulaSchema Γ :=
      ⟨θ.arity, θ.domain, θ.formula.formulaArity, θ.formula.formulaDomain, θ.formula.source, rational⟩
    have hfirst : dist (η.toFormulaSchema.sectionValue q (σ.toEmbedding.mapAssignment b))
        (θ.sectionValue q (σ.toEmbedding.mapAssignment b)) ≤ ε / 2 :=
      rational_section_close q θ rational (hclose M) (σ.toEmbedding.mapAssignment b)
    have hsecond : dist (η.toFormulaSchema.sectionValue q b) (θ.sectionValue q b) ≤ ε / 2 :=
      rational_section_close q θ rational (hclose M) b
    have heq := hfix η b
    calc
      dist (θ.sectionValue q (σ.toEmbedding.mapAssignment b)) (θ.sectionValue q b) ≤
          dist (θ.sectionValue q (σ.toEmbedding.mapAssignment b))
            (η.toFormulaSchema.sectionValue q (σ.toEmbedding.mapAssignment b)) +
          dist (η.toFormulaSchema.sectionValue q (σ.toEmbedding.mapAssignment b))
            (θ.sectionValue q b) := dist_triangle _ _ _
      _ ≤ ε := by
        rw [heq] at hfirst
        rw [dist_comm, heq]
        linarith
  · intro hfix θ b
    exact (preserves_formulaSections_iff q σ).mpr hfix θ.toFormulaSchema b

end

end ContinuousLogic.CompleteTypeSpace
