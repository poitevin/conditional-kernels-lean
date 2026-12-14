import ConditionalKernelsNondividing.FiniteNondividingTests

/-! The local-to-global step from the stable condition criterion to a
global invariant extension of a complete nondividing type. -/

namespace ContinuousLogic

universe u v w x

variable {L : Signature.{u, v, w}} {U : Structure.{u, v, w, x} L}
  {B D Names : L.SortType → Type (max u v w x)}
  {κ : Cardinal.{max u v w x}} {n : ℕ} {Γ : Context L n}

namespace ParameterizedFormula

/-- An exact formula value is nondividing if every indiscernible test in an
elementary extension has a simultaneous realization of that value. -/
def ValueDoesNotDivideOver (base : ∀ r, B r → U.Carrier r) (parameter : ∀ r, Names r → U.Carrier r)
    (φ : ParameterizedFormula L Names Γ) (value : TruthValue) : Prop :=
  ∀ (V : Structure.{u, v, w, x} L) (e : ElementaryEmbedding U.toPrestructure V.toPrestructure)
    (copies : ℕ → ∀ r, Names r → V.Carrier r),
    copies 0 = (fun r a => e r (parameter r a)) →
    IsIndiscernibleOver (fun r a => e r (base r a)) copies →
    ∃ (W : Prestructure.{u, v, w, max u v w x} L)
      (f : ElementaryEmbedding V.toPrestructure W) (a : W.Assignment Γ),
      ∀ i, φ.value W (fun r b => f r (copies i r b)) a = value

end ParameterizedFormula

namespace CompleteTypeSpace

/-- The local extension criterion for exact conditions used in the stable
nonforking argument. Its conclusion is formulated in an ambient theory
where the relevant algebraic closure is interpreted as a named family. -/
def ExactValueInvariantExtensionCriterion (base : ∀ r, B r → U.Carrier r)
    (invarianceBase : ∀ r, D r → U.Carrier r) (Γ : Context L n) : Prop :=
  ∀ (Family : L.SortType → Type (max u v w x)), Finite (Σ r, Family r) →
    ∀ (parameter : ∀ r, Family r → U.Carrier r) (φ : ParameterizedFormula L Family Γ) (value : TruthValue),
      φ.ValueDoesNotDivideOver base parameter value ↔
        ∃ q : CompleteTypeSpace U.toPrestructure (fun _ a => a) Γ,
          IsInvariantOver invarianceBase q ∧ q.1 (φ.reindexParameters parameter) = value

/-- The condition-level invariant extension criterion implies its complete
type form. Compactness combines the invariant extensions of finite
conjunctions. For the converse each finite-parameter formula value inherits
an invariant extension from the given global type. -/
theorem doesNotDivideOverInExtensions_iff_exists_invariantExtension
    (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
    (hcountable : Cardinal.aleph0 < κ)
    (hbase : Cardinal.mk (Σ r, B r) < κ) (hnames : Cardinal.mk (Σ r, Names r) < κ)
    (base : ∀ r, B r → U.Carrier r) (invarianceBase : ∀ r, D r → U.Carrier r)
    (criterion : ExactValueInvariantExtensionCriterion (U := U) base invarianceBase Γ)
    {parameter : ∀ r, Names r → U.Carrier r} (p : CompleteTypeSpace U.toPrestructure parameter Γ) :
    DoesNotDivideOverInExtensions (U := U) base p ↔
      ∃ q : CompleteTypeSpace U.toPrestructure (fun _ a => a) Γ, IsInvariantOver invarianceBase q ∧
        parameterRestriction parameter U.toPrestructure (fun _ a => a) q = p := by
  classical
  let htests := doesNotDivideOverInExtensions_iff_finiteParameterTests hsat hhom hcountable
    hbase hnames base p
  constructor
  · intro hp
    apply (exists_invariantExtension_iff_finite invarianceBase p).mpr
    intro F
    let enumeration := Fintype.equivFin (↥F)
    let formulas (i : Fin (Fintype.card (↥F))) : ParameterizedFormula L Names Γ := (enumeration.symm i).1
    let θ := ParameterizedFormula.finiteValueTest formulas (fun j => p.1 (formulas j))
    obtain ⟨Family, inc, ψ, hfinite, hψ⟩ := θ.exists_finite_parameterization
    let smaller (r : L.SortType) (a : Family r) := parameter r (inc r a)
    have hpθ : p.1 θ = trueValue := finiteValueTest_self_eq_trueValue p formulas
    have hψNondividing : ψ.ValueDoesNotDivideOver base smaller trueValue := by
      intro V e copies hfirst hind
      obtain ⟨W, f, a, ha⟩ := htests.mp hp Family inc hfinite ψ V e copies hfirst hind
      refine ⟨W, f, a, fun i => ?_⟩
      exact (ha i).trans ((congrArg p.1 hψ).trans hpθ)
    obtain ⟨q, hq, hqψ⟩ := (criterion Family hfinite smaller ψ trueValue).mp hψNondividing
    let restricted := parameterRestriction parameter U.toPrestructure (fun _ a => a) q
    have hqθ : restricted.1 θ = trueValue := by
      change q.1 (θ.reindexParameters parameter) = trueValue
      rw [← hψ, reindexParameters_reindexParameters]
      exact hqψ
    have hvalues := (finiteValueTest_eq_trueValue_iff restricted formulas (fun j => p.1 (formulas j))).mp hqθ
    refine ⟨q, hq, fun φ hφ => ?_⟩
    simpa only [formulas, Equiv.symm_apply_apply] using hvalues (enumeration ⟨φ, hφ⟩)
  · rintro ⟨q, hq, hr⟩
    apply htests.mpr
    intro Family inc hfinite φ V e copies hfirst hind
    let smaller (r : L.SortType) (a : Family r) := parameter r (inc r a)
    have hqφ : q.1 (φ.reindexParameters smaller) = p.1 (φ.reindexParameters inc) := by
      have hvalue := congrFun (congrArg Subtype.val hr) (φ.reindexParameters inc)
      change q.1 ((φ.reindexParameters inc).reindexParameters parameter) = _ at hvalue
      rw [reindexParameters_reindexParameters] at hvalue
      exact hvalue
    exact (criterion Family hfinite smaller φ _).mpr ⟨q, hq, hqφ⟩ V e copies hfirst hind

end CompleteTypeSpace
end ContinuousLogic
