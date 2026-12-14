import ConditionalKernelsNondividing.StableConditionExtensions
import ConditionalKernelsNondividing.FiniteParameterTuples

/-! Deriving the exact-condition criterion and ordinary nondividing stationarity from invariant extensions. -/

namespace ContinuousLogic.CompleteTypeSpace

open Set

noncomputable section

universe u v w x

variable {L : Signature.{u, v, w}} {U : Structure.{u, v, w, x} L}
  {κ : Cardinal.{max u v w x}} {n : ℕ} {Γ : Context L n}
  {A : ∀ s, Set (U.Carrier s)}

local notation "base" => liftedSubsetParameter U A

/-- The stable exact-condition criterion follows from invariant extensions for finite tuple types
over the same small real base. It is no longer an independent assumption. -/
theorem exactValueInvariantExtensionCriterion_of_hasInvariantExtensions
    (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
    (hcountable : Cardinal.aleph0 < κ)
    (hA : Cardinal.mk (Σ s, LiftedSubsetNames U A s) < κ)
    (hstable : HasStableFormulas U.toPrestructure) (hexists : HasInvariantExtensions U A) :
    ExactValueInvariantExtensionCriterion (U := U) base base Γ := by
  intro Family hfinite parameter φ value
  letI := hfinite
  letI := Fintype.ofFinite (Σ s, Family s)
  constructor
  · intro hnd
    let formulas : Fin 1 → ParameterizedFormula L Family Γ := fun _ => φ
    let values : Fin 1 → TruthValue := fun _ => value
    let ψ := ParameterizedFormula.finiteValueTest formulas values
    have hψnd : ψ.ValueDoesNotDivideOver base parameter trueValue := by
      intro V e copies hfirst hind
      obtain ⟨W, f, a, ha⟩ := hnd V e copies hfirst hind
      refine ⟨W, f, a, fun i => ?_⟩
      apply (ParameterizedFormula.finiteValueTest_value_eq_trueValue_iff formulas values W _ a).mpr
      intro j
      exact ha i
    let θ := finiteParameterSchema ψ
    let b := finiteParameterTuple U.toPrestructure parameter
    have hθnd := valueDoesNotDivideOver_finiteParameterSchema base parameter ψ trueValue hψnd
    obtain ⟨q, hq, hzero⟩ := exists_invariant_zeroExtension_of_hasInvariantExtensions
      hsat hhom hcountable hA hstable hexists θ b hθnd
    let restricted := parameterRestriction parameter U.toPrestructure (fun _ a => a) q
    have hψ : restricted.1 ψ = trueValue := by
      have hcode := congrArg q.1 (finiteParameterSchema_reindex ψ U.toPrestructure parameter)
      exact hcode.symm.trans hzero
    have hvalues := (finiteValueTest_eq_trueValue_iff restricted formulas values).mp hψ
    exact ⟨q, hq, hvalues 0⟩
  · rintro ⟨q, hq, hvalue⟩
    have hdef := hasDefinableFormulaSections_of_invariant_of_stable hstable hsat hhom hcountable.le hA hq
    have h := hdef.valueDoesNotDivideOver_of_stable hstable parameter φ
    rwa [hvalue] at h

/-- Ordinary nondividing is equivalent to admitting a global base-invariant extension,
under stable formulas and invariant-extension existence over that base. -/
theorem doesNotDivideOverInExtensions_iff_exists_invariantExtension_of_hasInvariantExtensions
    (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
    (hcountable : Cardinal.aleph0 < κ)
    (hA : Cardinal.mk (Σ s, LiftedSubsetNames U A s) < κ)
    (hstable : HasStableFormulas U.toPrestructure) (hexists : HasInvariantExtensions U A)
    {Names : L.SortType → Type (max u v w x)}
    (hnames : Cardinal.mk (Σ s, Names s) < κ)
    {parameter : ∀ s, Names s → U.Carrier s} (p : CompleteTypeSpace U.toPrestructure parameter Γ) :
    DoesNotDivideOverInExtensions (U := U) base p ↔
      ∃ q : OverModel U.toPrestructure Γ, IsInvariantOver base q ∧
        parameterRestriction parameter U.toPrestructure (fun _ a => a) q = p :=
  doesNotDivideOverInExtensions_iff_exists_invariantExtension hsat hhom hcountable hA hnames base base
    (exactValueInvariantExtensionCriterion_of_hasInvariantExtensions hsat hhom hcountable hA hstable hexists) p

/-- Stationarity for ordinary nondividing over a small base with invariant parameter-type extensions,
with no separate exact-condition criterion or imaginary algebraic-closure hypothesis. -/
theorem existsUnique_nondividingExtension_of_hasInvariantExtensions
    (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
    (hcountable : Cardinal.aleph0 < κ)
    (hA : Cardinal.mk (Σ s, LiftedSubsetNames U A s) < κ)
    (hstable : HasStableFormulas U.toPrestructure) (hexists : HasInvariantExtensions U A)
    {B : ∀ s, Set (U.Carrier s)} (hAB : ∀ s, A s ⊆ B s)
    (hB : Cardinal.mk (Σ s, LiftedSubsetNames U B s) < κ)
    {q : OverModel U.toPrestructure Γ} (hq : IsInvariantOver base q) :
    ∃! p : CompleteTypeSpace U.toPrestructure (liftedSubsetParameter U B) Γ,
      subsetRestriction hAB p = parameterRestriction base U.toPrestructure (fun _ a => a) q ∧
        DoesNotDivideOverInExtensions (U := U) base p := by
  apply existsUnique_nondividingExtension_of_invariantExtensions (D := A) hsat hhom hcountable.le hA hstable hexists
    hcountable (fun _ => Subset.rfl) hAB hA hB
  · intro σ hσ s a ha
    rw [hσ s a ha]
    exact ha
  · exact exactValueInvariantExtensionCriterion_of_hasInvariantExtensions hsat hhom hcountable hA hstable hexists
  · exact hq

end

end ContinuousLogic.CompleteTypeSpace
