import ConditionalKernelsNondividing.RealQuotientFormulaApproximation
import ConditionalKernelsNondividing.DefinableExpansionCopyConsistency
import ConditionalKernelsNondividing.SupportedReductIndiscernibles

/-! Uniform approximations retain the SAME original parameter names.
Imaginary fibers of the parameter family are empty, while quantified
variables in the expanded formula may be arbitrary imaginary sorts. -/

namespace ContinuousLogic.CountableDefinableMetricQuotientFamily

noncomputable section

universe u v w a x z

variable {L : Signature.{u, v, w}} {ι : Type a} (F : Schema L ι)

def realNames (Names : L.SortType → Type z) : (signature F).SortType → Type z
  | .inl s => Names s
  | .inr _ => PEmpty

def realParameter {M : Prestructure.{u, v, w, x} L} (δ : Distances F M) (h : Approximates F δ)
    {Names : L.SortType → Type z} (parameter : ∀ s, Names s → M.Carrier s) :
    ∀ s, realNames F Names s → (expand F δ h).Carrier s
  | .inl s, name => parameter s name
  | .inr _, name => nomatch name

theorem realNames_supported (Names : L.SortType → Type z) :
    ∀ s, realNames F Names s → ∃ r, (realLanguage F).sort r = s
  | .inl s, _ => ⟨s, rfl⟩
  | .inr _, name => nomatch name

/-- Adjoining empty imaginary name fibers does not add actual names. -/
def realNamesEquiv (Names : L.SortType → Type z) :
    (Σ s, realNames F Names s) ≃ ULift.{a} (Σ s, Names s) where
  toFun
    | ⟨.inl s, name⟩ => ULift.up ⟨s, name⟩
    | ⟨.inr _, name⟩ => nomatch name
  invFun name := ⟨.inl name.down.1, name.down.2⟩
  left_inv := by
    rintro ⟨s, name⟩
    cases s with
    | inl r => rfl
    | inr i => exact PEmpty.elim name
  right_inv := by rintro ⟨⟨s, name⟩⟩; rfl

theorem mk_realNames (Names : L.SortType → Type z) :
    Cardinal.mk (Σ s, realNames F Names s) = Cardinal.lift.{a} (Cardinal.mk (Σ s, Names s)) := by
  simpa only [Cardinal.mk_uLift] using Cardinal.mk_congr (realNamesEquiv F Names)

private def parameterRealSort (Names : L.SortType → Type z) :
    (s : (signature F).SortType) → realNames F Names s → L.SortType
  | .inl s, _ => s
  | .inr _, name => nomatch name

private def originalParameter (Names : L.SortType → Type z) :
    (s : (signature F).SortType) → (name : realNames F Names s) →
      Names (parameterRealSort F Names s name)
  | .inl _, name => name
  | .inr _, name => nomatch name

private theorem parameterRealSort_eq (Names : L.SortType → Type z) :
    ∀ s (name : realNames F Names s), Sum.inl (parameterRealSort F Names s name) = s
  | .inl _, _ => rfl
  | .inr _, name => nomatch name

variable {n : ℕ} {Γ : Context L n} {Names : L.SortType → Type z}

private def sourceRealSort : {s : (signature F).SortType} →
    TupleVariableSource ((realLanguage F).sort ∘ Γ) (realNames F Names) s → L.SortType
  | _, .variable (.ofIndex j) => Γ j
  | s, .parameter name => parameterRealSort F Names s name

private def originalSource : {s : (signature F).SortType} →
    (source : TupleVariableSource ((realLanguage F).sort ∘ Γ) (realNames F Names) s) →
      TupleVariableSource Γ Names (sourceRealSort F source)
  | _, .variable (.ofIndex j) => .variable (.ofIndex j)
  | s, .parameter name => .parameter (originalParameter F Names s name)

private theorem sourceRealSort_eq :
    ∀ {s} (source : TupleVariableSource ((realLanguage F).sort ∘ Γ) (realNames F Names) s),
      Sum.inl (sourceRealSort F source) = s
  | _, .variable (.ofIndex _) => rfl
  | s, .parameter name => parameterRealSort_eq F Names s name

private theorem originalSource_value
    {M : Prestructure.{u, v, w, x} L} (δ : Distances F M) (h : Approximates F δ)
    (parameter : ∀ s, Names s → M.Carrier s) (a : M.Assignment Γ) :
    ∀ {s} (source : TupleVariableSource ((realLanguage F).sort ∘ Γ) (realNames F Names) s),
      (sourceRealSort_eq F source) ▸
        (show (expand F δ h).Carrier (.inl (sourceRealSort F source)) from
          (originalSource F source).value M parameter a) =
      source.value (expand F δ h) (realParameter F δ h parameter) (realAssignment F δ h a)
  | _, .variable (.ofIndex _) => rfl
  | .inl _, .parameter _ => rfl
  | .inr _, .parameter name => nomatch name

private theorem realize_castContext
    {K : Signature} (P : Prestructure K) {k : ℕ} {Δ Ξ : Context K k}
    (he : Δ = Ξ) (φ : Formula K Ξ) (a : P.Assignment Δ) (b : P.Assignment Ξ)
    (hab : ∀ i, (congrFun he i) ▸ a i = b i) :
    (he.symm ▸ φ).realize P a = φ.realize P b := by
  subst Ξ
  have heq : a = b := funext hab
  subst b
  rfl

variable {M : Prestructure.{u, v, w, x} L} (δ : Distances F M) (h : Approximates F δ)
  (hδ : IsPseudometric F δ)

include hδ in
/-- A single ORIGINAL-name formula works uniformly at EVERY assignment
of the original real parameters. No extra parameter names or sorts occur. -/
theorem exists_uniform_originalName_formula
    (φ : ParameterizedFormula (signature F) (realNames F Names) ((realLanguage F).sort ∘ Γ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : ParameterizedFormula L Names Γ,
      ∀ (parameter : ∀ s, Names s → M.Carrier s) (a : M.Assignment Γ),
        dist (ψ.value M parameter a)
          (φ.value (expand F δ h) (realParameter F δ h parameter) (realAssignment F δ h a)) < ε := by
  let Δ : Context L φ.formulaArity := fun i => sourceRealSort F (φ.source i)
  have hΔ : (realLanguage F).sort ∘ Δ = φ.formulaDomain := funext fun i => sourceRealSort_eq F (φ.source i)
  let f : Formula (signature F) ((realLanguage F).sort ∘ Δ) := hΔ.symm ▸ φ.formula
  obtain ⟨g, hg⟩ := hasUniformReductFormulas_realLanguage F δ h hδ Δ f ε hε
  let ψ : ParameterizedFormula L Names Γ := {
    formulaArity := φ.formulaArity
    formulaDomain := Δ
    source := fun i => originalSource F (φ.source i)
    formula := g }
  refine ⟨ψ, fun parameter a => ?_⟩
  let tuple : M.Assignment Δ := fun i => (originalSource F (φ.source i)).value M parameter a
  have heval : f.realize (expand F δ h) (realAssignment F δ h tuple) =
      φ.value (expand F δ h) (realParameter F δ h parameter) (realAssignment F δ h a) := by
    apply realize_castContext (expand F δ h) hΔ φ.formula
      (realAssignment F δ h tuple)
      (φ.assignment (expand F δ h) (realParameter F δ h parameter) (realAssignment F δ h a))
    intro i
    exact originalSource_value F δ h parameter a (φ.source i)
  have hbound := hg tuple
  change dist (ψ.value M parameter a) (f.realize (expand F δ h) (realAssignment F δ h tuple)) < ε at hbound
  exact (congrArg (fun value => dist (ψ.value M parameter a) value) heval) ▸ hbound

theorem realParameter_restrict_eq
    (parameter : ∀ s, realNames F Names s → (expand F δ h).Carrier s) :
    realParameter F δ h (fun s => parameter (.inl s)) = parameter := by
  funext s
  cases s with
  | inl r => rfl
  | inr i => funext name; exact PEmpty.elim name

include hδ in
/-- Uniform parameter reduct approximation with exactly the original
names, at every expanded assignment of those real-only names. -/
theorem hasUniformParameterReductFormulas_realNames :
    (realLanguage F).HasUniformParameterReductFormulas
      (Γ := Γ) (Names := realNames F Names) (expand F δ h) := by
  intro φ ε hε
  obtain ⟨ψ, hψ⟩ := exists_uniform_originalName_formula F δ h hδ φ hε
  refine ⟨ψ, fun parameter a => ?_⟩
  have hv := hψ (fun s => parameter (.inl s)) a
  exact Eq.mp (congrArg (fun p => dist (ψ.value M (fun s => parameter (.inl s)) a)
    (φ.value (expand F δ h) p (realAssignment F δ h a)) < ε)
      (realParameter_restrict_eq F δ h parameter)) hv

include hδ in
/-- Original real-base indiscernibility and its actual expanded version
agree, despite the non-surjective inclusion of sorts. -/
theorem isIndiscernibleOver_realNames_iff
    {Base : L.SortType → Type z} (base : ∀ s, Base s → M.Carrier s)
    (copies : ℕ → ∀ s, Names s → M.Carrier s) :
    IsIndiscernibleOver base copies ↔
      IsIndiscernibleOver (realParameter F δ h base) (fun i => realParameter F δ h (copies i)) :=
  (realLanguage F).isIndiscernibleOver_iff_of_supported_uniformReductFormulas
    (expand F δ h) (hasUniformReductFormulas_realLanguage F δ h hδ)
    (realNames_supported F Base) (realNames_supported F Names)
    (realParameter F δ h base) (fun i => realParameter F δ h (copies i))

include hδ in
/-- The ACTUAL common-realization definition of ambient nondividing
agrees for a real-parameter expanded type and its original-language
restriction. No monster properties or stability are needed. -/
theorem doesNotDivideOver_realNames_iff
    {Base : L.SortType → Type z} (base : ∀ s, Base s → M.Carrier s)
    (parameter : ∀ s, Names s → M.Carrier s)
    (p : CompleteTypeSpace (expand F δ h) (realParameter F δ h parameter)
      ((realLanguage F).sort ∘ Γ)) :
    CompleteTypeSpace.DoesNotDivideOver (realParameter F δ h base) p ↔
      CompleteTypeSpace.DoesNotDivideOver base
        ((realLanguage F).restrictType (expand F δ h) (fun _ name => name)
          (realParameter F δ h parameter) p) := by
  constructor
  · intro hnd copies hzero hind
    let expanded := fun i => realParameter F δ h (copies i)
    have heq : expanded 0 = realParameter F δ h parameter := congrArg (realParameter F δ h) hzero
    have hind' := (isIndiscernibleOver_realNames_iff F δ h hδ base copies).mp hind
    have hreal := hnd expanded heq hind'
    exact ((realLanguage F).realizingCopies_iff_of_uniformParameterReductFormulas (expand F δ h)
      (hasUniformParameterReductFormulas_realNames F δ h hδ) p expanded).mp hreal
  · intro hnd
    exact (realLanguage F).doesNotDivideOver_of_reduct (expand F δ h)
      (hasUniformParameterReductFormulas_realNames F δ h hδ) (realParameter F δ h base) p hnd

end
end ContinuousLogic.CountableDefinableMetricQuotientFamily
