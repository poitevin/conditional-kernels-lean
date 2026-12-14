import ConditionalKernelsNondividing.DefinableExpansionCopyConsistency
import ConditionalKernelsNondividing.DefinableExpansionIndiscernibles
import Nakano.ContinuousLogic.DecompositionType

/-! The ACTUAL many-ball Banach-lattice language inclusion and exact
source/context transport. All-context reduct formula approximation is
still an explicit hypothesis here; modular definability is not proved. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Nakano.ContinuousLogic
open ContinuousLogic.CompleteTypeSpace

noncomputable section

universe v z t

/-- The literal norm-only language includes into the normalized modular
language with the SAME BallRadius sorts and Banach-lattice functions. -/
def banachLatticeLanguageInclusion (parameters : LanguageParameters) :
    SignatureMorphism banachLatticeSignature (nakanoSignature parameters) where
  sort := id
  func f := f
  pred r := by cases r with | norm n => exact .norm n
  metricBound_eq _ := rfl
  functionModulus_eq _ := rfl
  predicateModulus_eq r := by cases r; rfl

/-- The generic signature reduct is EXACTLY the existing native reduct. -/
theorem banachLatticeLanguageInclusion_reduct (parameters : LanguageParameters)
    (M : Prestructure.{0, 0, 0, v} (nakanoSignature parameters)) :
    (banachLatticeLanguageInclusion parameters).reduct M = banachLatticeReduct parameters M := by
  unfold banachLatticeLanguageInclusion SignatureMorphism.reduct banachLatticeReduct
  congr 1
  funext arity domain symbol
  cases symbol
  rfl

variable {parameters : LanguageParameters}
  {Names : BallRadius → Type z} {n : ℕ} {Γ : Context banachLatticeSignature n}

private def reductVariable : {s : BallRadius} →
    Context.Variable (L := nakanoSignature parameters) Γ s →
      Context.Variable (L := banachLatticeSignature) Γ s
  | _, .ofIndex i => Context.Variable.ofIndex (L := banachLatticeSignature) (Γ := Γ) i

private def reductTupleSource : {s : BallRadius} →
    TupleVariableSource (L := nakanoSignature parameters) Γ Names s →
      TupleVariableSource (L := banachLatticeSignature) Γ Names s
  | _, .variable var => .variable (reductVariable var)
  | _, .parameter p => .parameter p

private theorem reductVariable_lookup
    (M : Prestructure.{0, 0, 0, v} (nakanoSignature parameters))
    (a : M.Assignment Γ) : ∀ {s : BallRadius}
    (var : Context.Variable (L := nakanoSignature parameters) Γ s),
    Context.Variable.lookup (L := banachLatticeSignature) a (reductVariable var) =
      Context.Variable.lookup (L := nakanoSignature parameters) a var
  | _, .ofIndex i => rfl

private theorem reductTupleSource_value
    (M : Prestructure.{0, 0, 0, v} (nakanoSignature parameters))
    (parameter : ∀ r, Names r → M.Carrier r) (a : M.Assignment Γ) :
    ∀ {s : BallRadius} (source : TupleVariableSource (L := nakanoSignature parameters) Γ Names s),
      (reductTupleSource source).value ((banachLatticeLanguageInclusion parameters).reduct M) parameter a =
        source.value M parameter a
  | _, .variable var => reductVariable_lookup M a var
  | _, .parameter _p => rfl

/-- Retain EVERY original parameter name and object index while replacing
only the formula body by a reduct formula on the same finite context. -/
def withBanachLatticeBody
    (φ : ParameterizedFormula (nakanoSignature parameters) Names Γ)
    (ψ : Formula banachLatticeSignature φ.formulaDomain) :
    ParameterizedFormula banachLatticeSignature Names Γ where
  formulaArity := φ.formulaArity
  formulaDomain := φ.formulaDomain
  source j := reductTupleSource (φ.source j)
  formula := ψ

theorem assignment_withBanachLatticeBody
    (M : Prestructure.{0, 0, 0, v} (nakanoSignature parameters))
    (φ : ParameterizedFormula (nakanoSignature parameters) Names Γ)
    (ψ : Formula banachLatticeSignature φ.formulaDomain)
    (parameter : ∀ r, Names r → M.Carrier r) (a : M.Assignment Γ) :
    (withBanachLatticeBody φ ψ).assignment ((banachLatticeLanguageInclusion parameters).reduct M) parameter a =
      φ.assignment M parameter a := by
  funext j
  exact reductTupleSource_value M parameter a (φ.source j)

/-- Parameter-free approximation on all contexts supplies ONE reduct
parameterized formula uniformly over ALL copied parameter assignments. -/
theorem uniformParameterReductFormulas_of_nakano_uniformReductFormulas
    (M : Prestructure.{0, 0, 0, v} (nakanoSignature parameters))
    (happrox : (banachLatticeLanguageInclusion parameters).HasUniformReductFormulas M) :
    (banachLatticeLanguageInclusion parameters).HasUniformParameterReductFormulas
      (Γ := Γ) (Names := Names) M := by
  intro φ ε hε
  obtain ⟨ψ, hψ⟩ := happrox φ.formulaDomain φ.formula ε hε
  refine ⟨withBanachLatticeBody φ ψ, ?_⟩
  intro parameter a
  change dist (ψ.realize ((banachLatticeLanguageInclusion parameters).reduct M)
    ((withBanachLatticeBody φ ψ).assignment _ parameter a))
      (φ.formula.realize M (φ.assignment M parameter a)) < ε
  rw [assignment_withBanachLatticeBody]
  exact hψ (φ.assignment M parameter a)

/-- In the ACTUAL same-sort languages, ambient nondividing agrees under
all-context uniform approximation. The remaining concrete modular
approximation and full all-elementary-extension transfer are separate. -/
theorem nakano_doesNotDivideOver_iff_banachLatticeReduct
    (M : Prestructure.{0, 0, 0, v} (nakanoSignature parameters))
    (happrox : (banachLatticeLanguageInclusion parameters).HasUniformReductFormulas M)
    {Base : BallRadius → Type t} (base : ∀ r, Base r → M.Carrier r)
    {parameter : ∀ r, Names r → M.Carrier r}
    (p : CompleteTypeSpace M parameter Γ) :
    DoesNotDivideOver base p ↔
      DoesNotDivideOver (M := (banachLatticeLanguageInclusion parameters).reduct M) base
        ((banachLatticeLanguageInclusion parameters).restrictType M (fun _ a => a) parameter p) := by
  let I := banachLatticeLanguageInclusion parameters
  have hparam := uniformParameterReductFormulas_of_nakano_uniformReductFormulas
    (Γ := Γ) (Names := Names) M happrox
  constructor
  · intro hnd copies hzero hind
    have hind' : IsIndiscernibleOver (M := M) base copies :=
      (I.isIndiscernibleOver_iff_of_uniformReductFormulas M (fun r => ⟨r, rfl⟩)
        happrox base copies).mp hind
    exact (I.realizingCopies_iff_of_uniformParameterReductFormulas (Γ := Γ) M hparam p copies).mp
      (hnd copies hzero hind')
  · intro hnd
    exact I.doesNotDivideOver_of_reduct (Γ := Γ) M hparam base p hnd

end
end ConditionalKernelsNondividing
