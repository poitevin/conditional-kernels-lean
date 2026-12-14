import ContinuousLogic.Types.Topology

/-! Formula and type restriction along a map of continuous signatures. -/

namespace ContinuousLogic

noncomputable section

universe u v w u' v' w' x y z

/-- A map of sorts and symbols preserving the signature's metric bounds and continuity moduli. -/
structure SignatureMorphism (L : Signature.{u, v, w}) (K : Signature.{u', v', w'}) where
  sort : L.SortType → K.SortType
  func : ∀ {arity domain codomain}, L.Function (arity := arity) domain codomain →
    K.Function (sort ∘ domain) (sort codomain)
  pred : ∀ {arity domain}, L.Predicate (arity := arity) domain → K.Predicate (sort ∘ domain)
  metricBound_eq (s) : K.metricBound (sort s) = L.metricBound s
  functionModulus_eq : ∀ {arity domain codomain} (f : L.Function (arity := arity) domain codomain),
    K.functionModulus (func f) = L.functionModulus f
  predicateModulus_eq : ∀ {arity domain} (r : L.Predicate (arity := arity) domain),
    K.predicateModulus (pred r) = L.predicateModulus r

namespace SignatureMorphism

variable {L : Signature.{u, v, w}} {K : Signature.{u', v', w'}} (I : SignatureMorphism L K)
  {n m : ℕ} {Γ : Context L n} {Δ : Context K m}

/-- Read a model through the given map of symbols and sorts. -/
def reduct (P : Prestructure.{u', v', w', x} K) : Prestructure.{u, v, w, x} L where
  Carrier s := P.Carrier (I.sort s)
  carrierNonempty s := P.carrierNonempty (I.sort s)
  carrierPseudoMetric s := P.carrierPseudoMetric (I.sort s)
  diameter_le s p q := I.metricBound_eq s ▸ P.diameter_le (I.sort s) p q
  functionInterpretation f := P.functionInterpretation (I.func f)
  predicateInterpretation r := P.predicateInterpretation (I.pred r)
  function_control f a b := I.functionModulus_eq f ▸ P.function_control (I.func f) a b
  predicate_control r a b := I.predicateModulus_eq r ▸ P.predicate_control (I.pred r) a b

/-- Regard a variable as a variable in the mapped context. -/
def liftVariable : {s : L.SortType} → Context.Variable Γ s →
    Context.Variable (I.sort ∘ Γ) (I.sort s)
  | _, .ofIndex j => .ofIndex j

private abbrev Translation (Γ : Context L n) (Δ : Context K m) :=
  ∀ {s : L.SortType}, Context.Variable Γ s → Term K Δ (I.sort s)

private def translateTerm (ρ : Translation I Γ Δ) :
    {s : L.SortType} → Term L Γ s → Term K Δ (I.sort s)
  | _, .variable v => ρ v
  | _, .func f args => .func (I.func f) (fun j => translateTerm ρ (args j))

private def liftTranslation (s : L.SortType) (ρ : Translation I Γ Δ) :
    Translation I (Context.cons s Γ) (Context.cons (I.sort s) Δ) :=
  fun v => match v with
  | .ofIndex j =>
    Fin.cases (.variable (.ofIndex 0))
      (fun i => (ρ (.ofIndex i)).rename (Context.Renaming.weaken (I.sort s))) j

private def translateFormula {n m : ℕ} {Γ : Context L n} {Δ : Context K m}
    (ρ : Translation I Γ Δ) : Formula L Γ → Formula K Δ
  | .distance t t' => .distance (translateTerm I ρ t) (translateTerm I ρ t')
  | .predicate r args => .predicate (I.pred r) (fun j => translateTerm I ρ (args j))
  | .constant r => .constant r
  | .connective gate children => .connective gate (fun j => translateFormula ρ (children j))
  | .iSup s body => .iSup (I.sort s) (translateFormula (liftTranslation I s ρ) body)
  | .iInf s body => .iInf (I.sort s) (translateFormula (liftTranslation I s ρ) body)

/-- Translate a formula by mapping its sorts and symbols. -/
def liftFormula (f : Formula L Γ) : Formula K (I.sort ∘ Γ) :=
  translateFormula I (fun v => .variable (I.liftVariable v)) f

/-- Translate a formula into any typed context by specifying the image
term of each original variable. This avoids artificial context casts. -/
def liftFormulaWithVariables
    (ρ : ∀ {s : L.SortType}, Context.Variable Γ s → Term K Δ (I.sort s))
    (f : Formula L Γ) : Formula K Δ :=
  translateFormula I ρ f

variable (P : Prestructure.{u', v', w', x} K) (b : P.Assignment Δ)

private def realizeTranslation (ρ : Translation I Γ Δ) : (I.reduct P).Assignment Γ :=
  fun j => (ρ (.ofIndex j)).realize P b

private theorem realize_translateTerm (ρ : Translation I Γ Δ) {s : L.SortType} (t : Term L Γ s) :
    (translateTerm I ρ t).realize P b = t.realize (I.reduct P) (realizeTranslation I P b ρ) := by
  induction t with
  | «variable» v =>
    cases v
    rfl
  | func f args ih => exact congrArg (P.functionInterpretation (I.func f)) (funext ih)

private theorem realize_liftTranslation (s : L.SortType) (ρ : Translation I Γ Δ)
    (c : P.Carrier (I.sort s)) :
    realizeTranslation I P (Fin.cons c b) (liftTranslation I s ρ) =
      Fin.cons c (realizeTranslation I P b ρ) := by
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j => exact (ρ (.ofIndex j)).realize_rename_weaken P (I.sort s) c b

private theorem realize_translateFormula (ρ : Translation I Γ Δ) (f : Formula L Γ) :
    (translateFormula I ρ f).realize P b = f.realize (I.reduct P) (realizeTranslation I P b ρ) := by
  induction f generalizing m with
  | distance t t' =>
    simp only [translateFormula, Formula.realize, realize_translateTerm]
    apply Subtype.ext
    simp only [normalizedDistance_coe, I.metricBound_eq]
    rfl
  | predicate r args =>
    simp only [translateFormula, Formula.realize]
    exact congrArg (P.predicateInterpretation (I.pred r))
      (funext fun j => realize_translateTerm I P b ρ (args j))
  | constant r => rfl
  | connective gate children ih =>
    exact congrArg (fun values => gate values) (funext fun j => ih j b ρ)
  | iSup s body ih =>
    simp only [translateFormula, Formula.realize]
    apply iSup_congr
    intro c
    rw [ih, realize_liftTranslation]
  | iInf s body ih =>
    simp only [translateFormula, Formula.realize]
    apply iInf_congr
    intro c
    rw [ih, realize_liftTranslation]

@[simp]
theorem realize_liftFormula (f : Formula L Γ) (a : (I.reduct P).Assignment Γ) :
    (I.liftFormula f).realize P a = f.realize (I.reduct P) a :=
  realize_translateFormula I P _ _ f

/-- The general variable translation preserves formula values in the reduct. -/
theorem realize_liftFormulaWithVariables
    (ρ : ∀ {s : L.SortType}, Context.Variable Γ s → Term K Δ (I.sort s))
    (f : Formula L Γ) (a : P.Assignment Δ) :
    (I.liftFormulaWithVariables ρ f).realize P a =
      f.realize (I.reduct P) (fun j => (ρ (.ofIndex j)).realize P a) :=
  realize_translateFormula I P a ρ f

private theorem lookup_liftVariable {s : L.SortType} (v : Context.Variable Γ s)
    (a : (I.reduct P).Assignment Γ) :
    Context.Variable.lookup (L := K) (Γ := I.sort ∘ Γ) (Carrier := P.Carrier) a (I.liftVariable v) =
      v.lookup a := by
  cases v
  rfl

variable {Names : L.SortType → Type y} {OtherNames : K.SortType → Type z}

/-- Translate a parameterized formula along the sort map and a compatible map of names. -/
def liftParameterizedFormula (name : ∀ s, Names s → OtherNames (I.sort s))
    (f : ParameterizedFormula L Names Γ) : ParameterizedFormula K OtherNames (I.sort ∘ Γ) where
  formulaArity := f.formulaArity
  formulaDomain := I.sort ∘ f.formulaDomain
  source j := match f.source j with
    | .variable v => .variable (I.liftVariable v)
    | .parameter p => .parameter (name _ p)
  formula := I.liftFormula f.formula

@[simp]
theorem value_liftParameterizedFormula (name : ∀ s, Names s → OtherNames (I.sort s))
    (f : ParameterizedFormula L Names Γ) (parameter : ∀ s, OtherNames s → P.Carrier s)
    (a : (I.reduct P).Assignment Γ) :
    (I.liftParameterizedFormula name f).value P parameter a =
      f.value (I.reduct P) (fun s p => parameter (I.sort s) (name s p)) a := by
  rw [ParameterizedFormula.value, ParameterizedFormula.value, liftParameterizedFormula, realize_liftFormula]
  apply congrArg (f.formula.realize (I.reduct P))
  funext j
  cases h : f.source j with
  | «variable» v =>
    simpa only [ParameterizedFormula.assignment, h, TupleVariableSource.value] using lookup_liftVariable I P v a
  | parameter p => simp only [ParameterizedFormula.assignment, h, TupleVariableSource.value, Function.comp_apply]

/-- Keep only the typed formula coordinates named in the original signature. -/
def restrictProfile (name : ∀ s, Names s → OtherNames (I.sort s))
    (p : CompleteTypeProfile K OtherNames (I.sort ∘ Γ)) : CompleteTypeProfile L Names Γ :=
  fun f => p (I.liftParameterizedFormula name f)

theorem continuous_restrictProfile (name : ∀ s, Names s → OtherNames (I.sort s)) :
    Continuous (I.restrictProfile (Γ := Γ) name) :=
  continuous_pi fun f => continuous_apply (I.liftParameterizedFormula name f)

/-- Restrict a type to the original signature and the indicated parameters. -/
def restrictType (name : ∀ s, Names s → OtherNames (I.sort s))
    (parameter : ∀ s, OtherNames s → P.Carrier s)
    (q : CompleteTypeSpace P parameter (I.sort ∘ Γ)) :
    CompleteTypeSpace (I.reduct P) (fun s p => parameter (I.sort s) (name s p)) Γ := by
  let source := realizedCompleteTypeProfile P parameter (domain := I.sort ∘ Γ)
  let target := realizedCompleteTypeProfile (I.reduct P) (fun s p => parameter (I.sort s) (name s p))
    (domain := Γ)
  have hmap : Set.MapsTo (I.restrictProfile name) (Set.range source) (Set.range target) := by
    rintro p ⟨a, rfl⟩
    refine ⟨a, funext fun f => ?_⟩
    exact (I.value_liftParameterizedFormula P name f parameter a).symm
  exact ⟨I.restrictProfile name q.1, hmap.closure (I.continuous_restrictProfile name) q.2⟩

theorem continuous_restrictType (name : ∀ s, Names s → OtherNames (I.sort s))
    (parameter : ∀ s, OtherNames s → P.Carrier s) :
    Continuous (I.restrictType (Γ := Γ) P name parameter) :=
  ((I.continuous_restrictProfile name).comp continuous_subtype_val).subtype_mk _

end SignatureMorphism

end

end ContinuousLogic
