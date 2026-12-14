import ContinuousLogic.Elementary.LowenheimSkolem
import Mathlib.Data.W.Cardinal

/-!
# Cardinal bounds for downward Löwenheim--Skolem hulls

This module proves that rational syntax has the conventional cardinality of
its primitive signature and propagates the resulting bound through every
witness stage.  The public endpoint gives each sort of a closed elementary
hull an explicit dense presentation of bounded cardinality.
-/

namespace ContinuousLogic

noncomputable section

universe u v w x

open Cardinal

namespace CardinalSyntax

variable {L : Signature.{u, v, w}}

/-- Node labels for the finitely branching tree encoding of a typed term. -/
inductive TermTreeLabel (L : Signature.{u, v, w}) {arity : ℕ}
    (context : Context L arity) where
  | variable : Term.VariableSymbol context → TermTreeLabel L context
  | function : L.FunctionSymbol → TermTreeLabel L context

/-- The children of a term-tree node. -/
def TermTreeBranch {arity : ℕ} {context : Context L arity} :
    TermTreeLabel L context → Type (max u v)
  | .variable _ => ULift.{max u v} (Fin 0)
  | .function ⟨symbolArity, _, _, _⟩ =>
      ULift.{max u v} (Fin symbolArity)

instance {arity : ℕ} {context : Context L arity}
    (label : TermTreeLabel L context) : Finite (TermTreeBranch label) := by
  cases label with
  | «variable» var =>
      change Finite (ULift (Fin 0))
      infer_instance
  | function symbol =>
      rcases symbol with ⟨symbolArity, domain, codomain, symbol⟩
      change Finite (ULift (Fin symbolArity))
      infer_instance

namespace TermEncoding

/-- Encode a typed term as a finitely branching well-founded tree. -/
def treeCode {arity : ℕ} {context : Context L arity} {sort : L.SortType} :
    ContinuousLogic.Term L context sort →
      WType (@TermTreeBranch L arity context)
  | .variable var =>
      .mk (.variable ⟨_, var⟩) fun i ↦ Fin.elim0 i.down
  | .func symbol arguments =>
      .mk (.function ⟨_, _, _, symbol⟩) fun i ↦ treeCode (arguments i.down)

/-- The term-tree encoding is injective on every fixed typed fiber. -/
theorem treeCode_injective {arity : ℕ} {context : Context L arity}
    {sort : L.SortType} :
    Function.Injective
      (treeCode : ContinuousLogic.Term L context sort →
        WType (@TermTreeBranch L arity context)) := by
  intro first
  induction first with
  | «variable» var =>
      intro second equality
      cases second with
      | «variable» other =>
          simp only [treeCode] at equality
          injection equality with labels
          injection labels with bundled
          have hvariable : HEq var other :=
            (Sigma.mk.inj_iff.mp bundled).2
          cases eq_of_heq hvariable
          rfl
      | func symbol arguments =>
          simp only [treeCode] at equality
          cases equality
  | func symbol arguments induction =>
      intro second equality
      cases second with
      | «variable» other =>
          simp only [treeCode] at equality
          cases equality
      | @func symbolArity domain codomain otherSymbol otherArguments =>
          simp only [treeCode] at equality
          injection equality with labels children
          injection labels with symbols
          cases symbols
          apply congrArg (ContinuousLogic.Term.func symbol)
          funext i
          exact induction i (congrFun (eq_of_heq children) (ULift.up i))

/-- Cardinality of a typed term fiber is bounded by its finite-branching node
alphabet and `aleph_0`. -/
theorem card_le {arity : ℕ} {context : Context L arity}
    {sort : L.SortType} :
    #(ContinuousLogic.Term L context sort) ≤
      max #(TermTreeLabel L context) ℵ₀ :=
  (Cardinal.mk_le_of_injective treeCode_injective).trans
    WType.cardinalMk_le_max_aleph0_of_finite

end TermEncoding

/-- Node labels for a finitely branching tree encoding of rational formulas.
Atomic term tuples are stored as labels; only formula children are branches. -/
inductive FormulaTreeLabel (L : Signature.{u, v, w}) where
  | distance : L.SortType → L.TermSymbol → L.TermSymbol → FormulaTreeLabel L
  | predicate : L.PredicateSymbol → List L.TermSymbol → FormulaTreeLabel L
  | constant : ℚ → FormulaTreeLabel L
  | connective : (Σ arity : ℕ, RationalLatticeCode arity) → FormulaTreeLabel L
  | iSup : L.SortType → FormulaTreeLabel L
  | iInf : L.SortType → FormulaTreeLabel L

/-- The children of a rational-formula tree node. -/
def FormulaTreeBranch : FormulaTreeLabel L → Type (max u v w)
  | .distance _ _ _ => ULift.{max u v w} (Fin 0)
  | .predicate _ _ => ULift.{max u v w} (Fin 0)
  | .constant _ => ULift.{max u v w} (Fin 0)
  | .connective ⟨arity, _⟩ => ULift.{max u v w} (Fin arity)
  | .iSup _ => ULift.{max u v w} (Fin 1)
  | .iInf _ => ULift.{max u v w} (Fin 1)

instance (label : FormulaTreeLabel L) : Finite (FormulaTreeBranch label) := by
  cases label with
  | distance sort left right =>
      change Finite (ULift (Fin 0)); infer_instance
  | predicate symbol arguments =>
      change Finite (ULift (Fin 0)); infer_instance
  | constant value =>
      change Finite (ULift (Fin 0)); infer_instance
  | connective code =>
      rcases code with ⟨arity, code⟩
      change Finite (ULift (Fin arity)); infer_instance
  | iSup sort =>
      change Finite (ULift (Fin 1)); infer_instance
  | iInf sort =>
      change Finite (ULift (Fin 1)); infer_instance

namespace FormulaEncoding

/-- Encode a rational formula as a finitely branching well-founded tree. -/
def treeCode {arity : ℕ} {context : Context L arity} :
    RationalFormula L context → WType (@FormulaTreeBranch L)
  | .distance (sort := sort) left right =>
      .mk (.distance sort ⟨arity, context, sort, left⟩
        ⟨arity, context, sort, right⟩) fun i ↦ Fin.elim0 i.down
  | .predicate (symbolArity := symbolArity) (domain := domain) symbol arguments =>
      .mk (.predicate ⟨symbolArity, domain, symbol⟩
        (List.ofFn fun i ↦ ⟨arity, context, domain i, arguments i⟩))
        fun i ↦ Fin.elim0 i.down
  | .constant value =>
      .mk (.constant value) fun i ↦ Fin.elim0 i.down
  | .connective (connectiveArity := connectiveArity) code children =>
      .mk (.connective ⟨connectiveArity, code⟩)
        fun i ↦ treeCode (children i.down)
  | .iSup sort body =>
      .mk (.iSup sort) fun _ ↦ treeCode body
  | .iInf sort body =>
      .mk (.iInf sort) fun _ ↦ treeCode body

/-- The formula-tree encoding is injective on every fixed typed fiber. -/
theorem treeCode_injective {arity : ℕ} {context : Context L arity} :
    Function.Injective
      (treeCode : RationalFormula L context →
        WType (@FormulaTreeBranch L)) := by
  intro first
  induction first with
  | distance left right =>
      intro second equality
      cases second with
      | distance otherLeft otherRight =>
          simp only [treeCode] at equality
          injection equality with labels
          injection labels with sorts leftTerms rightTerms
          cases sorts
          cases L.termSymbol_mk_injective leftTerms
          cases L.termSymbol_mk_injective rightTerms
          rfl
      | predicate symbol arguments => simp only [treeCode] at equality; cases equality
      | constant value => simp only [treeCode] at equality; cases equality
      | connective code children => simp only [treeCode] at equality; cases equality
      | iSup sort body => simp only [treeCode] at equality; cases equality
      | iInf sort body => simp only [treeCode] at equality; cases equality
  | @predicate formulaArity formulaContext symbolArity domain symbol arguments =>
      intro second equality
      cases second with
      | distance left right => simp only [treeCode] at equality; cases equality
      | predicate otherSymbol otherArguments =>
          simp only [treeCode] at equality
          injection equality with labels
          injection labels with symbols argumentLists
          cases symbols
          have bundledArguments :
              (fun i ↦ (⟨formulaArity, formulaContext, domain i, arguments i⟩ :
                L.TermSymbol)) =
              (fun i ↦ (⟨formulaArity, formulaContext, domain i, otherArguments i⟩ :
                L.TermSymbol)) :=
            List.ofFn_injective argumentLists
          apply congrArg (RationalFormula.predicate symbol)
          funext i
          exact L.termSymbol_mk_injective (congrFun bundledArguments i)
      | constant value => simp only [treeCode] at equality; cases equality
      | connective code children => simp only [treeCode] at equality; cases equality
      | iSup sort body => simp only [treeCode] at equality; cases equality
      | iInf sort body => simp only [treeCode] at equality; cases equality
  | constant value =>
      intro second equality
      cases second with
      | distance left right => simp only [treeCode] at equality; cases equality
      | predicate symbol arguments => simp only [treeCode] at equality; cases equality
      | constant other =>
          simp only [treeCode] at equality
          injection equality with labels
          injection labels with values
          cases values
          rfl
      | connective code children => simp only [treeCode] at equality; cases equality
      | iSup sort body => simp only [treeCode] at equality; cases equality
      | iInf sort body => simp only [treeCode] at equality; cases equality
  | connective code children induction =>
      intro second equality
      cases second with
      | distance left right => simp only [treeCode] at equality; cases equality
      | predicate symbol arguments => simp only [treeCode] at equality; cases equality
      | constant value => simp only [treeCode] at equality; cases equality
      | connective otherCode otherChildren =>
          simp only [treeCode] at equality
          injection equality with labels childTrees
          injection labels with codes
          cases codes
          apply congrArg (RationalFormula.connective code)
          funext i
          exact induction i (congrFun (eq_of_heq childTrees) (ULift.up i))
      | iSup sort body => simp only [treeCode] at equality; cases equality
      | iInf sort body => simp only [treeCode] at equality; cases equality
  | iSup sort body induction =>
      intro second equality
      cases second with
      | distance left right => simp only [treeCode] at equality; cases equality
      | predicate symbol arguments => simp only [treeCode] at equality; cases equality
      | constant value => simp only [treeCode] at equality; cases equality
      | connective code children => simp only [treeCode] at equality; cases equality
      | iSup otherSort otherBody =>
          simp only [treeCode] at equality
          injection equality with labels childTrees
          injection labels with sorts
          cases sorts
          cases induction (congrFun childTrees (ULift.up 0))
          rfl
      | iInf otherSort otherBody => simp only [treeCode] at equality; cases equality
  | iInf sort body induction =>
      intro second equality
      cases second with
      | distance left right => simp only [treeCode] at equality; cases equality
      | predicate symbol arguments => simp only [treeCode] at equality; cases equality
      | constant value => simp only [treeCode] at equality; cases equality
      | connective code children => simp only [treeCode] at equality; cases equality
      | iSup otherSort otherBody => simp only [treeCode] at equality; cases equality
      | iInf otherSort otherBody =>
          simp only [treeCode] at equality
          injection equality with labels childTrees
          injection labels with sorts
          cases sorts
          cases induction (congrFun childTrees (ULift.up 0))
          rfl

/-- Cardinality of a rational-formula fiber is bounded by its finite-
branching node alphabet and `aleph_0`. -/
theorem card_le {arity : ℕ} {context : Context L arity} :
    #(RationalFormula L context) ≤ max #(FormulaTreeLabel L) ℵ₀ :=
  (Cardinal.mk_le_of_injective treeCode_injective).trans
    WType.cardinalMk_le_max_aleph0_of_finite

end FormulaEncoding

/-- The finite-context index of a rational formula. -/
def FormulaContext (L : Signature.{u, v, w}) :=
  Σ arity : ℕ, Context L arity

/-- Universe-lifted finite contexts, aligned with the common syntax alphabet. -/
def LiftedFormulaContext (L : Signature.{u, v, w}) :=
  ULift.{max u v w} (FormulaContext L)

/-- Rational formulas bundled with their finite typed contexts. -/
def RationalFormulaSymbol (L : Signature.{u, v, w}) :=
  Σ arity : ℕ, Σ context : Context L arity, RationalFormula L context

/-- A single alphabet containing all labels needed by the Skolem-hull
cardinality argument. -/
inductive SkolemAlphabet (L : Signature.{u, v, w}) where
  | sort : L.SortType → SkolemAlphabet L
  | function : L.FunctionSymbol → SkolemAlphabet L
  | formula : FormulaTreeLabel L → SkolemAlphabet L

/-- The cardinal assigned to a language for the downward LS construction. -/
def languageCardinal (L : Signature.{u, v, w}) : Cardinal :=
  max ℵ₀ #(SkolemAlphabet L)

theorem aleph0_le_languageCardinal (L : Signature.{u, v, w}) :
    ℵ₀ ≤ languageCardinal L :=
  le_max_left _ _

theorem mk_skolemAlphabet_le_languageCardinal (L : Signature.{u, v, w}) :
    #(SkolemAlphabet L) ≤ languageCardinal L :=
  le_max_right _ _

/-- Encode a typed finite context as a list in the common language alphabet. -/
def contextCode : LiftedFormulaContext L → List (SkolemAlphabet L)
  | ⟨⟨_, context⟩⟩ =>
      List.map SkolemAlphabet.sort (List.ofFn context)

theorem contextCode_injective : Function.Injective (@contextCode L) := by
  rintro ⟨⟨firstArity, first⟩⟩ ⟨⟨secondArity, second⟩⟩ equality
  have labelInjective : Function.Injective (SkolemAlphabet.sort (L := L)) := by
    intro first second h
    injection h
  have tupleEquality : List.ofFn first = List.ofFn second :=
    labelInjective.list_map equality
  cases List.ofFn_inj'.mp tupleEquality
  rfl

theorem formulaContext_card_le :
    #(LiftedFormulaContext L) ≤ languageCardinal L := by
  calc
    #(LiftedFormulaContext L) ≤ #(List (SkolemAlphabet L)) :=
      Cardinal.mk_le_of_injective contextCode_injective
    _ ≤ max ℵ₀ #(SkolemAlphabet L) := Cardinal.mk_list_le_max _
    _ = languageCardinal L := rfl

/-- Encode a bundled rational formula by its context and formula tree. -/
def rationalFormulaSymbolCode : RationalFormulaSymbol L →
    LiftedFormulaContext L × WType (@FormulaTreeBranch L)
  | ⟨arity, context, formula⟩ =>
      (ULift.up ⟨arity, context⟩, FormulaEncoding.treeCode formula)

theorem rationalFormulaSymbolCode_injective :
    Function.Injective (@rationalFormulaSymbolCode L) := by
  rintro ⟨firstArity, firstContext, firstFormula⟩
    ⟨secondArity, secondContext, secondFormula⟩ equality
  injection equality with contexts trees
  cases contexts
  cases FormulaEncoding.treeCode_injective trees
  rfl

theorem formulaTree_card_le_languageCardinal :
    #(WType (@FormulaTreeBranch L)) ≤ languageCardinal L := by
  refine WType.cardinalMk_le_max_aleph0_of_finite.trans ?_
  apply max_le
  · exact (Cardinal.mk_le_of_injective
      (fun first second equality ↦ SkolemAlphabet.formula.inj equality)).trans
      (mk_skolemAlphabet_le_languageCardinal L)
  · exact aleph0_le_languageCardinal L

/-- The total rational-formula family has cardinal at most the language
cardinal. -/
theorem rationalFormulaSymbol_card_le :
    #(RationalFormulaSymbol L) ≤ languageCardinal L := by
  refine (Cardinal.mk_le_of_injective rationalFormulaSymbolCode_injective).trans ?_
  rw [Cardinal.mk_prod]
  exact (Cardinal.mul_le_max _ _).trans <|
    max_le (max_le
      (by simpa only [Cardinal.lift_id] using formulaContext_card_le (L := L))
      (by simpa only [Cardinal.lift_id] using
        formulaTree_card_le_languageCardinal (L := L)))
      (aleph0_le_languageCardinal L)

end CardinalSyntax

namespace CardinalBounds

universe z

open Cardinal

theorem mk_sum_le {A B : Type z} {κ : Cardinal.{z}}
    (hκ : ℵ₀ ≤ κ) (hA : #A ≤ κ) (hB : #B ≤ κ) : #(A ⊕ B) ≤ κ := by
  rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
  exact Cardinal.add_le_of_le hκ hA hB

theorem mk_prod_le {A B : Type z} {κ : Cardinal.{z}}
    (hκ : ℵ₀ ≤ κ) (hA : #A ≤ κ) (hB : #B ≤ κ) : #(A × B) ≤ κ := by
  rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
  exact (Cardinal.mul_le_max _ _).trans (max_le (max_le hA hB) hκ)

theorem mk_list_le {A : Type z} {κ : Cardinal.{z}}
    (hκ : ℵ₀ ≤ κ) (hA : #A ≤ κ) : #(List A) ≤ κ :=
  (Cardinal.mk_list_le_max A).trans (max_le hκ hA)

end CardinalBounds

/-- A concrete dense presentation of a topological space by at most `kappa`
many named points.  This is the cardinal interface used for density bounds;
it avoids choosing a particular definition of density character. -/
structure DensePresentationAtMost.{z, y} (X : Type z)
    [TopologicalSpace X] (kappa : Cardinal.{y}) where
  Index : Type y
  point : Index → X
  card_le : #Index ≤ kappa
  denseRange : DenseRange point

namespace SignatureCardinal

open Cardinal

variable {L : Signature.{u, v, w}}

/-- The total primitive-symbol alphabet of a many-sorted signature. -/
inductive Alphabet (L : Signature.{u, v, w}) where
  | sort : L.SortType → Alphabet L
  | function : L.FunctionSymbol → Alphabet L
  | predicate : L.PredicateSymbol → Alphabet L

/-- The conventional infinite cardinal of a continuous signature. -/
def cardinal (L : Signature.{u, v, w}) : Cardinal :=
  max ℵ₀ #(Alphabet L)

theorem aleph0_le (L : Signature.{u, v, w}) : ℵ₀ ≤ cardinal L :=
  le_max_left _ _

theorem sort_card_le : #(ULift.{max u v w} L.SortType) ≤ cardinal L := by
  refine (Cardinal.mk_le_of_injective
    (f := fun sort : ULift.{max u v w} L.SortType ↦
      Alphabet.sort sort.down) ?_).trans (le_max_right _ _)
  intro first second equality
  injection equality with sorts
  cases first
  cases second
  cases sorts
  rfl

theorem function_card_le :
    #(ULift.{max u v w} L.FunctionSymbol) ≤ cardinal L := by
  refine (Cardinal.mk_le_of_injective
    (f := fun symbol : ULift.{max u v w} L.FunctionSymbol ↦
      Alphabet.function symbol.down) ?_).trans (le_max_right _ _)
  intro first second equality
  injection equality with symbols
  cases first
  cases second
  cases symbols
  rfl

theorem predicate_card_le :
    #(ULift.{max u v w} L.PredicateSymbol) ≤ cardinal L := by
  refine (Cardinal.mk_le_of_injective
    (f := fun symbol : ULift.{max u v w} L.PredicateSymbol ↦
      Alphabet.predicate symbol.down) ?_).trans (le_max_right _ _)
  intro first second equality
  injection equality with symbols
  cases first
  cases second
  cases symbols
  rfl

/-- Node labels for an untyped tree encoding of all typed terms. -/
inductive RawTermTreeLabel (L : Signature.{u, v, w}) where
  | variable : ULift.{max u v w} ℕ → RawTermTreeLabel L
  | function : ULift.{max u v w} L.FunctionSymbol → RawTermTreeLabel L

def RawTermTreeBranch : RawTermTreeLabel L → Type (max u v w)
  | .variable _ => ULift.{max u v w} (Fin 0)
  | .function ⟨⟨arity, _, _, _⟩⟩ => ULift.{max u v w} (Fin arity)

instance (label : RawTermTreeLabel L) : Finite (RawTermTreeBranch label) := by
  cases label with
  | «variable» index => change Finite (ULift (Fin 0)); infer_instance
  | function symbol =>
      rcases symbol with ⟨⟨arity, domain, codomain, symbol⟩⟩
      change Finite (ULift (Fin arity)); infer_instance

def rawTermTreeLabelCode : RawTermTreeLabel L →
    ULift.{max u v w} ℕ ⊕ ULift.{max u v w} L.FunctionSymbol
  | .variable index => .inl index
  | .function symbol => .inr symbol

theorem rawTermTreeLabelCode_injective :
    Function.Injective (@rawTermTreeLabelCode L) := by
  intro first second equality
  cases first <;> cases second <;> simp_all [rawTermTreeLabelCode]

theorem rawTermTreeLabel_card_le :
    #(RawTermTreeLabel L) ≤ cardinal L := by
  refine (Cardinal.mk_le_of_injective
    rawTermTreeLabelCode_injective).trans ?_
  exact CardinalBounds.mk_sum_le (aleph0_le L)
    (Cardinal.mk_le_aleph0.trans (aleph0_le L)) function_card_le

namespace RawTermEncoding

def treeCode {arity : ℕ} {context : Context L arity} {sort : L.SortType} :
    ContinuousLogic.Term L context sort → WType (@RawTermTreeBranch L)
  | .variable var =>
      .mk (.variable (ULift.up
        (Term.VariableSymbol.index ⟨_, var⟩))) fun i ↦ Fin.elim0 i.down
  | .func symbol arguments =>
      .mk (.function (ULift.up ⟨_, _, _, symbol⟩))
        fun i ↦ treeCode (arguments i.down)

theorem treeCode_injective {arity : ℕ} {context : Context L arity}
    {sort : L.SortType} :
    Function.Injective
      (treeCode : ContinuousLogic.Term L context sort →
        WType (@RawTermTreeBranch L)) := by
  intro first
  induction first with
  | «variable» var =>
      intro second equality
      cases second with
      | «variable» other =>
          simp only [treeCode] at equality
          injection equality with labels
          injection labels with indices
          have bundled :
              (⟨_, var⟩ : Term.VariableSymbol context) = ⟨_, other⟩ :=
            Term.VariableSymbol.index_injective
              (Fin.val_injective (ULift.up_injective indices))
          have hvariable : HEq var other := (Sigma.mk.inj_iff.mp bundled).2
          cases eq_of_heq hvariable
          rfl
      | func symbol arguments =>
          simp only [treeCode] at equality
          injection equality with labels
          cases labels
  | func symbol arguments induction =>
      intro second equality
      cases second with
      | «variable» other =>
          simp only [treeCode] at equality
          injection equality with labels
          cases labels
      | @func symbolArity domain codomain otherSymbol otherArguments =>
          simp only [treeCode] at equality
          injection equality with labels children
          injection labels with symbols
          cases symbols
          apply congrArg (ContinuousLogic.Term.func symbol)
          funext i
          exact induction i (congrFun (eq_of_heq children) (ULift.up i))

end RawTermEncoding

/-- A universe-aligned code for a total typed term. -/
def TotalTermCode (L : Signature.{u, v, w}) :=
  List (ULift.{max u v w} L.SortType) ×
    (ULift.{max u v w} L.SortType × WType (@RawTermTreeBranch L))

def totalTermCode : L.TermSymbol → TotalTermCode L
  | ⟨_, context, sort, term⟩ =>
      (List.ofFn fun i ↦ ULift.up (context i),
        ULift.up sort, RawTermEncoding.treeCode term)

theorem totalTermCode_injective : Function.Injective (@totalTermCode L) := by
  rintro ⟨firstArity, firstContext, firstSort, firstTerm⟩
    ⟨secondArity, secondContext, secondSort, secondTerm⟩ equality
  injection equality with contextLists tails
  injection tails with sorts trees
  have contextsSigma :
      (⟨firstArity, firstContext⟩ : Σ arity, Context L arity) =
        ⟨secondArity, secondContext⟩ := by
    apply List.ofFn_inj'.mp
    have := congrArg
      (List.map fun sort : ULift.{max u v w} L.SortType ↦ sort.down)
      contextLists
    simpa only [List.map_ofFn, ULift.down_up] using this
  cases contextsSigma
  cases ULift.up_injective sorts
  cases RawTermEncoding.treeCode_injective trees
  rfl

def liftedTotalTermCode : ULift.{max u v w} L.TermSymbol → TotalTermCode L
  | ⟨term⟩ => totalTermCode term

theorem liftedTotalTermCode_injective :
    Function.Injective (@liftedTotalTermCode L) := by
  rintro ⟨first⟩ ⟨second⟩ equality
  cases totalTermCode_injective equality
  rfl

theorem rawTermTree_card_le :
    #(WType (@RawTermTreeBranch L)) ≤ cardinal L := by
  refine WType.cardinalMk_le_max_aleph0_of_finite.trans ?_
  exact max_le rawTermTreeLabel_card_le (aleph0_le L)

theorem termSymbol_card_le :
    #(ULift.{max u v w} L.TermSymbol) ≤ cardinal L := by
  refine (Cardinal.mk_le_of_injective
    liftedTotalTermCode_injective).trans ?_
  have hcontext : #(List (ULift.{max u v w} L.SortType)) ≤ cardinal L :=
    CardinalBounds.mk_list_le (aleph0_le L) sort_card_le
  have htail :
      #(ULift.{max u v w} L.SortType ×
        WType (@RawTermTreeBranch L)) ≤ cardinal L :=
    CardinalBounds.mk_prod_le (aleph0_le L) sort_card_le rawTermTree_card_le
  exact CardinalBounds.mk_prod_le (aleph0_le L) hcontext htail

/-- Universe-aligned code for a formula-tree label. -/
def FormulaTreeLabelCode (L : Signature.{u, v, w}) :=
  (ULift.{max u v w} L.SortType ×
      (ULift.{max u v w} L.TermSymbol ×
        ULift.{max u v w} L.TermSymbol)) ⊕
    ((ULift.{max u v w} L.PredicateSymbol ×
        List (ULift.{max u v w} L.TermSymbol)) ⊕
      (ULift.{max u v w} ℚ ⊕
        (ULift.{max u v w} (Σ arity : ℕ, RationalLatticeCode arity) ⊕
          (ULift.{max u v w} L.SortType ⊕
            ULift.{max u v w} L.SortType))))

def formulaTreeLabelCode : CardinalSyntax.FormulaTreeLabel L →
    FormulaTreeLabelCode L
  | .distance sort left right =>
      .inl (ULift.up sort, ULift.up left, ULift.up right)
  | .predicate symbol arguments =>
      .inr (.inl (ULift.up symbol, arguments.map ULift.up))
  | .constant value => .inr (.inr (.inl (ULift.up value)))
  | .connective code => .inr (.inr (.inr (.inl (ULift.up code))))
  | .iSup sort => .inr (.inr (.inr (.inr (.inl (ULift.up sort)))))
  | .iInf sort => .inr (.inr (.inr (.inr (.inr (ULift.up sort)))))

def formulaTreeLabelCodeDecode : FormulaTreeLabelCode L →
    CardinalSyntax.FormulaTreeLabel L
  | .inl (sort, left, right) =>
      .distance sort.down left.down right.down
  | .inr (.inl (symbol, arguments)) =>
      .predicate symbol.down (arguments.map ULift.down)
  | .inr (.inr (.inl value)) => .constant value.down
  | .inr (.inr (.inr (.inl code))) => .connective code.down
  | .inr (.inr (.inr (.inr (.inl sort)))) => .iSup sort.down
  | .inr (.inr (.inr (.inr (.inr sort)))) => .iInf sort.down

theorem formulaTreeLabelCode_injective :
    Function.Injective (@formulaTreeLabelCode L) := by
  apply Function.LeftInverse.injective (g := formulaTreeLabelCodeDecode)
  intro label
  cases label <;>
    simp [formulaTreeLabelCode, formulaTreeLabelCodeDecode, List.map_map,
      Function.comp_def]

theorem formulaTreeLabel_card_le :
    #(CardinalSyntax.FormulaTreeLabel L) ≤ cardinal L := by
  refine (Cardinal.mk_le_of_injective
    formulaTreeLabelCode_injective).trans ?_
  have htermPair :
      #(ULift.{max u v w} L.TermSymbol ×
        ULift.{max u v w} L.TermSymbol) ≤ cardinal L :=
    CardinalBounds.mk_prod_le (aleph0_le L)
      termSymbol_card_le termSymbol_card_le
  have hdistance :
      #(ULift.{max u v w} L.SortType ×
        (ULift.{max u v w} L.TermSymbol ×
          ULift.{max u v w} L.TermSymbol)) ≤ cardinal L :=
    CardinalBounds.mk_prod_le (aleph0_le L) sort_card_le htermPair
  have htermList : #(List (ULift.{max u v w} L.TermSymbol)) ≤ cardinal L :=
    CardinalBounds.mk_list_le (aleph0_le L) termSymbol_card_le
  have hpredicate :
      #(ULift.{max u v w} L.PredicateSymbol ×
        List (ULift.{max u v w} L.TermSymbol)) ≤ cardinal L :=
    CardinalBounds.mk_prod_le (aleph0_le L) predicate_card_le htermList
  have hrational : #(ULift.{max u v w} ℚ) ≤ cardinal L :=
    Cardinal.mk_le_aleph0.trans (aleph0_le L)
  have hconnective :
      #(ULift.{max u v w} (Σ arity : ℕ, RationalLatticeCode arity)) ≤
        cardinal L := by
    exact Cardinal.mk_le_aleph0.trans (aleph0_le L)
  have hquantifiers :
      #(ULift.{max u v w} L.SortType ⊕
        ULift.{max u v w} L.SortType) ≤ cardinal L :=
    CardinalBounds.mk_sum_le (aleph0_le L) sort_card_le sort_card_le
  have hconnectiveQuantifiers :
      #(ULift.{max u v w} (Σ arity : ℕ, RationalLatticeCode arity) ⊕
        (ULift.{max u v w} L.SortType ⊕
          ULift.{max u v w} L.SortType)) ≤ cardinal L :=
    CardinalBounds.mk_sum_le (aleph0_le L) hconnective hquantifiers
  have hrationalTail :
      #(ULift.{max u v w} ℚ ⊕
        (ULift.{max u v w} (Σ arity : ℕ, RationalLatticeCode arity) ⊕
          (ULift.{max u v w} L.SortType ⊕
            ULift.{max u v w} L.SortType))) ≤ cardinal L :=
    CardinalBounds.mk_sum_le (aleph0_le L) hrational hconnectiveQuantifiers
  have hpredicateTail :
      #((ULift.{max u v w} L.PredicateSymbol ×
          List (ULift.{max u v w} L.TermSymbol)) ⊕
        (ULift.{max u v w} ℚ ⊕
          (ULift.{max u v w} (Σ arity : ℕ, RationalLatticeCode arity) ⊕
            (ULift.{max u v w} L.SortType ⊕
              ULift.{max u v w} L.SortType)))) ≤ cardinal L :=
    CardinalBounds.mk_sum_le (aleph0_le L) hpredicate hrationalTail
  exact CardinalBounds.mk_sum_le (aleph0_le L) hdistance hpredicateTail

theorem skolemAlphabet_card_le :
    #(CardinalSyntax.SkolemAlphabet L) ≤ cardinal L := by
  let code : CardinalSyntax.SkolemAlphabet L →
      ULift.{max u v w} L.SortType ⊕
        (ULift.{max u v w} L.FunctionSymbol ⊕
          CardinalSyntax.FormulaTreeLabel L)
    | .sort sort => .inl (ULift.up sort)
    | .function symbol => .inr (.inl (ULift.up symbol))
    | .formula label => .inr (.inr label)
  have hcode : Function.Injective code := by
    intro first second equality
    cases first <;> cases second <;> simp_all [code]
  refine (Cardinal.mk_le_of_injective hcode).trans ?_
  exact CardinalBounds.mk_sum_le (aleph0_le L) sort_card_le
    (CardinalBounds.mk_sum_le (aleph0_le L)
      function_card_le formulaTreeLabel_card_le)

end SignatureCardinal

namespace WitnessIndexing

open Cardinal

variable {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}

/-- All names in all sorts of one witness-indexing stage. -/
def TotalIndex (current : WitnessIndexing M) :=
  Σ sort : L.SortType, current.Index sort

/-- The language alphabet lifted to the universe of ambient witness names.
The ambient structure is only a universe anchor. -/
def LiftedSkolemAlphabet (_M : Structure.{u, v, w, x} L) :=
  ULift.{max u v w x} (CardinalSyntax.SkolemAlphabet L)

/-- The fixed alphabet combining the language and the initially named points. -/
def HullAlphabet (initial : WitnessIndexing M) :=
  LiftedSkolemAlphabet M ⊕ initial.TotalIndex

/-- The cardinal bound propagated through the Skolem-hull construction. -/
def hullCardinal (initial : WitnessIndexing M) : Cardinal :=
  max ℵ₀ #(initial.HullAlphabet)

theorem aleph0_le_hullCardinal (initial : WitnessIndexing M) :
    ℵ₀ ≤ initial.hullCardinal :=
  le_max_left _ _

theorem initial_totalIndex_card_le_hullCardinal (initial : WitnessIndexing M) :
    #(initial.TotalIndex) ≤ initial.hullCardinal := by
  exact (Cardinal.mk_le_of_injective
    (f := fun index ↦ (Sum.inr index : initial.HullAlphabet))
    (fun _ _ equality ↦ Sum.inr.inj equality)).trans (le_max_right _ _)

theorem liftedSkolemAlphabet_card_le_hullCardinal
    (initial : WitnessIndexing M) :
    #(LiftedSkolemAlphabet M) ≤ initial.hullCardinal := by
  exact (Cardinal.mk_le_of_injective
    (f := fun label ↦ (Sum.inl label : initial.HullAlphabet))
    (fun _ _ equality ↦ Sum.inl.inj equality)).trans (le_max_right _ _)

theorem liftedLanguageCardinal_le_hullCardinal
    (initial : WitnessIndexing M) :
    Cardinal.lift.{max u v w x} (CardinalSyntax.languageCardinal L) ≤
      initial.hullCardinal := by
  rw [CardinalSyntax.languageCardinal, Cardinal.lift_max,
    Cardinal.lift_aleph0]
  apply max_le initial.aleph0_le_hullCardinal
  simpa only [LiftedSkolemAlphabet, Cardinal.mk_uLift] using
    initial.liftedSkolemAlphabet_card_le_hullCardinal

theorem liftedSort_card_le_hullCardinal (initial : WitnessIndexing M) :
    #(ULift.{max u v w x} L.SortType) ≤ initial.hullCardinal := by
  refine (Cardinal.mk_le_of_injective
    (f := fun sort : ULift.{max u v w x} L.SortType ↦
      (ULift.up (CardinalSyntax.SkolemAlphabet.sort sort.down) :
        LiftedSkolemAlphabet M)) ?_).trans
      initial.liftedSkolemAlphabet_card_le_hullCardinal
  intro first second equality
  injection equality with labels
  injection labels with sorts
  cases first
  cases second
  cases sorts
  rfl

theorem liftedFunctionSymbol_card_le_hullCardinal
    (initial : WitnessIndexing M) :
    #(ULift.{max u v w x} L.FunctionSymbol) ≤ initial.hullCardinal := by
  refine (Cardinal.mk_le_of_injective
    (f := fun symbol : ULift.{max u v w x} L.FunctionSymbol ↦
      (ULift.up (CardinalSyntax.SkolemAlphabet.function symbol.down) :
        LiftedSkolemAlphabet M)) ?_).trans
      initial.liftedSkolemAlphabet_card_le_hullCardinal
  intro first second equality
  injection equality with labels
  injection labels with symbols
  cases first
  cases second
  cases symbols
  rfl

theorem liftedFormulaTree_card_le_hullCardinal
    (initial : WitnessIndexing M) :
    #(ULift.{max u v w x}
        (WType (@CardinalSyntax.FormulaTreeBranch L))) ≤
      initial.hullCardinal := by
  rw [Cardinal.mk_uLift]
  exact (Cardinal.lift_le.2
    CardinalSyntax.formulaTree_card_le_languageCardinal).trans
      initial.liftedLanguageCardinal_le_hullCardinal

/-- Total function requests, bundled with their output sort. -/
def TotalFunctionRequest (current : WitnessIndexing M) :=
  Σ sort : L.SortType, FunctionRequest current sort

/-- Universe-aligned code for total function requests. -/
def TotalFunctionRequestCode (current : WitnessIndexing M) :=
  ULift.{max u v w x} L.FunctionSymbol × List current.TotalIndex

def totalFunctionRequestCode (current : WitnessIndexing M) :
    current.TotalFunctionRequest → current.TotalFunctionRequestCode
  | ⟨codomain, request⟩ =>
      (ULift.up ⟨request.arity, request.domain, codomain, request.symbol⟩,
        List.ofFn fun i ↦ ⟨request.domain i, request.arguments i⟩)

theorem totalFunctionRequestCode_injective (current : WitnessIndexing M) :
    Function.Injective current.totalFunctionRequestCode := by
  rintro ⟨firstSort, ⟨firstArity, firstDomain, firstSymbol, firstArguments⟩⟩
    ⟨secondSort, ⟨secondArity, secondDomain, secondSymbol, secondArguments⟩⟩
    equality
  injection equality with symbols argumentLists
  cases symbols
  have bundledArguments :
      (fun i ↦ (⟨firstDomain i, firstArguments i⟩ : current.TotalIndex)) =
      (fun i ↦ (⟨firstDomain i, secondArguments i⟩ : current.TotalIndex)) :=
    List.ofFn_injective argumentLists
  have argumentsEqual : firstArguments = secondArguments := by
    funext i
    have := congrFun bundledArguments i
    exact eq_of_heq (Sigma.mk.inj_iff.mp this).2
  cases argumentsEqual
  rfl

theorem totalFunctionRequest_card_le_hullCardinal
    (initial current : WitnessIndexing M)
    (hcurrent : #(current.TotalIndex) ≤ initial.hullCardinal) :
    #(current.TotalFunctionRequest) ≤ initial.hullCardinal := by
  refine (Cardinal.mk_le_of_injective
    current.totalFunctionRequestCode_injective).trans ?_
  let κ := initial.hullCardinal
  have hκ : ℵ₀ ≤ κ := initial.aleph0_le_hullCardinal
  have hfunctions :
      #(ULift.{max u v w x} L.FunctionSymbol) ≤ κ :=
    initial.liftedFunctionSymbol_card_le_hullCardinal
  have hnames : #(List current.TotalIndex) ≤ κ :=
    CardinalBounds.mk_list_le hκ hcurrent
  exact CardinalBounds.mk_prod_le hκ hfunctions hnames

/-- Total rational quantifier requests, bundled with their witness sort. -/
def TotalQuantifierRequest (current : WitnessIndexing M) :=
  Σ sort : L.SortType, QuantifierRequest current sort

/-- Universe-aligned code for total quantifier requests. -/
def TotalQuantifierRequestCode (current : WitnessIndexing M) :=
  ULift.{max u v w x} L.SortType ×
    (List (ULift.{max u v w x} L.SortType) ×
      (ULift.{max u v w x}
          (WType (@CardinalSyntax.FormulaTreeBranch L)) ×
        (List current.TotalIndex ×
          (ULift.{max u v w x} ℕ ×
            ULift.{max u v w x} ApproximationDirection))))

def totalQuantifierRequestCode (current : WitnessIndexing M) :
    current.TotalQuantifierRequest → current.TotalQuantifierRequestCode
  | ⟨sort, request⟩ =>
      (ULift.up sort,
        List.ofFn fun i ↦ ULift.up (request.domain i),
        ULift.up (CardinalSyntax.FormulaEncoding.treeCode request.body),
        List.ofFn fun i ↦ ⟨request.domain i, request.assignment i⟩,
        ULift.up request.precision,
        ULift.up request.direction)

theorem totalQuantifierRequestCode_injective (current : WitnessIndexing M) :
    Function.Injective current.totalQuantifierRequestCode := by
  rintro ⟨firstSort,
      ⟨firstArity, firstDomain, firstBody, firstAssignment, firstPrecision,
        firstDirection⟩⟩
    ⟨secondSort,
      ⟨secondArity, secondDomain, secondBody, secondAssignment, secondPrecision,
        secondDirection⟩⟩ equality
  injection equality with sorts tails
  injection tails with domainLists tails
  injection tails with bodyTrees tails
  injection tails with assignmentLists tails
  injection tails with precisions directions
  cases sorts
  have domainsSigma :
      (⟨firstArity, firstDomain⟩ : Σ arity, Context L arity) =
      ⟨secondArity, secondDomain⟩ := by
    apply List.ofFn_inj'.mp
    have := congrArg (List.map fun sort : ULift L.SortType ↦ sort.down)
      domainLists
    simpa only [List.map_ofFn, ULift.down_up] using this
  cases domainsSigma
  cases CardinalSyntax.FormulaEncoding.treeCode_injective
    (ULift.up_injective bodyTrees)
  have bundledAssignments :
      (fun i ↦ (⟨firstDomain i, firstAssignment i⟩ : current.TotalIndex)) =
      (fun i ↦ (⟨firstDomain i, secondAssignment i⟩ : current.TotalIndex)) :=
    List.ofFn_injective assignmentLists
  have assignmentsEqual : firstAssignment = secondAssignment := by
    funext i
    have := congrFun bundledAssignments i
    exact eq_of_heq (Sigma.mk.inj_iff.mp this).2
  cases assignmentsEqual
  cases ULift.up_injective precisions
  cases ULift.up_injective directions
  rfl

theorem totalQuantifierRequest_card_le_hullCardinal
    (initial current : WitnessIndexing M)
    (hcurrent : #(current.TotalIndex) ≤ initial.hullCardinal) :
    #(current.TotalQuantifierRequest) ≤ initial.hullCardinal := by
  refine (Cardinal.mk_le_of_injective
    current.totalQuantifierRequestCode_injective).trans ?_
  let κ := initial.hullCardinal
  have hκ : ℵ₀ ≤ κ := initial.aleph0_le_hullCardinal
  have hsort : #(ULift.{max u v w x} L.SortType) ≤ κ :=
    initial.liftedSort_card_le_hullCardinal
  have hdomain : #(List (ULift.{max u v w x} L.SortType)) ≤ κ :=
    CardinalBounds.mk_list_le hκ hsort
  have hbody :
      #(ULift.{max u v w x}
        (WType (@CardinalSyntax.FormulaTreeBranch L))) ≤ κ :=
    initial.liftedFormulaTree_card_le_hullCardinal
  have hassignment : #(List current.TotalIndex) ≤ κ :=
    CardinalBounds.mk_list_le hκ hcurrent
  have hprecision : #(ULift.{max u v w x} ℕ) ≤ κ := by
    exact Cardinal.mk_le_aleph0.trans hκ
  have hdirection :
      #(ULift.{max u v w x} ApproximationDirection) ≤ κ := by
    exact Cardinal.mk_le_aleph0.trans hκ
  have hprecisionDirection :
      #(ULift.{max u v w x} ℕ ×
        ULift.{max u v w x} ApproximationDirection) ≤ κ :=
    CardinalBounds.mk_prod_le hκ hprecision hdirection
  have hassignmentTail :
      #(List current.TotalIndex ×
        (ULift.{max u v w x} ℕ ×
          ULift.{max u v w x} ApproximationDirection)) ≤ κ :=
    CardinalBounds.mk_prod_le hκ hassignment hprecisionDirection
  have hbodyTail :
      #(ULift.{max u v w x}
          (WType (@CardinalSyntax.FormulaTreeBranch L)) ×
        (List current.TotalIndex ×
          (ULift.{max u v w x} ℕ ×
            ULift.{max u v w x} ApproximationDirection))) ≤ κ :=
    CardinalBounds.mk_prod_le hκ hbody hassignmentTail
  have hdomainTail :
      #(List (ULift.{max u v w x} L.SortType) ×
        (ULift.{max u v w x}
            (WType (@CardinalSyntax.FormulaTreeBranch L)) ×
          (List current.TotalIndex ×
            (ULift.{max u v w x} ℕ ×
              ULift.{max u v w x} ApproximationDirection)))) ≤ κ :=
    CardinalBounds.mk_prod_le hκ hdomain hbodyTail
  exact CardinalBounds.mk_prod_le hκ hsort hdomainTail

/-- Sum code for every name in a successor witness stage. -/
def TotalNextCode (current : WitnessIndexing M) :=
  current.TotalIndex ⊕
    (current.TotalFunctionRequest ⊕ current.TotalQuantifierRequest)

def totalNextCode (current : WitnessIndexing M) :
    current.next.TotalIndex → current.TotalNextCode
  | ⟨sort, .inl index⟩ => .inl ⟨sort, index⟩
  | ⟨sort, .inr (.inl request)⟩ => .inr (.inl ⟨sort, request⟩)
  | ⟨sort, .inr (.inr request)⟩ => .inr (.inr ⟨sort, request⟩)

theorem totalNextCode_injective (current : WitnessIndexing M) :
    Function.Injective current.totalNextCode := by
  rintro ⟨firstSort, first⟩ ⟨secondSort, second⟩ equality
  rcases first with first | first
  · rcases second with second | second
    · injection equality with names
      cases names
      rfl
    · rcases second with second | second <;> cases equality
  · rcases first with first | first
    · rcases second with second | second
      · cases equality
      · rcases second with second | second
        · injection equality with requests
          cases requests
          rfl
        · cases equality
    · rcases second with second | second
      · cases equality
      · rcases second with second | second
        · cases equality
        · injection equality with requests
          cases requests
          rfl

theorem next_totalIndex_card_le_hullCardinal
    (initial current : WitnessIndexing M)
    (hcurrent : #(current.TotalIndex) ≤ initial.hullCardinal) :
    #(current.next.TotalIndex) ≤ initial.hullCardinal := by
  refine (Cardinal.mk_le_of_injective current.totalNextCode_injective).trans ?_
  have hκ := initial.aleph0_le_hullCardinal
  apply CardinalBounds.mk_sum_le hκ hcurrent
  apply CardinalBounds.mk_sum_le hκ
  · exact totalFunctionRequest_card_le_hullCardinal initial current hcurrent
  · exact totalQuantifierRequest_card_le_hullCardinal initial current hcurrent

theorem iterate_totalIndex_card_le_hullCardinal
    (initial : WitnessIndexing M) :
    ∀ stage : ℕ,
      #((initial.iterate stage).TotalIndex) ≤ initial.hullCardinal
  | 0 => by
      change #(initial.TotalIndex) ≤ initial.hullCardinal
      exact initial.initial_totalIndex_card_le_hullCardinal
  | stage + 1 => by
      change #((initial.iterate stage).next.TotalIndex) ≤ initial.hullCardinal
      exact next_totalIndex_card_le_hullCardinal initial (initial.iterate stage)
        (initial.iterate_totalIndex_card_le_hullCardinal stage)

/-- All names from all finite witness stages. -/
def AllStageIndex (initial : WitnessIndexing M) :=
  Σ stage : ℕ, (initial.iterate stage).TotalIndex

theorem allStageIndex_card_le_hullCardinal (initial : WitnessIndexing M) :
    #(initial.AllStageIndex) ≤ initial.hullCardinal := by
  change #(Σ stage : ℕ, (initial.iterate stage).TotalIndex) ≤
    initial.hullCardinal
  rw [Cardinal.mk_sigma]
  refine (Cardinal.sum_le_lift_mk_mul_iSup _).trans ?_
  have hsup :
      (⨆ stage : ℕ, #((initial.iterate stage).TotalIndex)) ≤
        initial.hullCardinal :=
    ciSup_le' fun stage ↦ initial.iterate_totalIndex_card_le_hullCardinal stage
  rw [Cardinal.mk_nat, Cardinal.lift_aleph0]
  exact (Cardinal.mul_le_max _ _).trans <|
    max_le (max_le initial.aleph0_le_hullCardinal hsup)
      initial.aleph0_le_hullCardinal

def limitIndexToAllStage (initial : WitnessIndexing M) (sort : L.SortType) :
    initial.LimitIndex sort → initial.AllStageIndex
  | ⟨stage, index⟩ => ⟨stage, sort, index⟩

theorem limitIndexToAllStage_injective (initial : WitnessIndexing M)
    (sort : L.SortType) :
    Function.Injective (initial.limitIndexToAllStage sort) := by
  rintro ⟨firstStage, first⟩ ⟨secondStage, second⟩ equality
  injection equality with stages names
  cases stages
  have totalNames :
      (⟨sort, first⟩ : (initial.iterate firstStage).TotalIndex) =
        ⟨sort, second⟩ :=
    eq_of_heq names
  have : HEq first second := (Sigma.mk.inj_iff.mp totalNames).2
  cases eq_of_heq this
  rfl

theorem limitIndex_card_le_hullCardinal (initial : WitnessIndexing M)
    (sort : L.SortType) :
    #(initial.LimitIndex sort) ≤ initial.hullCardinal :=
  (Cardinal.mk_le_of_injective
    (initial.limitIndexToAllStage_injective sort)).trans
      initial.allStageIndex_card_le_hullCardinal

/-- Each sort of the closed witness hull has a dense presentation of
cardinality at most the fixed hull bound. -/
def closedLimitDensePresentationAtMost (initial : WitnessIndexing M)
    (sort : L.SortType) :
    DensePresentationAtMost (initial.closedLimitStructure.Carrier sort)
      initial.hullCardinal where
  Index := initial.LimitIndex sort
  point := initial.closedLimitPoint sort
  card_le := initial.limitIndex_card_le_hullCardinal sort
  denseRange := initial.denseRange_closedLimitPoint sort

/-- All named parameters in all sorts. -/
def TotalParameter (Parameter : L.SortType → Type (max u v w x)) :=
  Σ sort : L.SortType, Parameter sort

/-- The primitive signature alphabet lifted to the universe of ambient
parameter names.  The structure is only a universe anchor. -/
def LiftedSignatureAlphabet (_M : Structure.{u, v, w, x} L) :=
  ULift.{max u v w x} (SignatureCardinal.Alphabet L)

/-- The alphabet whose cardinal controls a named-parameter hull. -/
def ParameterHullAlphabet (M : Structure.{u, v, w, x} L)
    (Parameter : L.SortType → Type (max u v w x)) :=
  LiftedSignatureAlphabet M ⊕ TotalParameter Parameter

/-- The explicit infinite cardinal controlling the elementary hull generated
by a sortwise parameter family. -/
def parameterHullCardinal {Parameter : L.SortType → Type (max u v w x)}
    (_parameter : ∀ sort, Parameter sort → M.Carrier sort) :
    Cardinal.{max u v w x} :=
  max ℵ₀ #(ParameterHullAlphabet M Parameter)

theorem aleph0_le_parameterHullCardinal
    {Parameter : L.SortType → Type (max u v w x)}
    (parameter : ∀ sort, Parameter sort → M.Carrier sort) :
    ℵ₀ ≤ parameterHullCardinal parameter :=
  le_max_left _ _

/-- Encode the initial parameter-or-dummy names into the parameter-hull
alphabet. -/
def ofParametersTotalIndexCode
    {Parameter : L.SortType → Type (max u v w x)}
    (parameter : ∀ sort, Parameter sort → M.Carrier sort) :
    (ofParameters parameter).TotalIndex → ParameterHullAlphabet M Parameter
  | ⟨sort, .inl name⟩ => .inr ⟨sort, name⟩
  | ⟨sort, .inr _⟩ =>
      .inl (ULift.up (SignatureCardinal.Alphabet.sort sort))

theorem ofParametersTotalIndexCode_injective
    {Parameter : L.SortType → Type (max u v w x)}
    (parameter : ∀ sort, Parameter sort → M.Carrier sort) :
    Function.Injective (ofParametersTotalIndexCode parameter) := by
  rintro ⟨firstSort, first⟩ ⟨secondSort, second⟩ equality
  rcases first with first | first
  · rcases second with second | second
    · injection equality with names
      cases names
      rfl
    · cases equality
  · rcases second with second | second
    · cases equality
    · injection equality with labels
      injection labels with sorts
      cases sorts
      rfl

theorem ofParameters_totalIndex_card_le_parameterHullCardinal
    {Parameter : L.SortType → Type (max u v w x)}
    (parameter : ∀ sort, Parameter sort → M.Carrier sort) :
    #((ofParameters parameter).TotalIndex) ≤
      parameterHullCardinal parameter :=
  (Cardinal.mk_le_of_injective
    (ofParametersTotalIndexCode_injective parameter)).trans
      (le_max_right _ _)

theorem liftedSignatureAlphabet_card_le_parameterHullCardinal
    {Parameter : L.SortType → Type (max u v w x)}
    (parameter : ∀ sort, Parameter sort → M.Carrier sort) :
    #(LiftedSignatureAlphabet M) ≤ parameterHullCardinal parameter := by
  exact (Cardinal.mk_le_of_injective
    (f := fun label ↦
      (Sum.inl label : ParameterHullAlphabet M Parameter))
    (fun _ _ equality ↦ Sum.inl.inj equality)).trans (le_max_right _ _)

theorem liftedSignatureCardinal_le_parameterHullCardinal
    {Parameter : L.SortType → Type (max u v w x)}
    (parameter : ∀ sort, Parameter sort → M.Carrier sort) :
    Cardinal.lift.{max u v w x} (SignatureCardinal.cardinal L) ≤
      parameterHullCardinal parameter := by
  rw [SignatureCardinal.cardinal, Cardinal.lift_max, Cardinal.lift_aleph0]
  apply max_le (aleph0_le_parameterHullCardinal parameter)
  simpa only [LiftedSignatureAlphabet, Cardinal.mk_uLift] using
    liftedSignatureAlphabet_card_le_parameterHullCardinal parameter

theorem liftedSkolemAlphabet_card_le_parameterHullCardinal
    {Parameter : L.SortType → Type (max u v w x)}
    (parameter : ∀ sort, Parameter sort → M.Carrier sort) :
    #(LiftedSkolemAlphabet M) ≤ parameterHullCardinal parameter := by
  rw [LiftedSkolemAlphabet, Cardinal.mk_uLift]
  exact (Cardinal.lift_le.2 SignatureCardinal.skolemAlphabet_card_le).trans
    (liftedSignatureCardinal_le_parameterHullCardinal parameter)

theorem ofParameters_hullCardinal_le_parameterHullCardinal
    {Parameter : L.SortType → Type (max u v w x)}
    (parameter : ∀ sort, Parameter sort → M.Carrier sort) :
    (ofParameters parameter).hullCardinal ≤
      parameterHullCardinal parameter := by
  apply max_le (aleph0_le_parameterHullCardinal parameter)
  exact CardinalBounds.mk_sum_le
    (aleph0_le_parameterHullCardinal parameter)
    (liftedSkolemAlphabet_card_le_parameterHullCardinal parameter)
    (ofParameters_totalIndex_card_le_parameterHullCardinal parameter)

/-- Every sort of the named-parameter elementary hull has an explicit dense
presentation bounded by the language, the named parameters, and `aleph_0`. -/
def parameterHullDensePresentationAtMost
    {Parameter : L.SortType → Type (max u v w x)}
    (parameter : ∀ sort, Parameter sort → M.Carrier sort)
    (sort : L.SortType) :
    DensePresentationAtMost ((parameterHull parameter).Carrier sort)
      (parameterHullCardinal parameter) where
  Index := (ofParameters parameter).LimitIndex sort
  point := (ofParameters parameter).closedLimitPoint sort
  card_le := ((ofParameters parameter).limitIndex_card_le_hullCardinal sort).trans
    (ofParameters_hullCardinal_le_parameterHullCardinal parameter)
  denseRange := (ofParameters parameter).denseRange_closedLimitPoint sort

end WitnessIndexing

end

end ContinuousLogic
