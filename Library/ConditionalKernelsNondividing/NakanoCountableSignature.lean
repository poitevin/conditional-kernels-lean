import Nakano.ContinuousLogic.ManyBall
import ContinuousLogic.Syntax.CountableEncoding

/-! Countability of the total symbol families of the literal Nakano language. -/

namespace Nakano.ContinuousLogic

open _root_.ContinuousLogic

noncomputable section

/-- Positive-integer ball radii form a countable sort family. -/
instance countableNakanoSort (parameters : LanguageParameters) :
    Countable (nakanoSignature parameters).SortType := by
  change Countable BallRadius
  infer_instance

private inductive FunctionCode where
  | zero : BallRadius → FunctionCode
  | inclusion : BallRadius → BallRadius → FunctionCode
  | smul : ℚ → BallRadius → BallRadius → FunctionCode
  | add : BallRadius → FunctionCode
  | inf : BallRadius → FunctionCode
  | sup : BallRadius → FunctionCode
  | abs : BallRadius → FunctionCode
  deriving Countable

private def functionCode (parameters : LanguageParameters) :
    (nakanoSignature parameters).FunctionSymbol → FunctionCode
  | ⟨_, _, _, .zero n⟩ => .zero n
  | ⟨_, _, _, @BanachLatticeFunction.inclusion n m _⟩ => .inclusion n m
  | ⟨_, _, _, .smul q n m _⟩ => .smul q n m
  | ⟨_, _, _, .add n⟩ => .add n
  | ⟨_, _, _, .inf n⟩ => .inf n
  | ⟨_, _, _, .sup n⟩ => .sup n
  | ⟨_, _, _, .abs n⟩ => .abs n

private def decodeFunctionCode (parameters : LanguageParameters) :
    FunctionCode → Option (nakanoSignature parameters).FunctionSymbol
  | .zero n => some ⟨0, fun i => Fin.elim0 i, n, .zero n⟩
  | .inclusion n m =>
      if h : n ≤ m then some ⟨1, fun _ => n, m, .inclusion h⟩ else none
  | .smul q n m =>
      if h : q.nnabs * ((n : ℕ) : ℚ≥0) ≤ ((m : ℕ) : ℚ≥0) then
        some ⟨1, fun _ => n, m, .smul q n m h⟩ else none
  | .add n => some ⟨2, ![n, n], n + n, .add n⟩
  | .inf n => some ⟨2, ![n, n], n + n, .inf n⟩
  | .sup n => some ⟨2, ![n, n], n + n, .sup n⟩
  | .abs n => some ⟨1, fun _ => n, n, .abs n⟩

private theorem decode_functionCode (parameters : LanguageParameters)
    (symbol : (nakanoSignature parameters).FunctionSymbol) :
    decodeFunctionCode parameters (functionCode parameters symbol) = some symbol := by
  rcases symbol with ⟨arity, domain, codomain, symbol⟩
  cases symbol <;> simp [functionCode, decodeFunctionCode, *] <;> rfl

private theorem functionCode_injective (parameters : LanguageParameters) :
    Function.Injective (functionCode parameters) := by
  intro first second heq
  have h := congrArg (decodeFunctionCode parameters) heq
  simpa only [decode_functionCode, Option.some.injEq] using h

/-- Rational scalars and integer ball sorts make the total function-symbol
family countable, including the indices of the dependent symbol fibers. -/
instance countableNakanoFunctionSymbol (parameters : LanguageParameters) :
    Countable (nakanoSignature parameters).FunctionSymbol :=
  (functionCode_injective parameters).countable

private def predicateCode (parameters : LanguageParameters) :
    (nakanoSignature parameters).PredicateSymbol → Bool × BallRadius
  | ⟨_, _, .norm n⟩ => (false, n)
  | ⟨_, _, .modular n⟩ => (true, n)

private def decodePredicateCode (parameters : LanguageParameters) (code : Bool × BallRadius) :
    (nakanoSignature parameters).PredicateSymbol :=
  if code.1 then ⟨1, fun _ => code.2, .modular code.2⟩ else ⟨1, fun _ => code.2, .norm code.2⟩

private theorem decode_predicateCode (parameters : LanguageParameters)
    (symbol : (nakanoSignature parameters).PredicateSymbol) :
    decodePredicateCode parameters (predicateCode parameters symbol) = symbol := by
  rcases symbol with ⟨arity, domain, symbol⟩
  cases symbol <;> rfl

private theorem predicateCode_injective (parameters : LanguageParameters) :
    Function.Injective (predicateCode parameters) := by
  intro first second heq
  have h := congrArg (decodePredicateCode parameters) heq
  simpa only [decode_predicateCode] using h

/-- Norm and modular predicates contribute a countable total symbol family. -/
instance countableNakanoPredicateSymbol (parameters : LanguageParameters) :
    Countable (nakanoSignature parameters).PredicateSymbol :=
  (predicateCode_injective parameters).countable

end

end Nakano.ContinuousLogic
