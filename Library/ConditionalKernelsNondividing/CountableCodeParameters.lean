import ConditionalKernelsNondividing.CountableCodeUltrapowers

/-! Named real and imaginary parameters in the coded ultrapower formula theorem. -/

namespace ContinuousLogic.CountableDefinableMetricQuotientFamily

noncomputable section

universe u v w a x y z t

variable {L : Signature.{u, v, w}} {ι : Type a} (F : Schema L ι)

/-- Select a full code from an object coordinate or from the named parameter family. -/
def sourceValueCode (M : Prestructure.{u, v, w, x} L)
    {Names : (signature F).SortType → Type z} {k : ℕ} {Ξ : Context (signature F) k}
    (parameter : ∀ s, Names s → ValueCode F M s) (objects : ∀ j, ValueCode F M (Ξ j)) :
    {s : (signature F).SortType} → TupleVariableSource Ξ Names s → ValueCode F M s
  | _, .parameter p => parameter _ p
  | _, .variable v => v.lookup objects

/-- Selecting a source code and realizing it commutes with selecting its interpreted value. -/
theorem realize_sourceValueCode (M : Prestructure.{u, v, w, x} L)
    (δ : Distances F M) (h : Approximates F δ)
    {Names : (signature F).SortType → Type z} {k : ℕ} {Ξ : Context (signature F) k}
    (parameter : ∀ s, Names s → ValueCode F M s) (objects : ∀ j, ValueCode F M (Ξ j))
    {s : (signature F).SortType} (source : TupleVariableSource Ξ Names s) :
    realizeValueCode F δ h (sourceValueCode F M parameter objects source) =
      source.value (expand F δ h) (fun s p => realizeValueCode F δ h (parameter s p))
        (realizeCodes F δ h objects) := by
  cases source with
  | parameter p => rfl
  | «variable» v =>
    cases v with
    | ofIndex j => rfl

/-- The whole assignment of a parameterized formula is the realization of its selected codes. -/
theorem assignment_realizeSourceCodes (M : Prestructure.{u, v, w, x} L)
    (δ : Distances F M) (h : Approximates F δ)
    {Names : (signature F).SortType → Type z} {k : ℕ} {Ξ : Context (signature F) k}
    (parameter : ∀ s, Names s → ValueCode F M s) (objects : ∀ j, ValueCode F M (Ξ j))
    (φ : ParameterizedFormula (signature F) Names Ξ) :
    φ.assignment (expand F δ h) (fun s p => realizeValueCode F δ h (parameter s p))
        (realizeCodes F δ h objects) =
      realizeCodes F δ h (fun i => sourceValueCode F M parameter objects (φ.source i)) := by
  funext i
  exact (realize_sourceValueCode F M δ h parameter objects (φ.source i)).symm

/-- The canonical quotient embedding commutes with realization of every full code. -/
theorem embed_realizeValueCode (M : Prestructure.{u, v, w, x} L)
    (δ : Distances F M) (h : Approximates F δ) (hδ : IsPseudometric F δ)
    {N : Prestructure.{u, v, w, y} L} (e : ElementaryEmbedding M N)
    {s : (signature F).SortType} (c : ValueCode F M s) :
    embed F δ h hδ e s (realizeValueCode F δ h c) =
      realizeValueCode F (extendDistances F δ h e) (h.extend e) (mapValueCode F e c) := by
  cases s with
  | inl r => rfl
  | inr i => exact embed_profileCode F δ h hδ e i c

section Ultrapowers

variable {Index : Type t} (V : Ultrafilter Index) (M : Prestructure.{u, v, w, x} L)

local notation "Power" => Structure.toPrestructure (ReducedProduct.completedReducedProduct V (fun _ : Index => M))
local notation "e₀" => ReducedProduct.diagonalCompletedElementaryEmbedding V M

/-- A constant family of source codes gives the coordinatewise diagonal code. -/
theorem internalValueCode_const {s : (signature F).SortType} (c : ValueCode F M s) :
    internalValueCode F V M (fun _ : Index => c) = mapValueCode F e₀ c := by
  cases s <;> rfl

/-- Internal formation commutes with selecting an object code or a constant parameter code. -/
theorem internalValueCode_sourceValueCode
    {Names : (signature F).SortType → Type z} {k : ℕ} {Ξ : Context (signature F) k}
    (parameter : ∀ s, Names s → ValueCode F M s) (objects : Index → ∀ j, ValueCode F M (Ξ j))
    {s : (signature F).SortType} (source : TupleVariableSource Ξ Names s) :
    internalValueCode F V M (fun index => sourceValueCode F M parameter (objects index) source) =
      sourceValueCode F Power (fun s p => mapValueCode F e₀ (parameter s p))
        (internalCodes F V M objects) source := by
  cases source with
  | parameter p => exact internalValueCode_const F V M (parameter _ p)
  | «variable» v =>
    cases v with
    | ofIndex j => rfl

set_option maxHeartbeats 1500000 in
/-- Parameterized expanded formula values on internal codes are source ultralimits. Named
parameters may be real or imaginary and are transported by the canonical quotient embedding.
Full codes for the named parameters are supplied; no saturation or stability is needed. -/
theorem parameterizedFormula_value_internalCodes
    (δ : Distances F M) (h : Approximates F δ) (hδ : IsPseudometric F δ)
    {Names : (signature F).SortType → Type z} {k : ℕ} {Ξ : Context (signature F) k}
    (parameter : ∀ s, Names s → ValueCode F M s)
    (φ : ParameterizedFormula (signature F) Names Ξ) (objects : Index → ∀ j, ValueCode F M (Ξ j)) :
    φ.value (expand F (extendDistances F δ h e₀) (h.extend e₀))
      (fun s p => embed F δ h hδ e₀ s (realizeValueCode F δ h (parameter s p)))
      (realizeCodes F (extendDistances F δ h e₀) (h.extend e₀) (internalCodes F V M objects)) =
      TruthValue.ultralimit V (fun index => φ.value (expand F δ h)
        (fun s p => realizeValueCode F δ h (parameter s p)) (realizeCodes F δ h (objects index))) := by
  let δN := extendDistances F δ h e₀
  let hN := h.extend e₀
  let parameterN : ∀ s, Names s → ValueCode F Power s := fun s p => mapValueCode F e₀ (parameter s p)
  let valuesN := fun s p => embed F δ h hδ e₀ s (realizeValueCode F δ h (parameter s p))
  let combined : Index → ∀ i, ValueCode F M (φ.formulaDomain i) :=
    fun index i => sourceValueCode F M parameter (objects index) (φ.source i)
  have hparameter : valuesN = fun s p => realizeValueCode F δN hN (parameterN s p) := by
    funext s p
    exact embed_realizeValueCode F M δ h hδ e₀ (parameter s p)
  have hcombined : internalCodes F V M combined =
      fun i => sourceValueCode F Power parameterN (internalCodes F V M objects) (φ.source i) := by
    funext i
    exact internalValueCode_sourceValueCode F V M parameter objects (φ.source i)
  have hleft : φ.value (expand F δN hN) valuesN (realizeCodes F δN hN (internalCodes F V M objects)) =
      φ.formula.realize (expand F δN hN) (realizeCodes F δN hN (internalCodes F V M combined)) := by
    apply congrArg (φ.formula.realize (expand F δN hN))
    rw [hparameter]
    exact (assignment_realizeSourceCodes F Power δN hN parameterN (internalCodes F V M objects) φ).trans
      (congrArg (realizeCodes F δN hN) hcombined.symm)
  have hsource (index : Index) : φ.formula.realize (expand F δ h) (realizeCodes F δ h (combined index)) =
      φ.value (expand F δ h) (fun s p => realizeValueCode F δ h (parameter s p))
        (realizeCodes F δ h (objects index)) :=
    congrArg (φ.formula.realize (expand F δ h))
      (assignment_realizeSourceCodes F M δ h parameter (objects index) φ).symm
  exact hleft.trans ((formula_value_internalCodes F V M δ h hδ φ.formula combined).trans
    (congrArg (TruthValue.ultralimit V) (funext hsource)))

end Ultrapowers

section Saturated

variable {Index : Type t} (V : Ultrafilter Index) (U : Structure.{u, v, w, x} L)

local notation "Real" => Structure.toPrestructure U
local notation "e₀" => ReducedProduct.diagonalCompletedElementaryEmbedding V Real

/-- Uncountable source saturation supplies codes for every named real or imaginary parameter,
so the parameterized coded ultrapower formula applies to an arbitrary parameter family. -/
theorem parameterizedFormula_value_internalCodes_of_isSaturated
    {κ : Cardinal.{max u v w x}} (hsat : IsSaturated Real κ) (hκ : Cardinal.aleph0 < κ)
    (δ : Distances F Real) (h : Approximates F δ) (hδ : IsPseudometric F δ)
    {Names : (signature F).SortType → Type z} {k : ℕ} {Ξ : Context (signature F) k}
    (parameter : ∀ s, Names s → (expand F δ h).Carrier s)
    (φ : ParameterizedFormula (signature F) Names Ξ) (objects : Index → ∀ j, ValueCode F Real (Ξ j)) :
    φ.value (expand F (extendDistances F δ h e₀) (h.extend e₀))
      (fun s p => embed F δ h hδ e₀ s (parameter s p))
      (realizeCodes F (extendDistances F δ h e₀) (h.extend e₀) (internalCodes F V Real objects)) =
      TruthValue.ultralimit V (fun index => φ.value (expand F δ h) parameter
        (realizeCodes F δ h (objects index))) := by
  choose parameterCode hcode using fun s (p : Names s) =>
    realizeValueCode_surjective_of_isSaturated F hsat hκ δ h hδ s (parameter s p)
  simpa only [hcode] using
    parameterizedFormula_value_internalCodes F V Real δ h hδ parameterCode φ objects

end Saturated

end

end ContinuousLogic.CountableDefinableMetricQuotientFamily
