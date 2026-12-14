import ConditionalKernelsNondividing.FullCodeNames
import ConditionalKernelsNondividing.CountableCodeParameters

/-! Preserving named expanded formulas by transfer of their full real code diagrams. -/

namespace ContinuousLogic.CountableDefinableMetricQuotientFamily

noncomputable section

open CountableDefinableMetricQuotient (Tuple)

universe u v w a x y z q

variable {L : Signature.{u, v, w}} {ι : Type a} (F : Schema L ι)
    {k : ℕ} (Ξ : Context (signature F) k) (enumeration : ℕ ≃ Fin k × ℕ)
    (B : L.SortType → Type (max u z)) {Names : (signature F).SortType → Type q}
    (parameterNames : ∀ s, Names s → ∀ stage : ℕ, Assignment B (codeContext F stage s))

local notation "Γ" => countableCodeArrayContext F Ξ enumeration

/-- Select a finite code block from the named real base or the decoded object tuple. -/
def sourceCodePrefixName (stage : ℕ) : {s : (signature F).SortType} →
    TupleVariableSource Ξ Names s →
      Assignment (CountableTupleNames.{u, v, w, z} B Γ) (codeContext F stage s)
  | _, .parameter p => fun j => .inl (parameterNames _ p stage j)
  | _, .variable (.ofIndex j) => codeArrayPrefixName F Ξ enumeration B stage j

/-- A selected named block evaluates to the finite code of its selected object or parameter. -/
theorem countableNamedParameters_sourceCodePrefixName
    (M : Prestructure.{u, v, w, x} L) (base : ∀ s, B s → M.Carrier s) (tuple : Tuple Γ M)
    (parameter : ∀ s, Names s → ValueCode F M s)
    (hparameter : ∀ s (p : Names s) (stage : ℕ) (j : Fin (codeArity F stage s)),
      base _ (parameterNames s p stage j) = truncateCode F stage (parameter s p) j)
    (stage : ℕ) {s : (signature F).SortType} (source : TupleVariableSource Ξ Names s)
    (j : Fin (codeArity F stage s)) :
    countableNamedParameters.{u, v, w, x, z} base tuple _
        (sourceCodePrefixName F Ξ enumeration B parameterNames stage source j) =
      truncateCode F stage
        (sourceValueCode F M parameter (decodeCountableCodeArray F Ξ enumeration tuple) source) j := by
  cases source with
  | parameter p => exact hparameter _ p stage j
  | «variable» v =>
    cases v with
    | ofIndex i => exact countableNamedParameters_prefixName F Ξ enumeration B M base tuple stage i j

/-- Full named real-diagram agreement preserves every parameterized expanded formula on
decoded mixed tuples when the real prefixes of both parameter-code families have the same
names in the original base. No saturation, stability, or elementary embedding is assumed. -/
theorem parameterizedFormula_value_decodedCodes_eq
    {M : Prestructure.{u, v, w, x} L} {N : Prestructure.{u, v, w, y} L}
    (δM : Distances F M) (hM : Approximates F δM) (hδM : IsPseudometric F δM)
    (δN : Distances F N) (hN : Approximates F δN) (hδN : IsPseudometric F δN)
    (source : ∀ s, B s → M.Carrier s) (target : ∀ s, B s → N.Carrier s)
    (a : Tuple Γ M) (b : Tuple Γ N)
    (hsame : ParameterInterpretationsHaveSameType M N
      (countableNamedParameters.{u, v, w, x, z} source a)
      (countableNamedParameters.{u, v, w, y, z} target b))
    (parameterM : ∀ s, Names s → ValueCode F M s)
    (parameterN : ∀ s, Names s → ValueCode F N s)
    (hparameterM : ∀ s (p : Names s) (stage : ℕ) (j : Fin (codeArity F stage s)),
      source _ (parameterNames s p stage j) = truncateCode F stage (parameterM s p) j)
    (hparameterN : ∀ s (p : Names s) (stage : ℕ) (j : Fin (codeArity F stage s)),
      target _ (parameterNames s p stage j) = truncateCode F stage (parameterN s p) j)
    (φ : ParameterizedFormula (signature F) Names Ξ) :
    φ.value (expand F δM hM) (fun s p => realizeValueCode F δM hM (parameterM s p))
        (realizeCodes F δM hM (decodeCountableCodeArray F Ξ enumeration a)) =
      φ.value (expand F δN hN) (fun s p => realizeValueCode F δN hN (parameterN s p))
        (realizeCodes F δN hN (decodeCountableCodeArray F Ξ enumeration b)) := by
  change φ.formula.realize (expand F δM hM) (φ.assignment (expand F δM hM) _ _) =
    φ.formula.realize (expand F δN hN) (φ.assignment (expand F δN hN) _ _)
  rw [assignment_realizeSourceCodes F M δM hM parameterM (decodeCountableCodeArray F Ξ enumeration a) φ,
    assignment_realizeSourceCodes F N δN hN parameterN (decodeCountableCodeArray F Ξ enumeration b) φ]
  refine formula_value_eq_of_codeAssignments F δM hM hδM δN hN hδN _ _ ?_ φ.formula
  intro stage ψ
  let names := fun j => sourceCodePrefixName F Ξ enumeration B parameterNames stage (φ.source j)
  let codesM := fun j => sourceValueCode F M parameterM (decodeCountableCodeArray F Ξ enumeration a) (φ.source j)
  let codesN := fun j => sourceValueCode F N parameterN (decodeCountableCodeArray F Ξ enumeration b) (φ.source j)
  have ha := finiteCodeNameAssignment_value F stage M
    (countableNamedParameters.{u, v, w, x, z} source a) φ.formulaDomain names codesM
    (fun j => countableNamedParameters_sourceCodePrefixName F Ξ enumeration B parameterNames
      M source a parameterM hparameterM stage (φ.source j))
  have hb := finiteCodeNameAssignment_value F stage N
    (countableNamedParameters.{u, v, w, y, z} target b) φ.formulaDomain names codesN
    (fun j => countableNamedParameters_sourceCodePrefixName F Ξ enumeration B parameterNames
      N target b parameterN hparameterN stage (φ.source j))
  have hv := hsame ψ (finiteCodeNameAssignment F stage _ φ.formulaDomain names)
  rw [ha, hb] at hv
  exact hv

/-- Finite code coordinates stay in any real base containing the full code. -/
theorem truncateCode_mem_of_codeIn {M : Prestructure.{u, v, w, x} L}
    {A : ∀ r, Set (M.Carrier r)} {s : (signature F).SortType}
    (c : ValueCode F M s) (hc : CodeIn F A c) (stage : ℕ) (j : Fin (codeArity F stage s)) :
    truncateCode F stage c j ∈ A (codeContext F stage s j) := by
  cases s with
  | inl r => exact hc 0
  | inr i => exact hc j.val

/-- Finite code blocks commute with a real elementary embedding. -/
theorem truncateCode_mapValueCode_eq {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L} (e : ElementaryEmbedding M N) (stage : ℕ)
    {s : (signature F).SortType} (c : ValueCode F M s) :
    truncateCode F stage (mapValueCode F e c) = e.toEmbedding.mapAssignment (truncateCode F stage c) := by
  cases s <;> rfl

/-- A finite nonempty mixed code tuple in a real elementary extension can be returned to a
saturated source, preserving every expanded formula over any named parameter-code family
supported in one small real base. The family of expanded names itself need not be small.
Parameter codes are supplied, so countable source saturation is sufficient. -/
theorem exists_codes_sameParameterizedValues_of_smallCodeBase
    {U : Structure.{u, v, w, x} L} {N : Prestructure.{u, v, w, y} L}
    {κ : Cardinal.{max u v w x}} (hsat : IsSaturated U.toPrestructure κ)
    (hκ : Cardinal.aleph0 ≤ κ) (e : ElementaryEmbedding U.toPrestructure N)
    (δ : Distances F U.toPrestructure) (h : Approximates F δ) (hδ : IsPseudometric F δ)
    (parameter : ∀ s, Names s → ValueCode F U.toPrestructure s)
    (A : ∀ r, Set (U.Carrier r)) (hA : Cardinal.mk (Σ r, LiftedSubsetNames U A r) < κ)
    (hparameter : ∀ s (p : Names s), CodeIn F A (parameter s p))
    {n : ℕ} (Ω : Context (signature F) (n + 1)) (objects : ∀ j, ValueCode F N (Ω j)) :
    ∃ codes : ∀ j, ValueCode F U.toPrestructure (Ω j),
      ∀ φ : ParameterizedFormula (signature F) Names Ω,
        φ.value (expand F (extendDistances F δ h e) (h.extend e))
            (fun s p => embed F δ h hδ e s (realizeValueCode F δ h (parameter s p)))
            (realizeCodes F (extendDistances F δ h e) (h.extend e) objects) =
          φ.value (expand F δ h) (fun s p => realizeValueCode F δ h (parameter s p))
            (realizeCodes F δ h codes) := by
  let enumeration := finiteCodeEnumeration n
  let a := countableCodeArrayTuple F Ω enumeration objects
  let base : ∀ r, LiftedSubsetNames U A r → U.Carrier r := liftedSubsetParameter U A
  obtain ⟨b, hb⟩ := hsat.exists_countableTuple_namedParameters_of_elementaryEmbedding hκ e base hA a
  let parameterNames : ∀ s, Names s → ∀ stage : ℕ,
      Assignment (LiftedSubsetNames U A) (codeContext F stage s) :=
    fun s p stage j => ULift.up ⟨truncateCode F stage (parameter s p) j,
      truncateCode_mem_of_codeIn F (parameter s p) (hparameter s p) stage j⟩
  have hsource : ∀ s (p : Names s) (stage : ℕ) (j : Fin (codeArity F stage s)),
      base _ (parameterNames s p stage j) = truncateCode F stage (parameter s p) j := by
    intro s p stage j
    rfl
  have hextension : ∀ s (p : Names s) (stage : ℕ) (j : Fin (codeArity F stage s)),
      e _ (base _ (parameterNames s p stage j)) =
        truncateCode F stage (mapValueCode F e (parameter s p)) j := by
    intro s p stage j
    rw [truncateCode_mapValueCode_eq F e stage (parameter s p)]
    rfl
  refine ⟨decodeCountableCodeArray F Ω enumeration b, ?_⟩
  intro φ
  have hv := parameterizedFormula_value_decodedCodes_eq.{u, v, w, a, y, x, max v w x, q}
    F Ω enumeration (LiftedSubsetNames U A) parameterNames
    (extendDistances F δ h e) (h.extend e) (hδ.extend h e) δ h hδ
    (fun r p => e r (base r p)) base a b hb
    (fun s p => mapValueCode F e (parameter s p)) parameter hextension hsource φ
  simpa only [a, decodeCountableCodeArray_tuple, embed_realizeValueCode] using hv

end

end ContinuousLogic.CountableDefinableMetricQuotientFamily
