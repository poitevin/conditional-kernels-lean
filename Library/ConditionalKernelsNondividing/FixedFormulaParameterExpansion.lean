import ConditionalKernelsNondividing.PredicateParameterExpansion
import ConditionalKernelsNondividing.FormulaCanonicalParameterDistance
import ConditionalKernelsNondividing.FiniteCodeQuantification

/-! Real codes are dense in the fixed-formula instance of the parameter expansion. -/

namespace ContinuousLogic
namespace PredicateParameterExpansion

open Set

noncomputable section

universe u v w x y z

variable {L : Signature.{u, v, w}} {Names : L.SortType → Type z}
  {n : ℕ} {Γ : Context L n}

variable (φ : ParameterizedFormula L Names Γ) (M : Prestructure.{u, v, w, x} L)

/-- For a constant approximating sequence the coded predicates are the
uniform closure of the instances of the repeated formula. -/
theorem codedPredicates_const :
    codedPredicates (fun _ : ℕ => φ) M = closure (range (φ.uniformValue M)) := by
  ext p
  constructor
  · intro hp
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨c, hc⟩ := hp k
    refine ⟨φ.uniformValue M c, mem_range_self c, ?_⟩
    rw [dist_comm]
    exact hc.trans_lt hk
  · intro hp k
    obtain ⟨f, ⟨c, rfl⟩, hf⟩ :=
      Metric.mem_closure_iff.mp hp (predicateApproximationError k) (predicateApproximationError_pos k)
    exact ⟨c, (dist_comm _ _).trans_le hf.le⟩

/-- Identifying both spaces by their uniform predicates gives an isometry
between the fixed-formula space and the constant-sequence space. -/
def constantSequenceEquiv :
    φ.CanonicalParameterSpace M ≃ᵢ PredicateCanonicalParameterSpace (fun _ : ℕ => φ) M := by
  have he : closure (codedPredicates (fun _ : ℕ => φ) M) = closure (range (φ.uniformValue M)) := by
    rw [codedPredicates_const, closure_closure]
  exact
    { toFun := fun p => ⟨p.1, he.symm ▸ p.2⟩
      invFun := fun p => ⟨p.1, he ▸ p.2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl
      isometry_toFun := fun _ _ => rfl }

/-- The parameter point in the expansion coded by real names for one formula instance. -/
def formulaCode (c : ∀ s, Names s → M.Carrier s) :
    PredicateCanonicalParameterSpace (fun _ : ℕ => φ) M :=
  constantSequenceEquiv φ M (φ.canonicalParameter M c)

theorem denseRange_formulaCode : DenseRange (formulaCode φ M) :=
  (constantSequenceEquiv φ M).surjective.denseRange.comp
    (φ.denseRange_canonicalParameter M) (constantSequenceEquiv φ M).continuous

/-- The fixed-formula parameter expansion needs no separate nonemptiness
hypothesis, since any interpretation of the formula names gives a code. -/
def expandFixedFormula : Prestructure (signature (fun _ : ℕ => φ)) :=
  expand (fun _ : ℕ => φ) M ⟨formulaCode φ M (fun s _ => Classical.choice (M.carrierNonempty s))⟩

@[simp]
theorem evaluate_formulaCode (c : ∀ s, Names s → M.Carrier s) (a : M.Assignment Γ) :
    (expandFixedFormula φ M).predicateInterpretation Predicate.evaluate (Fin.cons (formulaCode φ M c) a) =
      φ.value M c a :=
  rfl

/-- The real distance formula computes the distance of two coded points
in the added sort. -/
theorem distance_formulaCode (c d : ∀ s, Names s → M.Carrier s)
    (empty : M.Assignment (Context.empty L)) :
    dist (formulaCode φ M c) (formulaCode φ M d) =
      (φ.canonicalParameterDistanceFormula.value M (fun s => Sum.elim (c s) (d s)) empty : ℝ) :=
  (φ.value_canonicalParameterDistanceFormula M c d empty).symm

variable {M} {N : Prestructure.{u, v, w, y} L}

@[simp]
theorem embed_formulaCode (e : ElementaryEmbedding M N) (c : ∀ s, Names s → M.Carrier s) :
    (formulaCode φ M c).embed e = formulaCode φ N (fun s p => e s (c s p)) := by
  let p := StructureDefinablePredicate.ofFormula (parameter := fun s (x : M.Carrier s) => x)
    (φ.reindexParameters c)
  have hp : (formulaCode φ M c).toDefinablePredicate = p := by
    apply StructureDefinablePredicate.ext
    funext a
    change φ.value M c a = (φ.reindexParameters c).value M (fun _ p => p) a
    rw [ParameterizedFormula.value_reindexParameters]
  apply Subtype.ext
  apply UniformFun.toFun.injective
  funext a
  change (formulaCode φ M c).toDefinablePredicate.extend e a =
    φ.value N (fun s p => e s (c s p)) a
  rw [hp]
  dsimp only [p]
  rw [StructureDefinablePredicate.extend_ofFormula]
  change (φ.reindexParameters c).value N (fun s p => e s p) a = _
  rw [ParameterizedFormula.value_reindexParameters]

variable (M)

/-- Extend an assignment by one value from the fixed-formula parameter sort. -/
def prependFormulaParameter {m : ℕ} {Δ : Context (signature (fun _ : ℕ => φ)) m}
    (p : PredicateCanonicalParameterSpace (fun _ : ℕ => φ) M)
    (a : (expandFixedFormula φ M).Assignment Δ) :
    (expandFixedFormula φ M).Assignment (Context.cons (none : Option L.SortType) Δ) := by
  intro i
  cases i using Fin.cases with
  | zero => exact p
  | succ j => exact a j

private theorem prependFormulaParameter_eq_cons {m : ℕ} {Δ : Context (signature (fun _ : ℕ => φ)) m}
    (p : (expandFixedFormula φ M).Carrier (none : Option L.SortType))
    (a : (expandFixedFormula φ M).Assignment Δ) :
    prependFormulaParameter φ M p a =
      Fin.cons (n := m) (α := fun i => (expandFixedFormula φ M).Carrier
        (Context.cons (L := signature (fun _ : ℕ => φ)) (none : Option L.SortType) Δ i)) p a := by
  funext i
  cases i using Fin.cases <;> rfl

/-- A supremum over the fixed-formula parameter sort can be evaluated
over real codes, even when the body contains other expanded symbols. -/
theorem realize_iSup_parameter_eq_iSup_codes {m : ℕ} {Δ : Context (signature (fun _ : ℕ => φ)) m}
    (body : Formula (signature (fun _ : ℕ => φ)) (Context.cons none Δ))
    (a : (expandFixedFormula φ M).Assignment Δ) :
    (Formula.iSup (Γ := Δ) none body).realize (expandFixedFormula φ M) a =
      ⨆ c : (∀ s, Names s → M.Carrier s),
        body.realize (expandFixedFormula φ M) (prependFormulaParameter φ M (formulaCode φ M c) a) := by
  simp only [prependFormulaParameter_eq_cons]
  exact Formula.realize_iSup_of_denseRange (expandFixedFormula φ M) a
    (formulaCode φ M) (denseRange_formulaCode φ M) body

/-- An infimum over the fixed-formula parameter sort can likewise be
evaluated over real codes. -/
theorem realize_iInf_parameter_eq_iInf_codes {m : ℕ} {Δ : Context (signature (fun _ : ℕ => φ)) m}
    (body : Formula (signature (fun _ : ℕ => φ)) (Context.cons none Δ))
    (a : (expandFixedFormula φ M).Assignment Δ) :
    (Formula.iInf (Γ := Δ) none body).realize (expandFixedFormula φ M) a =
      ⨅ c : (∀ s, Names s → M.Carrier s),
        body.realize (expandFixedFormula φ M) (prependFormulaParameter φ M (formulaCode φ M c) a) := by
  simp only [prependFormulaParameter_eq_cons]
  exact Formula.realize_iInf_of_denseRange (expandFixedFormula φ M) a
    (formulaCode φ M) (denseRange_formulaCode φ M) body

end

end PredicateParameterExpansion
end ContinuousLogic
