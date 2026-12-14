import ConditionalKernelsNondividing.CountableCodePreservation
import ConditionalKernelsNondividing.IndexedStationaryTypes
import Mathlib.Topology.Order.OrderClosed

/-! Quotient-point recovery from its mixed code diagram.

Self-prefix evaluations of a full code vanish exactly. A uniform triangle
bound then detects a quotient point from types of its real code coordinates.
This uses the mixed parameter diagram itself, rather than requiring the
complete real codes of those parameters to lie in a conditioning base.
-/

namespace ContinuousLogic

open Set Filter
open scoped Topology

noncomputable section

universe u v w a x y z

namespace CountableDefinableMetricQuotient

variable {L : Signature.{u, v, w}} {Γ : RealContext L}
  {M : Prestructure.{u, v, w, x} L} {δ : DistancePredicate Γ M}

/-- Every prefix of a code has zero evaluation at its own quotient point. -/
theorem prefixEvaluation_profileCode_self (hδ : IsPseudometric M δ) (c : Tuple Γ M) (n : ℕ) :
    prefixEvaluation (profileCode M δ c) (truncate n c) = trueValue := by
  apply le_antisymm
  · calc
      _ ≤ δ c c := iInf_le (fun a : PrefixFiber (truncate n c) => δ c a.1) ⟨c, rfl⟩
      _ = trueValue := Subtype.ext (hδ.zero c)
  · exact bot_le

/-- A sufficiently long common prefix bounds the distance of any two
quotient points by their prefix evaluations and a vanishing uniform error. -/
theorem dist_le_prefixEvaluation_add {F : Schema Γ} (h : Approximates F δ)
    (hδ : IsPseudometric M δ) (k : ℕ) (q r : ProfileSpace M δ)
    (b : M.Assignment (prefixContext Γ (F.arity k))) :
    dist q r ≤ (prefixEvaluation q b : ℝ) + (prefixEvaluation r b : ℝ) +
      4 * predicateApproximationError k := by
  let c := extendPrefix b
  have hc : truncate (F.arity k) c = b := truncate_extendPrefix b
  have hq := dist_prefixEvaluation_truncate_le h hδ k q c
  have hr := dist_prefixEvaluation_truncate_le h hδ k r c
  rw [hc] at hq hr
  change |(prefixEvaluation q b : ℝ) - ((UniformFun.toFun q.1 c : TruthValue) : ℝ)| ≤ _ at hq
  change |(prefixEvaluation r b : ℝ) - ((UniformFun.toFun r.1 c : TruthValue) : ℝ)| ≤ _ at hr
  rw [hδ.evaluate_eq_dist_profileCode] at hq hr
  have hq' := (abs_sub_le_iff.mp hq).2
  have hr' := (abs_sub_le_iff.mp hr).2
  have ht := dist_triangle q (profileCode M δ c) r
  rw [dist_comm (profileCode M δ c) r] at ht
  linarith

end CountableDefinableMetricQuotient

namespace CompleteTypeSpace

/-- A closed real inequality between formula evaluations passes from all
realized tuples to every complete type in the logic closure. -/
theorem le_evaluation_add_of_forall_realized
    {L : Signature.{u, v, w}} {Names : L.SortType → Type z}
    {n : ℕ} {Γ : Context L n} {M : Prestructure.{u, v, w, x} L}
    (parameter : ∀ s, Names s → M.Carrier s) (q : CompleteTypeSpace M parameter Γ)
    (φ ψ : ParameterizedFormula L Names Γ) (D C : ℝ)
    (hbound : ∀ b, D ≤ (φ.value M parameter b : ℝ) + (ψ.value M parameter b : ℝ) + C) :
    D ≤ (q.1 φ : ℝ) + (q.1 ψ : ℝ) + C := by
  have hφ : Continuous (fun p : CompleteTypeSpace M parameter Γ => (p.1 φ : ℝ)) :=
    continuous_subtype_val.comp (continuous_evaluation φ)
  have hψ : Continuous (fun p : CompleteTypeSpace M parameter Γ => (p.1 ψ : ℝ)) :=
    continuous_subtype_val.comp (continuous_evaluation ψ)
  exact (denseRange_realizedType M parameter).induction_on q
    (isClosed_le continuous_const ((hφ.add hψ).add continuous_const))
    (fun b => by simpa only [realizedType_apply] using hbound b)

end CompleteTypeSpace

namespace CountableDefinableMetricQuotientFamily

open CompleteTypeSpace
open CountableDefinableMetricQuotient (Tuple ProfileSpace prefixContext truncate profileCode prefixEvaluation)

variable {L : Signature.{u, v, w}} {ι : Type a} (F : Schema L ι)

/-- The finite-prefix evaluation predicate with one named quotient point. -/
def prefixEvaluationFormula {Names : (signature F).SortType → Type y}
    (i : ι) (name : Names (.inr i)) (n : ℕ) :
    ParameterizedFormula (signature F) Names (Sum.inl ∘ prefixContext (F.domain i) n) where
  formulaArity := n + 1
  formulaDomain := Fin.cons (.inr i) (Sum.inl ∘ prefixContext (F.domain i) n)
  source := Fin.cons (.parameter name) (fun j => .variable (.ofIndex j))
  formula := .predicate (.evaluate i n) (fun j => .variable (.ofIndex j))

theorem prefixEvaluationFormula_reindexParameters
    {Names : (signature F).SortType → Type y} {Other : (signature F).SortType → Type z}
    (map : ∀ s, Names s → Other s) (i : ι) (name : Names (.inr i)) (n : ℕ) :
    (prefixEvaluationFormula F i name n).reindexParameters map =
      prefixEvaluationFormula F i (map (.inr i) name) n := by
  unfold prefixEvaluationFormula ParameterizedFormula.reindexParameters
  congr 1
  funext j
  cases j using Fin.cases <;> rfl

variable {M : Prestructure.{u, v, w, x} L} (δ : Distances F M) (h : Approximates F δ)

@[simp]
theorem value_prefixEvaluationFormula {Names : (signature F).SortType → Type y}
    (parameter : ∀ s, Names s → (expand F δ h).Carrier s)
    (i : ι) (name : Names (.inr i)) (n : ℕ) (b : M.Assignment (prefixContext (F.domain i) n)) :
    (prefixEvaluationFormula F i name n).value (expand F δ h) parameter b =
      prefixEvaluation (parameter (.inr i) name) b := by
  rfl

/-- Retaining the mixed diagram over a named code point forces every
self-prefix evaluation of the global code type to vanish. -/
theorem prefixEvaluation_type_eq_trueValue_of_codeDiagram
    (hδ : IsPseudometric F δ) (i : ι) (c : Tuple (F.domain i) M)
    (q : IndexedGlobalType (expand F δ h) (Sum.inl ∘ F.domain i))
    {Names : (signature F).SortType → Type y}
    (parameter : ∀ s, Names s → (expand F δ h).Carrier s) (name : Names (.inr i))
    (hname : parameter (.inr i) name = profileCode M (δ i) c)
    (hdiagram : ∀ n indices,
      parameterRestriction parameter (expand F δ h) (fun _ a => a) (q.finiteType n indices) =
        realizedType (expand F δ h) parameter
          (realAssignment F δ h (Ω := F.domain i ∘ indices) (fun j => c (indices j)))) (n : ℕ) :
    (q.finiteType n (fun j => j.val)).1
      (prefixEvaluationFormula F i (profileCode M (δ i) c) n) = trueValue := by
  have hv := congrArg (fun p => p.1 (prefixEvaluationFormula F i name n))
    (hdiagram n (fun j => j.val))
  change (q.finiteType n (fun j => j.val)).1
      ((prefixEvaluationFormula F i name n).reindexParameters parameter) =
    (prefixEvaluationFormula F i name n).value (expand F δ h) parameter (truncate n c) at hv
  rw [prefixEvaluationFormula_reindexParameters] at hv
  have hv' : (q.finiteType n (fun j => j.val)).1
      (prefixEvaluationFormula F i (profileCode M (δ i) c) n) =
      prefixEvaluation (profileCode M (δ i) c) (truncate n c) := by
    simpa only [value_prefixEvaluationFormula, hname] using hv
  exact hv'.trans (CountableDefinableMetricQuotient.prefixEvaluation_profileCode_self (hδ i) c n)

/-- A global code type's stabilizer fixes the quotient point once its
self-prefix evaluations vanish. Only finite formula values are tested. -/
theorem fixes_profileCode_of_preserves_codeType
    (hδ : IsPseudometric F δ) (i : ι) (c : Tuple (F.domain i) M)
    (q : IndexedGlobalType (expand F δ h) (Sum.inl ∘ F.domain i))
    (hzero : ∀ n, (q.finiteType n (fun j => j.val)).1
      (prefixEvaluationFormula F i (profileCode M (δ i) c) n) = trueValue)
    (σ : Isomorphism (expand F δ h) (expand F δ h))
    (hσ : ∀ n indices (φ : ParameterizedFormula (signature F) (expand F δ h).Carrier
        ((Sum.inl ∘ F.domain i) ∘ indices)),
      (q.finiteType n indices).1 (φ.reindexParameters (fun s a => σ s a)) =
        (q.finiteType n indices).1 φ) :
    σ (.inr i) (profileCode M (δ i) c) = profileCode M (δ i) c := by
  let e := profileCode M (δ i) c
  have hbound (k : ℕ) : dist e (σ (.inr i) e) ≤ 4 * predicateApproximationError k := by
    let n := (F.distances i).arity k
    let p := q.finiteType n (fun j => j.val)
    let φ : ParameterizedFormula (signature F) (expand F δ h).Carrier
        (Sum.inl ∘ prefixContext (F.domain i) n) := prefixEvaluationFormula F i e n
    let ψ : ParameterizedFormula (signature F) (expand F δ h).Carrier
        (Sum.inl ∘ prefixContext (F.domain i) n) := prefixEvaluationFormula F i (σ (.inr i) e) n
    have hφ : p.1 φ = trueValue := hzero n
    have hψ : p.1 ψ = trueValue := by
      have hv := hσ n (fun j => j.val) φ
      change p.1 ((prefixEvaluationFormula F i e n).reindexParameters (fun s a => σ s a)) = p.1 φ at hv
      rw [prefixEvaluationFormula_reindexParameters] at hv
      exact hv.trans hφ
    have hv := le_evaluation_add_of_forall_realized (fun _ a => a) p φ ψ
      (dist e (σ (.inr i) e)) (4 * predicateApproximationError k) (by
        intro b
        simpa only [φ, ψ, value_prefixEvaluationFormula] using
          CountableDefinableMetricQuotient.dist_le_prefixEvaluation_add
            (h i) (hδ i) k e (σ (.inr i) e) b)
    rw [hφ, hψ] at hv
    simpa only [show (trueValue : ℝ) = 0 from rfl, zero_add] using hv
  have herr : Tendsto (fun k => 4 * predicateApproximationError k) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto predicateApproximationError atTop (𝓝 0)).const_mul (4 : ℝ)
  have hd : dist e (σ (.inr i) e) ≤ 0 := ge_of_tendsto herr (Eventually.of_forall hbound)
  exact (dist_eq_zero.mp (le_antisymm hd dist_nonneg)).symm

/-- Preserving a global extension of the mixed code diagram fixes its
original named quotient point. No real-code support for the parameter family,
saturation, stability, or size bound is required. -/
theorem fixes_profileCode_of_preserves_mixedCodeDiagram
    (hδ : IsPseudometric F δ) (i : ι) (c : Tuple (F.domain i) M)
    (q : IndexedGlobalType (expand F δ h) (Sum.inl ∘ F.domain i))
    {Names : (signature F).SortType → Type y}
    (parameter : ∀ s, Names s → (expand F δ h).Carrier s) (name : Names (.inr i))
    (hname : parameter (.inr i) name = profileCode M (δ i) c)
    (hdiagram : ∀ n indices,
      parameterRestriction parameter (expand F δ h) (fun _ a => a) (q.finiteType n indices) =
        realizedType (expand F δ h) parameter
          (realAssignment F δ h (Ω := F.domain i ∘ indices) (fun j => c (indices j))))
    (σ : Isomorphism (expand F δ h) (expand F δ h))
    (hσ : ∀ n indices (φ : ParameterizedFormula (signature F) (expand F δ h).Carrier
        ((Sum.inl ∘ F.domain i) ∘ indices)),
      (q.finiteType n indices).1 (φ.reindexParameters (fun s a => σ s a)) =
        (q.finiteType n indices).1 φ) :
    σ (.inr i) (profileCode M (δ i) c) = profileCode M (δ i) c :=
  fixes_profileCode_of_preserves_codeType F δ h hδ i c q
    (prefixEvaluation_type_eq_trueValue_of_codeDiagram F δ h hδ i c q parameter name hname hdiagram) σ hσ

end CountableDefinableMetricQuotientFamily

end

end ContinuousLogic
