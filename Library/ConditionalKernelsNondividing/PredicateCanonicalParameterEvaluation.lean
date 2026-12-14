import ConditionalKernelsNondividing.DefinablePredicateCanonicalParameterEmbeddings

/-! Model-independent continuity of evaluation on completed predicate parameter spaces. -/

namespace ContinuousLogic
namespace PredicateCanonicalParameterSpace

open Filter Set
open scoped NNReal Topology UniformConvergence

noncomputable section

universe u v w x y z

variable {L : Signature.{u, v, w}} {Names : L.SortType → Type z}
  {n : ℕ} {Γ : Context L n}
  {M : Prestructure.{u, v, w, x} L} {N : Prestructure.{u, v, w, y} L}

private def approximationErrorNN (k : ℕ) : ℝ≥0 :=
  ⟨predicateApproximationError k, (predicateApproximationError_pos k).le⟩

variable (formulas : ℕ → ParameterizedFormula L Names Γ)

private def stageBound (k : ℕ) (d : ℝ≥0) : ℝ≥0 :=
  2 * approximationErrorNN k + (formulas k).formula.modulus d

private def objectBound (d : ℝ≥0) : ℝ≥0 :=
  ⨅ k, stageBound formulas k d

private theorem objectBound_le_stageBound (k : ℕ) (d : ℝ≥0) :
    objectBound formulas d ≤ stageBound formulas k d :=
  ciInf_le' _ k

private theorem objectBound_zero : objectBound formulas 0 = 0 := by
  have h : (objectBound formulas 0 : ℝ) ≤ 0 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
    have hb := NNReal.coe_le_coe.mpr (objectBound_le_stageBound formulas k 0)
    change 1 / ((k : ℝ) + 1) < ε / 2 at hk
    simp only [stageBound, DistanceControl.map_zero, add_zero, NNReal.coe_mul, NNReal.coe_ofNat,
      approximationErrorNN, predicateApproximationError] at hb
    change (objectBound formulas 0 : ℝ) ≤ 2 * (1 / ((k : ℝ) + 1)) at hb
    linarith
  exact le_antisymm (by exact_mod_cast h) (zero_le _)

private theorem tendsto_objectBound_zero : Tendsto (objectBound formulas) (𝓝 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < ε / 4 by positivity)
  let ω := (formulas k).formula.modulus
  obtain ⟨δ, hδ, hω⟩ := Metric.tendsto_nhds_nhds.mp ω.tendsto_zero (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun d hd => ?_⟩
  have hsmall := hω hd
  change dist (ω d : ℝ) 0 < ε / 2 at hsmall
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)] at hsmall
  have hb := NNReal.coe_le_coe.mpr (objectBound_le_stageBound formulas k d)
  change (objectBound formulas d : ℝ) ≤ (2 : ℝ) * predicateApproximationError k + (ω d : ℝ) at hb
  change 1 / ((k : ℝ) + 1) < ε / 4 at hk
  change dist (objectBound formulas d : ℝ) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)]
  unfold predicateApproximationError at hb
  linarith

/-- A common control for variation in the object tuple, computed from the
formula sequence and its uniform approximation errors. -/
def objectControl : DistanceControl where
  toFun := objectBound formulas
  monotone' := by
    intro d e hde
    apply le_ciInf
    intro k
    exact (objectBound_le_stageBound formulas k d).trans
      (add_le_add le_rfl ((formulas k).formula.modulus.monotone hde))
  map_zero' := objectBound_zero formulas
  tendsto_zero' := tendsto_objectBound_zero formulas

/-- The value of the predicate represented by a completed parameter. -/
def evaluate {formulas : ℕ → ParameterizedFormula L Names Γ}
    (q : PredicateCanonicalParameterSpace formulas M) (a : M.Assignment Γ) : TruthValue :=
  UniformFun.toFun q.1 a

/-- The completed parameter space has diameter at most one. -/
theorem dist_le_one (q r : PredicateCanonicalParameterSpace formulas M) : dist q r ≤ 1 := by
  change dist q.1 r.1 ≤ 1
  apply (UniformFun.dist_le zero_le_one).mpr
  intro a
  let u := q.evaluate a
  let v := r.evaluate a
  change |(u : ℝ) - (v : ℝ)| ≤ 1
  exact abs_le.mpr ⟨by linarith [u.2.1, v.2.2], by linarith [u.2.2, v.2.1]⟩

private theorem nndist_evaluate_le_stageBound
    (q : PredicateCanonicalParameterSpace formulas M) (a b : M.Assignment Γ) (k : ℕ) :
    nndist (q.evaluate a) (q.evaluate b) ≤ stageBound formulas k (nndist a b) := by
  let good : Set (M.Assignment Γ →ᵤ TruthValue) :=
    {f | nndist (UniformFun.toFun f a) (UniformFun.toFun f b) ≤ stageBound formulas k (nndist a b)}
  have hgood : IsClosed good :=
    isClosed_le ((UniformFun.lipschitzWith_eval a).continuous.nndist
      (UniformFun.lipschitzWith_eval b).continuous) continuous_const
  apply closure_minimal ?_ hgood q.2
  intro f hf
  obtain ⟨c, hc⟩ := hf k
  let g := (formulas k).value M c
  have happrox (s : M.Assignment Γ) : dist (g s) (UniformFun.toFun f s) ≤ predicateApproximationError k :=
    (UniformFun.dist_le (predicateApproximationError_pos k).le).mp hc s
  have hmiddle : nndist (g a) (g b) ≤ (formulas k).formula.modulus (nndist a b) := by
    simpa only [g, tupleNNDist, nndist_pi_def] using (formulas k).nndist_value_le M c a b
  have hmiddle' : dist (g a) (g b) ≤ ((formulas k).formula.modulus (nndist a b) : ℝ) := by
    exact_mod_cast hmiddle
  have htriangle := dist_triangle4 (UniformFun.toFun f a) (g a) (g b) (UniformFun.toFun f b)
  rw [dist_comm (UniformFun.toFun f a) (g a)] at htriangle
  have hresult : dist (UniformFun.toFun f a) (UniformFun.toFun f b) ≤
      (stageBound formulas k (nndist a b) : ℝ) := by
    change dist (UniformFun.toFun f a) (UniformFun.toFun f b) ≤
      2 * predicateApproximationError k + ((formulas k).formula.modulus (nndist a b) : ℝ)
    linarith [happrox a, happrox b]
  change nndist (UniformFun.toFun f a) (UniformFun.toFun f b) ≤ _
  exact_mod_cast hresult

/-- The object-tuple control works on every completed point in every model. -/
theorem objectControl_controls_evaluate (q : PredicateCanonicalParameterSpace formulas M) :
    (objectControl formulas).Controls q.evaluate := by
  intro a b
  apply le_ciInf
  exact nndist_evaluate_le_stageBound formulas q a b

/-- A common control for evaluation jointly in a canonical parameter and
an object tuple, each equipped with its prescribed metric. -/
def evaluationControl : DistanceControl where
  toFun := fun d => d + objectControl formulas d
  monotone' := fun _ _ h => add_le_add h ((objectControl formulas).monotone h)
  map_zero' := by simp
  tendsto_zero' := by simpa using tendsto_id.add (objectControl formulas).tendsto_zero

theorem evaluationControl_controls_evaluate :
    (evaluationControl formulas).Controls
      (fun x : PredicateCanonicalParameterSpace formulas M × M.Assignment Γ => x.1.evaluate x.2) := by
  intro a b
  have hfirst : nndist a.1 b.1 ≤ nndist a b := by
    apply NNReal.coe_le_coe.mp
    change dist a.1 b.1 ≤ dist a b
    rw [Prod.dist_eq]
    exact le_max_left _ _
  have hsecond : nndist a.2 b.2 ≤ nndist a b := by
    apply NNReal.coe_le_coe.mp
    change dist a.2 b.2 ≤ dist a b
    rw [Prod.dist_eq]
    exact le_max_right _ _
  have hparameter : nndist (a.1.evaluate b.2) (b.1.evaluate b.2) ≤ nndist a.1 b.1 := by
    simpa only [one_mul] using (UniformFun.lipschitzWith_eval b.2).nndist_le a.1.1 b.1.1
  calc
    _ ≤ nndist (a.1.evaluate a.2) (a.1.evaluate b.2) +
      nndist (a.1.evaluate b.2) (b.1.evaluate b.2) := nndist_triangle _ _ _
    _ ≤ objectControl formulas (nndist a b) + nndist a b :=
      add_le_add ((objectControl_controls_evaluate formulas a.1 a.2 b.2).trans
        ((objectControl formulas).monotone hsecond)) (hparameter.trans hfirst)
    _ = evaluationControl formulas (nndist a b) := add_comm _ _

theorem uniformContinuous_evaluate :
    UniformContinuous (fun x : PredicateCanonicalParameterSpace formulas M × M.Assignment Γ =>
      x.1.evaluate x.2) :=
  (evaluationControl_controls_evaluate formulas).uniformContinuous

@[simp]
theorem evaluate_embed (e : ElementaryEmbedding M N)
    (q : PredicateCanonicalParameterSpace formulas M) (a : M.Assignment Γ) :
    (q.embed e).evaluate (e.toEmbedding.mapAssignment a) = q.evaluate a :=
  q.embed_value e a

end

end PredicateCanonicalParameterSpace
end ContinuousLogic
