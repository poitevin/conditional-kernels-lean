import ConditionalKernelsNondividing.CountableTupleFormulas
import ContinuousLogic.Los
import ContinuousLogic.Types.Realization

/-! Actual countable real codes for completed quotient points in an uncountably saturated source. -/

namespace ContinuousLogic.CountableDefinableMetricQuotient

open Filter Set
open scoped Topology

noncomputable section

universe u v w x y z

variable {L : Signature.{u, v, w}} {Γ : RealContext L}

section StageParameters

variable {Names : L.SortType → Type z} {n : ℕ} {Δ : Context L n}

private def prependSources :
    {k : ℕ} → (front : Context L k) →
      (∀ i, TupleVariableSource Δ Names (front i)) → {m : ℕ} →
      (suffix : Context L m) → (∀ i, TupleVariableSource Δ Names (suffix i)) →
      ∀ i, TupleVariableSource Δ Names ((Context.prepend (Context.sorts front) suffix) i)
  | 0, _, _, _, _, right => right
  | k + 1, front, left, _, suffix, right =>
    Fin.cons (left 0) (prependSources (fun i : Fin k => front i.succ) (fun i => left i.succ) suffix right)

private theorem prependSources_value (M : Prestructure.{u, v, w, x} L)
    (parameter : ∀ s, Names s → M.Carrier s) (a : M.Assignment Δ) :
    {k : ℕ} → (front : Context L k) →
      (left : ∀ i, TupleVariableSource Δ Names (front i)) → {m : ℕ} →
      (suffix : Context L m) → (right : ∀ i, TupleVariableSource Δ Names (suffix i)) →
      (fun i => (prependSources front left suffix right i).value M parameter a) =
        Context.prependSortsAssignment M front (fun i => (left i).value M parameter a)
          suffix (fun i => (right i).value M parameter a)
  | 0, _, _, _, _, _ => rfl
  | k + 1, front, left, _, suffix, right => by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      exact congrFun (prependSources_value M parameter a (fun j : Fin k => front j.succ)
        (fun j => left j.succ) suffix right) i

/-- One distance-approximation stage with its second tuple supplied by named parameters. -/
def parameterizedStage (F : Schema Γ) (stage : ℕ)
    (names : Assignment Names (prefixContext Γ (F.arity stage))) :
    ParameterizedFormula L Names (prefixContext Γ (F.arity stage)) where
  formulaArity := _
  formulaDomain := Context.double (prefixContext Γ (F.arity stage))
  source := prependSources (prefixContext Γ (F.arity stage)) (fun i => .variable (.ofIndex i))
    (prefixContext Γ (F.arity stage)) (fun i => .parameter (names i))
  formula := F.formulas stage

/-- Evaluating the parameterized stage gives the original doubled-context formula. -/
theorem parameterizedStage_value (F : Schema Γ) (stage : ℕ)
    (names : Assignment Names (prefixContext Γ (F.arity stage)))
    (M : Prestructure.{u, v, w, x} L) (parameter : ∀ s, Names s → M.Carrier s) (a : Tuple Γ M) :
    (parameterizedStage F stage names).value M parameter (truncate (F.arity stage) a) =
      (F.formulas stage).realize M (Context.doubleAssignment M (prefixContext Γ (F.arity stage))
        (truncate (F.arity stage) a) (fun i => parameter _ (names i))) := by
  apply congrArg ((F.formulas stage).realize M)
  exact prependSources_value M parameter (truncate (F.arity stage) a)
    (prefixContext Γ (F.arity stage)) (fun i => .variable (.ofIndex i))
    (prefixContext Γ (F.arity stage)) (fun i => .parameter (names i))

end StageParameters

private theorem dist_ultralimit_le_of_forall_dist_le {ι : Type y}
    (V : Ultrafilter ι) (a b : ι → TruthValue) (ε : ℝ) (h : ∀ i, dist (a i) (b i) ≤ ε) :
    dist (TruthValue.ultralimit V a) (TruthValue.ultralimit V b) ≤ ε := by
  have hab := TruthValue.ultralimit_coe_le_of_eventually_le_add_const V a b ε
    (Eventually.of_forall fun i => by have hi := (abs_le.mp (h i)).2; linarith only [hi])
  have hba := TruthValue.ultralimit_coe_le_of_eventually_le_add_const V b a ε
    (Eventually.of_forall fun i => by have hi := (abs_le.mp (h i)).1; linarith only [hi])
  change |(TruthValue.ultralimit V a : ℝ) - (TruthValue.ultralimit V b : ℝ)| ≤ ε
  exact abs_le.mpr ⟨by linarith only [hba], by linarith only [hab]⟩

private theorem exists_countable_coordinateBase (U : Structure.{u, v, w, x} L)
    (a : ℕ → Tuple Γ U.toPrestructure) :
    ∃ A : ∀ s, Set (U.Carrier s), Countable (Σ s, LiftedSubsetNames U A s) ∧
      ∀ k i, a k i ∈ A (Γ i) := by
  let point (i : ℕ × ℕ) : ULift.{max u v w x} (Σ s, U.Carrier s) := ULift.up ⟨Γ i.2, a i.1 i.2⟩
  let A (s : L.SortType) : Set (U.Carrier s) := {b | ULift.up ⟨s, b⟩ ∈ Set.range point}
  let unpack (b : Set.range point) : Σ s, LiftedSubsetNames U A s :=
    ⟨b.val.down.1, ULift.up ⟨b.val.down.2, b.property⟩⟩
  have hsurj : Function.Surjective unpack := by
    rintro ⟨s, b⟩
    exact ⟨⟨ULift.up ⟨s, b.down.1⟩, b.down.2⟩, rfl⟩
  letI : Countable (Set.range point) := (Set.countable_range point).to_subtype
  exact ⟨A, hsurj.countable, fun k i => ⟨(k, i), rfl⟩⟩

variable {U : Structure.{u, v, w, x} L}
local notation "M" => Structure.toPrestructure U

set_option maxHeartbeats 1500000 in
/-- Every point of a completed countable definable quotient has an actual countable real
code in an uncountably saturated source. A completed ultrapower and countable tuple transfer
realize the limiting finite-prefix formula values; stability and homogeneity are unnecessary. -/
theorem profileCode_surjective_of_isSaturated
    {κ : Cardinal.{max u v w x}} (hsat : IsSaturated M κ) (hκ : Cardinal.aleph0 < κ)
    (F : Schema Γ) (δ : DistancePredicate Γ M) (h : Approximates F δ) (hδ : IsPseudometric M δ) :
    Function.Surjective (profileCode M δ) := by
  intro q
  have hdense (k : ℕ) : ∃ a : Tuple Γ M,
      dist (profileCode M δ a) q < predicateApproximationError k := by
    obtain ⟨a, ha⟩ := Metric.denseRange_iff.mp (denseRange_profileCode M δ)
      q (predicateApproximationError k) (predicateApproximationError_pos k)
    exact ⟨a, by rwa [dist_comm]⟩
  choose a ha using hdense
  obtain ⟨A, hcount, hcoordinates⟩ := exists_countable_coordinateBase U a
  letI : Countable (Σ s, LiftedSubsetNames U A s) := hcount
  have hA : Cardinal.mk (Σ s, LiftedSubsetNames U A s) < κ :=
    (Cardinal.mk_le_aleph0_iff.mpr hcount).trans_lt hκ
  let V : Ultrafilter ℕ := Ultrafilter.of atTop
  let N := (ReducedProduct.completedReducedProduct V (fun _ : ℕ => M)).toPrestructure
  let e : ElementaryEmbedding M N := ReducedProduct.diagonalCompletedElementaryEmbedding V M
  let internal : Tuple Γ N := fun i =>
    (ReducedProduct.rawPrestructure V (fun _ : ℕ => M)).completionEmbedding (Γ i) (fun k => a k i)
  obtain ⟨b, hb⟩ := hsat.exists_countableTuple_formulaValues_of_elementaryEmbedding hκ.le e
    (liftedSubsetParameter U A) hA internal
  have herr : Tendsto predicateApproximationError atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hseq : Tendsto (fun k => profileCode M δ (a k)) atTop (𝓝 q) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    exact (herr.eventually_lt_const hε).mono fun k hk => (ha k).trans hk
  have hseqV : Tendsto (fun k => profileCode M δ (a k)) V (𝓝 q) :=
    hseq.mono_left (Ultrafilter.of_le atTop)
  let d (k : ℕ) : TruthValue := TruthValue.ultralimit V (fun j => δ (a j) (a k))
  have hd (k : ℕ) : (d k : ℝ) = dist q (profileCode M δ (a k)) := by
    have hlim : Tendsto (fun j => (δ (a j) (a k) : ℝ)) V (𝓝 (d k : ℝ)) :=
      continuous_subtype_val.continuousAt.tendsto.comp
        (Ultralimit.tendsto_along V (fun j => δ (a j) (a k)))
    have hdist (j : ℕ) : dist (profileCode M δ (a j)) (profileCode M δ (a k)) =
        (δ (a j) (a k) : ℝ) := hδ.isometry_profileCode.dist_eq (a j) (a k)
    exact tendsto_nhds_unique hlim ((hseqV.dist tendsto_const_nhds).congr hdist)
  let names (stage k : ℕ) : Assignment (LiftedSubsetNames U A) (prefixContext Γ (F.arity stage)) :=
    fun i => ULift.up ⟨a k i.val, hcoordinates k i.val⟩
  let ψ (stage k : ℕ) := parameterizedStage F stage (names stage k)
  have hψ (stage k : ℕ) (c : Tuple Γ M) :
      (ψ stage k).value M (liftedSubsetParameter U A) (truncate (F.arity stage) c) =
        stageValue F M stage c (a k) :=
    parameterizedStage_value F stage (names stage k) M (liftedSubsetParameter U A) c
  have hdelta (k : ℕ) : δ b (a k) = d k := by
    have hbound (stage : ℕ) : dist (δ b (a k)) (d k) ≤ 2 * predicateApproximationError stage := by
      have hLos : (ψ stage k).value N (fun s p => e s (liftedSubsetParameter U A s p))
          (truncate (F.arity stage) internal) =
          TruthValue.ultralimit V (fun j => stageValue F M stage (a j) (a k)) := by
        have hvalue := ParameterizedFormula.value_completedReducedProduct V M (liftedSubsetParameter U A)
          (ψ stage k) (fun j => truncate (F.arity stage) (a j))
        simpa only [hψ] using hvalue
      have hstage : stageValue F M stage b (a k) =
          TruthValue.ultralimit V (fun j => stageValue F M stage (a j) (a k)) :=
        (hψ stage k b).symm.trans ((hb (F.arity stage) (ψ stage k)).symm.trans hLos)
      have hclose : dist (TruthValue.ultralimit V (fun j => stageValue F M stage (a j) (a k))) (d k) ≤
          predicateApproximationError stage :=
        dist_ultralimit_le_of_forall_dist_le V _ _ _ (fun j => h stage (a j) (a k))
      calc
        dist (δ b (a k)) (d k) ≤ dist (δ b (a k)) (stageValue F M stage b (a k)) +
            dist (stageValue F M stage b (a k)) (d k) := dist_triangle _ _ _
        _ ≤ predicateApproximationError stage + predicateApproximationError stage :=
          add_le_add (by rw [dist_comm]; exact h stage b (a k)) (by rw [hstage]; exact hclose)
        _ = 2 * predicateApproximationError stage := by ring
    have hzero : dist (δ b (a k)) (d k) ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds
        (show Tendsto (fun stage => 2 * predicateApproximationError stage) atTop (𝓝 (0 : ℝ)) by
          simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul herr) hbound
    exact dist_eq_zero.mp (le_antisymm hzero dist_nonneg)
  have hdist (k : ℕ) : dist (profileCode M δ b) (profileCode M δ (a k)) =
      dist q (profileCode M δ (a k)) :=
    (hδ.isometry_profileCode.dist_eq b (a k)).trans ((congrArg Subtype.val (hdelta k)).trans (hd k))
  refine ⟨b, ?_⟩
  apply dist_eq_zero.mp
  have hleft : Tendsto (fun k => dist (profileCode M δ b) (profileCode M δ (a k))) atTop
      (𝓝 (dist (profileCode M δ b) q)) := tendsto_const_nhds.dist hseq
  have hright : Tendsto (fun k => dist (profileCode M δ b) (profileCode M δ (a k))) atTop (𝓝 (0 : ℝ)) := by
    have hq : Tendsto (fun k => dist q (profileCode M δ (a k))) atTop (𝓝 (0 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := q)).dist hseq
    exact hq.congr fun k => (hdist k).symm
  exact tendsto_nhds_unique hleft hright

end

end ContinuousLogic.CountableDefinableMetricQuotient
