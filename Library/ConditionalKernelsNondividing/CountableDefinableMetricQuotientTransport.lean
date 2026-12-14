import ConditionalKernelsNondividing.CountableDefinableMetricQuotient
import ConditionalKernelsNondividing.DefinableMetricQuotientTransport

/-! Elementary transport of countable definable pseudometrics and their completed quotients. -/

namespace ContinuousLogic.CountableDefinableMetricQuotient

open Set Filter UniformSpace
open DefinableMetricQuotient (prependRenamings pullAssignment_prependRenamings closed_pairFormula_values_extend
  mapAssignment_prependSortsAssignment)
open scoped Topology UniformConvergence

noncomputable section

universe u v w x y z

variable {L : Signature.{u, v, w}} {Γ : RealContext L}
  {M : Prestructure.{u, v, w, x} L} {N : Prestructure.{u, v, w, y} L} (F : Schema Γ)

private def liftStage {stage n : ℕ} (hn : F.arity stage ≤ n) :
    Formula L (Context.double (prefixContext Γ n)) :=
  (F.formulas stage).substitute fun v => .variable
    (prependRenamings (Context.double (prefixContext Γ n)) (prefixContext Γ (F.arity stage))
      (fun v => Context.leftDoubleRenaming (prefixRenaming hn v)) (prefixContext Γ (F.arity stage))
      (fun v => Context.rightDoubleRenaming (prefixRenaming hn v)) v)

private theorem realize_liftStage {stage n : ℕ} (hn : F.arity stage ≤ n) (a b : Tuple Γ M) :
    (liftStage F hn).realize M (Context.doubleAssignment M (prefixContext Γ n) (truncate n a) (truncate n b)) =
      stageValue F M stage a b := by
  let c := Context.doubleAssignment M (prefixContext Γ n) (truncate n a) (truncate n b)
  let l : Context.Renaming (prefixContext Γ (F.arity stage)) (Context.double (prefixContext Γ n)) :=
    fun v => Context.leftDoubleRenaming (prefixRenaming hn v)
  let r : Context.Renaming (prefixContext Γ (F.arity stage)) (Context.double (prefixContext Γ n)) :=
    fun v => Context.rightDoubleRenaming (prefixRenaming hn v)
  have hl : Context.Renaming.pullAssignment l c = truncate (F.arity stage) a := by
    funext j
    exact Context.leftDoubleRenaming_lookup_doubleAssignment M (prefixContext Γ n)
      (truncate n a) (truncate n b) (prefixRenaming hn (.ofIndex j))
  have hr : Context.Renaming.pullAssignment r c = truncate (F.arity stage) b := by
    funext j
    exact Context.rightDoubleRenaming_lookup_doubleAssignment M (prefixContext Γ n)
      (truncate n a) (truncate n b) (prefixRenaming hn (.ofIndex j))
  simp only [liftStage, Formula.realize_substitute, Term.realize_variable, stageValue]
  apply congrArg ((F.formulas stage).realize M)
  change Context.Renaming.pullAssignment (prependRenamings _ (prefixContext Γ (F.arity stage)) l
    (prefixContext Γ (F.arity stage)) r) c = _
  simpa only [hl, hr, Context.doubleAssignment] using
    pullAssignment_prependRenamings M c (prefixContext Γ (F.arity stage)) l (prefixContext Γ (F.arity stage)) r

/-- Closed constraints on finitely many stage evaluations transfer to elementary extensions. -/
theorem closed_stageValues_extend {I : Type z} [Fintype I] (e : ElementaryEmbedding M N)
    (stages : I → ℕ) (pairs : I → Fin 3 × Fin 3) (S : Set (I → TruthValue)) (hS : IsClosed S)
    (hM : ∀ a : Fin 3 → Tuple Γ M,
      (fun i => stageValue F M (stages i) (a (pairs i).1) (a (pairs i).2)) ∈ S)
    (b : Fin 3 → Tuple Γ N) :
    (fun i => stageValue F N (stages i) (b (pairs i).1) (b (pairs i).2)) ∈ S := by
  let n := Finset.univ.sup (fun i => F.arity (stages i))
  have hn (i : I) : F.arity (stages i) ≤ n :=
    Finset.le_sup (f := fun j : I => F.arity (stages j)) (Finset.mem_univ i)
  let formulas (i : I) := liftStage F (hn i)
  have hc (c : Fin 3 → M.Assignment (prefixContext Γ n)) :
      (fun i => (formulas i).realize M (Context.doubleAssignment M (prefixContext Γ n)
        (c (pairs i).1) (c (pairs i).2))) ∈ S := by
    have he : (fun i => (formulas i).realize M (Context.doubleAssignment M (prefixContext Γ n)
        (c (pairs i).1) (c (pairs i).2))) =
        fun i => stageValue F M (stages i) (extendPrefix (c (pairs i).1)) (extendPrefix (c (pairs i).2)) := by
      funext i
      simpa only [formulas, truncate_extendPrefix] using realize_liftStage F (hn i)
        (extendPrefix (c (pairs i).1)) (extendPrefix (c (pairs i).2))
    rw [he]
    exact hM fun j => extendPrefix (c j)
  simpa only [formulas, realize_liftStage] using closed_pairFormula_values_extend e formulas pairs S hS hc
    (fun j => truncate n (b j))

private theorem error_tendsto_zero : Tendsto predicateApproximationError atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

variable {δ : DistancePredicate Γ M} (h : Approximates F δ) (e : ElementaryEmbedding M N)

include h in
/-- In the base model the approximating stages converge to the distance predicate. -/
theorem tendsto_stageValue (a b : Tuple Γ M) : Tendsto (fun k => stageValue F M k a b) atTop (𝓝 (δ a b)) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  exact (error_tendsto_zero.eventually_lt_const hε).mono fun k hk => (h k a b).trans_lt hk

include h e in
private theorem dist_stageValues_extend (k l : ℕ) (a b : Tuple Γ N) :
    dist (stageValue F N k a b) (stageValue F N l a b) ≤
      predicateApproximationError k + predicateApproximationError l := by
  let S : Set (Fin 2 → TruthValue) :=
    {v | dist (v 0) (v 1) ≤ predicateApproximationError k + predicateApproximationError l}
  have hS : IsClosed S :=
    isClosed_le ((continuous_apply (0 : Fin 2)).dist (continuous_apply (1 : Fin 2))) continuous_const
  have hc (c : Fin 3 → Tuple Γ M) :
      (fun i : Fin 2 => stageValue F M (![k, l] i) (c 0) (c 1)) ∈ S := by
    change dist (stageValue F M k (c 0) (c 1)) (stageValue F M l (c 0) (c 1)) ≤ _
    calc
      _ ≤ dist (stageValue F M k (c 0) (c 1)) (δ (c 0) (c 1)) +
          dist (δ (c 0) (c 1)) (stageValue F M l (c 0) (c 1)) := dist_triangle _ _ _
      _ ≤ _ := add_le_add (h k (c 0) (c 1)) (by rw [dist_comm]; exact h l (c 0) (c 1))
  exact closed_stageValues_extend F e ![k, l] (fun _ => (0, 1)) S hS hc ![a, b, b]

include h e in
private theorem cauchySeq_stageValue_extend (a b : Tuple Γ N) :
    CauchySeq (fun k => stageValue F N k a b) := by
  apply Metric.cauchySeq_iff.2
  intro ε hε
  obtain ⟨k, hk⟩ := eventually_atTop.1 (error_tendsto_zero.eventually_lt_const (half_pos hε))
  refine ⟨k, fun i hi j hj => ?_⟩
  exact (dist_stageValues_extend F h e i j a b).trans_lt (by linarith only [hk i hi, hk j hj])

/-- Extend the countable distance by taking the limit of the same finite formulas in the target. -/
def extendDistance : DistancePredicate Γ N :=
  fun a b => Classical.choose (cauchySeq_tendsto_of_complete (cauchySeq_stageValue_extend F h e a b))

theorem tendsto_stageValue_extendDistance (a b : Tuple Γ N) :
    Tendsto (fun k => stageValue F N k a b) atTop (𝓝 (extendDistance F h e a b)) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete (cauchySeq_stageValue_extend F h e a b))

/-- The original approximation errors remain valid on the target countable tuples. -/
theorem Approximates.extend : Approximates F (extendDistance F h e) := by
  intro k a b
  apply le_of_tendsto_of_tendsto' (tendsto_const_nhds.dist (tendsto_stageValue_extendDistance F h e a b))
    (show Tendsto (fun l => predicateApproximationError k + predicateApproximationError l) atTop
      (𝓝 (predicateApproximationError k)) by simpa using tendsto_const_nhds.add error_tendsto_zero)
  exact fun l => dist_stageValues_extend F h e k l a b

private theorem stageValue_mapTuple (k : ℕ) (a b : Tuple Γ M) :
    stageValue F N k (mapTuple e.toEmbedding a) (mapTuple e.toEmbedding b) = stageValue F M k a b := by
  unfold stageValue Context.doubleAssignment
  let head := prefixContext Γ (F.arity k)
  change (F.formulas k).realize N (Context.prependSortsAssignment N head
    (e.toEmbedding.mapAssignment (truncate (F.arity k) a)) head
    (e.toEmbedding.mapAssignment (truncate (F.arity k) b))) = _
  rw [← mapAssignment_prependSortsAssignment e]
  exact (e.map_formula _ _).symm

/-- The extension agrees with the distance of the original tuples. -/
theorem extendDistance_mapTuple (a b : Tuple Γ M) :
    extendDistance F h e (mapTuple e.toEmbedding a) (mapTuple e.toEmbedding b) = δ a b :=
  tendsto_nhds_unique ((tendsto_stageValue_extendDistance F h e
    (mapTuple e.toEmbedding a) (mapTuple e.toEmbedding b)).congr fun k => stageValue_mapTuple F e k a b)
    (tendsto_stageValue F h a b)

private def metricTests (ε : ℝ) : Set (Fin 3 × Fin 3 → TruthValue) :=
  {v | (v (0, 0) : ℝ) ≤ ε ∧ dist (v (0, 1)) (v (1, 0)) ≤ 2 * ε ∧
    (v (0, 2) : ℝ) ≤ (v (0, 1) : ℝ) + (v (1, 2) : ℝ) + 3 * ε}

private theorem isClosed_metricTests (ε : ℝ) : IsClosed (metricTests ε) := by
  have hc (ij : Fin 3 × Fin 3) : Continuous (fun v : Fin 3 × Fin 3 → TruthValue => (v ij : ℝ)) :=
    continuous_subtype_val.comp (continuous_apply ij)
  exact (isClosed_le (hc (0, 0)) continuous_const).inter
    ((isClosed_le ((continuous_apply (0, 1)).dist (continuous_apply (1, 0))) continuous_const).inter
      (isClosed_le (hc (0, 2)) (((hc (0, 1)).add (hc (1, 2))).add continuous_const)))

include h in
private theorem stageValue_metricTests (hδ : IsPseudometric M δ) (k : ℕ) (a : Fin 3 → Tuple Γ M) :
    (fun ij : Fin 3 × Fin 3 => stageValue F M k (a ij.1) (a ij.2)) ∈ metricTests (predicateApproximationError k) := by
  have hb (i j : Fin 3) :
      |(stageValue F M k (a i) (a j) : ℝ) - (δ (a i) (a j) : ℝ)| ≤ predicateApproximationError k :=
    h k (a i) (a j)
  refine ⟨?_, ?_, ?_⟩
  · linarith only [(abs_le.mp (hb 0 0)).2, hδ.zero (a 0)]
  · apply abs_le.mpr
    constructor
    · linarith only [(abs_le.mp (hb 0 1)).1, (abs_le.mp (hb 1 0)).2, hδ.symm (a 0) (a 1)]
    · linarith only [(abs_le.mp (hb 0 1)).2, (abs_le.mp (hb 1 0)).1, hδ.symm (a 0) (a 1)]
  · linarith only [(abs_le.mp (hb 0 2)).2, (abs_le.mp (hb 0 1)).1, (abs_le.mp (hb 1 2)).1,
      hδ.triangle (a 0) (a 1) (a 2)]

/-- The canonical extension of a countable definable pseudometric is a pseudometric. -/
theorem IsPseudometric.extend (hδ : IsPseudometric M δ) : IsPseudometric N (extendDistance F h e) := by
  have ht (k : ℕ) (a : Fin 3 → Tuple Γ N) :
      (fun ij : Fin 3 × Fin 3 => stageValue F N k (a ij.1) (a ij.2)) ∈ metricTests (predicateApproximationError k) :=
    closed_stageValues_extend F e (fun _ => k) id (metricTests (predicateApproximationError k))
      (isClosed_metricTests _) (stageValue_metricTests F h hδ k) a
  have hlim (a b : Tuple Γ N) :
      Tendsto (fun k => (stageValue F N k a b : ℝ)) atTop (𝓝 (extendDistance F h e a b : ℝ)) :=
    (continuous_subtype_val.tendsto _).comp (tendsto_stageValue_extendDistance F h e a b)
  constructor
  · intro a
    exact le_antisymm (le_of_tendsto_of_tendsto' (hlim a a) error_tendsto_zero
      (fun k => (ht k ![a, a, a]).1)) (extendDistance F h e a a).2.1
  · intro a b
    have hd : dist (extendDistance F h e a b) (extendDistance F h e b a) ≤ 0 :=
      le_of_tendsto_of_tendsto' ((tendsto_stageValue_extendDistance F h e a b).dist
        (tendsto_stageValue_extendDistance F h e b a))
        (by simpa using tendsto_const_nhds.mul error_tendsto_zero)
        (fun k => (ht k ![a, b, b]).2.1)
    exact congrArg Subtype.val (dist_eq_zero.mp (le_antisymm hd dist_nonneg))
  · intro a b c
    exact le_of_tendsto_of_tendsto' (hlim a c)
      (by simpa only [mul_zero, add_zero] using
        ((hlim a b).add (hlim b c)).add (tendsto_const_nhds.mul error_tendsto_zero))
      (fun k => (ht k ![a, b, c]).2.2)

namespace IsPseudometric

variable (hδ : IsPseudometric M δ)

/-- The coordinatewise embedding of real tuples preserves the countable pseudometric. -/
def mapPoint : hδ.Point → (hδ.extend F h e).Point :=
  mapTuple e.toEmbedding

theorem isometry_mapPoint : Isometry (hδ.mapPoint F h e) :=
  Isometry.of_dist_eq fun a b => congrArg Subtype.val (extendDistance_mapTuple F h e a b)

private def mapSeparationQuotient : SeparationQuotient hδ.Point → SeparationQuotient (hδ.extend F h e).Point :=
  SeparationQuotient.lift' (SeparationQuotient.mk ∘ hδ.mapPoint F h e)

private theorem mapSeparationQuotient_mk (a : hδ.Point) :
    hδ.mapSeparationQuotient F h e (SeparationQuotient.mk a) = SeparationQuotient.mk (hδ.mapPoint F h e a) :=
  SeparationQuotient.lift'_mk (SeparationQuotient.uniformContinuous_mk.comp
    (hδ.isometry_mapPoint F h e).uniformContinuous) a

private theorem isometry_mapSeparationQuotient : Isometry (hδ.mapSeparationQuotient F h e) := by
  apply Isometry.of_dist_eq
  intro p q
  obtain ⟨a, rfl⟩ := SeparationQuotient.surjective_mk p
  obtain ⟨b, rfl⟩ := SeparationQuotient.surjective_mk q
  rw [mapSeparationQuotient_mk, mapSeparationQuotient_mk, SeparationQuotient.dist_mk, SeparationQuotient.dist_mk]
  exact (hδ.isometry_mapPoint F h e).dist_eq a b

/-- The induced isometry between the completed countable distance-profile spaces. -/
def mapProfile : ProfileSpace M δ → ProfileSpace N (extendDistance F h e) :=
  (hδ.extend F h e).completedQuotientEquiv ∘ Completion.map (hδ.mapSeparationQuotient F h e) ∘
    hδ.completedQuotientEquiv.symm

theorem isometry_mapProfile : Isometry (hδ.mapProfile F h e) :=
  (hδ.extend F h e).completedQuotientEquiv.isometry.comp
    ((hδ.isometry_mapSeparationQuotient F h e).completion_map.comp hδ.completedQuotientEquiv.symm.isometry)

@[simp]
theorem mapProfile_profileCode (a : hδ.Point) :
    hδ.mapProfile F h e (profileCode M δ a) = profileCode N (extendDistance F h e) (mapTuple e.toEmbedding a) := by
  have ha : hδ.completedQuotientEquiv.symm (profileCode M δ a) =
      ((SeparationQuotient.mk a : SeparationQuotient hδ.Point) : Completion (SeparationQuotient hδ.Point)) := by
    apply hδ.completedQuotientEquiv.injective
    rw [IsometryEquiv.apply_symm_apply, completedQuotientEquiv_coe, separationProfile_mk]
  unfold mapProfile
  simp only [Function.comp_apply, ha, Completion.map_coe (hδ.isometry_mapSeparationQuotient F h e).uniformContinuous,
    mapSeparationQuotient_mk, completedQuotientEquiv_coe, separationProfile_mk]
  rfl

/-- A transported completed profile has the same value on every transported real tuple. -/
theorem evaluate_mapProfile_mapTuple (q : ProfileSpace M δ) (a : hδ.Point) :
    UniformFun.toFun (hδ.mapProfile F h e q).1 (mapTuple e.toEmbedding a) = UniformFun.toFun q.1 a := by
  apply Subtype.ext
  rw [(hδ.extend F h e).evaluate_eq_dist_profileCode, ← hδ.mapProfile_profileCode F h e a,
    (hδ.isometry_mapProfile F h e).dist_eq, hδ.evaluate_eq_dist_profileCode]

end IsPseudometric

end

end ContinuousLogic.CountableDefinableMetricQuotient
