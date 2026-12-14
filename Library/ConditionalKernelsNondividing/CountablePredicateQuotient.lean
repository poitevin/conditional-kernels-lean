import ConditionalKernelsNondividing.CountableDefinableMetricQuotientTypes

/-! Canonical predicate parameters as countable definable metric quotients. -/

namespace ContinuousLogic.CountablePredicateQuotient

open Filter Set UniformSpace
open CountableDefinableMetricQuotient (RealContext Tuple prefixContext truncate mapTuple)
open DefinableMetricQuotient (prependRenamings pullAssignment_prependRenamings mapAssignment_prependSortsAssignment)
open scoped Topology UniformConvergence

noncomputable section

universe u v w x y

variable {L : Signature.{u, v, w}} {n : ℕ} {Ω : Context L n} {Γ : RealContext L}
  {M : Prestructure.{u, v, w, x} L} {N : Prestructure.{u, v, w, y} L}

/-- A sequence of real predicate formulas using finite prefixes of a countable parameter tuple. -/
structure Schema (Γ : RealContext L) (Ω : Context L n) where
  arity : ℕ → ℕ
  formulas : (k : ℕ) → Formula L (Context.prepend (Context.sorts (prefixContext Γ (arity k))) Ω)

/-- An object predicate for each countable parameter tuple. -/
abbrev Predicates (Γ : RealContext L) (Ω : Context L n) (M : Prestructure L) :=
  Tuple Γ M → M.Assignment Ω → TruthValue

variable (F : Schema Γ Ω)

/-- Evaluate one finite stage of the predicate family. -/
def stageValue (M : Prestructure.{u, v, w, x} L) (k : ℕ) (a : Tuple Γ M) (b : M.Assignment Ω) : TruthValue :=
  (F.formulas k).realize M
    (Context.prependSortsAssignment M (prefixContext Γ (F.arity k)) (truncate (F.arity k) a) Ω b)

/-- The formulas approximate the whole predicate family uniformly. The factor of two
accounts for the two instances used to define its canonical-parameter distance. -/
def Approximates (p : Predicates Γ Ω M) : Prop :=
  ∀ k a b, dist (stageValue F M k a b) (p a b) ≤ predicateApproximationError k / 2

private def pairRenaming {m : ℕ} (D : Context L m) (right : Bool) : Context.Renaming D (Context.double D) :=
  fun v => if right then Context.rightDoubleRenaming v else Context.leftDoubleRenaming v

private theorem lookup_pairRenaming {m : ℕ} (D : Context L m) (right : Bool) (a b : M.Assignment D)
    {s : L.SortType} (v : Context.Variable D s) :
    (pairRenaming D right v).lookup (Context.doubleAssignment M D a b) =
      v.lookup (if right then b else a) := by
  cases right
  · exact Context.leftDoubleRenaming_lookup_doubleAssignment M D a b v
  · exact Context.rightDoubleRenaming_lookup_doubleAssignment M D a b v

private def predicateOnPair {m : ℕ} {D : Context L m}
    (f : Formula L (Context.prepend (Context.sorts D) Ω)) (right : Bool) :
    Formula L (Context.prepend (Context.sorts Ω) (Context.double D)) :=
  f.substitute fun v => .variable (prependRenamings (Context.prepend (Context.sorts Ω) (Context.double D))
    D (fun v => (pairRenaming D right v).prependSuffix (Context.sorts Ω))
    Ω (fun v => v.inSortsPrepend (suffix := Context.double D)) v)

private theorem realize_predicateOnPair {m : ℕ} {D : Context L m}
    (f : Formula L (Context.prepend (Context.sorts D) Ω)) (right : Bool)
    (a b : M.Assignment D) (c : M.Assignment Ω) :
    (predicateOnPair f right).realize M
      (Context.prependSortsAssignment M Ω c (Context.double D) (Context.doubleAssignment M D a b)) =
    f.realize M (Context.prependSortsAssignment M D (if right then b else a) Ω c) := by
  let pair := Context.doubleAssignment M D a b
  let z := Context.prependSortsAssignment M Ω c (Context.double D) pair
  let ra : Context.Renaming D (Context.prepend (Context.sorts Ω) (Context.double D)) :=
    fun v => (pairRenaming D right v).prependSuffix (Context.sorts Ω)
  let rc : Context.Renaming Ω (Context.prepend (Context.sorts Ω) (Context.double D)) :=
    fun v => v.inSortsPrepend (suffix := Context.double D)
  have ha : Context.Renaming.pullAssignment ra z = if right then b else a := by
    funext j
    exact (Context.Variable.lookup_prependSuffix_prependSortsAssignment M Ω c (Context.double D) pair
      (pairRenaming D right (.ofIndex j))).trans (lookup_pairRenaming D right a b (.ofIndex j))
  have hc : Context.Renaming.pullAssignment rc z = c := by
    funext j
    exact Context.Variable.lookup_inSortsPrepend_prependSortsAssignment M Ω c (Context.double D) pair (.ofIndex j)
  simp only [predicateOnPair, Formula.realize_substitute, Term.realize_variable]
  apply congrArg (f.realize M)
  exact (pullAssignment_prependRenamings M z D ra Ω rc).trans
    (congrArg₂ (fun a' c' => Context.prependSortsAssignment M D a' Ω c') ha hc)

/-- A real formula for the uniform distance between two finite instances of a predicate formula. -/
def distanceFormula {m : ℕ} {D : Context L m} (f : Formula L (Context.prepend (Context.sorts D) Ω)) :
    Formula L (Context.double D) :=
  Formula.iSupList (Context.sorts Ω) (Context.double D)
    (.connective Connective.truthValueDistance (Fin.cases (predicateOnPair f false) fun _ => predicateOnPair f true))

/-- Quantifying away the object variables computes the uniform distance on the predicate instances. -/
theorem realize_distanceFormula {m : ℕ} {D : Context L m}
    (f : Formula L (Context.prepend (Context.sorts D) Ω)) (a b : M.Assignment D) :
    ((distanceFormula f).realize M (Context.doubleAssignment M D a b) : ℝ) =
      dist (UniformFun.ofFun (fun c : M.Assignment Ω => f.realize M (Context.prependSortsAssignment M D a Ω c)))
        (UniformFun.ofFun (fun c : M.Assignment Ω => f.realize M (Context.prependSortsAssignment M D b Ω c))) := by
  rw [distanceFormula, Formula.realize_iSupList, Set.Icc.coe_iSup zero_le_one, UniformFun.dist_def]
  apply iSup_congr
  intro c
  simp only [Formula.realize, Connective.truthValueDistance_apply, TruthValue.metricDistance_coe,
    Fin.cases_zero, show (1 : Fin 2) = Fin.succ 0 from rfl, Fin.cases_succ, realize_predicateOnPair]
  rfl

/-- Use the uniform distance formulas as the stages of a countable quotient schema. -/
def distanceSchema : CountableDefinableMetricQuotient.Schema Γ where
  arity := F.arity
  formulas k := distanceFormula (F.formulas k)

variable (p : Predicates Γ Ω M)

/-- The predicate attached to a parameter tuple, with the uniform metric. -/
def uniformPredicate (a : Tuple Γ M) : M.Assignment Ω →ᵤ TruthValue :=
  UniformFun.ofFun (p a)

/-- The truth-valued uniform distance of two predicates in the family. -/
def predicateDistance : CountableDefinableMetricQuotient.DistancePredicate Γ M :=
  fun a b => ⟨dist (uniformPredicate p a) (uniformPredicate p b), dist_nonneg,
    (UniformFun.dist_le zero_le_one).mpr fun c => truthValue_dist_le_one (p a c) (p b c)⟩

theorem predicateDistance_isPseudometric :
    CountableDefinableMetricQuotient.IsPseudometric M (predicateDistance p) where
  zero a := dist_self (uniformPredicate p a)
  symm a b := dist_comm (uniformPredicate p a) (uniformPredicate p b)
  triangle a b c := dist_triangle (uniformPredicate p a) (uniformPredicate p b) (uniformPredicate p c)

/-- Uniform predicate approximation supplies the required distance approximation for the quotient. -/
theorem approximates_distanceSchema (h : Approximates F p) :
    CountableDefinableMetricQuotient.Approximates (distanceSchema F) (predicateDistance p) := by
  intro k a b
  let u := UniformFun.ofFun (stageValue F M k a)
  let v := UniformFun.ofFun (stageValue F M k b)
  have ha : dist u (uniformPredicate p a) ≤ predicateApproximationError k / 2 :=
    (UniformFun.dist_le (half_pos (predicateApproximationError_pos k)).le).mpr (h k a)
  have hb : dist v (uniformPredicate p b) ≤ predicateApproximationError k / 2 :=
    (UniformFun.dist_le (half_pos (predicateApproximationError_pos k)).le).mpr (h k b)
  change dist ((CountableDefinableMetricQuotient.stageValue (distanceSchema F) M k a b : TruthValue) : ℝ)
    (dist (uniformPredicate p a) (uniformPredicate p b)) ≤ _
  rw [CountableDefinableMetricQuotient.stageValue, distanceSchema, realize_distanceFormula]
  exact (dist_dist_dist_le u v (uniformPredicate p a) (uniformPredicate p b)).trans (by linarith only [ha, hb])

/-- The completed space of canonical parameters for the predicate family. -/
abbrev CanonicalParameterSpace := ↥(closure (range (uniformPredicate p)))

instance : CompleteSpace (CanonicalParameterSpace p) :=
  isClosed_closure.completeSpace_coe

/-- The canonical parameter represented by a countable tuple. -/
def canonicalParameter (a : Tuple Γ M) : CanonicalParameterSpace p :=
  ⟨uniformPredicate p a, subset_closure (mem_range_self a)⟩

theorem denseRange_canonicalParameter : DenseRange (canonicalParameter p) := by
  intro q
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Metric.mem_closure_iff.mp q.2 ε hε
  exact ⟨canonicalParameter p a, mem_range_self a, ha⟩

private theorem isometry_canonicalParameter :
    Isometry (fun a : (predicateDistance_isPseudometric p).Point => canonicalParameter p a) :=
  Isometry.of_dist_eq fun _ _ => rfl

private def separationCanonicalParameter :
    SeparationQuotient (predicateDistance_isPseudometric p).Point → CanonicalParameterSpace p :=
  SeparationQuotient.lift' (fun a : (predicateDistance_isPseudometric p).Point => canonicalParameter p a)

private theorem separationCanonicalParameter_mk (a : (predicateDistance_isPseudometric p).Point) :
    separationCanonicalParameter p (SeparationQuotient.mk a) = canonicalParameter p a :=
  SeparationQuotient.lift'_mk (isometry_canonicalParameter p).uniformContinuous a

private theorem isometry_separationCanonicalParameter : Isometry (separationCanonicalParameter p) := by
  apply Isometry.of_dist_eq
  intro u v
  obtain ⟨a, rfl⟩ := SeparationQuotient.surjective_mk u
  obtain ⟨b, rfl⟩ := SeparationQuotient.surjective_mk v
  rw [separationCanonicalParameter_mk, separationCanonicalParameter_mk, SeparationQuotient.dist_mk]
  exact (isometry_canonicalParameter p).dist_eq a b

private theorem denseRange_separationCanonicalParameter : DenseRange (separationCanonicalParameter p) := by
  apply (denseRange_canonicalParameter p).mono
  rintro _ ⟨a, rfl⟩
  exact ⟨SeparationQuotient.mk a, separationCanonicalParameter_mk p a⟩

/-- The countable distance-profile quotient is isometric to the completed canonical parameter space. -/
def canonicalParameterEquiv :
    CountableDefinableMetricQuotient.ProfileSpace M (predicateDistance p) ≃ᵢ CanonicalParameterSpace p :=
  (predicateDistance_isPseudometric p).completedQuotientEquiv.symm.trans
    ((isometry_separationCanonicalParameter p).completionEquivOfDenseRange
      (denseRange_separationCanonicalParameter p))

@[simp]
theorem canonicalParameterEquiv_profileCode (a : Tuple Γ M) :
    canonicalParameterEquiv p (CountableDefinableMetricQuotient.profileCode M (predicateDistance p) a) =
      canonicalParameter p a := by
  let hδ := predicateDistance_isPseudometric p
  let q : SeparationQuotient hδ.Point := SeparationQuotient.mk (X := hδ.Point) a
  have hq : hδ.completedQuotientEquiv (q : Completion (SeparationQuotient hδ.Point)) =
      CountableDefinableMetricQuotient.profileCode M (predicateDistance p) a :=
    (hδ.completedQuotientEquiv_coe q).trans (hδ.separationProfile_mk a)
  rw [← hq]
  change Completion.extension (separationCanonicalParameter p)
    (hδ.completedQuotientEquiv.symm (hδ.completedQuotientEquiv (q : Completion (SeparationQuotient hδ.Point)))) = _
  rw [IsometryEquiv.symm_apply_apply]
  exact (Completion.extension_coe (isometry_separationCanonicalParameter p).uniformContinuous q).trans
    (separationCanonicalParameter_mk p a)

/-- Equality of two quotient codes is exactly equality of their represented predicates. -/
theorem profileCode_eq_iff (a b : Tuple Γ M) :
    CountableDefinableMetricQuotient.profileCode M (predicateDistance p) a =
      CountableDefinableMetricQuotient.profileCode M (predicateDistance p) b ↔ ∀ c, p a c = p b c := by
  rw [← (canonicalParameterEquiv p).injective.eq_iff, canonicalParameterEquiv_profileCode,
    canonicalParameterEquiv_profileCode]
  constructor
  · intro he c
    exact congrArg (fun q : CanonicalParameterSpace p => UniformFun.toFun q.1 c) he
  · intro he
    exact Subtype.ext (congrArg UniformFun.ofFun (funext he))

private theorem tendsto_stageValue (h : Approximates F p) (a : Tuple Γ M) (b : M.Assignment Ω) :
    Tendsto (fun k => stageValue F M k a b) atTop (𝓝 (p a b)) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have herr : Tendsto predicateApproximationError atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  exact (herr.eventually_lt_const hε).mono fun k hk =>
    (h k a b).trans_lt (by linarith only [hk, predicateApproximationError_pos k])

private theorem stageValue_mapTuple (e : ElementaryEmbedding M N) (k : ℕ) (a : Tuple Γ M) (b : M.Assignment Ω) :
    stageValue F N k (mapTuple e.toEmbedding a) (e.toEmbedding.mapAssignment b) = stageValue F M k a b := by
  unfold stageValue
  change (F.formulas k).realize N (Context.prependSortsAssignment N (prefixContext Γ (F.arity k))
    (e.toEmbedding.mapAssignment (truncate (F.arity k) a)) Ω (e.toEmbedding.mapAssignment b)) = _
  rw [← mapAssignment_prependSortsAssignment e]
  exact (e.map_formula _ _).symm

/-- Predicates with the same uniform approximation schema agree on embedded codes and arguments. -/
theorem predicate_mapTuple (h : Approximates F p) {pN : Predicates Γ Ω N} (hN : Approximates F pN)
    (e : ElementaryEmbedding M N) (a : Tuple Γ M) (b : M.Assignment Ω) :
    pN (mapTuple e.toEmbedding a) (e.toEmbedding.mapAssignment b) = p a b :=
  tendsto_nhds_unique (tendsto_stageValue F pN hN (mapTuple e.toEmbedding a) (e.toEmbedding.mapAssignment b))
    ((tendsto_stageValue F p h a b).congr fun k => (stageValue_mapTuple F e k a b).symm)

/-- The canonical parameter represented by a real code as an element of the finitary quotient expansion. -/
def expandedCanonicalParameter (h : Approximates F p) (a : Tuple Γ M) :
    (CountableDefinableMetricQuotient.expandQuotient (distanceSchema F) (predicateDistance p)
      (approximates_distanceSchema F p h)).Carrier none :=
  CountableDefinableMetricQuotient.profileCode M (predicateDistance p) a

/-- A tuple and its automorphic image have the same code exactly when the predicate is preserved. -/
theorem profileCode_mapTuple_eq_iff (h : Approximates F p) (σ : Isomorphism M M) (a : Tuple Γ M) :
    CountableDefinableMetricQuotient.profileCode M (predicateDistance p)
        (mapTuple (ElementaryEmbedding.ofIsomorphism σ).toEmbedding a) =
      CountableDefinableMetricQuotient.profileCode M (predicateDistance p) a ↔
      ∀ b : M.Assignment Ω, p a (σ.toEmbedding.mapAssignment b) = p a b := by
  let e := ElementaryEmbedding.ofIsomorphism σ
  refine (profileCode_eq_iff p (mapTuple (ElementaryEmbedding.ofIsomorphism σ).toEmbedding a) a).trans ?_
  constructor
  · intro hp b
    exact (hp (σ.toEmbedding.mapAssignment b)).symm.trans (predicate_mapTuple F p h h e a b)
  · intro hp c
    let b := σ.symm.toEmbedding.mapAssignment c
    have hb : σ.toEmbedding.mapAssignment b = c := by
      funext i
      exact (σ.toEquiv (Ω i)).apply_symm_apply (c i)
    rw [← hb]
    exact (predicate_mapTuple F p h h e a b).trans (hp b).symm

/-- Fixing a canonical parameter in the lifted real automorphism is equivalent to preserving its predicate. -/
theorem fixes_expandedCanonicalParameter_iff (h : Approximates F p) (σ : Isomorphism M M) (a : Tuple Γ M) :
    CountableDefinableMetricQuotient.mapQuotientAutomorphism (distanceSchema F) (predicateDistance p)
        (approximates_distanceSchema F p h) (predicateDistance_isPseudometric p) σ none
        (expandedCanonicalParameter F p h a) = expandedCanonicalParameter F p h a ↔
      ∀ b : M.Assignment Ω, p a (σ.toEmbedding.mapAssignment b) = p a b := by
  have he := CountableDefinableMetricQuotient.mapQuotientAutomorphism_isCodeLift (distanceSchema F)
    (predicateDistance p) (approximates_distanceSchema F p h) (predicateDistance_isPseudometric p) σ
  unfold expandedCanonicalParameter
  rw [he.2 a]
  exact profileCode_mapTuple_eq_iff F p h σ a

end

end ContinuousLogic.CountablePredicateQuotient
