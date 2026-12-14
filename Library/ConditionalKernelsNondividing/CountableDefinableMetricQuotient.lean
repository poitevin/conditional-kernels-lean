import ConditionalKernelsNondividing.DefinableMetricQuotient

/-! Completed pseudometric quotients of countable real contexts. -/

namespace ContinuousLogic.CountableDefinableMetricQuotient

open Set UniformSpace
open scoped UniformConvergence

noncomputable section

universe u v w x y

variable {L : Signature.{u, v, w}}

/-- A countable context assigns a real sort to each natural-number coordinate. -/
abbrev RealContext (L : Signature) := ℕ → L.SortType

variable (Γ : RealContext L)

/-- An assignment to the full countable context. -/
abbrev Tuple (M : Prestructure L) := ∀ i, M.Carrier (Γ i)

/-- The finite context of the first `n` coordinates. -/
def prefixContext (n : ℕ) : Context L n := fun i => Γ i.val

variable {Γ} {M : Prestructure.{u, v, w, x} L}

/-- Take the initial segment of a countable tuple. -/
def truncate (n : ℕ) (a : Tuple Γ M) : M.Assignment (prefixContext Γ n) :=
  fun i => a i.val

/-- Complete a finite initial segment by choosing an element in each remaining sort. -/
def extendPrefix {n : ℕ} (a : M.Assignment (prefixContext Γ n)) : Tuple Γ M :=
  fun i => if hi : i < n then a ⟨i, hi⟩ else Classical.choice (M.carrierNonempty (Γ i))

@[simp]
theorem truncate_extendPrefix {n : ℕ} (a : M.Assignment (prefixContext Γ n)) :
    truncate n (extendPrefix a) = a := by
  funext i
  exact dif_pos i.isLt

/-- Restrict a longer prefix assignment to a shorter one. -/
def prefixRenaming {n m : ℕ} (hm : n ≤ m) : Context.Renaming (prefixContext Γ n) (prefixContext Γ m)
  | _, .ofIndex j => .ofIndex (Fin.castLE hm j)

@[simp]
theorem pullAssignment_prefixRenaming_truncate {n m : ℕ} (hm : n ≤ m) (a : Tuple Γ M) :
    Context.Renaming.pullAssignment (prefixRenaming (Γ := Γ) hm) (truncate m a) = truncate n a :=
  rfl

/-- Coordinatewise image of a countable tuple under a real embedding. -/
def mapTuple {N : Prestructure.{u, v, w, y} L} (e : Embedding M N) (a : Tuple Γ M) : Tuple Γ N :=
  fun i => e (Γ i) (a i)

variable (Γ)

/-- Each stage of a countable definable distance uses a finite prefix of each input tuple. -/
structure Schema where
  arity : ℕ → ℕ
  formulas : (stage : ℕ) → Formula L (Context.double (prefixContext Γ (arity stage)))

/-- A truth-value predicate on two countable real tuples. -/
abbrev DistancePredicate (M : Prestructure L) := Tuple Γ M → Tuple Γ M → TruthValue

variable {Γ}

/-- Evaluate a finite stage of the countable distance predicate. -/
def stageValue (F : Schema Γ) (M : Prestructure.{u, v, w, x} L) (stage : ℕ) (a b : Tuple Γ M) : TruthValue :=
  (F.formulas stage).realize M
    (Context.doubleAssignment M (prefixContext Γ (F.arity stage)) (truncate (F.arity stage) a) (truncate (F.arity stage) b))

variable (F : Schema Γ)

/-- The finite formulas uniformly approximate the proposed distance on all countable inputs. -/
def Approximates (δ : DistancePredicate Γ M) : Prop :=
  ∀ stage (a b : Tuple Γ M), dist (stageValue F M stage a b) (δ a b) ≤ predicateApproximationError stage

variable (M) (δ : DistancePredicate Γ M)

/-- The three pseudometric axioms for the countable distance predicate. -/
structure IsPseudometric : Prop where
  zero : ∀ a, (δ a a : ℝ) = 0
  symm : ∀ a b, (δ a b : ℝ) = (δ b a : ℝ)
  triangle : ∀ a b c, (δ a c : ℝ) ≤ (δ a b : ℝ) + (δ b c : ℝ)

/-- Each tuple gives a distance profile, with uniform distance between profiles. -/
def distanceProfile (a : Tuple Γ M) : Tuple Γ M →ᵤ TruthValue :=
  UniformFun.ofFun (δ a)

/-- The completed quotient consists of the uniform limits of the tuple profiles. -/
abbrev ProfileSpace := ↥(closure (range (distanceProfile M δ)))

instance : CompleteSpace (ProfileSpace M δ) :=
  isClosed_closure.completeSpace_coe

/-- Code a countable real tuple as a point of the completed quotient. -/
def profileCode (a : Tuple Γ M) : ProfileSpace M δ :=
  ⟨distanceProfile M δ a, subset_closure (mem_range_self a)⟩

theorem denseRange_profileCode : DenseRange (profileCode M δ) := by
  intro q
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Metric.mem_closure_iff.mp q.2 ε hε
  exact ⟨profileCode M δ a, mem_range_self a, ha⟩

namespace IsPseudometric

variable {M δ} (hδ : IsPseudometric M δ)

/-- Equip the countable tuples with the definable pseudometric. -/
def Point (_hδ : IsPseudometric M δ) := Tuple Γ M

instance : PseudoMetricSpace hδ.Point where
  dist a b := δ a b
  dist_self := hδ.zero
  dist_comm := hδ.symm
  dist_triangle := hδ.triangle

theorem isometry_profileCode : Isometry (fun a : hδ.Point => profileCode M δ a) := by
  apply Isometry.of_dist_eq
  intro a b
  exact (isometry_uniformDistanceProfiles (fun a : hδ.Point => distanceProfile M δ a)
    (fun _ _ => rfl)).dist_eq a b

include hδ in
/-- Evaluating a completed profile on a countable tuple gives distance to that tuple's code. -/
theorem evaluate_eq_dist_profileCode (q : ProfileSpace M δ) (a : Tuple Γ M) :
    ((UniformFun.toFun q.1 a : TruthValue) : ℝ) = dist q (profileCode M δ a) := by
  have heval : Continuous (fun q : ProfileSpace M δ => ((UniformFun.toFun q.1 a : TruthValue) : ℝ)) :=
    continuous_subtype_val.comp ((UniformFun.lipschitzWith_eval a).continuous.comp continuous_subtype_val)
  have hdist : Continuous (fun q : ProfileSpace M δ => dist q (profileCode M δ a)) :=
    continuous_id.dist continuous_const
  apply congrFun ((denseRange_profileCode M δ).equalizer heval hdist ?_) q
  funext b
  exact (hδ.isometry_profileCode.dist_eq b a).symm

/-- Map a class of tuples at zero pseudodistance to its common profile. -/
def separationProfile : SeparationQuotient hδ.Point → ProfileSpace M δ :=
  SeparationQuotient.lift' (fun a : hδ.Point => profileCode M δ a)

@[simp]
theorem separationProfile_mk (a : hδ.Point) :
    hδ.separationProfile (SeparationQuotient.mk a) = profileCode M δ a :=
  SeparationQuotient.lift'_mk hδ.isometry_profileCode.uniformContinuous a

theorem isometry_separationProfile : Isometry hδ.separationProfile := by
  apply Isometry.of_dist_eq
  intro p q
  obtain ⟨a, rfl⟩ := SeparationQuotient.surjective_mk p
  obtain ⟨b, rfl⟩ := SeparationQuotient.surjective_mk q
  rw [separationProfile_mk, separationProfile_mk, SeparationQuotient.dist_mk]
  exact hδ.isometry_profileCode.dist_eq a b

theorem denseRange_separationProfile : DenseRange hδ.separationProfile := by
  apply (denseRange_profileCode M δ).mono
  rintro _ ⟨a, rfl⟩
  exact ⟨SeparationQuotient.mk a, hδ.separationProfile_mk a⟩

/-- The completed separation quotient is isometric to the closed profile space. -/
def completedQuotientEquiv : Completion (SeparationQuotient hδ.Point) ≃ᵢ ProfileSpace M δ :=
  hδ.isometry_separationProfile.completionEquivOfDenseRange hδ.denseRange_separationProfile

@[simp]
theorem completedQuotientEquiv_coe (a : SeparationQuotient hδ.Point) :
    hδ.completedQuotientEquiv (a : Completion (SeparationQuotient hδ.Point)) = hδ.separationProfile a :=
  Completion.extension_coe hδ.isometry_separationProfile.uniformContinuous a

include hδ in
/-- A common prefix at one approximation stage controls the distance between the codes. -/
theorem dist_profileCode_le_of_truncate_eq {F : Schema Γ} (h : Approximates F δ) (stage : ℕ)
    {a b : Tuple Γ M} (hab : truncate (F.arity stage) a = truncate (F.arity stage) b) :
    dist (profileCode M δ a) (profileCode M δ b) ≤ 2 * predicateApproximationError stage := by
  have hstage : stageValue F M stage a a = stageValue F M stage a b := by
    unfold stageValue
    rw [← hab]
  have hdist : dist (δ a a) (δ a b) = (δ a b : ℝ) := by
    change dist ((δ a a : TruthValue) : ℝ) ((δ a b : TruthValue) : ℝ) = _
    rw [hδ.zero, dist_comm, Real.dist_eq, sub_zero, abs_of_nonneg (δ a b).2.1]
  have hclose := dist_triangle (δ a a) (stageValue F M stage a a) (δ a b)
  rw [hdist, dist_comm (δ a a) (stageValue F M stage a a)] at hclose
  have hb := h stage a b
  rw [← hstage] at hb
  rw [hδ.isometry_profileCode.dist_eq a b]
  change (δ a b : ℝ) ≤ _
  linarith only [hclose, h stage a a, hb]

end IsPseudometric

end

end ContinuousLogic.CountableDefinableMetricQuotient
