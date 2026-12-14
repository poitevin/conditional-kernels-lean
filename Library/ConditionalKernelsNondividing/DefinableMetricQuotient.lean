import ConditionalKernelsNondividing.FormulaMetricQuotient
import ContinuousLogic.Types.Theory

/-! Completed quotients of finite real contexts by definable pseudometrics. -/

namespace ContinuousLogic.DefinableMetricQuotient

open Set UniformSpace
open scoped UniformConvergence

noncomputable section

universe u v w x

variable {L : Signature.{u, v, w}} {n : ℕ} {Γ : Context L n}
  (M : Prestructure.{u, v, w, x} L)

/-- A parameter-free definable predicate with two copies of a real context. -/
abbrev DefinableDistance :=
  StructureDefinablePredicate L (ParameterFreeNames L)
    (Context.double Γ) M (parameterFreeInterpretation M)

variable (δ : DefinableDistance (Γ := Γ) M)

/-- Evaluate a definable distance predicate on two real tuples. -/
def distanceValue (a b : M.Assignment Γ) : TruthValue :=
  δ (Context.doubleAssignment M Γ a b)

structure IsPseudometric : Prop where
  zero : ∀ a, (distanceValue M δ a a : ℝ) = 0
  symm : ∀ a b, (distanceValue M δ a b : ℝ) = (distanceValue M δ b a : ℝ)
  triangle : ∀ a b c, (distanceValue M δ a c : ℝ) ≤
    (distanceValue M δ a b : ℝ) + (distanceValue M δ b c : ℝ)

/-- The distance predicate centered at a real tuple, with the uniform metric. -/
def distanceProfile (a : M.Assignment Γ) : M.Assignment Γ →ᵤ TruthValue :=
  UniformFun.ofFun (distanceValue M δ a)

/-- Only uniform limits of actual distance profiles are used in this quotient. -/
abbrev ProfileSpace := ↥(closure (range (distanceProfile M δ)))

instance : CompleteSpace (ProfileSpace M δ) :=
  isClosed_closure.completeSpace_coe

def profileCode (a : M.Assignment Γ) : ProfileSpace M δ :=
  ⟨distanceProfile M δ a, subset_closure (mem_range_self a)⟩

theorem denseRange_profileCode : DenseRange (profileCode M δ) := by
  intro q
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Metric.mem_closure_iff.mp q.2 ε hε
  exact ⟨profileCode M δ a, mem_range_self a, ha⟩

namespace IsPseudometric

variable {M δ} (h : IsPseudometric M δ)

/-- Real tuples with the metric given by the definable pseudometric. -/
def Point (_h : IsPseudometric M δ) := M.Assignment Γ

instance : PseudoMetricSpace h.Point where
  dist a b := distanceValue M δ a b
  dist_self := h.zero
  dist_comm := h.symm
  dist_triangle := h.triangle

theorem isometry_profileCode : Isometry (fun a : h.Point => profileCode M δ a) := by
  apply Isometry.of_dist_eq
  intro a b
  exact (isometry_uniformDistanceProfiles (fun a : h.Point => distanceProfile M δ a)
    (fun _ _ => rfl)).dist_eq a b

/-- Evaluation at a real tuple is distance to its profile, including
at uniform limits of real profiles. -/
theorem evaluate_eq_dist_profileCode (hδ : IsPseudometric M δ)
    (q : ProfileSpace M δ) (a : M.Assignment Γ) :
    ((UniformFun.toFun q.1 a : TruthValue) : ℝ) = dist q (profileCode M δ a) := by
  have heval : Continuous (fun q : ProfileSpace M δ =>
      ((UniformFun.toFun q.1 a : TruthValue) : ℝ)) :=
    continuous_subtype_val.comp ((UniformFun.lipschitzWith_eval a).continuous.comp continuous_subtype_val)
  have hdist : Continuous (fun q : ProfileSpace M δ => dist q (profileCode M δ a)) :=
    continuous_id.dist continuous_const
  apply congrFun ((denseRange_profileCode M δ).equalizer heval hdist ?_) q
  funext b
  exact (hδ.isometry_profileCode.dist_eq b a).symm

/-- Send a class modulo zero pseudodistance to its common distance profile. -/
def separationProfile : SeparationQuotient h.Point → ProfileSpace M δ :=
  SeparationQuotient.lift' (fun a : h.Point => profileCode M δ a)

@[simp]
theorem separationProfile_mk (a : h.Point) :
    h.separationProfile (SeparationQuotient.mk a) = profileCode M δ a :=
  SeparationQuotient.lift'_mk h.isometry_profileCode.uniformContinuous a

theorem isometry_separationProfile : Isometry h.separationProfile := by
  apply Isometry.of_dist_eq
  intro q r
  obtain ⟨a, rfl⟩ := SeparationQuotient.surjective_mk q
  obtain ⟨b, rfl⟩ := SeparationQuotient.surjective_mk r
  rw [separationProfile_mk, separationProfile_mk, SeparationQuotient.dist_mk]
  exact h.isometry_profileCode.dist_eq a b

theorem denseRange_separationProfile : DenseRange h.separationProfile := by
  apply (denseRange_profileCode M δ).mono
  rintro _ ⟨a, rfl⟩
  exact ⟨SeparationQuotient.mk a, h.separationProfile_mk a⟩

/-- The completed separation quotient is the uniform closure of the distance profiles. -/
def completedQuotientEquiv : Completion (SeparationQuotient h.Point) ≃ᵢ ProfileSpace M δ :=
  h.isometry_separationProfile.completionEquivOfDenseRange h.denseRange_separationProfile

@[simp]
theorem completedQuotientEquiv_coe (a : SeparationQuotient h.Point) :
    h.completedQuotientEquiv (a : Completion (SeparationQuotient h.Point)) = h.separationProfile a :=
  Completion.extension_coe h.isometry_separationProfile.uniformContinuous a

end IsPseudometric

private def removeEmptyParameters {k : ℕ} {Δ : Context L k}
    (f : ParameterizedFormula L (ParameterFreeNames L) Δ) : Formula L Δ :=
  f.formula.substitute fun {_} v =>
    Context.Variable.rec (L := L) (Γ := f.formulaDomain)
      (motive := fun s _ => Term L Δ s)
      (fun j => match f.source j with
        | .variable w => .variable w
        | .parameter p => nomatch p) v

private theorem realize_removeEmptyParameters {k : ℕ} {Δ : Context L k}
    (f : ParameterizedFormula L (ParameterFreeNames L) Δ) (a : M.Assignment Δ) :
    (removeEmptyParameters f).realize M a = f.value M (parameterFreeInterpretation M) a := by
  unfold removeEmptyParameters ParameterizedFormula.value ParameterizedFormula.assignment
  rw [Formula.realize_substitute]
  apply congrArg (f.formula.realize M)
  funext j
  change (match f.source j with
    | .variable w => Term.variable w
    | .parameter p => nomatch p).realize M a = _
  cases f.source j with
  | «variable» w => exact Term.realize_variable w M a
  | parameter p => exact PEmpty.elim p

/-- One sequence of original-language formulas approximates the binary
distance predicate uniformly on both inputs. -/
def binaryApproximation (k : ℕ) : Formula L (Context.double Γ) :=
  removeEmptyParameters (Classical.choose
    (δ.exists_formula_uniformly_close (predicateApproximationError_pos k)))

theorem dist_binaryApproximation (k : ℕ) (a b : M.Assignment Γ) :
    dist ((binaryApproximation M δ k).realize M (Context.doubleAssignment M Γ a b))
      (distanceValue M δ a b) < predicateApproximationError k := by
  rw [binaryApproximation, realize_removeEmptyParameters]
  exact Classical.choose_spec (δ.exists_formula_uniformly_close
    (predicateApproximationError_pos k)) (Context.doubleAssignment M Γ a b)

/-- Regard the first input of each uniform approximation as a parameter. -/
def approximationFamily (k : ℕ) : ParameterizedFormula L (Context.Variable Γ) Γ :=
  FormulaMetricQuotient.ofBinaryFormula (binaryApproximation M δ k)

theorem distanceProfile_mem_codedPredicates (a : M.Assignment Γ) :
    distanceProfile M δ a ∈ codedPredicates (approximationFamily M δ) M := by
  intro k
  refine ⟨fun _ v => v.lookup a, (UniformFun.dist_le (predicateApproximationError_pos k).le).mpr ?_⟩
  intro b
  change dist ((approximationFamily M δ k).value M (fun _ v => v.lookup a) b)
    (distanceValue M δ a b) ≤ predicateApproximationError k
  rw [approximationFamily, FormulaMetricQuotient.value_ofBinaryFormula]
  exact (dist_binaryApproximation M δ k a b).le

/-- The completed distance profiles lie in the completed predicate space
of the common sequence of formula approximations. -/
def embedInPredicateSpace (q : ProfileSpace M δ) :
    PredicateCanonicalParameterSpace (approximationFamily M δ) M :=
  ⟨q.1, closure_mono (Set.forall_mem_range.mpr (distanceProfile_mem_codedPredicates M δ)) q.2⟩

theorem isometry_embedInPredicateSpace : Isometry (embedInPredicateSpace M δ) :=
  fun _ _ => rfl

end

end ContinuousLogic.DefinableMetricQuotient
