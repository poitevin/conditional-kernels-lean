import ConditionalKernelsNondividing.FixedFormulaParameterExpansion
import ContinuousLogic.Types.Metric
import Mathlib.Topology.MetricSpace.Completion

/-! Formula-defined pseudometric quotients as fixed-formula parameter sorts. -/

noncomputable section

/-- An isometry with dense range into a complete metric space identifies
the completion with that space. -/
def Isometry.completionEquivOfDenseRange {X : Type*} {Y : Type*}
    [PseudoMetricSpace X] [MetricSpace Y] [CompleteSpace Y] {f : X → Y}
    (hf : Isometry f) (hd : DenseRange f) : UniformSpace.Completion X ≃ᵢ Y := by
  let g := UniformSpace.Completion.extension f
  have hg : Isometry g := hf.completion_extension
  have hdense : DenseRange g := hd.mono (by
    rintro _ ⟨a, rfl⟩
    exact ⟨(a : UniformSpace.Completion X), UniformSpace.Completion.extension_coe
      hf.uniformContinuous a⟩)
  have hsurj : Function.Surjective g := by
    rw [← Set.range_eq_univ, ← hg.isClosedEmbedding.isClosed_range.closure_eq]
    exact dense_iff_closure_eq.mp hdense
  exact ⟨Equiv.ofBijective g ⟨hg.injective, hsurj⟩, hg⟩

namespace ContinuousLogic

open scoped UniformConvergence

/-- The uniform distance of two distance profiles is the distance of their centers. -/
theorem isometry_uniformDistanceProfiles {X : Type*} [PseudoMetricSpace X]
    (f : X → (X →ᵤ TruthValue)) (hf : ∀ a c, ((UniformFun.toFun (f a) c : TruthValue) : ℝ) = dist a c) :
    Isometry f := by
  apply Isometry.of_dist_eq
  intro a b
  letI : Nonempty X := ⟨a⟩
  rw [UniformFun.dist_def]
  have hbound (c : X) : dist (UniformFun.toFun (f a) c) (UniformFun.toFun (f b) c) ≤ dist a b := by
    change dist ((UniformFun.toFun (f a) c : TruthValue) : ℝ) ((UniformFun.toFun (f b) c : TruthValue) : ℝ) ≤ dist a b
    rw [hf, hf]
    exact dist_dist_dist_le_left a b c
  refine le_antisymm (ciSup_le hbound) ?_
  have hbounded : BddAbove (Set.range fun c : X =>
      dist (UniformFun.toFun (f a) c) (UniformFun.toFun (f b) c)) :=
    ⟨_, Set.forall_mem_range.mpr hbound⟩
  calc
    dist a b = dist (UniformFun.toFun (f a) b) (UniformFun.toFun (f b) b) := by
      change dist a b = dist ((UniformFun.toFun (f a) b : TruthValue) : ℝ) ((UniformFun.toFun (f b) b : TruthValue) : ℝ)
      rw [hf, hf, dist_self, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    _ ≤ _ := le_ciSup hbounded b

end ContinuousLogic

end

namespace ContinuousLogic.FormulaMetricQuotient

open Set UniformSpace

noncomputable section

universe u v w x y

variable {L : Signature.{u, v, w}} {n : ℕ} {Γ : Context L n}
  (M : Prestructure.{u, v, w, x} L)

private def parameterSources :
    {p : ℕ} → (head : Context L p) → (∀ j, Context.Variable Γ (head j)) →
    ∀ j, TupleVariableSource Γ (Context.Variable Γ) (Context.prepend (Context.sorts head) Γ j)
  | 0, _, _ => fun j => .variable (.ofIndex j)
  | p + 1, head, vars =>
    Fin.cons (.parameter (vars 0))
      (parameterSources (fun j : Fin p => head j.succ) (fun j => vars j.succ))

/-- Treat the first tuple of a binary formula as its parameter. -/
def ofBinaryFormula (f : Formula L (Context.double Γ)) :
    ParameterizedFormula L (Context.Variable Γ) Γ where
  formulaArity := n + (Context.sorts Γ).length
  formulaDomain := Context.double Γ
  source := parameterSources Γ (fun j => .ofIndex j)
  formula := f

private theorem realize_parameterSources (a b : M.Assignment Γ) :
    {p : ℕ} → (head : Context L p) → (vars : ∀ j, Context.Variable Γ (head j)) →
    (fun j => (parameterSources head vars j).value M (fun _ v => v.lookup a) b) =
      Context.prependSortsAssignment M head (fun j => (vars j).lookup a) Γ b
  | 0, _, _ => rfl
  | p + 1, head, vars => by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      exact congrFun (realize_parameterSources a b (fun i : Fin p => head i.succ)
        (fun i => vars i.succ)) j

theorem value_ofBinaryFormula (f : Formula L (Context.double Γ)) (a b : M.Assignment Γ) :
    (ofBinaryFormula f).value M (fun _ v => v.lookup a) b =
      f.realize M (Context.doubleAssignment M Γ a b) :=
  congrArg (f.realize M) (realize_parameterSources M a b Γ (fun j => .ofIndex j))

variable (φ : ParameterizedFormula L (Context.Variable Γ) Γ)

/-- Evaluate the binary formula on two real tuples. -/
def distanceValue (a b : M.Assignment Γ) : TruthValue :=
  φ.value M (fun _ v => v.lookup a) b

/-- The formula values define a pseudometric on the real tuples. -/
structure IsPseudometric : Prop where
  zero : ∀ a, (distanceValue M φ a a : ℝ) = 0
  symm : ∀ a b, (distanceValue M φ a b : ℝ) = (distanceValue M φ b a : ℝ)
  triangle : ∀ a b c, (distanceValue M φ a c : ℝ) ≤
    (distanceValue M φ a b : ℝ) + (distanceValue M φ b c : ℝ)

namespace IsPseudometric

variable {M φ} (h : IsPseudometric M φ)

/-- Real tuples equipped with the formula pseudometric. -/
def Point (_h : IsPseudometric M φ) := M.Assignment Γ

instance : PseudoMetricSpace h.Point where
  dist a b := distanceValue M φ a b
  dist_self := h.zero
  dist_comm := h.symm
  dist_triangle := h.triangle

/-- Code a point by its distance predicate in the fixed-formula parameter sort. -/
def parameterCode (a : h.Point) : PredicateCanonicalParameterSpace (fun _ : ℕ => φ) M :=
  PredicateParameterExpansion.formulaCode φ M (fun _ v => v.lookup a)

theorem dist_parameterCode (a b : h.Point) :
    dist (h.parameterCode a) (h.parameterCode b) = dist a b := by
  unfold parameterCode PredicateParameterExpansion.formulaCode
  rw [(PredicateParameterExpansion.constantSequenceEquiv φ M).dist_eq]
  exact (isometry_uniformDistanceProfiles
    (fun a : h.Point => φ.uniformValue M (fun _ v => v.lookup a)) (fun _ _ => rfl)).dist_eq a b

theorem isometry_parameterCode : Isometry h.parameterCode :=
  Isometry.of_dist_eq h.dist_parameterCode

/-- Two real tuples give the same parameter exactly when they have zero formula distance. -/
theorem parameterCode_eq_iff (a b : h.Point) :
    h.parameterCode a = h.parameterCode b ↔ (distanceValue M φ a b : ℝ) = 0 := by
  rw [← dist_eq_zero, h.dist_parameterCode]
  rfl

theorem denseRange_parameterCode : DenseRange h.parameterCode := by
  apply (PredicateParameterExpansion.denseRange_formulaCode φ M).mono
  rintro _ ⟨c, rfl⟩
  refine ⟨(fun j => c _ (.ofIndex j)), congrArg (PredicateParameterExpansion.formulaCode φ M) ?_⟩
  funext s v
  cases v
  rfl

/-- The formula parameter of a class modulo zero pseudodistance. -/
def quotientCode :
    SeparationQuotient h.Point → PredicateCanonicalParameterSpace (fun _ : ℕ => φ) M :=
  SeparationQuotient.lift' h.parameterCode

@[simp]
theorem quotientCode_mk (a : h.Point) :
    h.quotientCode (SeparationQuotient.mk a) = h.parameterCode a :=
  SeparationQuotient.lift'_mk h.isometry_parameterCode.uniformContinuous a

theorem isometry_quotientCode : Isometry h.quotientCode := by
  apply Isometry.of_dist_eq
  intro q r
  obtain ⟨a, rfl⟩ := SeparationQuotient.surjective_mk q
  obtain ⟨b, rfl⟩ := SeparationQuotient.surjective_mk r
  rw [quotientCode_mk, quotientCode_mk, SeparationQuotient.dist_mk, dist_parameterCode]

theorem denseRange_quotientCode : DenseRange h.quotientCode := by
  apply h.denseRange_parameterCode.mono
  rintro _ ⟨a, rfl⟩
  exact ⟨SeparationQuotient.mk a, h.quotientCode_mk a⟩

/-- The completed separation quotient for the formula pseudometric. -/
abbrev CompletedQuotient := Completion (SeparationQuotient h.Point)

/-- The completed metric quotient is represented by the corresponding
fixed-formula parameter sort, with its original distances. -/
def completedQuotientEquiv :
    h.CompletedQuotient ≃ᵢ PredicateCanonicalParameterSpace (fun _ : ℕ => φ) M :=
  h.isometry_quotientCode.completionEquivOfDenseRange h.denseRange_quotientCode

@[simp]
theorem completedQuotientEquiv_coe (a : SeparationQuotient h.Point) :
    h.completedQuotientEquiv (a : h.CompletedQuotient) = h.quotientCode a :=
  Completion.extension_coe h.isometry_quotientCode.uniformContinuous a

variable {N : Prestructure.{u, v, w, y} L}

@[simp]
theorem embed_parameterCode (e : ElementaryEmbedding M N) (hN : IsPseudometric N φ)
    (a : h.Point) :
    (h.parameterCode a).embed e = hN.parameterCode (e.toEmbedding.mapAssignment a) := by
  rw [parameterCode, PredicateParameterExpansion.embed_formulaCode, parameterCode]
  apply congrArg (PredicateParameterExpansion.formulaCode φ N)
  funext s v
  cases v
  rfl

end IsPseudometric

end

end ContinuousLogic.FormulaMetricQuotient
