import ConditionalKernelsNondividing.CountableImaginaryFamily

/-! Finite definable pseudometric quotients are actual countable quotient
presentations. Padding changes neither the completed metric carrier nor
its tuple codes or evaluations. -/

namespace ContinuousLogic.FiniteQuotientCountablePresentation

open Set UniformSpace
open CountableDefinableMetricQuotient (RealContext Tuple prefixContext truncate extendPrefix)
open scoped Topology UniformConvergence

noncomputable section

universe u v w x

variable {L : Signature.{u, v, w}} {n : ℕ} (Γ : Context L n) (filler : L.SortType)

/-- Keep the finite context as an initial segment and pad with any real sort. -/
def context : RealContext L :=
  fun j => if hj : j < n then Γ ⟨j, hj⟩ else filler

theorem prefix_context : prefixContext (context Γ filler) n = Γ := by
  funext j
  exact dif_pos j.isLt

variable (M : Prestructure.{u, v, w, x} L)

/-- Read precisely the original finite coordinates. -/
def readTuple (a : Tuple (context Γ filler) M) : M.Assignment Γ :=
  (prefix_context Γ filler) ▸ truncate n a

/-- Every finite assignment has a padded countable representative. -/
def extendTuple (a : M.Assignment Γ) : Tuple (context Γ filler) M :=
  extendPrefix ((prefix_context Γ filler).symm ▸ a)

private theorem cast_assignment_symm {D E : Context L n} (h : D = E) (a : M.Assignment E) :
    h ▸ (h.symm ▸ a) = a := by
  cases h
  rfl

@[simp]
theorem readTuple_extendTuple (a : M.Assignment Γ) :
    readTuple Γ filler M (extendTuple Γ filler M a) = a := by
  unfold readTuple extendTuple
  rw [CountableDefinableMetricQuotient.truncate_extendPrefix]
  exact cast_assignment_symm M (prefix_context Γ filler) a

theorem surjective_readTuple : Function.Surjective (readTuple Γ filler M) :=
  fun a => ⟨extendTuple Γ filler M a, readTuple_extendTuple Γ filler M a⟩

private theorem realize_cast_double {D E : Context L n} (h : D = E)
    (f : Formula L (Context.double E)) (a b : M.Assignment D) :
    (Eq.ndrec (motive := fun C : Context L n => Formula L (Context.double C)) f h.symm).realize M
        (Context.doubleAssignment M D a b) =
      f.realize M (Context.doubleAssignment M E (h ▸ a) (h ▸ b)) := by
  cases h
  rfl

variable (δ : DefinableMetricQuotient.DefinableDistance (Γ := Γ) M)

/-- The finite uniform approximants, interpreted on their exact initial segment. -/
def schema : CountableDefinableMetricQuotient.Schema (context Γ filler) where
  arity _ := n
  formulas k := Eq.ndrec (motive := fun C : Context L n => Formula L (Context.double C))
    (DefinableMetricQuotient.binaryApproximation M δ k) (prefix_context Γ filler).symm

def distance : CountableDefinableMetricQuotient.DistancePredicate (context Γ filler) M :=
  fun a b => DefinableMetricQuotient.distanceValue M δ
    (readTuple Γ filler M a) (readTuple Γ filler M b)

theorem stageValue_schema (k : ℕ) (a b : Tuple (context Γ filler) M) :
    CountableDefinableMetricQuotient.stageValue (schema Γ filler M δ) M k a b =
      (DefinableMetricQuotient.binaryApproximation M δ k).realize M
        (Context.doubleAssignment M Γ (readTuple Γ filler M a) (readTuple Γ filler M b)) :=
  realize_cast_double M (prefix_context Γ filler) _ _ _

theorem approximates : CountableDefinableMetricQuotient.Approximates
    (schema Γ filler M δ) (distance Γ filler M δ) := by
  intro k a b
  rw [stageValue_schema]
  exact (DefinableMetricQuotient.dist_binaryApproximation M δ k
    (readTuple Γ filler M a) (readTuple Γ filler M b)).le

variable (hδ : DefinableMetricQuotient.IsPseudometric M δ)

include hδ in
theorem isPseudometric : CountableDefinableMetricQuotient.IsPseudometric M
    (distance Γ filler M δ) where
  zero a := hδ.zero (readTuple Γ filler M a)
  symm a b := hδ.symm (readTuple Γ filler M a) (readTuple Γ filler M b)
  triangle a b c := hδ.triangle
    (readTuple Γ filler M a) (readTuple Γ filler M b) (readTuple Γ filler M c)

/-- This finite quotient is one of the actual indices of the all-countable family. -/
def quotientData : CountableImaginaryFamily.QuotientData M where
  context := context Γ filler
  schema := schema Γ filler M δ
  distance := distance Γ filler M δ
  approximates := approximates Γ filler M δ
  isPseudometric := isPseudometric Γ filler M δ hδ

private def finiteCode (a : Tuple (context Γ filler) M) : DefinableMetricQuotient.ProfileSpace M δ :=
  DefinableMetricQuotient.profileCode M δ (readTuple Γ filler M a)

private theorem denseRange_finiteCode : DenseRange (finiteCode Γ filler M δ) := by
  apply (DefinableMetricQuotient.denseRange_profileCode M δ).mono
  rintro _ ⟨a, rfl⟩
  exact ⟨extendTuple Γ filler M a, congrArg (DefinableMetricQuotient.profileCode M δ)
    (readTuple_extendTuple Γ filler M a)⟩

private theorem isometry_finiteCode :
    Isometry (fun a : (isPseudometric Γ filler M δ hδ).Point => finiteCode Γ filler M δ a) :=
  Isometry.of_dist_eq fun a b => hδ.isometry_profileCode.dist_eq
    (readTuple Γ filler M a) (readTuple Γ filler M b)

private def separationFiniteCode :
    SeparationQuotient (isPseudometric Γ filler M δ hδ).Point → DefinableMetricQuotient.ProfileSpace M δ :=
  SeparationQuotient.lift'
    (fun a : (isPseudometric Γ filler M δ hδ).Point => finiteCode Γ filler M δ a)

private theorem separationFiniteCode_mk (a : (isPseudometric Γ filler M δ hδ).Point) :
    separationFiniteCode Γ filler M δ hδ (SeparationQuotient.mk a) = finiteCode Γ filler M δ a :=
  SeparationQuotient.lift'_mk (isometry_finiteCode Γ filler M δ hδ).uniformContinuous a

private theorem isometry_separationFiniteCode : Isometry (separationFiniteCode Γ filler M δ hδ) := by
  apply Isometry.of_dist_eq
  intro a b
  obtain ⟨a, rfl⟩ := SeparationQuotient.surjective_mk a
  obtain ⟨b, rfl⟩ := SeparationQuotient.surjective_mk b
  rw [separationFiniteCode_mk, separationFiniteCode_mk, SeparationQuotient.dist_mk]
  exact (isometry_finiteCode Γ filler M δ hδ).dist_eq a b

private theorem denseRange_separationFiniteCode : DenseRange (separationFiniteCode Γ filler M δ hδ) := by
  apply (denseRange_finiteCode Γ filler M δ).mono
  rintro _ ⟨a, rfl⟩
  exact ⟨SeparationQuotient.mk a, separationFiniteCode_mk Γ filler M δ hδ a⟩

/-- Padding identifies the ENTIRE completed quotient, not only its dense tuple codes. -/
def completedEquiv :
    CountableDefinableMetricQuotient.ProfileSpace M (distance Γ filler M δ) ≃ᵢ
      DefinableMetricQuotient.ProfileSpace M δ :=
  (isPseudometric Γ filler M δ hδ).completedQuotientEquiv.symm.trans
    ((isometry_separationFiniteCode Γ filler M δ hδ).completionEquivOfDenseRange
      (denseRange_separationFiniteCode Γ filler M δ hδ))

theorem completedEquiv_profileCode (a : Tuple (context Γ filler) M) :
    completedEquiv Γ filler M δ hδ
        (CountableDefinableMetricQuotient.profileCode M (distance Γ filler M δ) a) =
      DefinableMetricQuotient.profileCode M δ (readTuple Γ filler M a) := by
  let h := isPseudometric Γ filler M δ hδ
  let c : SeparationQuotient h.Point := SeparationQuotient.mk (X := h.Point) a
  have hc : h.completedQuotientEquiv (c : Completion (SeparationQuotient h.Point)) =
      CountableDefinableMetricQuotient.profileCode M (distance Γ filler M δ) a :=
    (h.completedQuotientEquiv_coe c).trans (h.separationProfile_mk a)
  rw [← hc]
  change Completion.extension (separationFiniteCode Γ filler M δ hδ)
    (h.completedQuotientEquiv.symm (h.completedQuotientEquiv (c : Completion (SeparationQuotient h.Point)))) = _
  rw [IsometryEquiv.symm_apply_apply]
  exact (Completion.extension_coe (isometry_separationFiniteCode Γ filler M δ hδ).uniformContinuous c).trans
    (separationFiniteCode_mk Γ filler M δ hδ a)

/-- Every evaluation at an original finite tuple agrees on all completion points. -/
theorem evaluate_completedEquiv
    (q : CountableDefinableMetricQuotient.ProfileSpace M (distance Γ filler M δ)) (b : M.Assignment Γ) :
    UniformFun.toFun (completedEquiv Γ filler M δ hδ q).1 b =
      UniformFun.toFun q.1 (extendTuple Γ filler M b) := by
  have hl : Continuous (fun q : CountableDefinableMetricQuotient.ProfileSpace M (distance Γ filler M δ) =>
      UniformFun.toFun (completedEquiv Γ filler M δ hδ q).1 b) :=
    (UniformFun.lipschitzWith_eval b).continuous.comp
      (continuous_subtype_val.comp (completedEquiv Γ filler M δ hδ).continuous)
  have hr : Continuous (fun q : CountableDefinableMetricQuotient.ProfileSpace M (distance Γ filler M δ) =>
      UniformFun.toFun q.1 (extendTuple Γ filler M b)) :=
    (UniformFun.lipschitzWith_eval _).continuous.comp continuous_subtype_val
  apply congrFun ((CountableDefinableMetricQuotient.denseRange_profileCode M
    (distance Γ filler M δ)).equalizer hl hr ?_) q
  funext a
  dsimp only [Function.comp_apply]
  rw [completedEquiv_profileCode Γ filler M δ hδ a]
  change DefinableMetricQuotient.distanceValue M δ (readTuple Γ filler M a) b =
    DefinableMetricQuotient.distanceValue M δ (readTuple Γ filler M a)
      (readTuple Γ filler M (extendTuple Γ filler M b))
  rw [readTuple_extendTuple]

/-- The ORIGINAL finite-quotient evaluation is exactly an actual finite-prefix
evaluation symbol, including at every point added by metric completion. -/
theorem prefixEvaluation_completedEquiv
    (q : CountableDefinableMetricQuotient.ProfileSpace M (distance Γ filler M δ))
    (b : M.Assignment Γ) :
    CountableDefinableMetricQuotient.prefixEvaluation q ((prefix_context Γ filler).symm ▸ b) =
      UniformFun.toFun (completedEquiv Γ filler M δ hδ q).1 b := by
  let b' : M.Assignment (prefixContext (context Γ filler) n) := (prefix_context Γ filler).symm ▸ b
  have hl : Continuous (fun q : CountableDefinableMetricQuotient.ProfileSpace M (distance Γ filler M δ) =>
      CountableDefinableMetricQuotient.prefixEvaluation q b') :=
    (UniformFun.lipschitzWith_eval b').continuous.comp
      (CountableDefinableMetricQuotient.continuous_prefixProfile n)
  have hr : Continuous (fun q : CountableDefinableMetricQuotient.ProfileSpace M (distance Γ filler M δ) =>
      UniformFun.toFun (completedEquiv Γ filler M δ hδ q).1 b) :=
    (UniformFun.lipschitzWith_eval b).continuous.comp
      (continuous_subtype_val.comp (completedEquiv Γ filler M δ hδ).continuous)
  apply congrFun ((CountableDefinableMetricQuotient.denseRange_profileCode M
    (distance Γ filler M δ)).equalizer hl hr ?_) q
  funext a
  dsimp only [Function.comp_apply]
  rw [CountableDefinableMetricQuotient.prefixEvaluation_profileCode,
    completedEquiv_profileCode Γ filler M δ hδ a]
  have hc (c : CountableDefinableMetricQuotient.PrefixFiber b') : readTuple Γ filler M c.1 = b := by
    exact (congrArg (fun z : M.Assignment (prefixContext (context Γ filler) n) =>
      (prefix_context Γ filler) ▸ z) c.2).trans (cast_assignment_symm M (prefix_context Γ filler) b)
  change (⨅ c : CountableDefinableMetricQuotient.PrefixFiber b',
      DefinableMetricQuotient.distanceValue M δ (readTuple Γ filler M a) (readTuple Γ filler M c.1)) =
    DefinableMetricQuotient.distanceValue M δ (readTuple Γ filler M a) b
  simp only [hc, iInf_const]

/-- The finite completed quotient is an actual carrier of the ONE
all-countable expansion, with the same completed metric. -/
def familyCarrierEquiv :
    (CountableImaginaryFamily.expansion M).Carrier (.inr (quotientData Γ filler M δ hδ)) ≃ᵢ
      DefinableMetricQuotient.ProfileSpace M δ :=
  completedEquiv Γ filler M δ hδ

/-- Its original finite evaluation is an ACTUAL predicate symbol of the
simultaneous family, with the exact finite real context cast. -/
theorem family_evaluate
    (q : (CountableImaginaryFamily.expansion M).Carrier (.inr (quotientData Γ filler M δ hδ)))
    (b : M.Assignment Γ) :
    (CountableImaginaryFamily.expansion M).predicateInterpretation
        (CountableDefinableMetricQuotientFamily.PrefixPredicate.evaluate (quotientData Γ filler M δ hδ) n)
        (Fin.cons q ((prefix_context Γ filler).symm ▸ b)) =
      UniformFun.toFun (familyCarrierEquiv Γ filler M δ hδ q).1 b :=
  prefixEvaluation_completedEquiv Γ filler M δ hδ q b

end

end ContinuousLogic.FiniteQuotientCountablePresentation
