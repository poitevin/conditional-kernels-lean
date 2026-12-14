import ConditionalKernelsNondividing.UniversalStableNonforking

/-! The example following Theorem 7.5. These arguments specialize the earlier
finite equality verification to the paper's definition of nonforking by
invariance in the imaginary expansion. Neither point is named. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Set

noncomputable section
set_option autoImplicit false

inductive EqualityPoint
  | left
  | right
  deriving DecidableEq, Fintype

instance : Inhabited EqualityPoint := ⟨.left⟩

def equalityPointCoordinate : EqualityPoint → ℝ
  | .left => 0
  | .right => 1

theorem equalityPointCoordinate_injective : Function.Injective equalityPointCoordinate := by
  intro a b h
  cases a <;> cases b <;> simp_all [equalityPointCoordinate]

instance : MetricSpace EqualityPoint :=
  MetricSpace.induced equalityPointCoordinate equalityPointCoordinate_injective inferInstance

theorem equalityPoint_dist (a b : EqualityPoint) : dist a b = if a = b then 0 else 1 := by
  change dist (equalityPointCoordinate a) (equalityPointCoordinate b) = _
  cases a <;> cases b <;> norm_num [equalityPointCoordinate] <;> decide

def equalityOnlySignature : Signature where
  SortType := Unit
  Function := fun _ _ => Empty
  Predicate := fun _ => Empty
  metricBound := fun _ => 1
  metricBound_pos := fun _ => zero_lt_one
  functionModulus := fun symbol => nomatch symbol
  predicateModulus := fun symbol => nomatch symbol
  functionModulus_continuous := fun symbol => nomatch symbol
  predicateModulus_continuous := fun symbol => nomatch symbol

def finiteEqualityStructure : Structure equalityOnlySignature where
  Carrier := fun _ => EqualityPoint
  carrierNonempty := fun _ => inferInstance
  carrierPseudoMetric := fun _ => inferInstance
  diameter_le := by
    intro s a b
    change nndist a b ≤ 1
    exact_mod_cast (by rw [equalityPoint_dist]; split <;> norm_num : dist a b ≤ 1)
  functionInterpretation := fun symbol => nomatch symbol
  predicateInterpretation := fun symbol => nomatch symbol
  function_control := fun symbol => nomatch symbol
  predicate_control := fun symbol => nomatch symbol
  eq_of_nndist_eq_zero := fun h => nndist_eq_zero.mp h

instance finiteEqualityAssignmentFintype {n : ℕ} (Γ : Context equalityOnlySignature n) :
    Fintype (finiteEqualityStructure.Assignment Γ) :=
  show Fintype (Fin n → EqualityPoint) from inferInstance

def equalityPointSwap : EqualityPoint → EqualityPoint
  | .left => .right
  | .right => .left

theorem equalityPointSwap_involutive : Function.Involutive equalityPointSwap := by
  intro a
  cases a <;> rfl

theorem equalityPointSwap_isometry : Isometry equalityPointSwap :=
  isometry_iff_dist_eq.mpr (by
    intro a b
    rw [equalityPoint_dist, equalityPoint_dist]
    simp only [equalityPointSwap_involutive.injective.eq_iff])

def finiteEqualitySwap : Isomorphism finiteEqualityStructure.toPrestructure
    finiteEqualityStructure.toPrestructure where
  toFun := fun _ => equalityPointSwap
  isometry := fun _ => equalityPointSwap_isometry
  map_function := fun symbol => nomatch symbol
  map_predicate := fun symbol => nomatch symbol
  bijective := fun _ => equalityPointSwap_involutive.bijective

/-- Finiteness gives stability for every relation, hence for every formula. -/
private theorem isStableRelation_of_finite_left {X Y : Type*} [Finite X]
    (f : X → Y → TruthValue) : IsStableRelation f := by
  letI := Fintype.ofFinite X
  intro l r hlr
  refine ⟨Fintype.card X + 1, ?_⟩
  rintro ⟨a, b, hu, hl⟩
  have hinj : Function.Injective a := by
    intro i j heq
    apply le_antisymm
    · by_contra h
      have hji : j < i := lt_of_not_ge h
      have hupper := hu j j le_rfl
      have hlower := hl i j hji
      rw [heq] at hlower
      exact (not_le_of_gt hlr) (hlower.trans hupper)
    · by_contra h
      have hij : i < j := lt_of_not_ge h
      have hupper := hu i i le_rfl
      have hlower := hl j i hij
      rw [← heq] at hlower
      exact (not_le_of_gt hlr) (hlower.trans hupper)
  have hcard := Fintype.card_le_of_injective a hinj
  simp only [Fintype.card_fin] at hcard
  omega

theorem finiteEquality_hasStableFormulas :
    CompleteTypeSpace.HasStableFormulas finiteEqualityStructure.toPrestructure := by
  intro n Γ θ
  exact isStableRelation_of_finite_left _

/-- In a finite assignment space the defining closure adds no unrealized types. -/
private theorem realizedType_surjective_of_finite_assignments
    {L : Signature} (M : Prestructure L) {n : ℕ} {Γ : Context L n}
    [Finite (M.Assignment Γ)] {Names : L.SortType → Type*}
    (parameter : ∀ s, Names s → M.Carrier s) :
    Function.Surjective (CompleteTypeSpace.realizedType M parameter :
      M.Assignment Γ → CompleteTypeSpace M parameter Γ) := by
  intro p
  have hclosed : IsClosed (range (realizedCompleteTypeProfile M parameter :
      M.Assignment Γ → CompleteTypeProfile L Names Γ)) := (finite_range _).isClosed
  have hp := p.property
  change p.1 ∈ closure (range (realizedCompleteTypeProfile M parameter :
    M.Assignment Γ → CompleteTypeProfile L Names Γ)) at hp
  rw [hclosed.closure_eq] at hp
  obtain ⟨a, ha⟩ := hp
  exact ⟨a, Subtype.ext ha⟩

abbrev equalityOneContext : Context equalityOnlySignature 1 := fun _ => ()

def finiteEqualityGlobalType (a : EqualityPoint) :
    CompleteTypeSpace finiteEqualityStructure.toPrestructure (fun _ x => x) equalityOneContext :=
  CompleteTypeSpace.realizedType finiteEqualityStructure.toPrestructure (fun _ x => x) (fun _ => a)

theorem finiteEqualityGlobalType_exhaustive
    (p : CompleteTypeSpace finiteEqualityStructure.toPrestructure (fun _ x => x) equalityOneContext) :
    ∃ a : EqualityPoint, finiteEqualityGlobalType a = p := by
  letI : Finite (finiteEqualityStructure.Assignment equalityOneContext) :=
    show Finite (Fin 1 → EqualityPoint) from inferInstance
  obtain ⟨a, rfl⟩ := realizedType_surjective_of_finite_assignments
    (Γ := equalityOneContext) finiteEqualityStructure.toPrestructure (fun _ x => x) p
  refine ⟨a 0, ?_⟩
  apply congrArg (CompleteTypeSpace.realizedType finiteEqualityStructure.toPrestructure (fun _ x => x))
  funext i
  exact congrArg a (Subsingleton.elim _ _)

theorem finiteEquality_emptyProfiles_eq (a b : EqualityPoint) :
    realizedCompleteTypeProfile (domain := equalityOneContext) finiteEqualityStructure.toPrestructure
        (parameterFreeInterpretation _) (fun _ : Fin 1 => a) =
      realizedCompleteTypeProfile (domain := equalityOneContext) finiteEqualityStructure.toPrestructure
        (parameterFreeInterpretation _) (fun _ : Fin 1 => b) := by
  have hswap : realizedCompleteTypeProfile (domain := equalityOneContext)
      finiteEqualityStructure.toPrestructure (parameterFreeInterpretation _) (fun _ => EqualityPoint.left) =
      realizedCompleteTypeProfile (domain := equalityOneContext)
      finiteEqualityStructure.toPrestructure (parameterFreeInterpretation _) (fun _ => EqualityPoint.right) := by
    funext φ
    exact φ.value_isomorphism finiteEqualitySwap (parameterFreeInterpretation _)
      (parameterFreeInterpretation _) (fun _ name => PEmpty.elim name) (fun _ => EqualityPoint.left)
  cases a <;> cases b
  · rfl
  · exact hswap
  · exact hswap.symm
  · rfl

theorem finiteEquality_emptyType_unique
    (p : CompleteTypeSpace finiteEqualityStructure.toPrestructure
      (parameterFreeInterpretation _) equalityOneContext) :
    p = CompleteTypeSpace.realizedType finiteEqualityStructure.toPrestructure
      (parameterFreeInterpretation _) (fun _ : Fin 1 => EqualityPoint.left) := by
  letI : Finite (finiteEqualityStructure.Assignment equalityOneContext) :=
    show Finite (Fin 1 → EqualityPoint) from inferInstance
  obtain ⟨a, rfl⟩ := realizedType_surjective_of_finite_assignments
    (Γ := equalityOneContext) finiteEqualityStructure.toPrestructure (parameterFreeInterpretation _) p
  apply Subtype.ext
  have ha : a = fun _ => a 0 := by
    funext i
    exact congrArg a (Subsingleton.elim _ _)
  rw [ha]
  exact finiteEquality_emptyProfiles_eq _ _

theorem finiteEqualityGlobalType_injective : Function.Injective finiteEqualityGlobalType := by
  intro a b h
  have hd := congrFun (congrArg Subtype.val h)
    (ParameterizedFormula.pointDistanceParameter (L := equalityOnlySignature)
      (Parameters := finiteEqualityStructure.Carrier) (sort := ()) a)
  change normalizedDistance finiteEqualityStructure.toPrestructure () a a =
    normalizedDistance finiteEqualityStructure.toPrestructure () b a at hd
  have hn := (normalizedDistance_eq_iff_nndist_eq finiteEqualityStructure.toPrestructure
    finiteEqualityStructure.toPrestructure () a a b a).mp hd
  have hba : b = a := finiteEqualityStructure.eq_of_nndist_eq_zero
    (hn.symm.trans (nndist_self a))
  exact hba.symm

theorem finiteEqualityGlobalTypes_ne :
    finiteEqualityGlobalType EqualityPoint.left ≠ finiteEqualityGlobalType EqualityPoint.right := by
  intro h
  have heq := finiteEqualityGlobalType_injective h
  cases heq

theorem finiteEqualityGlobalTypes_exactly_two
    (p : CompleteTypeSpace finiteEqualityStructure.toPrestructure (fun _ x => x) equalityOneContext) :
    p = finiteEqualityGlobalType EqualityPoint.left ∨ p = finiteEqualityGlobalType EqualityPoint.right := by
  obtain ⟨a, rfl⟩ := finiteEqualityGlobalType_exhaustive p
  cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem finiteEqualityGlobalType_restrict_empty (a : EqualityPoint) :
    CompleteTypeSpace.parameterRestriction (parameterFreeInterpretation finiteEqualityStructure.toPrestructure)
        finiteEqualityStructure.toPrestructure (fun _ x => x) (finiteEqualityGlobalType a) =
      CompleteTypeSpace.realizedType finiteEqualityStructure.toPrestructure
        (parameterFreeInterpretation _) (fun _ : Fin 1 => EqualityPoint.left) :=
  finiteEquality_emptyType_unique _

theorem finiteEqualityGlobalType_swap (a : EqualityPoint)
    (φ : ParameterizedFormula equalityOnlySignature finiteEqualityStructure.Carrier equalityOneContext) :
    (finiteEqualityGlobalType a).1 (φ.reindexParameters (fun s b => finiteEqualitySwap s b)) =
      (finiteEqualityGlobalType (equalityPointSwap a)).1 φ := by
  change (φ.reindexParameters (fun s b => finiteEqualitySwap s b)).value
    finiteEqualityStructure.toPrestructure (fun _ x => x) (fun _ => a) = _
  rw [ParameterizedFormula.value_reindexParameters]
  exact φ.value_isomorphism finiteEqualitySwap (fun s b => finiteEqualitySwap s b)
    (fun _ x => x) (fun _ b => equalityPointSwap_involutive b) (fun _ => a)

theorem finiteEqualityGlobalType_not_invariant_empty (a : EqualityPoint) :
    ¬ CompleteTypeSpace.IsInvariantOver (parameterFreeInterpretation finiteEqualityStructure.toPrestructure)
      (finiteEqualityGlobalType a) := by
  intro hinv
  have htypes : finiteEqualityGlobalType (equalityPointSwap a) = finiteEqualityGlobalType a := by
    apply CompleteTypeSpace.ext
    intro φ
    exact (finiteEqualityGlobalType_swap a φ).symm.trans
      (hinv finiteEqualitySwap (fun _ name => PEmpty.elim name) φ)
  have heq := finiteEqualityGlobalType_injective htypes
  cases a <;> cases heq

open ContinuousLogic.CountableImaginaryFamily
open ContinuousLogic.CountableDefinableMetricQuotientFamily

universe u v w x

private theorem isDefinableSetOver_univ {L : Signature.{u, v, w}} (M : Structure.{u, v, w, x} L)
    (A : ∀ s, Set (M.Carrier s)) (s : L.SortType) :
    IsDefinableSetOver M A (univ : Set (M.Carrier s)) := by
  let φ : ParameterizedFormula L (fun r => A r) (Context.singleton s) :=
    { formulaArity := 0
      formulaDomain := Context.empty L
      source := fun i => nomatch i
      formula := .constant trueValue }
  refine ⟨StructureDefinablePredicate.ofFormula φ, ?_⟩
  funext a
  change trueValue = normalizedSetDistance M.toPrestructure s univ (a 0)
  exact ((normalizedSetDistance_eq_trueValue_iff_mem_closure M.toPrestructure s
    (Set.univ_nonempty : (univ : Set (M.Carrier s)).Nonempty) (a 0)).mpr
      (subset_closure (mem_univ (a 0)))).symm

private theorem finiteSort_mem_algebraicClosure {L : Signature.{u, v, w}}
    (M : Structure.{u, v, w, x} L) (A : ∀ s, Set (M.Carrier s)) (s : L.SortType)
    [Finite (M.Carrier s)] (a : M.Carrier s) : a ∈ algebraicClosure M A s :=
  ⟨univ, (toFinite univ).isCompact, mem_univ a, isDefinableSetOver_univ M A s⟩

private theorem realizedType_isInvariantOver_of_coordinates_in_base {L : Signature.{u, v, w}}
    (M : Structure.{u, v, w, x} L) (A : ∀ s, Set (M.Carrier s))
    {n : ℕ} {Γ : Context L n} (a : M.Assignment Γ) (ha : ∀ i, a i ∈ A (Γ i)) :
    CompleteTypeSpace.IsInvariantOver (liftedSubsetParameter M A)
      (CompleteTypeSpace.realizedType M.toPrestructure (fun _ b => b) a) := by
  intro σ hfix φ
  have htuple : σ.toEmbedding.mapAssignment a = a := by
    funext i
    exact hfix (Γ i) (ULift.up ⟨a i, ha i⟩)
  have h := φ.value_isomorphism σ (fun _ b => b) (fun s b => σ s b) (fun _ _ => rfl) a
  rw [htuple] at h
  change (φ.reindexParameters (fun s b => σ s b)).value M.toPrestructure (fun _ b => b) a = _
  rw [ParameterizedFormula.value_reindexParameters]
  exact h.symm

abbrev finiteEqualityImaginaryStructure := universalStructure finiteEqualityStructure

def finiteEqualityImaginaryGlobalType (a : EqualityPoint) :
    CompleteTypeSpace finiteEqualityImaginaryStructure.toPrestructure (fun _ b => b)
      (Sum.inl ∘ equalityOneContext) :=
  CompleteTypeSpace.realizedType finiteEqualityImaginaryStructure.toPrestructure (fun _ b => b)
    (fun _ => a)

theorem finiteEqualityImaginaryRealBase_empty :
    universalRealBase finiteEqualityStructure (fun _ => ∅) = fun _ => ∅ := by
  funext s
  cases s <;> rfl

theorem finiteEqualityImaginaryAlgebraicBase_empty :
    universalAlgebraicBase finiteEqualityStructure (fun _ => ∅) =
      algebraicClosure finiteEqualityImaginaryStructure (fun _ => ∅) := by
  unfold universalAlgebraicBase
  rw [finiteEqualityImaginaryRealBase_empty]

theorem finiteEqualityImaginaryPoint_mem_acl_empty (a : EqualityPoint) :
    (a : finiteEqualityImaginaryStructure.Carrier (.inl ())) ∈
      algebraicClosure finiteEqualityImaginaryStructure (fun _ => ∅) (.inl ()) := by
  letI : Finite (finiteEqualityImaginaryStructure.Carrier (.inl ())) :=
    show Finite EqualityPoint from inferInstance
  exact finiteSort_mem_algebraicClosure finiteEqualityImaginaryStructure (fun _ => ∅) (.inl ()) a

theorem finiteEqualityImaginaryGlobalType_invariant_acl_empty (a : EqualityPoint) :
    CompleteTypeSpace.IsInvariantOver
      (liftedSubsetParameter finiteEqualityImaginaryStructure
        (algebraicClosure finiteEqualityImaginaryStructure (fun _ => ∅)))
      (finiteEqualityImaginaryGlobalType a) := by
  apply realizedType_isInvariantOver_of_coordinates_in_base
  intro i
  exact finiteEqualityImaginaryPoint_mem_acl_empty a

theorem finiteEqualityImaginaryGlobalType_eq_interpretType (a : EqualityPoint) :
    finiteEqualityImaginaryGlobalType a =
      interpretType (family finiteEqualityStructure.toPrestructure)
        (distances finiteEqualityStructure.toPrestructure)
        (approximates finiteEqualityStructure.toPrestructure)
        (isPseudometric finiteEqualityStructure.toPrestructure) (finiteEqualityGlobalType a) := by
  let F := family finiteEqualityStructure.toPrestructure
  let δ := distances finiteEqualityStructure.toPrestructure
  let h := approximates finiteEqualityStructure.toPrestructure
  let hδ := isPseudometric finiteEqualityStructure.toPrestructure
  apply restrictRealType_injective F δ h hδ
  rw [restrictRealType_interpretType]
  apply CompleteTypeSpace.ext
  intro φ
  exact value_liftRealParameterizedFormula F δ h φ (fun _ b => b) (fun _ => a)

theorem finiteEquality_interpretedGlobalType_invariant_actualImaginaryAcl (a : EqualityPoint) :
    CompleteTypeSpace.IsInvariantOver
      (liftedSubsetParameter finiteEqualityImaginaryStructure
        (universalAlgebraicBase finiteEqualityStructure (fun _ => ∅)))
      (interpretType (family finiteEqualityStructure.toPrestructure)
        (distances finiteEqualityStructure.toPrestructure)
        (approximates finiteEqualityStructure.toPrestructure)
        (isPseudometric finiteEqualityStructure.toPrestructure) (finiteEqualityGlobalType a)) := by
  rw [finiteEqualityImaginaryAlgebraicBase_empty,
    ← finiteEqualityImaginaryGlobalType_eq_interpretType]
  exact finiteEqualityImaginaryGlobalType_invariant_acl_empty a

/-- Both global extensions of the unique empty one-type are nonforking
in the sense of §7. Neither is invariant over the empty set. -/
theorem finiteEquality_nonforking_not_invariant
    (p : CompleteTypeSpace finiteEqualityStructure.toPrestructure (fun _ x => x) equalityOneContext) :
    CompleteTypeSpace.IsInvariantOver
      (liftedSubsetParameter finiteEqualityImaginaryStructure
        (universalAlgebraicBase finiteEqualityStructure (fun _ => ∅)))
      (interpretType (family finiteEqualityStructure.toPrestructure)
        (distances finiteEqualityStructure.toPrestructure)
        (approximates finiteEqualityStructure.toPrestructure)
        (isPseudometric finiteEqualityStructure.toPrestructure) p) ∧
    ¬ CompleteTypeSpace.IsInvariantOver (parameterFreeInterpretation finiteEqualityStructure.toPrestructure) p := by
  obtain ⟨a,rfl⟩ := finiteEqualityGlobalType_exhaustive p
  exact ⟨finiteEquality_interpretedGlobalType_invariant_actualImaginaryAcl a,
    finiteEqualityGlobalType_not_invariant_empty a⟩

end
end ConditionalKernelsNondividing
