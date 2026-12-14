import NakanoLattices.ParameterBands.DefinableClosureProducts
import NakanoLattices.Conditioning.ConditionalExpectationRules

/-! Bounded multipliers on the original parameter support (Corollary 7.16). -/

namespace NakanoLattices

open ConditionalKernelsNondividing ContinuousLogic GurarijBanachLattice MeasureTheory
  Nakano.ContinuousLogic Set
open scoped ENNReal NNReal Topology BigOperators

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

universe u

variable {C : Type u} [CompleteBooleanAlgebra C]

local notation "joins" => fun f : ℕ → _ => ⨆ n, f n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤
local notation "mulS" => booleanScalarMul joins joinLUB

/-- Measurability of joint Borel values requires only the countable joins of the
given subalgebra. The whole algebra may have infinite measure. -/
theorem jointBorelValue_mem_of_countablyClosed (H : BooleanSubalgebra C)
    (hH : IsCountableSupClosed joins H) {ι : Type*} [Countable ι]
    (f : ι → Scalar) (hf : ∀ i q, (f i).cut q ∈ H)
    {E : Set (ι → ℝ)} (hE : MeasurableSet E) :
    (intrinsicJointBorel joins joinLUB f).value E hE ∈ H := by
  let hSup := sigmaBooleanSubalgebraSup joins H hH
  have hLUB := sigmaBooleanSubalgebraSup_isLUB joins joinLUB H hH
  let lift (i : ι) : IntrinsicRationalScalar H ⊥ ⊤ :=
    ⟨fun q => ⟨(f i).cut q, hf i q⟩, (f i).antitone_cut,
      fun q => ⟨fun _ ⟨r, hr⟩ => hr ▸ ((f i).rounded q).1 (mem_range_self r),
        fun b hb => ((f i).rounded q).2 (by rintro _ ⟨r, rfl⟩; exact hb (mem_range_self r))⟩,
      ⟨fun _ _ => le_top, fun b hb =>
        (f i).exhaustive.2 (by rintro _ ⟨r, rfl⟩; exact hb (mem_range_self r))⟩,
      ⟨fun _ _ => bot_le, fun b hb =>
        (f i).finite.2 (by rintro _ ⟨r, rfl⟩; exact hb (mem_range_self r))⟩⟩
  let α := intrinsicJointBorel hSup hLUB lift
  let β : SigmaBooleanEvaluation (ι → ℝ) C joins :=
    ⟨fun A hA => (α.value A hA).1, congrArg Subtype.val α.map_empty,
      fun A hA => congrArg Subtype.val (α.map_compl A hA),
      fun A hA => congrArg Subtype.val (α.map_iUnion A hA)⟩
  have heq := intrinsicJointBorel_unique joins joinLUB f β (fun i q => by
    change (α.value _ _).1 = _
    rw [intrinsicJointBorel_coordinateCut]) hE
  rw [← heq]
  exact (α.value E hE).2

local instance multiplierIdeal (e : C) : CompleteBooleanAlgebra (Iic e) :=
  principalIdealCompleteBooleanAlgebra e

private theorem restrict_mul (e : C) (f g : Scalar) :
    booleanScalarRestrict e (mulS f g) =
      mulS (booleanScalarRestrict e f) (booleanScalarRestrict e g) := by
  unfold booleanScalarRestrict booleanScalarMul
  rw [intrinsicScalarMap_jointBorelApply_pair]

private theorem zeroExtend_mul (e : C)
    (f g : IntrinsicRationalScalar (Iic e) ⊥ ⊤) :
    intrinsicScalarZeroExtend e (mulS f g) =
      mulS (intrinsicScalarZeroExtend e f) (intrinsicScalarZeroExtend e g) := by
  let F := intrinsicScalarZeroExtend e f
  let G := intrinsicScalarZeroExtend e g
  change _ = mulS F G
  have he : intrinsicScalarRestrict e (mulS F G) = mulS f g := by
    rw [← booleanScalarRestrict_eq_intrinsicScalarRestrict, restrict_mul,
      booleanScalarRestrict_zeroExtend, booleanScalarRestrict_zeroExtend]
  rw [← he]
  apply (intrinsicScalarZeroExtend_restrict_eq_iff e _).mpr
  have hzero : booleanScalarRestrict eᶜ F =
      booleanScalarConst joins joinLUB 0 := by
    apply IntrinsicRationalScalar.ext
    intro q
    apply Subtype.ext
    rw [booleanScalarRestrict_cut, inf_comm, intrinsicScalarZeroExtend_cut_inf_compl,
      booleanScalarConst_cut]
    simp only [Rat.cast_lt_zero]
    split_ifs <;> rfl
  have hprod : booleanScalarRestrict eᶜ (mulS F G) =
      booleanScalarConst joins joinLUB 0 := by
    rw [restrict_mul, hzero]
    let v := booleanScalarRestrict eᶜ G
    let β := intrinsicJointBorel joins joinLUB (fun _ : Fin 1 => v)
    change mulS (booleanScalarConst joins joinLUB 0) v = _
    rw [booleanScalarConst_coordinate joins joinLUB β,
      ← show (coordinateScalar β joinLUB (Function.eval 0) (measurable_pi_apply 0)).toRational = v
        from jointCoordinate_eq (fun _ : Fin 1 => v) 0, booleanScalarMul_coordinate]
    simp only [zero_mul]
  intro q
  have hq := congrArg (fun v : IntrinsicRationalScalar (Iic eᶜ) ⊥ ⊤ => (v.cut q).1) hprod
  dsimp only at hq
  rw [booleanScalarRestrict_cut, inf_comm, booleanScalarConst_cut] at hq
  by_cases hr : q < 0
  · simpa only [if_pos hr, if_pos (Rat.cast_lt_zero.mpr hr)] using hq
  · simpa only [if_neg hr, if_neg (mt Rat.cast_lt_zero.mp hr)] using hq

namespace BooleanNakanoSpace

variable {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}

local notation "X" => BooleanNakanoSpace μ p

private theorem boundedScalarProduct_add (x y : X) (ψ : Scalar) (M : ℝ≥0)
    (hψ : BooleanScalarBoundedBy M ψ) :
    boundedScalarProduct (x + y) ψ M hψ =
      boundedScalarProduct x ψ M hψ + boundedScalarProduct y ψ M hψ := by
  apply ext
  let u : Fin 3 → Scalar := ![x.scalar, y.scalar, ψ]
  let β := intrinsicJointBorel joins joinLUB u
  let F i := (coordinateScalar β joinLUB (Function.eval i) (measurable_pi_apply i)).toRational
  have hF (i : Fin 3) : F i = u i := jointCoordinate_eq u i
  change mulS (booleanScalarAdd joins joinLUB x.scalar y.scalar) ψ =
    booleanScalarAdd joins joinLUB (mulS x.scalar ψ) (mulS y.scalar ψ)
  rw [← show F 0 = x.scalar from hF 0, ← show F 1 = y.scalar from hF 1,
    ← show F 2 = ψ from hF 2]
  dsimp only [F]
  rw [booleanScalarAdd_coordinate, booleanScalarMul_coordinate, booleanScalarMul_coordinate,
    booleanScalarMul_coordinate, booleanScalarAdd_coordinate]
  congr 2
  funext z
  exact add_mul (z 0) (z 1) (z 2)

/-- The bound of a scalar multiplier also bounds its operator norm. -/
theorem norm_boundedParameterProduct_le (S : Set X) (x : X)
    (ψ : IntrinsicRationalScalar (Iic (parameterSupport S)) ⊥ ⊤) (M : ℝ≥0)
    (hψ : BooleanScalarBoundedBy M ψ) :
    ‖boundedParameterProduct S x ψ M hψ‖ ≤ (M : ℝ) * ‖x‖ := by
  unfold boundedParameterProduct
  calc
    _ ≤ ‖(M : ℝ) • x‖ := by
      apply norm_le_norm_of_abs_le_abs
      rw [latticeAbs_smul_of_nonneg (M : ℝ) M.2 x]
      exact abs_boundedScalarProduct_le _ _ _ _
    _ = _ := by
      rw [norm_smul]
      exact congrArg (fun r : ℝ => r * ‖x‖) (Real.norm_of_nonneg M.2)

private def parameterMultiplier (S : Set X)
    (ψ : IntrinsicRationalScalar (Iic (parameterSupport S)) ⊥ ⊤) (M : ℝ≥0)
    (hψ : BooleanScalarBoundedBy M ψ) : X →+ X :=
  AddMonoidHom.mk' (fun x => boundedParameterProduct S x ψ M hψ) fun x y => by
    unfold boundedParameterProduct
    exact boundedScalarProduct_add x y _ _ _

private theorem parameterMultiplier_continuous (S : Set X)
    (ψ : IntrinsicRationalScalar (Iic (parameterSupport S)) ⊥ ⊤) (M : ℝ≥0)
    (hψ : BooleanScalarBoundedBy M ψ) :
    Continuous (parameterMultiplier S ψ M hψ : X → X) := by
  apply (show LipschitzWith M (parameterMultiplier S ψ M hψ : X → X) by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact norm_boundedParameterProduct_le S (x - y) ψ M hψ).continuous

private theorem boundedParameterProduct_comp (S : Set X) (x : X)
    (ψ φ : IntrinsicRationalScalar (Iic (parameterSupport S)) ⊥ ⊤)
    (M N : ℝ≥0) (hψ : BooleanScalarBoundedBy M ψ) (hφ : BooleanScalarBoundedBy N φ)
    (hprod : BooleanScalarBoundedBy (M * N) (mulS ψ φ)) :
    boundedParameterProduct S (boundedParameterProduct S x ψ M hψ) φ N hφ =
      boundedParameterProduct S x (mulS ψ φ) (M * N) hprod := by
  apply ext
  let Ψ := intrinsicScalarZeroExtend (parameterSupport S) ψ
  let Φ := intrinsicScalarZeroExtend (parameterSupport S) φ
  change mulS (mulS x.scalar Ψ) Φ = mulS x.scalar _
  rw [zeroExtend_mul]
  change mulS (mulS x.scalar Ψ) Φ = mulS x.scalar (mulS Ψ Φ)
  let u : Fin 3 → Scalar := ![x.scalar, Ψ, Φ]
  let β := intrinsicJointBorel joins joinLUB u
  let F i := (coordinateScalar β joinLUB (Function.eval i) (measurable_pi_apply i)).toRational
  have hF (i : Fin 3) : F i = u i := jointCoordinate_eq u i
  rw [← show F 0 = x.scalar from hF 0, ← show F 1 = Ψ from hF 1,
    ← show F 2 = Φ from hF 2]
  dsimp only [F]
  rw [booleanScalarMul_coordinate, booleanScalarMul_coordinate,
    booleanScalarMul_coordinate, booleanScalarMul_coordinate]
  congr 2
  funext z
  exact mul_assoc (z 0) (z 1) (z 2)

private theorem parameterMultiplier_mapsTo_productSums (S : Set X) {K : Set ℝ}
    (hK : MeasurableSet K)
    (φ : IntrinsicRationalScalar (Iic (parameterSupport S)) ⊥ ⊤)
    (N : ℝ≥0) (hφ : BooleanScalarBoundedBy N φ)
    (hφcuts : ∀ r, φ.cut r ∈ parameterRatioAlgebra S hK) :
    MapsTo (parameterMultiplier S φ N hφ) (boundedParameterProductSums S hK)
      (boundedParameterProductSums S hK) := by
  rintro _ ⟨n, x, ψ, M, hψ, hx, hcuts, rfl⟩
  let ν : BooleanSigmaMeasureData (Iic (parameterSupport S)) joins :=
    ⟨(principalIdealSigmaMeasureData joins joinLUB μ (parameterSupport S)).mass,
      (principalIdealSigmaMeasureData joins joinLUB μ (parameterSupport S)).mass_eq_zero_iff,
      fun f hf => by
        rw [isLUB_iSup.unique (principalIdealCountableSup_isLUB joins joinLUB (parameterSupport S) f)]
        exact (principalIdealSigmaMeasureData joins joinLUB μ (parameterSupport S)).mass_disjointSup f hf⟩
  have hprod (i : Fin n) := booleanScalarBoundedBy_mul ν (hψ i) hφ
  refine ⟨n, x, fun i => mulS (ψ i) φ, fun i => M i * N, hprod, hx, ?_, ?_⟩
  · intro i r
    change (mulS (ψ i) φ).cut r ∈ parameterRatioAlgebra S hK
    rw [booleanScalarMul, intrinsicJointBorelApply_cut]
    apply jointBorelValue_mem_of_countablyClosed _ (parameterRatioAlgebra_countablyClosed S hK)
    intro j q
    fin_cases j
    · exact hcuts i q
    · exact hφcuts q
  · rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact boundedParameterProduct_comp S (x i) (ψ i) φ (M i) N (hψ i) hφ (hprod i)

variable {L : LanguageParameters} {K : CompactNakanoRange}
  (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀) (A : ∀ r, Set (ClosedBall (BooleanNakanoSpace μ p) r))

local notation "M₀" => originalBallStructure (m := μ) L hp
local notation "P" => (M₀).toPrestructure
local notation "Θ" => cutModular (m := μ) (p := p)
local notation "hb" => cutModular_toReal_le_modularBound (m := μ) L hp
local notation "hd" => abs_cutModular_toReal_sub_le_on_ball (m := μ) L hp
local notation "S" => realBallParameters A
local notation "D" => realDefinableClosure («Θ» := Θ) (hbound := hb) (hdiff := hd) A

/-- A bounded measurable multiplier preserves definable closure by acting
continuously on its finite-product approximants. -/
theorem realDefinableClosure_mapsTo_boundedMultiplier
    (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    (hM : (atomlessCompactRangeTheory L K).Models P)
    (hfull : (booleanScalarEvaluation joins joinLUB p.scalar).value
      K.values K.compact.measurableSet = ⊤)
    {κ : Cardinal.{u}} (hsat : IsSaturated P κ) (hhom : IsStronglyHomogeneous M₀ κ)
    (hκ : Cardinal.aleph0 < κ) (hA : Cardinal.mk (Σ r, LiftedSubsetNames M₀ A r) < κ)
    (ψ : IntrinsicRationalScalar (Iic (parameterSupport S)) ⊥ ⊤)
    (M : ℝ≥0) (hψ : BooleanScalarBoundedBy M ψ)
    (hcuts : ∀ r, ψ.cut r ∈ parameterRatioAlgebra S K.compact.measurableSet)
    {x : X} (hx : x ∈ D) :
    boundedParameterProduct S x ψ M hψ ∈ D := by
  have hD := realDefinableClosure_eq_closure_boundedParameterProductSums hp A hK hM hfull
    hsat hhom hκ hA
  rw [hD] at hx ⊢
  exact (parameterMultiplier_mapsTo_productSums S K.compact.measurableSet ψ M hψ hcuts).closure
    (parameterMultiplier_continuous S ψ M hψ) hx

/-- The parameter support and the associated band agree before and after
adjoining all definable vectors. -/
theorem parameterSupport_realDefinableClosure
    (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    (hM : (atomlessCompactRangeTheory L K).Models P)
    {κ : Cardinal.{u}} (hsat : IsSaturated P κ) (hhom : IsStronglyHomogeneous M₀ κ)
    (hκ : Cardinal.aleph0 < κ) (hA : Cardinal.mk (Σ r, LiftedSubsetNames M₀ A r) < κ) :
    parameterSupport D = parameterSupport S ∧
    eventBand (μ := μ) (p := p) (parameterSupport D) = eventBand (parameterSupport S) := by
  have hSD : S ⊆ D := fun x hx =>
    generated_realBallParameters_subset_realDefinableClosure hsat hhom hκ.le A hA
      (ClosedBanachSublattice.subset_generated S hx)
  have hDX := realDefinableClosure_subset_parameterBand hp hK hM hsat hκ A hhom hA
  have he : parameterSupport D = parameterSupport S := le_antisymm
    (iSup_le fun x => mem_eventBand_iff.mp (hDX x.2))
    (iSup_le fun x => support_le_parameterSupport (hSD x.2))
  exact ⟨he, congrArg eventBand he⟩

end BooleanNakanoSpace
end
end NakanoLattices
