import ConditionalKernelsNondividing.BooleanStoneBorelDescent
import ConditionalKernelsNondividing.SigmaBooleanBorelCalculus
import NakanoLattices.MeasureAlgebras.CoordinateDistribution
import NakanoLattices.MeasureAlgebras.BooleanScalarOrder
import NakanoLattices.MeasureAlgebras.BooleanScalarSuprema

/-! Scalar cuts and Borel operations in the form used in Chapter 1. -/

namespace NakanoLattices

open ConditionalKernelsNondividing Filter MeasureTheory Set

noncomputable section

variable {C : Type*} [BooleanAlgebra C]

variable (cSup : (ℕ → C) → C) (hcSup : ∀ a, IsLUB (range a) (cSup a))

/-- The upper-orthant condition in the chapter, on a finite tuple of cut scalars. -/
def AgreesOnUpperOrthants {n : ℕ} (f : Fin n → IntrinsicRationalScalar C ⊥ ⊤)
    (β : SigmaBooleanEvaluation (Fin n → ℝ) C cSup) : Prop :=
  ∀ q : Fin n → ℚ, β.value (Set.pi univ (fun i => Ioi (q i : ℝ)))
    (MeasurableSet.univ_pi fun _ => measurableSet_Ioi) = Finset.univ.inf (fun i => (f i).cut (q i))

private theorem canonical_agreesOnUpperOrthants {n : ℕ}
    (f : Fin n → IntrinsicRationalScalar C ⊥ ⊤) :
    AgreesOnUpperOrthants cSup f (intrinsicJointBorel cSup hcSup f) := by
  intro q
  rw [SigmaBooleanEvaluation.map_pi hcSup _ _ (fun _ => measurableSet_Ioi)]
  congr 1
  funext i
  exact intrinsicJointBorel_coordinateCut cSup hcSup f i (q i)

private theorem coordinateUpper_eq_iUnion_orthants {n : ℕ} (i : Fin n) (q : ℚ) :
    (fun z : Fin n → ℝ => z i) ⁻¹' Ioi (q : ℝ) =
      ⋃ k : ℕ, Set.pi univ (fun j => Ioi ((if j = i then q else -(k : ℚ)) : ℝ)) := by
  classical
  ext z
  constructor
  · intro hz
    change (q : ℝ) < z i at hz
    obtain ⟨k, hk⟩ := exists_nat_gt (∑ j, |z j|)
    refine mem_iUnion.mpr ⟨k, mem_pi.mpr fun j _ => ?_⟩
    by_cases hj : j = i
    · simpa [hj] using hz
    · have hle : |z j| ≤ ∑ l, |z l| :=
        Finset.single_le_sum (fun l _ => abs_nonneg (z l)) (Finset.mem_univ j)
      have hzj := (neg_lt_neg (hle.trans_lt hk)).trans_le (neg_abs_le (z j))
      simpa [hj] using hzj
  · intro hz
    obtain ⟨k, hk⟩ := mem_iUnion.mp hz
    simpa using (mem_pi.mp hk i (mem_univ i))

include hcSup in
/-- Every finite tuple has a unique sigma-Boolean evaluation with its specified upper orthants. -/
theorem existsUnique_jointBorelValues {n : ℕ} (f : Fin n → IntrinsicRationalScalar C ⊥ ⊤) :
    ∃! β : SigmaBooleanEvaluation (Fin n → ℝ) C cSup, AgreesOnUpperOrthants cSup f β := by
  classical
  let β := intrinsicJointBorel cSup hcSup f
  refine ⟨β, canonical_agreesOnUpperOrthants cSup hcSup f, fun γ hγ => ?_⟩
  have hcut (i : Fin n) (q : ℚ) : γ.value
      ((fun z : Fin n → ℝ => z i) ⁻¹' Ioi (q : ℝ))
      ((measurable_pi_apply i) measurableSet_Ioi) = (f i).cut q := by
    rw [← intrinsicJointBorel_coordinateCut cSup hcSup f i q]
    simp only [coordinateUpper_eq_iUnion_orthants i q]
    rw [γ.map_iUnion, β.map_iUnion]
    congr 1
    funext k
    let r (j : Fin n) : ℚ := if j = i then q else -(k : ℚ)
    have hr (j : Fin n) : (r j : ℝ) = if j = i then (q : ℝ) else -(k : ℝ) := by
      by_cases hj : j = i <;> simp [r, hj]
    simpa only [hr, Rat.cast_natCast] using
      (hγ r).trans ((canonical_agreesOnUpperOrthants cSup hcSup f) r).symm
    all_goals exact fun _ => MeasurableSet.univ_pi fun _ => measurableSet_Ioi
  apply SigmaBooleanEvaluation.eq_of_values
  exact funext fun s => funext fun hs =>
    intrinsicJointBorel_unique cSup hcSup f γ hcut hs

local notation "S" => IntrinsicRationalScalar C ⊥ ⊤

include hcSup in
/-- Existence and uniqueness on finite or countably infinite tuples,
with the rational half-space condition in the current chapter. -/
theorem existsUnique_intrinsicJointBorel {ι : Type*} [Countable ι] (f : ι → S) :
    ∃! β : SigmaBooleanEvaluation (ι → ℝ) C cSup, ∀ (i : ι) (q : ℚ),
      β.value ((Function.eval i) ⁻¹' Ioi (q : ℝ)) (measurable_pi_apply i measurableSet_Ioi) =
        (f i).cut q := by
  refine ⟨intrinsicJointBorel cSup hcSup f, intrinsicJointBorel_coordinateCut cSup hcSup f,
    fun β hβ => SigmaBooleanEvaluation.eq_of_values cSup ?_⟩
  exact funext fun A => funext fun hA => intrinsicJointBorel_unique cSup hcSup f β hβ hA

/-- Rational coordinate cylinders have the finite meet of the indicated cuts. -/
theorem intrinsicJointBorel_cylinder {ι : Type*} [Countable ι] (f : ι → S)
    (J : Finset (ι × ℚ)) :
    (intrinsicJointBorel cSup hcSup f).value
      (⋂ p ∈ J, (Function.eval p.1) ⁻¹' Ioi (p.2 : ℝ))
      (MeasurableSet.biInter (Set.to_countable _) fun p _ =>
        measurable_pi_apply p.1 measurableSet_Ioi) =
      J.inf (fun p => (f p.1).cut p.2) := by
  rw [SigmaBooleanEvaluation.map_finset_iInter _ hcSup J _ (fun p =>
    measurable_pi_apply p.1 measurableSet_Ioi)]
  simp only [intrinsicJointBorel_coordinateCut]

/-- On finite tuples the direct construction agrees on every Borel set with the existing API. -/
theorem intrinsicJointBorel_eq_finite {n : ℕ} (f : Fin n → S) :
    intrinsicJointBorel cSup hcSup f = sigmaBooleanBorelEvaluation cSup hcSup f := by
  symm
  apply SigmaBooleanEvaluation.eq_of_values cSup
  exact funext fun _ => funext fun hA => intrinsicJointBorel_unique cSup hcSup f _
    (sigmaBooleanBorelEvaluation_coordinateCut cSup hcSup f) hA

/-- In a supplied measure-space representation, countable joint values are the actual
inverse-image classes of the representing functions. -/
theorem intrinsicJointBorel_rep {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    (μ : Measure Ω) (e : C ≃o MeasureAlgebra μ)
    (h₀ : e ⊥ = MeasureAlgebra.ofSet μ ∅ MeasurableSet.empty)
    (h₁ : e ⊤ = MeasureAlgebra.ofSet μ univ MeasurableSet.univ)
    (f : ι → S) {A : Set (ι → ℝ)} (hA : MeasurableSet A) :
    e ((intrinsicJointBorel cSup hcSup f).value A hA) =
      MeasureAlgebra.ofSet μ
        ((fun x i => intrinsicScalarRepresentation μ e h₀ h₁ (f i) x) ⁻¹' A)
        ((measurable_pi_iff.mpr fun i =>
          (intrinsicScalarRepresentation μ e h₀ h₁ (f i)).measurable) hA) := by
  let g x i := intrinsicScalarRepresentation μ e h₀ h₁ (f i) x
  have hg : Measurable g := measurable_pi_iff.mpr fun i =>
    (intrinsicScalarRepresentation μ e h₀ h₁ (f i)).measurable
  let β := representedSigmaBooleanEvaluation μ e h₀ h₁ cSup hcSup g hg
  have hcut (i : ι) (q : ℚ) :
      β.value ((Function.eval i) ⁻¹' Ioi (q : ℝ)) (measurable_pi_apply i measurableSet_Ioi) =
        (f i).cut q := by
    apply e.injective
    change e (e.symm (MeasureAlgebra.ofSet μ _ _)) = _
    rw [e.apply_symm_apply]
    exact (intrinsicScalarRepresentation_cut μ e h₀ h₁ (f i) q).symm
  rw [← intrinsicJointBorel_unique cSup hcSup f β hcut hA]
  exact e.apply_symm_apply _

theorem intrinsicJointBorelApply_eq_finite {n : ℕ} (f : Fin n → S)
    (H : (Fin n → ℝ) → ℝ) (hH : Measurable H) :
    intrinsicJointBorelApply cSup hcSup f H hH = sigmaBooleanBorelApply cSup hcSup f H hH := by
  apply IntrinsicRationalScalar.ext
  intro q
  rw [intrinsicJointBorelApply_cut, sigmaBooleanBorelApply_cut, intrinsicJointBorel_eq_finite]

/-- The Borel comparison of two coordinates is null exactly when their cuts are ordered. -/
theorem intrinsicJointBorel_gt_eq_bot_iff {ι : Type*} [Countable ι] (f : ι → S) (i j : ι) :
    (intrinsicJointBorel cSup hcSup f).value {z | z j < z i}
      (measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)) = ⊥ ↔ f i ≤ f j := by
  let β := intrinsicJointBorel cSup hcSup f
  have hi : (coordinateScalar β hcSup (Function.eval i) (measurable_pi_apply i)).toRational = f i :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut cSup hcSup f i)
  have hj : (coordinateScalar β hcSup (Function.eval j) (measurable_pi_apply j)).toRational = f j :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut cSup hcSup f j)
  simpa only [hi, hj] using
    (coordinateScalar_le_iff cSup hcSup β (Function.eval i) (Function.eval j)
      (measurable_pi_apply i) (measurable_pi_apply j)).symm

/-- Recover the scalars of a real tuple coordinate from its rational upper half-spaces. -/
def coordinateTuple {n : ℕ} (β : SigmaBooleanEvaluation (Fin n → ℝ) C cSup) : Fin n → S :=
  fun i => (coordinateScalar β hcSup (fun z => z i) (measurable_pi_apply i)).toRational

@[simp] theorem coordinateTuple_cut {n : ℕ} (β : SigmaBooleanEvaluation (Fin n → ℝ) C cSup)
    (i : Fin n) (q : ℚ) :
    (coordinateTuple cSup hcSup β i).cut q =
      β.value ((fun z : Fin n → ℝ => z i) ⁻¹' Ioi (q : ℝ))
        ((measurable_pi_apply i) measurableSet_Ioi) := rfl

/-- Joint Borel evaluation recovers the original coordinate on every Borel set. -/
@[simp] theorem jointBorelEvaluation_coordinateTuple {n : ℕ}
    (β : SigmaBooleanEvaluation (Fin n → ℝ) C cSup) :
    sigmaBooleanBorelEvaluation cSup hcSup (coordinateTuple cSup hcSup β) = β := by
  apply SigmaBooleanEvaluation.eq_of_values
  exact funext fun s => funext fun hs =>
    (sigmaBooleanBorelEvaluation_unique cSup hcSup (coordinateTuple cSup hcSup β) β
      (fun i q => (coordinateTuple_cut cSup hcSup β i q).symm) hs).symm

/-- The tuple reconstructed from joint Borel evaluation is the original tuple. -/
@[simp] theorem coordinateTuple_jointBorelEvaluation {n : ℕ} (f : Fin n → S) :
    coordinateTuple cSup hcSup (sigmaBooleanBorelEvaluation cSup hcSup f) = f := by
  funext i
  exact IntrinsicRationalScalar.ext (sigmaBooleanBorelEvaluation_coordinateCut cSup hcSup f i)

private theorem stoneBorelApply_le_of_leOn (m : BooleanSigmaMeasureData C cSup)
    {n : ℕ} (f : Fin n → S) {D : Set (Fin n → ℝ)} (hD : MeasurableSet D)
    (hfull : (booleanStoneBorelEvaluation cSup hcSup m f).value D hD = ⊤)
    (H G : (Fin n → ℝ) → ℝ) (hH : Measurable H) (hG : Measurable G)
    (hle : ∀ z ∈ D, H z ≤ G z) :
    booleanStoneBorelApply cSup hcSup m f H hH ≤ booleanStoneBorelApply cSup hcSup m f G hG := by
  intro r
  rw [booleanStoneBorelApply_cut, booleanStoneBorelApply_cut]
  let β := booleanStoneBorelEvaluation cSup hcSup m f
  let A := H ⁻¹' Ioi (r : ℝ)
  let B := G ⁻¹' Ioi (r : ℝ)
  have hA : MeasurableSet A := hH measurableSet_Ioi
  have hB : MeasurableSet B := hG measurableSet_Ioi
  have hsub : A ∩ D ⊆ B := fun z hz => (show (r : ℝ) < H z from hz.1).trans_le (hle z hz.2)
  have hmeet : β.value (A ∩ D) (hA.inter hD) = β.value A hA := by
    rw [β.map_inter hcSup A D hA hD, hfull, inf_top_eq]
  have hsame : β.value ((A ∩ D) ∩ B) ((hA.inter hD).inter hB) =
      β.value (A ∩ D) (hA.inter hD) := by
    congr 1
    exact inter_eq_left.mpr hsub
  rw [β.map_inter hcSup (A ∩ D) B (hA.inter hD) hB, hmeet] at hsame
  exact inf_eq_left.mp hsame

/-- A pointwise inequality on a Boolean-full Borel domain is preserved by
evaluation in the original cut order. -/
theorem sigmaBooleanBorelApply_le_of_leOn {n : ℕ} (f : Fin n → S)
    {D : Set (Fin n → ℝ)} (hD : MeasurableSet D)
    (hfull : (sigmaBooleanBorelEvaluation cSup hcSup f).value D hD = ⊤)
    (H G : (Fin n → ℝ) → ℝ) (hH : Measurable H) (hG : Measurable G)
    (hle : ∀ z ∈ D, H z ≤ G z) :
    sigmaBooleanBorelApply cSup hcSup f H hH ≤ sigmaBooleanBorelApply cSup hcSup f G hG :=
  stoneBorelApply_le_of_leOn cSup hcSup (sigmaBooleanAuxiliaryMeasureData cSup hcSup)
    f hD hfull H G hH hG hle

/-- Borel evaluation preserves order for functions defined on the
Boolean-full subspace itself. -/
theorem booleanStoneBorelSubspaceApply_le (m : BooleanSigmaMeasureData C cSup)
    {n : ℕ} (f : Fin n → S) {D : Set (Fin n → ℝ)} (hD : MeasurableSet D)
    (hfull : (booleanStoneBorelEvaluation cSup hcSup m f).value D hD = ⊤)
    (H G : D → ℝ) (hH : Measurable H) (hG : Measurable G) (hle : ∀ z, H z ≤ G z) :
    booleanStoneBorelSubspaceApply cSup hcSup m f D hD H hH ≤
      booleanStoneBorelSubspaceApply cSup hcSup m f D hD G hG := by
  apply stoneBorelApply_le_of_leOn cSup hcSup m f hD hfull
    (borelSubspaceExtend D H) (borelSubspaceExtend D G)
    (measurable_borelSubspaceExtend hD H hH) (measurable_borelSubspaceExtend hD G hG)
  intro z hz
  let hx : D := ⟨z, hz⟩
  change borelSubspaceExtend D H hx.1 ≤ borelSubspaceExtend D G hx.1
  simpa only [borelSubspaceExtend_coe] using hle hx

local notation "μ" => sigmaBooleanScalarMeasure cSup hcSup
local notation "e" => sigmaBooleanScalarEventOrderIso cSup hcSup
local notation "h₀" => booleanStoneEventOrderIso_bot cSup hcSup (sigmaBooleanAuxiliaryMeasureData cSup hcSup)
local notation "h₁" => booleanStoneEventOrderIso_top cSup hcSup (sigmaBooleanAuxiliaryMeasureData cSup hcSup)
local notation "R" => intrinsicScalarRepresentation μ e h₀ h₁
local notation "cut[" f "]" => intrinsicRealCut μ e h₀ h₁ f

/-- The strict upper cut of a sum is the join of the two-cut meets over the rationals. -/
theorem scalar_add_realCut (f g : S) (u : ℝ) :
    letI := sigmaBooleanScalarCommRing cSup hcSup
    IsLUB (range fun q : ℚ => cut[f] (q : ℝ) ⊓ cut[g] (u - (q : ℝ))) (cut[f + g] u) := by
  letI := sigmaBooleanScalarCommRing cSup hcSup
  let F := R f
  let G := R g
  let s (q : ℚ) := {x | (q : ℝ) < F x} ∩ {x | u - (q : ℝ) < G x}
  have hs (q : ℚ) : MeasurableSet (s q) :=
    (measurableSet_lt measurable_const F.measurable).inter
      (measurableSet_lt measurable_const G.measurable)
  have hUnion : {x | u < F x + G x} = ⋃ q, s q := by
    ext x
    simp only [s, mem_setOf_eq, mem_iUnion, mem_inter_iff]
    constructor
    · intro hx
      obtain ⟨q, hlo, hhi⟩ := exists_rat_btwn (show u - G x < F x by linarith)
      exact ⟨q, hhi, by linarith⟩
    · rintro ⟨q, hf, hg⟩
      linarith
  have hsum : e (cut[f + g] u) = MeasureAlgebra.ofSet μ (⋃ q, s q) (MeasurableSet.iUnion hs) := by
    simp only [intrinsicRealCut, (e).apply_symm_apply, sigmaBooleanScalar_add cSup hcSup]
    apply (MeasureAlgebra.ofSet_eq_iff μ _ _).mpr
    rw [← hUnion]
    filter_upwards [AEEqFun.coeFn_add F G] with x hx
    change (u < R (intrinsicScalarAdd μ e h₀ h₁ f g) x) = (u < F x + G x)
    rw [intrinsicScalarAdd_rep, hx, Pi.add_apply]
  have hmeet (q : ℚ) : e (cut[f] (q : ℝ) ⊓ cut[g] (u - (q : ℝ))) =
      MeasureAlgebra.ofSet μ (s q) (hs q) := by
    let β := representedSigmaBooleanEvaluation μ e h₀ h₁ cSup hcSup
      (id : BooleanStonePoint C → BooleanStonePoint C) measurable_id
    have h : (e).symm (MeasureAlgebra.ofSet μ (s q) (hs q)) =
        cut[f] (q : ℝ) ⊓ cut[g] (u - (q : ℝ)) :=
      β.map_inter hcSup _ _ (measurableSet_lt measurable_const F.measurable)
        (measurableSet_lt measurable_const G.measurable)
    exact (congrArg e h).symm.trans ((e).apply_symm_apply _)
  apply (e).isLUB_image'.mp
  rw [← range_comp, hsum]
  change IsLUB (range fun q : ℚ => e (cut[f] (q : ℝ) ⊓ cut[g] (u - (q : ℝ)))) _
  simp_rw [hmeet]
  exact MeasureAlgebra.isLUB_ofSet_iUnion μ s hs

/-- Positive scalar multiplication divides the threshold of the strict upper cut. -/
theorem scalar_pos_smul_realCut (f : S) (γ u : ℝ) (hγ : 0 < γ) :
    letI := sigmaBooleanScalarCommRing cSup hcSup
    letI := sigmaBooleanScalarRealAlgebra cSup hcSup
    cut[γ • f] u = cut[f] (u / γ) := by
  letI := sigmaBooleanScalarCommRing cSup hcSup
  letI := sigmaBooleanScalarRealAlgebra cSup hcSup
  rw [sigmaBooleanScalar_smul cSup hcSup]
  apply (e).injective
  simp only [intrinsicRealCut, (e).apply_symm_apply]
  apply (MeasureAlgebra.ofSet_eq_iff μ _ _).mpr
  filter_upwards [AEEqFun.coeFn_smul γ (R f)] with x hx
  change (u < R (intrinsicScalarSmul μ e h₀ h₁ γ f) x) = (u / γ < R f x)
  rw [intrinsicScalarSmul_rep, hx, Pi.smul_apply, smul_eq_mul, div_lt_iff₀ hγ, mul_comm γ]

/-- When the upper integer tails have meet bottom, joining the cuts constructs the scalar
supremum and gives its cut at every real level. -/
theorem exists_scalar_isLUB_of_integerTails (f : ℕ → S)
    (ht : IsGLB (range fun n : ℕ => cSup (fun i => (f i).cut (n + 1 : ℚ))) ⊥) :
    ∃ w : S, IsLUB (range f) w ∧ ∀ u : ℝ, cut[w] u = cSup (fun i => cut[f i] u) := by
  let s (u : ℝ) := cSup (fun i => cut[f i] u)
  have hs (u : ℝ) : IsLUB (range fun i => cut[f i] u) (s u) := hcSup _
  let wReal : IntrinsicRealScalar C ⊥ ⊤ := {
    cut := s
    antitone_cut := by
      intro u v huv
      apply (hs v).2
      rintro _ ⟨i, rfl⟩
      exact (((sigmaBooleanRealCutEquiv cSup hcSup) (f i)).antitone_cut huv).trans
        ((hs u).1 (mem_range_self i))
    rounded := by
      intro u
      constructor
      · rintro _ ⟨q, rfl⟩
        apply (hs (q.1 : ℝ)).2
        rintro _ ⟨i, rfl⟩
        exact ((intrinsicRealCut_rounded μ e h₀ h₁ (f i) u).1 (mem_range_self q)).trans
          ((hs u).1 (mem_range_self i))
      · intro b hb
        apply (hs u).2
        rintro _ ⟨i, rfl⟩
        apply (intrinsicRealCut_rounded μ e h₀ h₁ (f i) u).2
        rintro _ ⟨q, rfl⟩
        exact ((hs (q.1 : ℝ)).1 (mem_range_self i)).trans (hb (mem_range_self q))
    exhaustive := by
      refine ⟨fun _ _ => le_top, fun b hb => (f 0).exhaustive.2 ?_⟩
      rintro _ ⟨q, rfl⟩
      rw [← intrinsicRealCut_rat μ e h₀ h₁ (f 0) q]
      exact ((hs (q : ℝ)).1 (mem_range_self 0)).trans (hb (mem_range_self q))
    finite := by
      refine ⟨fun _ _ => bot_le, fun b hb => ht.2 ?_⟩
      rintro _ ⟨n, rfl⟩
      have h : b ≤ s (((n + 1 : ℚ) : ℝ)) := hb (mem_range_self (n + 1 : ℚ))
      simpa only [s, intrinsicRealCut_rat] using h }
  refine ⟨wReal.toRational, ⟨?_, ?_⟩, fun u => ?_⟩
  · rintro _ ⟨i, rfl⟩ q
    simpa only [intrinsicRealCut_rat] using (hs (q : ℝ)).1 (mem_range_self i)
  · intro b hb q
    change s (q : ℝ) ≤ b.cut q
    apply (hs (q : ℝ)).2
    rintro _ ⟨i, rfl⟩
    change cut[f i] (q : ℝ) ≤ b.cut q
    rw [intrinsicRealCut_rat]
    exact hb (mem_range_self i) q
  · exact congrArg (fun g : IntrinsicRealScalar C ⊥ ⊤ => g.cut u)
      ((sigmaBooleanRealCutEquiv cSup hcSup).apply_symm_apply wReal)

include hcSup in
/-- A sequence of original scalars has a supremum exactly when its upper integer tails
have meet bottom in the original Boolean algebra. -/
theorem exists_scalar_isLUB_iff_integerTails (f : ℕ → S) :
    (∃ w : S, IsLUB (range f) w) ↔
      IsGLB (range fun n : ℕ => cSup (fun i => (f i).cut (n + 1 : ℚ))) ⊥ := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨fun _ _ => bot_le, fun b hb => (scalar_integerEndpoints w).1.2 ?_⟩
    rintro _ ⟨n, rfl⟩
    refine (hb (mem_range_self n)).trans ((hcSup _).2 ?_)
    rintro _ ⟨i, rfl⟩
    exact hw.1 (mem_range_self i) (n + 1 : ℚ)
  · intro ht
    obtain ⟨w, hw, _⟩ := exists_scalar_isLUB_of_integerTails cSup hcSup f ht
    exact ⟨w, hw⟩

/-- Every scalar supremum has cuts given by the countable joins of the original cuts. -/
theorem scalar_isLUB_realCut (f : ℕ → S) {w : S} (hw : IsLUB (range f) w) (u : ℝ) :
    cut[w] u = cSup (fun i => cut[f i] u) := by
  have ht := (exists_scalar_isLUB_iff_integerTails cSup hcSup f).mp ⟨w, hw⟩
  obtain ⟨v, hv, hcut⟩ := exists_scalar_isLUB_of_integerTails cSup hcSup f ht
  rw [hw.unique hv, hcut]

end

end NakanoLattices
