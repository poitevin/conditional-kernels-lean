import ConditionalKernelsNondividing.TermRealizers
import NakanoLattices.ConditionalLaws.RelativeConditionalExpectation
import NakanoLattices.ParameterBands.PositiveGeneratorIsometry
import NakanoLattices.ParameterBands.RatioConvergence
import NakanoLattices.ParameterBands.RestrictedSummand
import NakanoLattices.Stability.BooleanMinStability
import NakanoLattices.Stability.FiniteBandDecomposition

/-! Term evaluation and the modular on an anchored Boolean support (Theorem 8.4). -/

namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing ContinuousLogic MeasureTheory Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

variable {C : Type*} [CompleteBooleanAlgebra C]
  {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}

local notation "joins" => fun f : ℕ → C => ⨆ n, f n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤
local notation "Θ" => cutModular (m := μ) (p := p)
local instance termRatioIdeal (e : C) : CompleteBooleanAlgebra (Iic e) :=
  principalIdealCompleteBooleanAlgebra e

variable {Lang : LanguageParameters} (hp : (2 : ℝ≥0∞) ^ p.upper ≤ Lang.k₀)
  {n : ℕ} {Γ : Context (nakanoSignature Lang) n}

local notation "P" => (originalBallStructure (m := μ) Lang hp).toPrestructure

set_option maxHeartbeats 900000 in
/-- The real term function computes the scalar of the original lattice
term in any joint Boolean evaluation of its arguments. -/
theorem scalar_termRealize_coordinate {Y : Type*} [MeasurableSpace Y]
    (β : SigmaBooleanEvaluation Y C joins) (v : (P).Assignment Γ)
    (f : Y → Fin n → ℝ) (hf : Measurable f)
    (hv : ∀ i, (coordinateScalar β joinLUB (fun y => f y i)
      ((measurable_pi_apply i).comp hf)).toRational = (v i).1.scalar)
    {r : BallRadius} (t : Term (nakanoSignature Lang) Γ r) :
    (t.realize P v).1.scalar =
      (coordinateScalar β joinLUB (fun y => termRealizer t (f y))
        ((continuous_termRealizer t).measurable.comp hf)).toRational := by
  refine Term.rec (motive := fun _ t => (t.realize P v).1.scalar =
    (coordinateScalar β joinLUB (fun y => termRealizer t (f y))
      ((continuous_termRealizer t).measurable.comp hf)).toRational) ?_ ?_ t
  · intro _ x
    cases x with
    | ofIndex i => exact (hv i).symm
  · intro k Δ r symbol args ih
    change BanachLatticeFunction Δ r at symbol
    cases symbol with
    | zero =>
      change (0 : BooleanNakanoSpace μ p).scalar = _
      rw [scalar_zero]
      exact booleanScalarConst_coordinate joins joinLUB β 0
    | inclusion => exact ih 0
    | smul c =>
      change ((c : ℝ) • ((args 0).realize P v).1).scalar = _
      rw [scalar_smul, ih 0, booleanScalarSmul_coordinate]
      rfl
    | add =>
      change (((args 0).realize P v).1 + ((args 1).realize P v).1).scalar = _
      rw [scalar_add, ih 0, ih 1, booleanScalarAdd_coordinate]
      rfl
    | inf =>
      change (((args 0).realize P v).1 ⊓ ((args 1).realize P v).1).scalar = _
      rw [scalar_inf, ih 0, ih 1, booleanScalarInf_coordinate]
      rfl
    | sup =>
      let g (i : Fin 2) (y : Y) := termRealizer (args i) (f y)
      have hg (i : Fin 2) : Measurable (g i) := (continuous_termRealizer (args i)).measurable.comp hf
      change (((args 0).realize P v).1 ⊔ ((args 1).realize P v).1).scalar = _
      apply IntrinsicRationalScalar.ext
      intro q
      rw [scalar_sup_cut, ih 0, ih 1]
      change β.value (g 0 ⁻¹' Ioi (q : ℝ)) (hg 0 measurableSet_Ioi) ⊔
          β.value (g 1 ⁻¹' Ioi (q : ℝ)) (hg 1 measurableSet_Ioi) =
        β.value ((fun y => max (g 0 y) (g 1 y)) ⁻¹' Ioi (q : ℝ))
          (((hg 0).max (hg 1)) measurableSet_Ioi)
      rw [← β.map_union joinLUB _ _ (hg 0 measurableSet_Ioi) (hg 1 measurableSet_Ioi)]
      congr 1
      ext y
      change ((q : ℝ) < g 0 y ∨ (q : ℝ) < g 1 y) ↔ (q : ℝ) < max (g 0 y) (g 1 y)
      exact lt_max_iff.symm
    | abs =>
      change |((args 0).realize P v).1|.scalar = _
      rw [scalar_abs, ih 0, booleanScalarAbs_coordinate]
      rfl

variable (a : BooleanNakanoSpace μ p) (ha : 0 ≤ a)

local notation "e" => booleanScalarSupport joins joinLUB a.scalar
local notation "relJoins" => fun f : ℕ → Iic e => ⨆ n, f n
local notation "ν" => conditionalScaleSupportMeasure a

include ha in
set_option maxHeartbeats 1000000 in
/-- Positive homogeneity gives the term's ratio by evaluating the real
term on the argument ratios, on the original support of the anchor. -/
theorem supportRatio_termRealize (v : (P).Assignment Γ) {r : BallRadius}
    (t : Term (nakanoSignature Lang) Γ r) :
    supportRatio a (t.realize P v).1 = intrinsicJointBorelApply relJoins joinLUB
      (fun i => supportRatio a (v i).1) (termRealizer t) (continuous_termRealizer t).measurable := by
  let w : Fin (n + 1) → Scalar := Fin.cons a.scalar (fun i => (v i).1.scalar)
  let β := intrinsicJointBorel joins joinLUB w
  let γ := supportEvaluation a β
  let F : (Fin (n + 1) → ℝ) → ℝ := Function.eval 0
  let V (z : Fin (n + 1) → ℝ) (i : Fin n) := z i.succ
  let W (z : Fin (n + 1) → ℝ) (i : Fin n) := V z i / F z
  let T (z : Fin (n + 1) → ℝ) := termRealizer t (V z)
  have hF : Measurable F := measurable_pi_apply 0
  have hV : Measurable V := measurable_pi_iff.mpr fun i => measurable_pi_apply i.succ
  have hW (i : Fin n) : Measurable (fun z => W z i) := (measurable_pi_apply i.succ).div hF
  have hT : Measurable T := (continuous_termRealizer t).measurable.comp hV
  have eF : (coordinateScalar β joinLUB F hF).toRational = a.scalar := by
    simpa only [w, Fin.cons_zero] using jointCoordinate_eq w 0
  have eV (i : Fin n) : (coordinateScalar β joinLUB (fun z => V z i)
      ((measurable_pi_apply i).comp hV)).toRational = (v i).1.scalar := by
    simpa only [w, Fin.cons_succ] using jointCoordinate_eq w i.succ
  have eT : (coordinateScalar β joinLUB T hT).toRational = (t.realize P v).1.scalar :=
    (scalar_termRealize_coordinate hp β v V hV eV t).symm
  have eW (i : Fin n) : (coordinateScalar γ joinLUB (fun z => W z i) (hW i)).toRational =
      supportRatio a (v i).1 :=
    (supportRatio_coordinate a β F (fun z => V z i) hF _ _ eF (eV i)).symm
  let A₀ : Set (Fin (n + 1) → ℝ) := {z | F z ≠ 0}
  have hA₀ : MeasurableSet A₀ := hF (measurableSet_singleton 0).compl
  have hfull : γ.value A₀ hA₀ = ⊤ := by
    apply Subtype.ext
    change e ⊓ β.value A₀ hA₀ = e
    have he := booleanScalarSupport_coordinate joins joinLUB β F hF
    change booleanScalarSupport joins joinLUB (coordinateScalar β joinLUB F hF).toRational =
      β.value A₀ hA₀ at he
    rw [eF] at he
    rw [← he, inf_idem]
  have hnonneg : (fun _ => (0 : ℝ)) ≤ᵐ[coordinateEventDistribution γ ν ⊤] F := by
    apply coordinateEventDistribution_ae_le γ ν ⊤ measurable_const hF
    have ez := supportEvaluation_scalar a β F hF
    rw [eF] at ez
    change booleanScalarRestrict e a.scalar = (coordinateScalar γ joinLUB F hF).toRational at ez
    have hzero : (coordinateScalar γ joinLUB (fun _ => (0 : ℝ)) measurable_const).toRational =
        booleanScalarConst relJoins joinLUB 0 := (booleanScalarConst_coordinate relJoins joinLUB γ 0).symm
    rw [hzero, ← ez, ← booleanScalarRestrict_const]
    exact booleanScalarRestrict_monotone e (by simpa only [← scalar_zero] using scalar_le_iff.mpr ha)
  have hpoint : (fun z => T z / F z) =ᵐ[coordinateEventDistribution γ ν ⊤]
      fun z => termRealizer t (W z) := by
    filter_upwards [ae_mem_coordinateEventDistribution γ ν hA₀ hfull.ge, hnonneg] with z hz hpos
    have hVz : F z • W z = V z := by
      funext i
      change F z * (V z i / F z) = V z i
      exact mul_div_cancel₀ _ hz
    change termRealizer t (V z) / F z = termRealizer t (W z)
    rw [← hVz, termRealizer_smul t (W z) hpos, mul_div_cancel_left₀ _ hz]
  rw [supportRatio_coordinate a β F T hF hT _ eF eT]
  have htest := intrinsicJointBorelApply_of_coordinate relJoins joinLUB γ
    (fun i z => W z i) hW (termRealizer t) (continuous_termRealizer t).measurable
  rw [show (fun i => (coordinateScalar γ joinLUB (fun z => W z i) (hW i)).toRational) = _ from funext eW] at htest
  rw [htest]
  exact le_antisymm (coordinateScalar_le_of_ae ν γ _ _ hpoint.le)
    (coordinateScalar_le_of_ae ν γ _ _ hpoint.symm.le)

include ha in
/-- The modular splits into the weighted ratio test on the anchor support
and the term with all its arguments projected to the complementary event. -/
theorem term_modular_split_supportRatio (v : (P).Assignment Γ) {r : BallRadius}
    (t : Term (nakanoSignature Lang) Γ r) :
    Θ (t.realize P v).1 =
      booleanNakanoModular relJoins joinLUB ν
        (intrinsicJointBorelApply relJoins joinLUB (fun i => supportRatio a (v i).1)
          (termRealizer t) (continuous_termRealizer t).measurable)
        (conditionalScaleSupportExponent a) +
      Θ (t.realize P (fun i => projectBall (e)ᶜ (v i))).1 := by
  let x := (t.realize P v).1
  let y := eventProjection e x
  have hy : booleanScalarSupport joins joinLUB y.scalar ≤ e :=
    (support_eventProjection e x).trans_le inf_le_left
  have hr : supportRatio a y = supportRatio a x :=
    supportRatio_eq_of_scalar_eq_fromSupportScalar a y (supportRatio a x) (fromSupportScalar_supportRatio a x).symm
  have hmod := (supportRatio_spec a y hy).2
  rw [hr, supportRatio_termRealize hp a ha v t] at hmod
  rw [cutModular_split_eventCompl e, eventProjection_realize hp t (e)ᶜ v]
  exact congrArg (fun u => u + Θ (t.realize P (fun i => projectBall (e)ᶜ (v i))).1) hmod.symm

end
end NakanoLattices.BooleanNakanoSpace
