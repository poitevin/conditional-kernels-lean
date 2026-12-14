import NakanoLattices.Conditioning.ConditionalQuantileMoments
import NakanoLattices.Conditioning.ConditionalQuantileSupports
import NakanoLattices.Conditioning.ConditionalScaleSupport
import NakanoLattices.MeasureAlgebras.BooleanZeroExtension
import NakanoLattices.Stability.WeightedCoordinates

/-! Quantiles of ratios on the original weighted support and their return to the band. -/

namespace NakanoLattices

open MeasureTheory Set
open scoped ENNReal

noncomputable section
set_option autoImplicit false

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joinSeq" => fun a : ℕ → _ => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤
local notation "unary" => booleanScalarEvaluation joinSeq joinLUB
local notation "suppS" => booleanScalarSupport joinSeq joinLUB
local notation "mulS" => booleanScalarMul joinSeq joinLUB
local notation "divS" => booleanScalarDiv joinSeq joinLUB
local notation "Θ" => booleanNakanoModular joinSeq joinLUB

variable {μ : BooleanSigmaMeasureData C (fun a : ℕ → C => ⨆ n, a n)}
  {p : BooleanNakanoExponent (fun a : ℕ → C => ⨆ n, a n) (fun _ => isLUB_iSup)}

section Moment

/-- On a Nakano exponent the moment in Lemma 6.9 is exactly the modular.
The lower bound on the exponent removes the maximum in the power gate. -/
theorem booleanScalarAbsPower_mass_top (μ : BooleanSigmaMeasureData C joinSeq)
    (f : Scalar) (p : BooleanNakanoExponent (fun a : ℕ → C => ⨆ n, a n) (fun _ => isLUB_iSup)) :
    booleanWeightedEventMass joinSeq joinLUB μ (booleanScalarAbsPower f p.scalar) ⊤ =
      Θ μ f p.scalar := by
  let u : Fin 2 → Scalar := ![f, p.scalar]
  let β := intrinsicJointBorel joinSeq joinLUB u
  let F : (Fin 2 → ℝ) → ℝ := Function.eval 0
  let P : (Fin 2 → ℝ) → ℝ := Function.eval 1
  have hF : Measurable F := measurable_pi_apply 0
  have hP : Measurable P := measurable_pi_apply 1
  have ef : (coordinateScalar β joinLUB F hF).toRational = f := jointCoordinate_eq u 0
  have ep : (coordinateScalar β joinLUB P hP).toRational = p.scalar := jointCoordinate_eq u 1
  have hfull : β.value (P ⁻¹' Icc p.lower p.upper) (hP measurableSet_Icc) = ⊤ := by
    change (β.comap P hP).value (Icc p.lower p.upper) measurableSet_Icc = ⊤
    rw [← booleanScalarEvaluation_coordinate β P hP, ep]
    exact p.full
  have hae := ae_mem_coordinateEventDistribution β μ (a := ⊤) (hP measurableSet_Icc) hfull.ge
  rw [← ef, ← ep, booleanScalarAbsPower_coordinate, booleanWeightedEventMass,
    booleanPositiveIntegral_on_coordinate, booleanNakanoModular_coordinate]
  unfold coordinateEventDistribution at hae ⊢
  rw [sigmaCoordinateEventDistribution_top] at hae ⊢
  apply lintegral_congr_ae
  filter_upwards [hae] with z hz
  rw [max_eq_right (p.one_le_lower.trans hz.1)]

theorem booleanConditionalLowerQuantile_modular (hμ : μ.mass ⊤ ≠ ∞) (H : BooleanSubalgebra C)
    (hH : IsCountableSupClosed (fun a : ℕ → C => ⨆ n, a n) H)
    (hp : ∀ r, p.scalar.cut r ∈ H) (Z : Scalar) (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    Θ μ (booleanConditionalLowerQuantile μ hμ H hH Z t ht₀ ht₁) p.scalar ≤
      ENNReal.ofReal ((min t (1 - t))⁻¹) * Θ μ Z p.scalar := by
  have hpos : p.scalar.cut 0 = ⊤ := by
    rw [← booleanScalarEvaluation_cut joinSeq joinLUB, Rat.cast_zero]
    exact top_unique (p.full.ge.trans (coordinateValue_mono joinSeq joinLUB (unary p.scalar)
      measurableSet_Icc measurableSet_Ioi fun _ hz => zero_lt_one.trans_le (p.one_le_lower.trans hz.1)))
  have h := booleanConditionalLowerQuantile_moment μ hμ H hH Z p.scalar hp hpos t ht₀ ht₁ ⊤ H.top_mem
  rwa [booleanScalarAbsPower_mass_top, booleanScalarAbsPower_mass_top] at h

end Moment

namespace BooleanNakanoSpace

local instance relativeBandComplete (d : C) : CompleteBooleanAlgebra (Iic d) :=
  principalIdealCompleteBooleanAlgebra d

/-- Multiplication by an anchor kills exactly the part outside its support. -/
theorem support_mul_restrict (a v : Scalar) :
    suppS (mulS a v) = (suppS (booleanScalarRestrict (suppS a) v)).val := by
  let u : Fin 2 → Scalar := ![a, v]
  let β := intrinsicJointBorel joinSeq joinLUB u
  let A : (Fin 2 → ℝ) → ℝ := Function.eval 0
  let V : (Fin 2 → ℝ) → ℝ := Function.eval 1
  have hA : Measurable A := measurable_pi_apply 0
  have hV : Measurable V := measurable_pi_apply 1
  have ea : (coordinateScalar β joinLUB A hA).toRational = a := jointCoordinate_eq u 0
  have ev : (coordinateScalar β joinLUB V hV).toRational = v := jointCoordinate_eq u 1
  have h := booleanScalarEvaluation_restrict_value joinSeq joinLUB (suppS a) v joinSeq joinLUB
    (measurableSet_singleton (0 : ℝ)).compl
  refine Eq.trans ?_ h.symm
  change suppS (mulS a v) = suppS a ⊓ suppS v
  rw [← ea, ← ev, booleanScalarMul_coordinate, booleanScalarSupport_coordinate,
    booleanScalarSupport_coordinate, booleanScalarSupport_coordinate, ← β.map_inter joinLUB]
  congr 1
  ext z
  simp

variable (a : BooleanNakanoSpace μ p)
local notation "e" => suppS a.scalar
local notation "ν" => conditionalScaleSupportMeasure a
local notation "hν" => conditionalScaleSupportMeasure_finite a
local notation "Pₐ" => conditionalScaleSupportExponent a
local notation "Rel" => IntrinsicRationalScalar (Iic e) ⊥ ⊤

/-- The inherited exponent on the relative algebra, with its original bounds. -/
def supportNakanoExponent : BooleanNakanoExponent (fun b : ℕ → Iic e => ⨆ n, b n) joinLUB where
  scalar := Pₐ
  lower := p.lower
  upper := p.upper
  one_le_lower := p.one_le_lower
  lower_le_upper := p.lower_le_upper
  full := conditionalScaleSupportExponent_full a

/-- Use the complete relative algebra's countable joins for the same restricted evaluation. -/
def supportEvaluation {X : Type*} [MeasurableSpace X]
    (β : SigmaBooleanEvaluation X C joinSeq) : SigmaBooleanEvaluation X (Iic e) joinSeq where
  value := (booleanEvaluationRestrict joinSeq joinLUB e β).value
  map_empty := (booleanEvaluationRestrict joinSeq joinLUB e β).map_empty
  map_compl := (booleanEvaluationRestrict joinSeq joinLUB e β).map_compl
  map_iUnion D hD := ((booleanEvaluationRestrict joinSeq joinLUB e β).map_iUnion D hD).trans
    ((principalIdealCountableSup_isLUB joinSeq joinLUB e _).unique isLUB_iSup)

theorem supportEvaluation_scalar {X : Type*} [MeasurableSpace X]
    (β : SigmaBooleanEvaluation X C joinSeq) (f : X → ℝ) (hf : Measurable f) :
    booleanScalarRestrict e (coordinateScalar β joinLUB f hf).toRational =
      (coordinateScalar (supportEvaluation a β) joinLUB f hf).toRational := by
  apply IntrinsicRationalScalar.ext
  intro q
  rfl

/-- Changing density on the support absorbs the factor |a|^p in the modular.
This identity holds also for scalars of infinite modular. -/
theorem modular_mul_restrict (v : Scalar) :
    Θ μ (mulS a.scalar v) p.scalar = Θ ν (booleanScalarRestrict e v) Pₐ := by
  let u : Fin 3 → Scalar := ![a.scalar, v, p.scalar]
  let β := intrinsicJointBorel joinSeq joinLUB u
  let A : (Fin 3 → ℝ) → ℝ := Function.eval 0
  let V : (Fin 3 → ℝ) → ℝ := Function.eval 1
  let P : (Fin 3 → ℝ) → ℝ := Function.eval 2
  have hA : Measurable A := measurable_pi_apply 0
  have hV : Measurable V := measurable_pi_apply 1
  have hP : Measurable P := measurable_pi_apply 2
  have ea : (coordinateScalar β joinLUB A hA).toRational = a.scalar := jointCoordinate_eq u 0
  have ev : (coordinateScalar β joinLUB V hV).toRational = v := jointCoordinate_eq u 1
  have ep : (coordinateScalar β joinLUB P hP).toRational = p.scalar := jointCoordinate_eq u 2
  let W (z : Fin 3 → ℝ) := |A z| ^ max 1 (P z)
  have hW : Measurable W := hA.abs.pow (measurable_const.max hP)
  have hW₀ (z) : 0 ≤ W z := Real.rpow_nonneg (abs_nonneg _) _
  have hw : (coordinateScalar β joinLUB W hW).toRational =
      booleanNakanoPower joinSeq joinLUB a.scalar p.scalar := by
    rw [← ea, ← ep, booleanNakanoPower_coordinate]
  have hlaw : coordinateDistribution (supportEvaluation a β) joinLUB ν =
      (coordinateDistribution β joinLUB μ).withDensity (fun z => ENNReal.ofReal (W z)) := by
    refine Eq.trans ?_ (coordinateDistribution_weightOn_coordinate joinSeq joinLUB μ β a rfl
      W hW hW₀ hw)
    ext D hD
    rw [coordinateDistribution_apply _ _ _ hD, coordinateDistribution_apply _ _ _ hD]
    rfl
  have er := supportEvaluation_scalar a β V hV
  rw [ev] at er
  have erp := supportEvaluation_scalar a β P hP
  rw [ep] at erp
  change Θ μ (mulS a.scalar v) p.scalar = Θ ν (booleanScalarRestrict e v) (booleanScalarRestrict e p.scalar)
  rw [er, erp, booleanNakanoModular_coordinate, hlaw, ← ea, ← ev, ← ep,
    booleanScalarMul_coordinate, booleanNakanoModular_coordinate,
    lintegral_withDensity_eq_lintegral_mul _ hW.ennreal_ofReal
      (hV.abs.pow (measurable_const.max hP)).ennreal_ofReal]
  apply lintegral_congr
  intro z
  rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), ENNReal.ofReal_mul (hW₀ z)]
  rfl

/-- The ratio is taken only on the support of the anchor. -/
def supportRatio (u : BooleanNakanoSpace μ p) : Rel :=
  booleanScalarRestrict e (divS u.scalar a.scalar)

/-- Before restriction, multiplication reverses division exactly on the band. -/
theorem mul_div_eq_projection (u : BooleanNakanoSpace μ p) :
    mulS a.scalar (divS u.scalar a.scalar) = (eventProjection e u).scalar := by
  let z : Fin 2 → Scalar := ![a.scalar, u.scalar]
  let β := intrinsicJointBorel joinSeq joinLUB z
  let A : (Fin 2 → ℝ) → ℝ := Function.eval 0
  let U : (Fin 2 → ℝ) → ℝ := Function.eval 1
  have hA : Measurable A := measurable_pi_apply 0
  have hU : Measurable U := measurable_pi_apply 1
  have ea : (coordinateScalar β joinLUB A hA).toRational = a.scalar := jointCoordinate_eq z 0
  have eu : (coordinateScalar β joinLUB U hU).toRational = u.scalar := jointCoordinate_eq z 1
  rw [scalar_eventProjection, ← ea, ← eu, booleanScalarDiv_coordinate, booleanScalarMul_coordinate,
    booleanScalarSupport_coordinate, booleanScalarOnEvent_coordinate]
  have he : (fun x => A x * (U x / A x)) = {x | A x ≠ 0}.indicator U := by
    funext x
    by_cases hx : A x = 0
    · simp [hx]
    · simp [hx, mul_div_cancel₀ _ hx]
  congr 1

theorem supportRatio_spec (u : BooleanNakanoSpace μ p) (hu : suppS u.scalar ≤ e) :
    (suppS (supportRatio a u)).val = suppS u.scalar ∧
    Θ ν (supportRatio a u) Pₐ = Θ μ u.scalar p.scalar := by
  unfold supportRatio
  rw [← support_mul_restrict, ← modular_mul_restrict, mul_div_eq_projection,
    (eventProjection_eq_self_iff e u).mpr hu]
  exact ⟨rfl, rfl⟩

/-- Multiply the zero extension of a relative scalar by the original anchor. -/
def fromSupportScalar (f : Rel) : Scalar :=
  mulS a.scalar (intrinsicScalarZeroExtend e f)

theorem fromSupportScalar_spec (f : Rel) :
    suppS (fromSupportScalar a f) = (suppS f).val ∧
    Θ μ (fromSupportScalar a f) p.scalar = Θ ν f Pₐ := by
  unfold fromSupportScalar
  rw [support_mul_restrict, modular_mul_restrict, booleanScalarRestrict_zeroExtend]
  exact ⟨rfl, rfl⟩

variable (H : BooleanSubalgebra (Iic (booleanScalarSupport
    (fun b : ℕ → C => ⨆ n, b n) (fun _ => isLUB_iSup) a.scalar)))
  (hH : IsCountableSupClosed (fun b => ⨆ n : ℕ, b n) H)
  (hp : ∀ r, (conditionalScaleSupportExponent a).cut r ∈ H)

local notation "Q" => booleanConditionalLowerQuantile ν hν H hH
local notation "Levels" => {t : ℚ // 0 < (t : ℝ) ∧ (t : ℝ) < 1}

include hp in
/-- The exact bound on the weighted support, for every real interior level. -/
theorem supportRatio_quantile_bound (u : BooleanNakanoSpace μ p) (hu : suppS u.scalar ≤ e)
    (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    Θ ν (Q (supportRatio a u) t ht₀ ht₁) Pₐ ≤
      ENNReal.ofReal ((min t (1 - t))⁻¹) * cutModular u := by
  have h := booleanConditionalLowerQuantile_modular (p := supportNakanoExponent a)
    hν H hH hp (supportRatio a u) t ht₀ ht₁
  change Θ ν (Q (supportRatio a u) t ht₀ ht₁) Pₐ ≤
    ENNReal.ofReal ((min t (1 - t))⁻¹) * Θ ν (supportRatio a u) Pₐ at h
  rw [(supportRatio_spec a u hu).2] at h
  exact h

/-- The conditional quantile, as a vector for the weighted measure. -/
def supportQuantileVector (u : BooleanNakanoSpace μ p) (hu : suppS u.scalar ≤ e)
    (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) : BooleanNakanoSpace ν (supportNakanoExponent a) :=
  ⟨Q (supportRatio a u) t ht₀ ht₁, (supportRatio_quantile_bound a H hH hp u hu t ht₀ ht₁).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top u.finite_modular)⟩

/-- The corresponding vector in the original band, zero off the support of a. -/
def rescaledQuantile (u : BooleanNakanoSpace μ p) (hu : suppS u.scalar ≤ e)
    (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) : BooleanNakanoSpace μ p :=
  let y := supportQuantileVector a H hH hp u hu t ht₀ ht₁
  ⟨fromSupportScalar a y.scalar, (fromSupportScalar_spec a y.scalar).2.trans_lt y.finite_modular⟩

theorem rescaledQuantile_spec (u : BooleanNakanoSpace μ p) (hu : suppS u.scalar ≤ e)
    (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    let y := Q (supportRatio a u) t ht₀ ht₁
    let v := rescaledQuantile a H hH hp u hu t ht₀ ht₁
    v.scalar = mulS a.scalar (intrinsicScalarZeroExtend e y) ∧
    suppS v.scalar = (suppS y).val ∧ suppS v.scalar ≤ e ∧
    cutModular v = Θ ν y Pₐ ∧
    cutModular v ≤ ENNReal.ofReal ((min t (1 - t))⁻¹) * cutModular u := by
  have h := fromSupportScalar_spec a (Q (supportRatio a u) t ht₀ ht₁)
  exact ⟨rfl, h.1, h.1.trans_le (suppS (Q (supportRatio a u) t ht₀ ht₁)).property, h.2,
    h.2.trans_le (supportRatio_quantile_bound a H hH hp u hu t ht₀ ht₁)⟩

/-- Compute the join in the ambient algebra. It is the least original event
from H containing the supports of all the input vectors. -/
theorem rescaledQuantile_support_isLeast {ι : Type*} [Countable ι]
    (u : ι → BooleanNakanoSpace μ p) (hu : ∀ i, suppS (u i).scalar ≤ e) :
    IsLeast {d : C | (∃ b ∈ H, b.val = d) ∧ ∀ i, suppS (u i).scalar ≤ d}
      (⨆ i, ⨆ t : Levels, suppS (rescaledQuantile a H hH hp (u i) (hu i) t.1 t.2.1 t.2.2).scalar) := by
  let Z (i : ι) := supportRatio a (u i)
  let S := ⨆ i, ⨆ t : Levels, suppS (Q (Z i) t.1 t.2.1 t.2.2)
  have hleast : IsLeast {d | d ∈ H ∧ (⨆ i, suppS (Z i)) ≤ d} S :=
    (booleanConditionalLowerQuantile_tuple_support ν hν H hH Z).2
  have heq : (⨆ i, ⨆ t : Levels,
      suppS (rescaledQuantile a H hH hp (u i) (hu i) t.1 t.2.1 t.2.2).scalar) = S.val := by
    have h (i : ι) (t : Levels) :
        suppS (rescaledQuantile a H hH hp (u i) (hu i) t.1 t.2.1 t.2.2).scalar =
          (suppS (Q (Z i) t.1 t.2.1 t.2.2)).val :=
      (rescaledQuantile_spec a H hH hp (u i) (hu i) t.1 t.2.1 t.2.2).2.1
    simp only [h, S, Set.Iic.coe_iSup]
  rw [heq]
  constructor
  · refine ⟨⟨S, hleast.1.1, rfl⟩, fun i => ?_⟩
    rw [← (supportRatio_spec a (u i) (hu i)).1]
    exact (le_iSup (fun j => suppS (Z j)) i).trans hleast.1.2
  · rintro _ ⟨⟨d, hd, rfl⟩, hu'⟩
    apply hleast.2
    refine ⟨hd, iSup_le fun i => ?_⟩
    exact (supportRatio_spec a (u i) (hu i)).1.trans_le (hu' i)

end BooleanNakanoSpace
end
end NakanoLattices
