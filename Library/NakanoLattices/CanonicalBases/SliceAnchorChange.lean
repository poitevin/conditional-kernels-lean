import NakanoLattices.CanonicalBases.ConditionalSlices
import NakanoLattices.CanonicalBases.QuantileRestriction
import NakanoLattices.ConditionalLaws.ChangeAnchorLaw
import NakanoLattices.Conditioning.ConditionalQuantileDivision

/-! Independence of the covering anchor in the conditional slice. -/

namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing GurarijBanachLattice Set
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

universe u

variable {C : Type u} [CompleteBooleanAlgebra C]
  {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}

local notation "X" => BooleanNakanoSpace μ p
local notation "joins" => fun f : ℕ → _ => ⨆ n, f n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "σ" => fun x : X => booleanScalarSupport joins joinLUB x.scalar
local notation "divS" => booleanScalarDiv joins joinLUB
local notation "mulS" => booleanScalarMul joins joinLUB
local notation "Scalar" D => IntrinsicRationalScalar D ⊥ ⊤
local notation "R[" d "]" => booleanScalarRestrict d
local notation "H[" S "," a "]" => supportRatioAlgebra S a
local notation "hH[" S "," a "]" => supportRatioAlgebra_countablyClosed S a
local notation "ν[" a "," h "]" => anchorWeightOn a h
local notation "hν[" a "," h "]" => anchorWeightOn_finite a h

local instance sliceAnchorChangeIdeal (d : C) : CompleteBooleanAlgebra (Iic d) :=
  principalIdealCompleteBooleanAlgebra d

private theorem restrict_mul (d : C) (f g : Scalar C) :
    R[d] (mulS f g) = mulS (R[d] f) (R[d] g) := by
  unfold booleanScalarMul
  rw [booleanScalarRestrict_jointBorelApply]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem eventProjection_eq_of_restrictedRatios (a x y : X) {d : C}
    (hx : σ x ≤ σ a) (hy : σ y ≤ σ a)
    (h : R[d] (divS x.scalar a.scalar) = R[d] (divS y.scalar a.scalar)) :
    eventProjection d x = eventProjection d y := by
  have hm (v : X) (hv : σ v ≤ σ a) :
      R[d] v.scalar = mulS (R[d] a.scalar) (R[d] (divS v.scalar a.scalar)) := by
    rw [← restrict_mul, mul_div_eq_projection, (eventProjection_eq_self_iff _ _).mpr hv]
  have hxy := (hm x hx).trans (h.symm ▸ (hm y hy).symm)
  have he (v : X) :
      intrinsicScalarZeroExtend d (R[d] v.scalar) = (eventProjection d v).scalar := by
    apply IntrinsicRationalScalar.ext
    intro q
    rw [intrinsicScalarZeroExtend_cut, scalar_eventProjection, booleanScalarOnEvent_cut]
    rfl
  apply ext
  rw [← he x, ← he y, hxy]

/-- On an original conditioning event in the anchor support, the ratio of
the slice is the quantile calculated with the restricted measure. -/
theorem conditionalSliceAtAnchor_restrict_ratio (S : Set X) (a u : X) (hu : σ u ≤ σ a)
    {d : C} (hde : d ≤ σ a) (hc : (⟨d, hde⟩ : Iic (σ a)) ∈ H[S,a])
    (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    R[d] (divS (conditionalSliceAtAnchor S a u hu t ht₀ ht₁).scalar a.scalar) =
      booleanConditionalLowerQuantile ν[a,hde] hν[a,hde] (restrictBooleanSubalgebra hde H[S,a])
        (restrictBooleanSubalgebra_countablyClosed hde H[S,a] hH[S,a])
        (R[d] (divS u.scalar a.scalar)) t ht₀ ht₁ := by
  rw [← nestedRelativeOrderIso_scalar hde
    (divS (conditionalSliceAtAnchor S a u hu t ht₀ ht₁).scalar a.scalar)]
  change intrinsicScalarOrderIsoOfBooleanIso (nestedRelativeOrderIso hde)
    (R[(⟨d, hde⟩ : Iic (σ a))] (supportRatio a (conditionalSliceAtAnchor S a u hu t ht₀ ht₁))) = _
  rw [conditionalSliceAtAnchor_ratio, anchorConditionalLowerQuantile_restrict a hde _ _ hc]
  rw [show supportRatio a u = R[σ a] (divS u.scalar a.scalar) from rfl,
    nestedRelativeOrderIso_scalar]

/-- On a conditioning event where the projected vector vanishes, the
restricted quantile is zero and the slice vanishes there too. -/
theorem conditionalSliceAtAnchor_disjoint (S : Set X) (a u : X) (hu : σ u ≤ σ a)
    {d : C} (hde : d ≤ σ a) (hc : (⟨d, hde⟩ : Iic (σ a)) ∈ H[S,a])
    (hd : Disjoint d (σ u)) (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    Disjoint d (σ (conditionalSliceAtAnchor S a u hu t ht₀ ht₁)) := by
  let v := conditionalSliceAtAnchor S a u hu t ht₀ ht₁
  have hv := conditionalSliceAtAnchor_support_le S a u hu t ht₀ ht₁
  have hz : Disjoint d (σ (0 : X)) :=
    disjoint_iff.mpr (eventProjection_eq_zero_iff.mp (eventProjection_zero d))
  have hz' : σ (0 : X) ≤ σ a := (eventProjection_eq_self_iff _ _).mp (eventProjection_zero (σ a))
  have hvr : R[d] (divS v.scalar a.scalar) = booleanScalarConst joins joinLUB 0 := by
    dsimp only [v]
    rw [conditionalSliceAtAnchor_restrict_ratio S a u hu hde hc,
      restrictedRatio_eq_zero_of_disjoint a u hd]
    apply booleanConditionalLowerQuantile_fix
    intro q
    rw [booleanScalarConst_cut]
    split <;> simp
  have h := eventProjection_eq_of_restrictedRatios a v 0 hv hz'
    (hvr.trans (restrictedRatio_eq_zero_of_disjoint a 0 hz).symm)
  rw [eventProjection_zero] at h
  exact disjoint_iff.mpr (eventProjection_eq_zero_iff.mp h)

theorem conditionalSliceAtAnchor_support_le_conditioningEvent (S : Set X) (a u : X)
    (hu : σ u ≤ σ a) {d : C} (hde : d ≤ σ a) (hc : (⟨d, hde⟩ : Iic (σ a)) ∈ H[S,a])
    (hud : σ u ≤ d) (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    σ (conditionalSliceAtAnchor S a u hu t ht₀ ht₁) ≤ d := by
  let c : Iic (σ a) := (⟨d, hde⟩ : Iic (σ a))ᶜ
  have hd : Disjoint c.1 (σ u) :=
    (disjoint_compl_left : Disjoint dᶜ d).mono inf_le_right hud
  have hdis := conditionalSliceAtAnchor_disjoint S a u hu c.2 ((H[S,a]).compl_mem hc) hd t ht₀ ht₁
  have hle := le_inf (conditionalSliceAtAnchor_support_le S a u hu t ht₀ ht₁) hdis.symm.le_compl_right
  change σ (conditionalSliceAtAnchor S a u hu t ht₀ ht₁) ≤ σ a ⊓ (σ a ⊓ dᶜ)ᶜ at hle
  simpa only [compl_inf, compl_compl, inf_sup_left, inf_compl_eq_bot, bot_sup_eq,
    inf_eq_right.mpr hde] using hle

private theorem anchorQuantile_changeMeasure (a b : X) {d : C} (ha : d ≤ σ a) (hb : d ≤ σ b)
    (H : BooleanSubalgebra (Iic d)) (hH : IsCountableSupClosed joins H)
    (hg : ∀ q, (anchorRatioDensity a b d).cut q ∈ H)
    (z : Scalar (Iic d)) (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    booleanConditionalLowerQuantile ν[b,hb] hν[b,hb] H hH z t ht₀ ht₁ =
      booleanConditionalLowerQuantile ν[a,ha] hν[a,ha] H hH z t ht₀ ht₁ := by
  have h := booleanConditionalLowerQuantile_withDensity ν[a,ha] hν[a,ha] H hH
    (anchorRatioDensity a b d) (anchorRatioDensity_cut_zero a b ha hb)
    (anchorRatioDensity_integrable a b ha hb) hg z t ht₀ ht₁
  simpa only [anchorWeightOn_eq_weighted a b ha hb] using h

private theorem quantile_congr_algebra {D : Type*} [CompleteBooleanAlgebra D]
    (m : BooleanSigmaMeasureData D (fun f : ℕ → D => ⨆ n, f n)) (hm : m.mass ⊤ ≠ ∞)
    {H J : BooleanSubalgebra D} (e : H = J)
    (hH : IsCountableSupClosed joins H) (hJ : IsCountableSupClosed joins J)
    (z : Scalar D) (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    booleanConditionalLowerQuantile m hm H hH z t ht₀ ht₁ =
      booleanConditionalLowerQuantile m hm J hJ z t ht₀ ht₁ := by
  subst J
  rfl

/-- Equal conditioning algebras give the same slice at a fixed anchor. -/
theorem conditionalSliceAtAnchor_eq_of_supportRatioAlgebra_eq (S T : Set X) (a v : X)
    (h : H[S,a] = H[T,a]) (hv : σ v ≤ σ a) (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    conditionalSliceAtAnchor S a v hv t ht₀ ht₁ = conditionalSliceAtAnchor T a v hv t ht₀ ht₁ := by
  apply ext
  rw [conditionalSliceAtAnchor_scalar, conditionalSliceAtAnchor_scalar]
  exact congrArg (fromSupportScalar a)
    (quantile_congr_algebra (conditionalScaleSupportMeasure a) (conditionalScaleSupportMeasure_finite a)
      h hH[S,a] hH[T,a] (supportRatio a v) t ht₀ ht₁)

private theorem anchorRatio_positive (a b : X) (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b) :
    (R[σ a ⊓ σ b] (divS b.scalar a.scalar)).cut 0 = ⊤ := by
  have h := supportRatio_cut_eq_support_posPart a b ha₀ 0
  rw [Rat.cast_zero, zero_smul, sub_zero, posPart_of_nonneg hb₀] at h
  apply Subtype.ext
  change (σ a ⊓ σ b) ⊓ (divS b.scalar a.scalar).cut 0 = σ a ⊓ σ b
  calc
    _ = (σ a ⊓ σ b) ⊓ ((supportRatio a b).cut 0).1 := by
      change _ = (σ a ⊓ σ b) ⊓ (σ a ⊓ (divS b.scalar a.scalar).cut 0)
      rw [← inf_assoc, inf_eq_left.mpr inf_le_left]
    _ = _ := by rw [h, inf_idem]

set_option maxHeartbeats 1200000 in
/-- Conditioning on the common support and changing its measurable density
preserve the slice on the original Boolean algebra. -/
theorem conditionalSliceAtAnchor_eq_of_overlap
    (S : Set X) (a b u : X) (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b)
    (hua : σ u ≤ σ a) (hub : σ u ≤ σ b)
    (hda : σ a ⊓ σ b ≤ σ a) (hdb : σ a ⊓ σ b ≤ σ b)
    (hdHa : (⟨σ a ⊓ σ b, hda⟩ : Iic (σ a)) ∈ H[S,a])
    (hdHb : (⟨σ a ⊓ σ b, hdb⟩ : Iic (σ b)) ∈ H[S,b])
    (htrace : restrictBooleanSubalgebra hdb H[S,b] = restrictBooleanSubalgebra hda H[S,a])
    (hh : ∀ q, (R[σ a ⊓ σ b] (divS b.scalar a.scalar)).cut q ∈ restrictBooleanSubalgebra hda H[S,a])
    (he : ∀ q, (R[σ a ⊓ σ b] p.scalar).cut q ∈ restrictBooleanSubalgebra hda H[S,a])
    (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    conditionalSliceAtAnchor S a u hua t ht₀ ht₁ = conditionalSliceAtAnchor S b u hub t ht₀ ht₁ := by
  let d := σ a ⊓ σ b
  let x := conditionalSliceAtAnchor S a u hua t ht₀ ht₁
  let y := conditionalSliceAtAnchor S b u hub t ht₀ ht₁
  let H₀ := restrictBooleanSubalgebra hda H[S,a]
  let hH₀ := restrictBooleanSubalgebra_countablyClosed hda H[S,a] hH[S,a]
  let h := R[d] (divS b.scalar a.scalar)
  let z := R[d] (divS u.scalar a.scalar)
  have hQa := conditionalSliceAtAnchor_restrict_ratio S a u hua hda hdHa t ht₀ ht₁
  have hQb := (conditionalSliceAtAnchor_restrict_ratio S b u hub hdb hdHb t ht₀ ht₁).trans
    (quantile_congr_algebra ν[b,hdb] hν[b,hdb] htrace _ hH₀
      (R[d] (divS u.scalar b.scalar)) t ht₀ ht₁)
  rw [restrictedRatio_changeAnchor a b hda u] at hQb
  have hmass := anchorQuantile_changeMeasure a b hda hdb H₀ hH₀
    (anchorRatioDensity_cut_mem a b hda H₀ hH₀ hh he) (divS z h) t ht₀ ht₁
  have hdivide := booleanConditionalLowerQuantile_div ν[a,hda] hν[a,hda] H₀ hH₀ z h hh
    (anchorRatio_positive a b ha₀ hb₀) t ht₀ ht₁
  have hyRatio : R[d] (divS y.scalar b.scalar) = divS (R[d] (divS x.scalar a.scalar)) h :=
    hQb.trans (hmass.trans (hdivide.trans (congrArg (fun w => divS w h) hQa.symm)))
  have hxRatio : R[d] (divS x.scalar b.scalar) = R[d] (divS y.scalar b.scalar) :=
    (restrictedRatio_changeAnchor a b hda x).trans hyRatio.symm
  have hxd : σ x ≤ d := conditionalSliceAtAnchor_support_le_conditioningEvent
    S a u hua hda hdHa (le_inf hua hub) t ht₀ ht₁
  have hyd : σ y ≤ d := conditionalSliceAtAnchor_support_le_conditioningEvent
    S b u hub hdb hdHb (le_inf hua hub) t ht₀ ht₁
  have hpj := eventProjection_eq_of_restrictedRatios b x y (hxd.trans hdb) (hyd.trans hdb) hxRatio
  rwa [(eventProjection_eq_self_iff _ _).mpr hxd, (eventProjection_eq_self_iff _ _).mpr hyd] at hpj

end
end NakanoLattices.BooleanNakanoSpace
