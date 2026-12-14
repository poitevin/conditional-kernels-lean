import NakanoLattices.Conditioning.ConditionalDistributionAtoms

/-! Conditional powers of an exponent on the original Boolean algebra. -/

namespace NakanoLattices

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joinSeq" => fun a : ℕ → C => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤
local notation "unary" => booleanScalarEvaluation joinSeq joinLUB

/-- A unary evaluation of a scalar already given in Borel coordinates is
the pullback of those coordinates along its test function. -/
theorem booleanScalarEvaluation_coordinate {X : Type*} [MeasurableSpace X]
    (β : SigmaBooleanEvaluation X C joinSeq) (f : X → ℝ) (hf : Measurable f) :
    unary (coordinateScalar β joinLUB f hf).toRational = β.comap f hf := by
  apply SigmaBooleanEvaluation.eq_of_values joinSeq
  funext D hD
  apply SigmaBooleanEvaluation.value_eq_of_ratUpperCuts
  intro q
  rw [booleanScalarEvaluation_cut]
  rfl

/-- Evaluate the function (q\mapsto t^q) on the original exponent cuts. -/
def booleanScalarConstRpow (P : Scalar) (t : ℝ) (ht : 0 < t) : Scalar :=
  (coordinateScalar (unary P) joinLUB (fun q => t ^ q)
    (Real.continuous_const_rpow ht.ne').measurable).toRational

theorem booleanScalarConstRpow_coordinate {X : Type*} [MeasurableSpace X]
    (β : SigmaBooleanEvaluation X C joinSeq) (f : X → ℝ) (hf : Measurable f)
    (t : ℝ) (ht : 0 < t) :
    booleanScalarConstRpow (coordinateScalar β joinLUB f hf).toRational t ht =
      (coordinateScalar β joinLUB (fun x => t ^ f x)
        ((Real.continuous_const_rpow ht.ne').measurable.comp hf)).toRational := by
  unfold booleanScalarConstRpow
  rw [booleanScalarEvaluation_coordinate β f hf]
  rfl

variable (P : IntrinsicRationalScalar C ⊥ ⊤) {K : Set ℝ}

local notation "expOn[" hK "," hfull "]" => coordinateOnFullSubtype joinLUB (unary P) hK hfull

/-- Restrict the exponent's Borel value law to its compact Boolean-full
range and test it on the original event. -/
def compactExponentEventDistribution
    (μ : BooleanSigmaMeasureData C joinSeq) (hK : MeasurableSet K)
    (hfull : (unary P).value K hK = ⊤) (a : C) : Measure K :=
  coordinateEventDistribution expOn[hK, hfull] μ a

theorem isFiniteMeasure_compactExponentEventDistribution
    (μ : BooleanSigmaMeasureData C joinSeq) (hμ : μ.mass ⊤ ≠ ∞) (hK : MeasurableSet K)
    (hfull : (unary P).value K hK = ⊤) (a : C) :
    IsFiniteMeasure (compactExponentEventDistribution P μ hK hfull a) :=
  isFiniteMeasure_coordinateEventDistribution expOn[hK, hfull] μ hμ a

theorem booleanScalarConstRpow_on_fullSubtype (hK : MeasurableSet K)
    (hfull : (unary P).value K hK = ⊤) (t : ℝ) (ht : 0 < t) :
    booleanScalarConstRpow P t ht =
      (coordinateScalar expOn[hK, hfull] joinLUB (fun q : K => t ^ (q : ℝ))
        ((Real.continuous_const_rpow ht.ne').measurable.comp measurable_subtype_coe)).toRational := by
  apply IntrinsicRationalScalar.ext
  intro r
  let A := (fun q : ℝ => t ^ q) ⁻¹' Ioi (r : ℝ)
  have hA : MeasurableSet A := (Real.continuous_const_rpow ht.ne').measurable measurableSet_Ioi
  have hpre : MeasurableSet (Subtype.val ⁻¹' A : Set K) := measurable_subtype_coe hA
  change (unary P).value A hA = (unary P).value (Subtype.val '' (Subtype.val ⁻¹' A : Set K))
    ((MeasurableEmbedding.subtype_coe hK).measurableSet_image' hpre)
  have hset : (Subtype.val '' (Subtype.val ⁻¹' A : Set K)) = K ∩ A := by
    rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_comm]
  calc
    _ = (unary P).value (K ∩ A) (hK.inter hA) := by
      rw [(unary P).map_inter joinLUB _ _ hK hA, hfull, top_inf_eq]
    _ = _ := by congr 1; exact hset.symm

private theorem exists_scaleBound (hK : IsCompact K) (t : ℝ) (ht : 0 < t) :
    ∃ M : ℝ≥0, ∀ q : K, |t ^ (q : ℝ)| ≤ (M : ℝ) := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (Real.continuous_const_rpow ht.ne').continuousOn
  refine ⟨⟨max M 0, le_max_right _ _⟩, fun q => ?_⟩
  exact (by simpa only [Real.norm_eq_abs] using hM q.1 q.2 : |t ^ (q : ℝ)| ≤ M).trans (le_max_left _ _)

private def scaleBound (hK : IsCompact K) (t : ℝ) (ht : 0 < t) : ℝ≥0 :=
  (exists_scaleBound hK t ht).choose

private theorem scaleBound_spec (hK : IsCompact K) (t : ℝ) (ht : 0 < t) :
    ∀ q : K, |t ^ (q : ℝ)| ≤ (scaleBound hK t ht : ℝ) :=
  (exists_scaleBound hK t ht).choose_spec

private theorem booleanScalarConstRpow_bounded (hK : IsCompact K)
    (hfull : (unary P).value K hK.measurableSet = ⊤) (t : ℝ) (ht : 0 < t) :
    BooleanScalarBoundedBy (scaleBound hK t ht) (booleanScalarConstRpow P t ht) := by
  rw [booleanScalarConstRpow_on_fullSubtype P hK.measurableSet hfull t ht]
  exact coordinate_boundedBy_of_pointwise _ _ _ _ (scaleBound_spec hK t ht)

variable (μ : BooleanSigmaMeasureData C (fun a : ℕ → C => ⨆ n, a n))
  (hμ : μ.mass ⊤ ≠ ∞) (H : BooleanSubalgebra C)
  (hH : IsCountableSupClosed (fun a : ℕ → C => ⨆ n, a n) H)

/-- Definition 6.7. The scale function is the conditional expectation
of (t^P) for every positive real scale (t). -/
def booleanConditionalScale (hK : IsCompact K)
    (hfull : (unary P).value K hK.measurableSet = ⊤) (t : ℝ) (ht : 0 < t) : Scalar :=
  booleanConditionalExpectation μ hμ H hH (booleanScalarConstRpow P t ht)
    (scaleBound hK t ht) (booleanScalarConstRpow_bounded P hK hfull t ht)

theorem booleanConditionalScale_eventIntegral (hK : IsCompact K)
    (hfull : (unary P).value K hK.measurableSet = ⊤) (t : ℝ) (ht : 0 < t)
    (a : C) (ha : a ∈ H) :
    booleanSignedEventIntegral μ (booleanConditionalScale P μ hμ H hH hK hfull t ht) a =
      booleanSignedEventIntegral μ (booleanScalarConstRpow P t ht) a :=
  (booleanConditionalExpectation_spec μ hμ H hH _ _ (booleanScalarConstRpow_bounded P hK hfull t ht)).2.2 a ha

include hμ in
theorem booleanScalarConstRpow_eventIntegral (hK : IsCompact K)
    (hfull : (unary P).value K hK.measurableSet = ⊤) (t : ℝ) (ht : 0 < t) (a : C) :
    booleanSignedEventIntegral μ (booleanScalarConstRpow P t ht) a =
      ∫ q : K, t ^ (q : ℝ) ∂compactExponentEventDistribution P μ hK.measurableSet hfull a := by
  let β := expOn[hK.measurableSet, hfull]
  have he := booleanScalarConstRpow_on_fullSubtype P hK.measurableSet hfull t ht
  have hf : Measurable (fun q : K => t ^ (q : ℝ)) :=
    (Real.continuous_const_rpow ht.ne').measurable.comp measurable_subtype_coe
  have hi := eventCoordinate_integrable μ hμ β a hf
    (coordinate_boundedBy_of_pointwise β _ hf _ (scaleBound_spec hK t ht))
  rw [he]
  exact booleanSignedEventIntegral_coordinate β μ a _ hf hi

include hμ in
theorem ofReal_booleanScalarConstRpow_eventIntegral (hK : IsCompact K)
    (hfull : (unary P).value K hK.measurableSet = ⊤) (t : ℝ) (ht : 0 < t) (a : C) :
    ENNReal.ofReal (booleanSignedEventIntegral μ (booleanScalarConstRpow P t ht) a) =
      ∫⁻ q, ENNReal.ofReal (t ^ q) ∂coordinateEventDistribution (unary P) μ a := by
  have hf := (Real.continuous_const_rpow ht.ne').measurable
  have hi := eventCoordinate_integrable μ hμ (unary P) a hf
    (booleanScalarConstRpow_bounded P hK hfull t ht)
  change ENNReal.ofReal (booleanSignedEventIntegral μ
    (coordinateScalar (unary P) joinLUB (fun q => t ^ q) hf).toRational a) = _
  rw [booleanSignedEventIntegral_coordinate _ μ a _ hf hi]
  exact ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg ht.le _)

theorem booleanConditionalScale_compactEventIntegral (hK : IsCompact K)
    (hfull : (unary P).value K hK.measurableSet = ⊤) (t : ℝ) (ht : 0 < t)
    (a : C) (ha : a ∈ H) :
    booleanSignedEventIntegral μ (booleanConditionalScale P μ hμ H hH hK hfull t ht) a =
      ∫ q : K, t ^ (q : ℝ) ∂compactExponentEventDistribution P μ hK.measurableSet hfull a :=
  (booleanConditionalScale_eventIntegral P μ hμ H hH hK hfull t ht a ha).trans
    (booleanScalarConstRpow_eventIntegral P μ hμ hK hfull t ht a)

theorem booleanConditionalScale_fix (hK : IsCompact K)
    (hfull : (unary P).value K hK.measurableSet = ⊤) (t : ℝ) (ht : 0 < t)
    (hP : ∀ q, P.cut q ∈ H) :
    booleanConditionalScale P μ hμ H hH hK hfull t ht = booleanScalarConstRpow P t ht := by
  unfold booleanConditionalScale
  apply booleanConditionalExpectation_fix
  intro q
  exact conditioning_jointBorelValue_mem μ hμ H hH (fun _ : Fin 1 => P) (fun _ => hP)
    (((Real.continuous_const_rpow ht.ne').measurable.comp (measurable_pi_apply (0 : Fin 1)))
      measurableSet_Ioi)

/-- On a conditioning atom the scale function is the normalized power
integral of the exponent law of that atom. -/
theorem booleanConditionalScale_cut_on_atom (hK : IsCompact K)
    (hfull : (unary P).value K hK.measurableSet = ⊤) (t : ℝ) (ht : 0 < t)
    (a : H) (ha : IsAtom a) (q : ℚ) :
    (a : C) ⊓ (booleanConditionalScale P μ hμ H hH hK hfull t ht).cut q =
      (a : C) ⊓ (booleanScalarConst joinSeq joinLUB
        ((∫ r : K, t ^ (r : ℝ) ∂compactExponentEventDistribution P μ hK.measurableSet hfull a) /
          (μ.mass a).toReal)).cut q := by
  have hs := booleanConditionalExpectation_spec μ hμ H hH _ _
    (booleanScalarConstRpow_bounded P hK hfull t ht)
  have he := booleanScalar_cut_on_conditioningAtom μ hμ H a ha
    (booleanConditionalScale P μ hμ H hH hK hfull t ht) _ hs.1 hs.2.1 q
  rw [booleanConditionalScale_compactEventIntegral P μ hμ H hH hK hfull t ht a a.2] at he
  exact he

theorem isCountableSupClosed_trivial : IsCountableSupClosed joinSeq (⊥ : BooleanSubalgebra C) := by
  intro f hf
  by_cases h : ∃ n, f n = ⊤
  · obtain ⟨n, hn⟩ := h
    have htop : (⨆ n, f n) = ⊤ := top_unique (show ⊤ ≤ ⨆ n, f n by rw [← hn]; exact le_iSup f n)
    change (⨆ n, f n) ∈ (⊥ : BooleanSubalgebra C)
    rw [htop]
    exact BooleanSubalgebra.top_mem
  · have hz (n : ℕ) : f n = ⊥ := (BooleanSubalgebra.mem_bot.mp (hf n)).resolve_right
      (fun hn => h ⟨n, hn⟩)
    simp [hz]

/-- With trivial conditioning on a nonzero finite algebra, the scale
function is the constant normalized power integral. -/
theorem booleanConditionalScale_trivial (μ : BooleanSigmaMeasureData C joinSeq)
    (hμ : μ.mass ⊤ ≠ ∞) (hpos : μ.mass ⊤ ≠ 0)
    (hK : IsCompact K) (hfull : (unary P).value K hK.measurableSet = ⊤) (t : ℝ) (ht : 0 < t) :
    booleanConditionalScale P μ hμ ⊥ isCountableSupClosed_trivial hK hfull t ht = booleanScalarConst joinSeq joinLUB
      ((∫ r : K, t ^ (r : ℝ) ∂compactExponentEventDistribution P μ hK.measurableSet hfull ⊤) /
        (μ.mass ⊤).toReal) := by
  have hne : (⊤ : C) ≠ ⊥ := fun h => hpos ((μ.mass_eq_zero_iff ⊤).mpr h)
  have ha : IsAtom (⊤ : (⊥ : BooleanSubalgebra C)) := by
    refine ⟨fun h => hne (congrArg Subtype.val h), ?_⟩
    intro a ha
    rcases BooleanSubalgebra.mem_bot.mp a.2 with h | h
    · exact Subtype.ext h
    · exact (ha.ne (Subtype.ext h)).elim
  apply IntrinsicRationalScalar.ext
  intro q
  have he := booleanConditionalScale_cut_on_atom P μ hμ ⊥ isCountableSupClosed_trivial hK hfull t ht ⊤ ha q
  have hcoe : ((⊤ : (⊥ : BooleanSubalgebra C)) : C) = ⊤ := rfl
  simpa only [hcoe, top_inf_eq] using he

/-- The power scalar and its conditional expectation have a common bound. -/
theorem booleanConditionalScale_spec (hK : IsCompact K)
    (hfull : (unary P).value K hK.measurableSet = ⊤) (t : ℝ) (ht : 0 < t) :
    ∃ M : ℝ≥0, BooleanScalarBoundedBy M (booleanScalarConstRpow P t ht) ∧
      BooleanScalarBoundedBy M (booleanConditionalScale P μ hμ H hH hK hfull t ht) ∧
      IsBooleanConditionalExpectation μ H (booleanScalarConstRpow P t ht)
        (booleanConditionalScale P μ hμ H hH hK hfull t ht) := by
  have hb := booleanScalarConstRpow_bounded P hK hfull t ht
  exact ⟨scaleBound hK t ht, hb, booleanConditionalExpectation_spec μ hμ H hH _ _ hb⟩

end
end NakanoLattices
