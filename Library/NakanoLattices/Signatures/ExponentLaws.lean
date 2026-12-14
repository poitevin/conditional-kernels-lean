import NakanoLattices.MeasureAlgebras.AnchorExponentDistribution
import NakanoLattices.MeasureAlgebras.BooleanScalarCompatibility
import NakanoLattices.MeasureAlgebras.DyadicMoments
import NakanoLattices.MeasureAlgebras.ScalarCuts
import NakanoLattices.Signatures.BooleanExponentLawSupport
import NakanoLattices.Signatures.ManyBall

/-! Weighted exponent distributions of arbitrary vectors and their determination by dyadic scaling. -/

namespace NakanoLattices

open ConditionalKernelsNondividing GurarijBanachLattice MeasureTheory Nakano.Analysis
  Nakano.ContinuousLogic Set
open scoped ENNReal BigOperators

noncomputable section

universe u v

section OriginalScalars

variable {K : Set ℝ} {C : Type u} {D : Type v} [BooleanAlgebra C] [BooleanAlgebra D]
  (cSup : (ℕ → C) → C) (hcSup : ∀ a, IsLUB (range a) (cSup a)) (m : BooleanSigmaMeasureData C cSup)
  (dSup : (ℕ → D) → D) (hdSup : ∀ a, IsLUB (range a) (dSup a)) (n : BooleanSigmaMeasureData D dSup)

/-- The dyadic modulars determine the exponent law on the original algebras.
The two algebras may have different carrier universes. -/
theorem booleanExponentDistribution_eq_iff_dyadicModular_eq (hK : IsCompact K) (hK₁ : K ⊆ Ici 1)
    (f p : IntrinsicRationalScalar C ⊥ ⊤) (g r : IntrinsicRationalScalar D ⊥ ⊤)
    (hp : (booleanScalarEvaluation cSup hcSup p).value K hK.isClosed.measurableSet = ⊤)
    (hr : (booleanScalarEvaluation dSup hdSup r).value K hK.isClosed.measurableSet = ⊤)
    (hf : booleanNakanoModular cSup hcSup m f p < ∞) (hg : booleanNakanoModular dSup hdSup n g r < ∞) :
    booleanExponentDistribution cSup hcSup m f p K = booleanExponentDistribution dSup hdSup n g r K ↔
      ∀ j : ℕ, booleanNakanoModular cSup hcSup m (booleanScalarSmul cSup hcSup ((2 : ℝ) ^ j) f) p =
        booleanNakanoModular dSup hdSup n (booleanScalarSmul dSup hdSup ((2 : ℝ) ^ j) g) r := by
  have hBorel := hK.isClosed.measurableSet
  constructor
  · intro h j
    have ht : 0 < (2 : ℝ) ^ j := by positivity
    rw [booleanNakanoModular_smul_eq_lintegral cSup hcSup m f p hBorel hK₁ hp ht,
      booleanNakanoModular_smul_eq_lintegral dSup hdSup n g r hBorel hK₁ hr ht, h]
  · intro h
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    letI : IsFiniteMeasure (booleanExponentDistribution cSup hcSup m f p K) :=
      ⟨(booleanExponentDistribution_univ cSup hcSup m f p hBorel hK₁ hp).trans_lt hf⟩
    letI : IsFiniteMeasure (booleanExponentDistribution dSup hdSup n g r K) :=
      ⟨(booleanExponentDistribution_univ dSup hdSup n g r hBorel hK₁ hr).trans_lt hg⟩
    apply measure_eq_of_dyadicMoments_eq
    intro j
    have ht : 0 < (2 : ℝ) ^ j := by positivity
    simp_rw [Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [← booleanNakanoModular_smul_toReal_eq_integral cSup hcSup m f p hBorel hK₁ hp ht,
      ← booleanNakanoModular_smul_toReal_eq_integral dSup hdSup n g r hBorel hK₁ hr ht, h j]

end OriginalScalars

namespace BooleanNakanoData

variable {K : CompactNakanoRange} (B : BooleanNakanoData.{u} K)

/-- The distribution of the exponent in the measure weighted by `|f|^p`,
constructed from the joint Borel values of `f` and `p` on the original algebra. -/
def vectorExponentDistribution (f : B.Space) : Measure K.values :=
  booleanExponentDistribution B.countableSup B.isLUB_countableSup B.measure f.1 B.exponent K.values

section Representation

local notation "μ" => B.stoneMeasure
local notation "P" => B.representedExponent
local notation "L" => B.linearIsometryEquiv
local notation "R" => B.scalarIso
local notation "e" => B.eventIso

def exponentOnRange (x : BooleanStonePoint B.Events) : K.values :=
  ⟨P x, B.representedExponent_mem x⟩

theorem measurable_exponentOnRange : Measurable B.exponentOnRange :=
  (P).measurable_toFun.subtype_mk

private theorem represented_latticeAbs (f : B.Space) : L |f| = |L f| := by
  change L (f ⊔ -f) = L f ⊔ -L f
  have h : L (f ⊔ -f) = L f ⊔ L (-f) := B.orderIso.map_sup f (-f)
  rw [h, map_neg (L)]

private theorem anchorWeight_latticeAbs (f : B.Space) : B.anchorWeight |f| = B.anchorWeight f := by
  change (μ).withDensity (variablePower P (L |f|).1) = (μ).withDensity (variablePower P (L f).1)
  rw [B.represented_latticeAbs]
  apply withDensity_congr_ae
  filter_upwards [AEEqFun.coeFn_abs (L f).1] with x hx
  change variablePower P (|(L f).1| : BooleanStonePoint B.Events →ₘ[μ] ℝ) x =
    variablePower P (L f).1 x
  simp only [variablePower, hx, abs_abs]

private theorem anchorExponentDistribution_abs_eq_map (f : B.Space) :
    B.anchorExponentDistribution |f| (abs_nonneg f) = Measure.map B.exponentOnRange (B.anchorWeight f) := by
  let i : K.values → ℝ := Subtype.val
  have hi : MeasurableEmbedding i := MeasurableEmbedding.subtype_coe K.compact.isClosed.measurableSet
  apply hi.map_injective
  rw [Measure.map_map hi.measurable B.measurable_exponentOnRange]
  change Measure.map i (B.anchorExponentDistribution |f| (abs_nonneg f)) =
    Measure.map P (B.anchorWeight f)
  rw [B.map_anchorExponentDistribution, B.anchorWeight_latticeAbs]

theorem exponentOnRange_preimage (s : Set K.values) :
    B.exponentOnRange ⁻¹' s = P ⁻¹' (Subtype.val '' s) := by
  change B.exponentOnRange ⁻¹' s = B.exponentOnRange ⁻¹' (Subtype.val ⁻¹' (Subtype.val '' s))
  rw [Set.preimage_image_eq _ Subtype.val_injective]

/-- In the Stone representation the direct law is the pushforward of the weighted measure. -/
theorem vectorExponentDistribution_eq_map (f : B.Space) :
    B.vectorExponentDistribution f = Measure.map B.exponentOnRange (B.anchorWeight f) := by
  symm
  let X : BooleanStonePoint B.Events → (Fin 2 → ℝ) := fun x => ![R f.1 x, P x]
  have hX : Measurable X := measurable_pi_iff.mpr fun i => by
    fin_cases i
    · exact (R f.1).measurable
    · exact (P).measurable_toFun
  let u : Fin 2 → B.Scalar := ![f.1, B.exponent]
  let γ := intrinsicJointBorel B.countableSup B.isLUB_countableSup u
  have hjoint : coordinateDistribution γ B.isLUB_countableSup B.measure = Measure.map X μ := by
    ext1 s hs
    rw [coordinateDistribution_apply γ B.isLUB_countableSup B.measure hs, B.mass_eq,
      Measure.map_apply hX hs, intrinsicJointBorel_rep B.countableSup B.isLUB_countableSup μ e
        B.eventIso_bot B.eventIso_top u hs, MeasureAlgebra.mass_ofSet]
    apply measure_congr
    filter_upwards [B.exponent_rep] with x hx
    have htuple : (fun i => R (u i) x) = X x := by
      funext i
      fin_cases i
      · rfl
      · exact hx
    exact congrArg (· ∈ s) htuple
  ext1 s hs
  have hK := K.compact.isClosed.measurableSet
  have hpre : MeasurableSet ((Function.eval 1 : (Fin 2 → ℝ) → ℝ) ⁻¹'
      ((Subtype.val : K.values → ℝ) '' s)) := measurable_pi_apply (1 : Fin 2)
    ((MeasurableEmbedding.subtype_coe hK).measurableSet_image' hs)
  rw [Measure.map_apply B.measurable_exponentOnRange hs, B.exponentOnRange_preimage,
    vectorExponentDistribution, booleanExponentDistribution_apply_eq_lintegral _ _ _ _ _ hK hs]
  change (μ).withDensity (variablePower P (L f).1) (P ⁻¹' (Subtype.val '' s)) =
    ∫⁻ z in _, ENNReal.ofReal (intrinsicVariablePowerGate z)
      ∂coordinateDistribution γ B.isLUB_countableSup B.measure
  rw [withDensity_apply _ ((P).measurable_toFun ((MeasurableEmbedding.subtype_coe hK).measurableSet_image' hs)),
    hjoint, setLIntegral_map hpre continuous_intrinsicVariablePowerGate.measurable.ennreal_ofReal hX]
  apply lintegral_congr
  intro x
  change ENNReal.ofReal |R f.1 x| ^ P x = ENNReal.ofReal (|R f.1 x| ^ max 1 (P x))
  rw [max_eq_right ((P).one_le x), ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) ((P).nonneg x)]

/-- The direct law agrees with the Chapter 1 distribution on the support of `|f|`. -/
theorem vectorExponentDistribution_eq_anchor (f : B.Space) :
    B.vectorExponentDistribution f = B.anchorExponentDistribution |f| (abs_nonneg f) :=
  (B.vectorExponentDistribution_eq_map f).trans (B.anchorExponentDistribution_abs_eq_map f).symm

end Representation

@[simp] theorem vectorExponentDistribution_univ (f : B.Space) :
    B.vectorExponentDistribution f univ = B.modular f.1 B.exponent := by
  rw [vectorExponentDistribution, booleanExponentDistribution_univ B.countableSup B.isLUB_countableSup
    B.measure f.1 B.exponent K.compact.isClosed.measurableSet K.one_le B.exponent_value_top,
    B.booleanNakanoModular_eq]

instance vectorExponentDistribution_finite (f : B.Space) : IsFiniteMeasure (B.vectorExponentDistribution f) :=
  ⟨(B.vectorExponentDistribution_univ f).trans_lt f.2⟩

@[simp] theorem vectorExponentDistribution_zero : B.vectorExponentDistribution 0 = 0 := by
  apply Measure.measure_univ_eq_zero.mp
  rw [B.vectorExponentDistribution_univ, B.modular_rep]
  change B.representedExponent.modular B.stoneMeasure (B.linearIsometryEquiv (0 : B.Space)).1 = 0
  rw [map_zero]
  exact B.representedExponent.modular_zero B.stoneMeasure

/-- Scaling any vector gives the `t ^ q` integral of its original exponent distribution. -/
theorem modular_smul_eq_lintegral_vectorExponentDistribution (f : B.Space) {t : ℝ} (ht : 0 < t) :
    B.modular (t • f).1 B.exponent =
      ∫⁻ q, ENNReal.ofReal (t ^ (q : ℝ)) ∂B.vectorExponentDistribution f := by
  rw [← B.booleanNakanoModular_eq, B.val_smul_eq_boolean, vectorExponentDistribution]
  exact booleanNakanoModular_smul_eq_lintegral B.countableSup B.isLUB_countableSup B.measure
    f.1 B.exponent K.compact.isClosed.measurableSet K.one_le B.exponent_value_top ht

theorem realModular_smul_eq_integral_vectorExponentDistribution (f : B.Space) {t : ℝ} (ht : 0 < t) :
    B.realModular (t • f) = ∫ q, t ^ (q : ℝ) ∂B.vectorExponentDistribution f := by
  rw [realModular, ← B.booleanNakanoModular_eq, B.val_smul_eq_boolean, vectorExponentDistribution]
  exact booleanNakanoModular_smul_toReal_eq_integral B.countableSup B.isLUB_countableSup B.measure
    f.1 B.exponent K.compact.isClosed.measurableSet K.one_le B.exponent_value_top ht

/-- A nonzero real scalar reweights the law by its absolute value to the exponent. -/
theorem vectorExponentDistribution_smul (f : B.Space) {t : ℝ} (ht : t ≠ 0) :
    B.vectorExponentDistribution (t • f) =
      (B.vectorExponentDistribution f).withDensity (fun q => ENNReal.ofReal (|t| ^ (q : ℝ))) := by
  rw [vectorExponentDistribution, vectorExponentDistribution, B.val_smul_eq_boolean]
  exact booleanExponentDistribution_smul B.countableSup B.isLUB_countableSup B.measure f.1 B.exponent
    K.compact.isClosed.measurableSet K.one_le ht

theorem vectorExponentDistribution_eq_iff_dyadicModular_eq (C : BooleanNakanoData.{v} K)
    (f : B.Space) (g : C.Space) :
    B.vectorExponentDistribution f = C.vectorExponentDistribution g ↔
      ∀ j : ℕ, B.modular (((2 : ℝ) ^ j) • f).1 B.exponent =
        C.modular (((2 : ℝ) ^ j) • g).1 C.exponent := by
  have hf : booleanNakanoModular B.countableSup B.isLUB_countableSup B.measure f.1 B.exponent < ∞ := by
    rw [B.booleanNakanoModular_eq]
    exact f.2
  have hg : booleanNakanoModular C.countableSup C.isLUB_countableSup C.measure g.1 C.exponent < ∞ := by
    rw [C.booleanNakanoModular_eq]
    exact g.2
  rw [vectorExponentDistribution, vectorExponentDistribution]
  simpa only [B.booleanNakanoModular_eq, C.booleanNakanoModular_eq,
    ← B.val_smul_eq_boolean, ← C.val_smul_eq_boolean] using
    booleanExponentDistribution_eq_iff_dyadicModular_eq B.countableSup B.isLUB_countableSup B.measure
      C.countableSup C.isLUB_countableSup C.measure K.compact K.one_le f.1 B.exponent g.1 C.exponent
      B.exponent_value_top C.exponent_value_top hf hg

theorem vectorExponentDistribution_eq_iff_positiveModular_eq (C : BooleanNakanoData.{v} K)
    (f : B.Space) (g : C.Space) :
    B.vectorExponentDistribution f = C.vectorExponentDistribution g ↔
      ∀ t : ℝ, 0 < t → B.modular (t • f).1 B.exponent = C.modular (t • g).1 C.exponent := by
  constructor
  · intro h t ht
    rw [B.modular_smul_eq_lintegral_vectorExponentDistribution f ht,
      C.modular_smul_eq_lintegral_vectorExponentDistribution g ht, h]
  · intro h
    exact (B.vectorExponentDistribution_eq_iff_dyadicModular_eq C f g).2
      (fun j => h ((2 : ℝ) ^ j) (by positivity))

/-- The weighted laws of disjoint vectors add on their original Boolean measure algebra. -/
theorem vectorExponentDistribution_add_of_disjoint {f g : B.Space} (hd : LatticeDisjoint f g) :
    B.vectorExponentDistribution (f + g) =
      B.vectorExponentDistribution f + B.vectorExponentDistribution g := by
  have hdis : booleanScalarSupport B.countableSup B.isLUB_countableSup f.1 ⊓
      booleanScalarSupport B.countableSup B.isLUB_countableSup g.1 = ⊥ := by
    simpa only [B.booleanScalarSupport_eq_vectorSupport] using
      (B.latticeDisjoint_iff_support_inf_eq_bot f g).mp hd
  rw [vectorExponentDistribution, vectorExponentDistribution, vectorExponentDistribution,
    B.val_add_eq_boolean]
  exact booleanExponentDistribution_add_of_support_inf_eq_bot B.countableSup B.isLUB_countableSup
    B.measure f.1 g.1 B.exponent K.compact.isClosed.measurableSet hdis

/-- Polynomial tests in `2^q` approximate an integral against the exponent law
with error at most the uniform approximation error times the modular of `f`. -/
theorem integral_polynomialModular_error_le (f : B.Space) (H : C(K.values, ℝ)) (P : Polynomial ℝ)
    {ε : ℝ} (hP : ∀ q : K.values, |H q - P.eval ((2 : ℝ) ^ (q : ℝ))| ≤ ε) :
    |(∫ q, H q ∂B.vectorExponentDistribution f) -
      ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * B.realModular (((2 : ℝ) ^ j) • f)| ≤
      ε * B.realModular f := by
  letI : CompactSpace K.values := isCompact_iff_compactSpace.mp K.compact
  have h (j : ℕ) :
      (∫ q : K.values, (2 : ℝ) ^ ((j : ℝ) * (q : ℝ)) ∂B.vectorExponentDistribution f) =
        B.realModular (((2 : ℝ) ^ j) • f) := by
    simp_rw [Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact (B.realModular_smul_eq_integral_vectorExponentDistribution f (by positivity)).symm
  simpa only [h, B.vectorExponentDistribution_univ] using
    integral_dyadicPolynomial_error_le (B.vectorExponentDistribution f) H P hP

/-- The polynomial approximation has uniform error at most `ε Mₙ` on `Bₙ`. -/
theorem integral_polynomialModular_error_le_on_ball (L : LanguageParameters)
    (hL : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀) (n : BallRadius) (f : B.Space) (hf : ‖f‖ ≤ (n : ℕ))
    (H : C(K.values, ℝ)) (P : Polynomial ℝ) {ε : ℝ}
    (hP : ∀ q : K.values, |H q - P.eval ((2 : ℝ) ^ (q : ℝ))| ≤ ε) :
    |(∫ q, H q ∂B.vectorExponentDistribution f) -
      ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * B.realModular (((2 : ℝ) ^ j) • f)| ≤
      ε * modularBound L n := by
  obtain ⟨q, hq⟩ := K.nonempty
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hP ⟨q, hq⟩)
  exact (B.integral_polynomialModular_error_le f H P hP).trans
    (mul_le_mul_of_nonneg_left (B.realModular_bounds_on_ball L hL n f hf).2 hε)

/-- The supports of all vectors have join one. Semifiniteness suffices, since
the finite-mass indicators already force any upper bound to be one. -/
theorem isLUB_vectorSupports_top_of_semifinite
    (hsemi : ∀ a : B.Events, a ≠ ⊥ → ∃ b : B.Events, b ≤ a ∧ b ≠ ⊥ ∧ B.measure.mass b < ∞) :
    IsLUB (range B.vectorSupport) ⊤ := by
  have himage : booleanScalarSupport B.countableSup B.isLUB_countableSup ''
      {f | booleanNakanoModular B.countableSup B.isLUB_countableSup B.measure f B.exponent < ∞} =
      range B.vectorSupport := by
    ext a
    constructor
    · rintro ⟨f, hf, rfl⟩
      have hv : B.modular f B.exponent < ∞ := by
        simpa only [mem_setOf_eq, B.booleanNakanoModular_eq] using hf
      exact ⟨⟨f, hv⟩, (B.booleanScalarSupport_eq_vectorSupport ⟨f, hv⟩).symm⟩
    · rintro ⟨f, rfl⟩
      refine ⟨f.1, ?_, B.booleanScalarSupport_eq_vectorSupport f⟩
      rw [mem_setOf_eq, B.booleanNakanoModular_eq]
      exact f.2
  rw [← himage]
  exact isLUB_booleanScalarSupports_top B.countableSup B.isLUB_countableSup B.measure B.exponent hsemi

/-- The localizable case of the support join, with the original hypotheses. -/
theorem isLUB_vectorSupports_top
    (hsemi : ∀ a : B.Events, a ≠ ⊥ → ∃ b : B.Events, b ≤ a ∧ b ≠ ⊥ ∧ B.measure.mass b < ∞)
    (hcomplete : ∀ S : Set B.Events, ∃ e, IsLUB S e) :
    IsLUB (range B.vectorSupport) ⊤ := by
  obtain ⟨a, ha⟩ := hcomplete (range B.vectorSupport)
  exact (ha.unique (B.isLUB_vectorSupports_top_of_semifinite hsemi)) ▸ ha

end BooleanNakanoData
end
end NakanoLattices
