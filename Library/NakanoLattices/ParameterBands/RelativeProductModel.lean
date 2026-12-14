import NakanoLattices.ParameterBands.RelativeProductAssembly
import NakanoLattices.QuantifierElimination.CompactCompleteness
import NakanoLattices.Signatures.BooleanNakanoFragmentation
import NakanoLattices.Signatures.BooleanNakanoGuards
import NakanoLattices.Signatures.BooleanNakanoRange

/-! Range, atomlessness, and elementarity of the original relative-product model. -/

namespace NakanoLattices.BooleanNakanoSpace

open Axioms2 ConditionalKernelsNondividing ContinuousLogic GurarijBanachLattice MeasureTheory
  Nakano.ContinuousLogic Nakano.ContinuousLogic.NakanoTheory RelativeGridCompletion Set
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

universe u

variable {C : Type u} [CompleteBooleanAlgebra C]

local notation "joins" => fun f : ℕ → _ => ⨆ n, f n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "unary" => booleanScalarEvaluation joins joinLUB
local instance relativeProductModelIdeal (e : C) : CompleteBooleanAlgebra (Iic e) :=
  principalIdealCompleteBooleanAlgebra e

variable {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}
  (a : BooleanNakanoSpace μ p)

local notation "e" => booleanScalarSupport joins joinLUB a.scalar
local notation "m" => conditionalScaleSupportMeasure a
local notation "hm" => conditionalScaleSupportMeasure_finite a
local notation "p₀" => conditionalScaleSupportExponent a

variable (H : BooleanSubalgebra (Iic (booleanScalarSupport (fun f : ℕ → C => ⨆ n, f n)
    (fun _ => isLUB_iSup) a.scalar)))
  (hH : IsCountableSupClosed (fun f => ⨆ n : ℕ, f n) H)

local notation "D" => relativeProductSummand a H hH
local notation "B" => (∀ i : Bool, D i)
local notation "ν" => relativeProductSummandMeasure a H hH
local notation "q" => relativeProductSummandExponent a H hH
local notation "mass" => relativeProductModelMeasure a H hH
local notation "exponent" => relativeProductModelExponent a H hH
local notation "eval" => booleanScalarEvaluation
  (booleanProductSup (fun i : Bool => fun f : ℕ → D i => ⨆ n, f n))
  (isLUB_booleanProductSup (fun _ _ => isLUB_iSup)) (exponent).scalar

set_option maxHeartbeats 1000000 in
/-- An exponent event in the assembled model is zero exactly when the
corresponding original exponent event is zero. -/
theorem relativeProductModelExponent_value_eq_bot_iff (hP : ∀ r, (p₀).cut r ∈ H)
    {U : Set ℝ} (hU : MeasurableSet U) :
    (eval).value U hU = ⊥ ↔ (unary p.scalar).value U hU = ⊥ := by
  let b := (unary p.scalar).value U hU
  let s := (unary p₀).value U hU
  let c := (eval).value U hU
  have hval (i : Bool) : c i = (unary (q i).scalar).value U hU := by
    have h := booleanProductScalar_value (C := D) (fun _ _ => isLUB_iSup)
      (booleanProductScalar (fun j => (q j).scalar)) i hU
    rwa [booleanProductScalarCoordinate_product] at h
  have hleft : c false = supportProductEventCopy a H hH false s :=
    (hval false).trans (supportProductExponent_value a H hH hP false hU)
  have hright : (show Iic eᶜ from c true).1 = eᶜ ⊓ b :=
    (congrArg (fun d : Iic eᶜ => d.1) (hval true)).trans
      (booleanScalarEvaluation_restrict_value joins joinLUB eᶜ p.scalar joins joinLUB hU)
  have hsource : (s : C) = e ⊓ b :=
    booleanScalarEvaluation_restrict_value joins joinLUB e p.scalar joins joinLUB hU
  change c = ⊥ ↔ b = ⊥
  constructor
  · intro hc
    have hs : s = ⊥ := by
      apply ((m).mass_eq_zero_iff s).mp
      rw [← supportProductEventCopy_mass a H hH false s, ← hleft, hc]
      exact ((ν false).mass_eq_zero_iff ⊥).mpr rfl
    have he : e ⊓ b = ⊥ := by rw [← hsource, hs]; rfl
    have hc' : eᶜ ⊓ b = ⊥ := by rw [← hright, hc]; rfl
    calc
      b = (e ⊓ b) ⊔ (eᶜ ⊓ b) := by rw [← inf_sup_right, sup_compl_eq_top, top_inf_eq]
      _ = ⊥ := by rw [he, hc', sup_bot_eq]
  · intro hb
    have hs : s = ⊥ := by
      apply Subtype.ext
      rw [hsource, hb, inf_bot_eq]
      rfl
    funext i
    cases i
    · rw [hleft, hs, map_bot]
      rfl
    · apply Subtype.ext
      rw [hright, hb, inf_bot_eq]
      rfl

/-- The assembled and original exponents have the same essential range. -/
theorem relativeProductModel_essentialRange (hP : ∀ r, (p₀).cut r ∈ H) (K : Set ℝ) :
    sigmaBooleanEssentialRange eval K = sigmaBooleanEssentialRange (unary p.scalar) K := by
  ext t
  change (t ∈ K ∧ ∀ r > 0, (eval).value (Metric.ball t r) measurableSet_ball ≠ ⊥) ↔
    t ∈ K ∧ ∀ r > 0, (unary p.scalar).value (Metric.ball t r) measurableSet_ball ≠ ⊥
  constructor
  · intro h
    exact ⟨h.1, fun r hr hz => h.2 r hr
      ((relativeProductModelExponent_value_eq_bot_iff a H hH hP measurableSet_ball).mpr hz)⟩
  · intro h
    exact ⟨h.1, fun r hr hz => h.2 r hr
      ((relativeProductModelExponent_value_eq_bot_iff a H hH hP measurableSet_ball).mp hz)⟩

private theorem relativeProductModelExponent_full (hP : ∀ r, (p₀).cut r ∈ H)
    {K : Set ℝ} (hK : MeasurableSet K) (hfull : (unary p.scalar).value K hK = ⊤) :
    (eval).value K hK = ⊤ := by
  have h := (relativeProductModelExponent_value_eq_bot_iff a H hH hP hK.compl).mpr (by
    rw [(unary p.scalar).map_compl K hK, hfull, compl_top])
  rw [(eval).map_compl K hK] at h
  exact compl_eq_bot.mp h

private theorem relativeProductSummand_atomless
    (hsplit : ∀ b : C, b ≠ ⊥ → ∃ c, ⊥ < c ∧ c < b)
    (i : Bool) (b : D i) (hb : b ≠ ⊥) : ∃ c, ⊥ < c ∧ c < b := by
  cases i
  · exact supportProduct_atomless a H hH hsplit b hb
  · change (Iic eᶜ) at b
    obtain ⟨c, hc₀, hcb⟩ := hsplit b.1 (fun h => hb (Subtype.ext h))
    exact ⟨⟨c, hcb.le.trans b.2⟩, hc₀, hcb⟩

private theorem relativeProductSummand_semifinite
    (hsemi : ∀ b : C, b ≠ ⊥ → ∃ c, c ≤ b ∧ c ≠ ⊥ ∧ μ.mass c < ∞)
    (i : Bool) (b : D i) (hb : b ≠ ⊥) : ∃ c, c ≤ b ∧ c ≠ ⊥ ∧ (ν i).mass c < ∞ := by
  cases i
  · refine ⟨b, le_rfl, hb, ?_⟩
    exact (booleanMeasureMass_mono joins joinLUB _ (show b ≤ ⊤ from le_top)).trans_lt
      (lt_top_iff_ne_top.mpr (target_finite m hm H hH))
  · change (Iic eᶜ) at b
    obtain ⟨c, hc, hcb, hcm⟩ := hsemi b.1 (fun h => hb (Subtype.ext h))
    exact ⟨⟨c, hc.trans b.2⟩, hc, fun h => hcb (congrArg Subtype.val h), hcm⟩

private theorem exists_relativeProduct_nonzero_coordinate {b : B} (hb : b ≠ ⊥) :
    ∃ i, b i ≠ ⊥ := by
  by_contra! h
  exact hb (funext h)

private theorem relativeProduct_single_mass (i : Bool) (b : D i) :
    (mass).mass (Function.update (⊥ : B) i b) = (ν i).mass b := by
  change (∑' k, (ν k).mass (Function.update (⊥ : B) i b k)) = _
  rw [tsum_eq_single i]
  · rw [Function.update_self]
  · intro k hk
    rw [Function.update_of_ne hk]
    exact ((ν k).mass_eq_zero_iff ⊥).mpr rfl

private theorem relativeProduct_single_le {b : B} {i : Bool} {c : D i} (hc : c ≤ b i) :
    Function.update (⊥ : B) i c ≤ b := by
  intro k
  by_cases hk : k = i
  · subst k
    simpa only [Function.update_self] using hc
  · rw [Function.update_of_ne hk]
    exact bot_le

/-- The assembled Boolean algebra is atomless when the original algebra is atomless. -/
theorem relativeProductModel_atomless (hsplit : ∀ b : C, b ≠ ⊥ → ∃ c, ⊥ < c ∧ c < b)
    (b : B) (hb : b ≠ ⊥) : ∃ c, ⊥ < c ∧ c < b := by
  obtain ⟨i, hi⟩ := exists_relativeProduct_nonzero_coordinate a H hH hb
  obtain ⟨c, hc₀, hcb⟩ := relativeProductSummand_atomless a H hH hsplit i (b i) hi
  refine ⟨Function.update (⊥ : B) i c, bot_lt_iff_ne_bot.mpr ?_,
    lt_of_le_of_ne (relativeProduct_single_le a H hH hcb.le) ?_⟩
  · intro h
    exact hc₀.ne' (by simpa only [Function.update_self] using congrFun h i)
  · intro h
    exact hcb.ne (by simpa only [Function.update_self] using congrFun h i)

/-- Semifiniteness passes to the disjoint sum in the original algebra. -/
theorem relativeProductModel_semifinite
    (hsemi : ∀ b : C, b ≠ ⊥ → ∃ c, c ≤ b ∧ c ≠ ⊥ ∧ μ.mass c < ∞)
    (b : B) (hb : b ≠ ⊥) : ∃ c, c ≤ b ∧ c ≠ ⊥ ∧ (mass).mass c < ∞ := by
  obtain ⟨i, hi⟩ := exists_relativeProduct_nonzero_coordinate a H hH hb
  obtain ⟨c, hcb, hc₀, hcm⟩ := relativeProductSummand_semifinite a H hH hsemi i (b i) hi
  refine ⟨Function.update (⊥ : B) i c, relativeProduct_single_le a H hH hcb, ?_, ?_⟩
  · intro h
    exact hc₀ (by simpa only [Function.update_self] using congrFun h i)
  · rwa [relativeProduct_single_mass]

section Logic

variable (L : LanguageParameters) (hL : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)

local notation "hLtarget" => (show (2 : ℝ≥0∞) ^ (exponent).upper ≤ L.k₀ from hL)
local notation "T" => (originalBallStructure («m» := mass) L hLtarget).toPrestructure
local notation "interval" => (⟨p.lower, p.upper, p.one_le_lower, p.lower_le_upper⟩ :
  WeightedDefect.ExponentInterval)

/-- The assembled original Boolean balls model the exact compact atomless theory. -/
theorem relativeProductModel_models (K : CompactNakanoRange)
    (hinterval : interval = K.enclosingInterval)
    (hP : ∀ r, (p₀).cut r ∈ H)
    (hfull : (unary p.scalar).value K.values K.compact.measurableSet = ⊤)
    (hrange : K.values ⊆ sigmaBooleanEssentialRange (unary p.scalar) K.values)
    (hsemi : ∀ b : C, b ≠ ⊥ → ∃ c, c ≤ b ∧ c ≠ ⊥ ∧ μ.mass c < ∞)
    (hsplit : ∀ b : C, b ≠ ⊥ → ∃ c, ⊥ < c ∧ c < b) :
    Theory.Models (atomlessCompactRangeTheory L K) T := by
  have hcore : Theory.Models (reconstructionTheory L interval) T :=
    models_reconstructionTheory_iff.mpr
      ⟨originalBallStructure_models_orliczCore L hLtarget,
        originalBallStructure_models_logConvexityTheory L hLtarget,
        originalBallStructure_models_partitionTheory L hLtarget⟩
  have hcontain := originalBallStructure_models_compactContainmentTheory («m» := mass) L hLtarget
    (relativeProductModelExponent_full a H hH hP K.compact.measurableSet hfull)
    (CompactContainmentPolynomials.choose K)
  have hwindow := originalBallStructure_models_compactWindowTheory («m» := mass) L hLtarget K
    (relativeProductModel_semifinite a H hH hsemi)
    (by rw [relativeProductModel_essentialRange a H hH hP K.values]; exact hrange)
  have hfrag := originalBallStructure_models_fragmentationTheory («m» := mass) L hLtarget
    (relativeProductModel_atomless a H hH hsplit)
  rw [hinterval] at hcore
  rintro φ (((hφ | hφ) | hφ) | hφ)
  · exact hcore _ hφ
  · exact hcontain _ hφ
  · exact hwindow _ hφ
  · exact hfrag _ hφ

local notation "S" => (originalBallStructure («m» := μ) L hL).toPrestructure
local notation "Θs" => cutModular («m» := μ) (p := p)
local notation "Θt" => cutModular («m» := mass) (p := exponent)
local notation "bs" => cutModular_toReal_le_modularBound («m» := μ) L hL
local notation "bt" => cutModular_toReal_le_modularBound («m» := mass) L hLtarget
local notation "ds" => abs_cutModular_toReal_sub_le_on_ball («m» := μ) L hL
local notation "dt" => abs_cutModular_toReal_sub_le_on_ball («m» := mass) L hLtarget

/-- The two maps on the manuscript's lattice balls. -/
def relativeProductModelBallEmbedding (hP : ∀ r, (p₀).cut r ∈ H) (ha : 0 ≤ a) (k : Bool) :
    Embedding S T :=
  modularBallEmbedding Θs Θt bs bt ds dt (relativeProductEmbedding a H hH hP ha k)
    (relativeProductVector_modular a H hH hP k)

/-- Agreement of the two ball images is exactly measurability of the ratio. -/
theorem relativeProductModelBallEmbedding_eq_iff (hP : ∀ r, (p₀).cut r ∈ H)
    (ha : 0 ≤ a) (r : BallRadius) (x : (S).Carrier r) :
    relativeProductModelBallEmbedding a H hH L hL hP ha false r x =
        relativeProductModelBallEmbedding a H hH L hL hP ha true r x ↔
      ∀ t, (supportRatio a x.1).cut t ∈ H := by
  have hval (k : Bool) : (relativeProductModelBallEmbedding a H hH L hL hP ha k r x).1 =
      relativeProductVector a H hH hP k x.1 := rfl
  refine Iff.trans ?_ (relativeProductVectors_eq_iff a H hH hP x.1)
  constructor
  · intro h
    exact (hval false).symm.trans ((congrArg Subtype.val h).trans (hval true))
  · intro h
    apply Subtype.ext
    exact (hval false).trans (h.trans (hval true).symm)

/-- Model-completeness makes the two assembled ball embeddings elementary. -/
theorem relativeProductModelBallEmbedding_isElementary (K : CompactNakanoRange)
    (hSource : Theory.Models (atomlessCompactRangeTheory L K) S)
    (hinterval : interval = K.enclosingInterval)
    (hP : ∀ r, (p₀).cut r ∈ H) (ha : 0 ≤ a)
    (hfull : (unary p.scalar).value K.values K.compact.measurableSet = ⊤)
    (hrange : K.values ⊆ sigmaBooleanEssentialRange (unary p.scalar) K.values)
    (hsemi : ∀ b : C, b ≠ ⊥ → ∃ c, c ≤ b ∧ c ≠ ⊥ ∧ μ.mass c < ∞)
    (hsplit : ∀ b : C, b ≠ ⊥ → ∃ c, ⊥ < c ∧ c < b) (k : Bool) :
    (relativeProductModelBallEmbedding a H hH L hL hP ha k).IsElementary :=
  atomlessCompact_embedding_isElementary hSource
    (relativeProductModel_models a H hH L hL K hinterval hP hfull hrange hsemi hsplit) _

end Logic
end
end NakanoLattices.BooleanNakanoSpace
