import NakanoLattices.ConditionalLaws.TermRatioModular
import NakanoLattices.Conditioning.ConditionalDistributionArguments

/-! The term-modular comparison from the conditional Borel tests (Theorem 8.4). -/

namespace NakanoLattices

open ConditionalKernelsNondividing ContinuousLogic MeasureTheory Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joins" => fun f : ℕ → C => ⨆ n, f n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤
local instance termLawModularIdeal (d : C) : CompleteBooleanAlgebra (Iic d) :=
  principalIdealCompleteBooleanAlgebra d

set_option maxHeartbeats 1000000 in
/-- The conditional law determines every nonnegative modular test of an
assembled tuple, with the exponent and the other arguments measurable
over the conditioning algebra. No bound on the ratio values is needed. -/
theorem modularBorelTest_eq_of_sameConditionalLaw
    (m : BooleanSigmaMeasureData C joins) (hm : m.mass ⊤ ≠ ∞)
    (H : BooleanSubalgebra C) (hH : IsCountableSupClosed joins H)
    {ι κ : Type*} [Countable ι] [Countable κ] (b : ι → Scalar) (z z' : κ → Scalar) (p : Scalar)
    (hb : ∀ i q, (b i).cut q ∈ H) (hp : ∀ q, p.cut q ∈ H)
    (hz : SameBooleanConditionalLaw z m hm H hH z')
    {k : ℕ} (pick : Fin k → ι ⊕ κ) (T : (Fin k → ℝ) → ℝ) (hT : Measurable T) :
    booleanNakanoModular joins joinLUB m
        (intrinsicJointBorelApply joins joinLUB (Sum.elim b z ∘ pick) T hT) p =
      booleanNakanoModular joins joinLUB m
        (intrinsicJointBorelApply joins joinLUB (Sum.elim b z' ∘ pick) T hT) p := by
  let w : Unit ⊕ ι → Scalar := Sum.elim (fun _ => p) b
  let Y := ((Unit ⊕ ι) → ℝ) × (κ → ℝ)
  let N (x : Y) : ℝ := x.1 (.inl ())
  let W (i : Fin k) (x : Y) : ℝ := Sum.elim (fun j => x.1 (.inr j)) x.2 (pick i)
  let F (x : Y) := T (fun i => W i x)
  have hN : Measurable N := (measurable_pi_apply (Sum.inl () : Unit ⊕ ι)).comp measurable_fst
  have hW (i : Fin k) : Measurable (W i) := by
    cases h : pick i with
    | inl j =>
      simpa only [W, h, Sum.elim_inl] using (measurable_pi_apply (Sum.inr j : Unit ⊕ ι)).comp
        (measurable_fst : Measurable (Prod.fst : Y → (Unit ⊕ ι) → ℝ))
    | inr j =>
      simpa only [W, h, Sum.elim_inr] using (measurable_pi_apply j).comp
        (measurable_snd : Measurable (Prod.snd : Y → κ → ℝ))
  have hF : Measurable F := hT.comp (measurable_pi_iff.mpr hW)
  have hw (i : Unit ⊕ ι) (q : ℚ) : (w i).cut q ∈ H := by
    cases i with
    | inl _ => exact hp q
    | inr j => exact hb j q
  have hmod (v : κ → Scalar) :
      booleanNakanoModular joins joinLUB m
          (intrinsicJointBorelApply joins joinLUB (Sum.elim b v ∘ pick) T hT) p =
        ∫⁻ x, ENNReal.ofReal (|F x| ^ max 1 (N x)) ∂coordinateEventDistribution (intrinsicPairedBorel w v) m ⊤ := by
    let β := intrinsicPairedBorel w v
    have eN : (coordinateScalar β joinLUB N hN).toRational = p := by
      have e := jointCoordinate_eq w (.inl ())
      rw [← intrinsicPairedBorel_fst w v] at e
      exact e
    have eW (i : Fin k) : (coordinateScalar β joinLUB (W i) (hW i)).toRational = (Sum.elim b v ∘ pick) i := by
      cases h : pick i with
      | inl j =>
        have e := jointCoordinate_eq w (.inr j)
        rw [← intrinsicPairedBorel_fst w v] at e
        simpa only [W, Function.comp_def, h, Sum.elim_inl] using e
      | inr j =>
        have e := jointCoordinate_eq v j
        rw [← intrinsicPairedBorel_snd w v] at e
        simpa only [W, Function.comp_def, h, Sum.elim_inr] using e
    have eF := intrinsicJointBorelApply_of_coordinate joins joinLUB β W hW T hT
    rw [show (fun i => (coordinateScalar β joinLUB (W i) (hW i)).toRational) = _ from funext eW] at eF
    rw [eF, ← eN, booleanNakanoModular_coordinate, coordinateEventDistribution,
      sigmaCoordinateEventDistribution_top]
  rw [hmod z, hmod z', pairedEventDistribution_eq_of_sameConditionalLaw m hm H hH w z z' hw hz ⊤ H.top_mem]

namespace BooleanNakanoSpace

variable {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}
  {Lang : LanguageParameters} (hp : (2 : ℝ≥0∞) ^ p.upper ≤ Lang.k₀)
  (a : BooleanNakanoSpace μ p) (ha : 0 ≤ a) (S : Set (BooleanNakanoSpace μ p))

local notation "P" => (originalBallStructure (m := μ) Lang hp).toPrestructure
local notation "Θ" => cutModular (m := μ) (p := p)
local notation "e" => booleanScalarSupport joins joinLUB a.scalar
local notation "Rel" => IntrinsicRationalScalar (Iic e) ⊥ ⊤
local notation "H" => supportRatioAlgebra S a

include ha in
set_option maxHeartbeats 900000 in
/-- For a term with the same projected arguments off the anchor support,
the joint law of the remaining ratios determines its entire modular. -/
theorem term_modular_eq_of_sameConditionalLaw
    {ι κ : Type*} [Countable ι] [Countable κ] (b : ι → Rel) (z z' : κ → Rel)
    (hb : ∀ i q, (b i).cut q ∈ H)
    (hz : SameBooleanConditionalLaw z (conditionalScaleSupportMeasure a)
      (conditionalScaleSupportMeasure_finite a) H (supportRatioAlgebra_countablyClosed S a) z')
    {k : ℕ} {Δ : Context (nakanoSignature Lang) k} (x y : (P).Assignment Δ)
    (pick : Fin k → ι ⊕ κ)
    (hx : ∀ i, supportRatio a (x i).1 = (Sum.elim b z ∘ pick) i)
    (hy : ∀ i, supportRatio a (y i).1 = (Sum.elim b z' ∘ pick) i)
    (hcompl : ∀ i, eventProjection (e)ᶜ (x i).1 = eventProjection (e)ᶜ (y i).1)
    {r : BallRadius} (t : Term (nakanoSignature Lang) Δ r) :
    Θ (t.realize P x).1 = Θ (t.realize P y).1 := by
  have hpH (r : ℚ) : (conditionalScaleSupportExponent a).cut r ∈ H :=
    subset_booleanSigmaClosure (Or.inl (mem_range_self r))
  have hterm := modularBorelTest_eq_of_sameConditionalLaw (conditionalScaleSupportMeasure a)
    (conditionalScaleSupportMeasure_finite a) H (supportRatioAlgebra_countablyClosed S a)
    b z z' (conditionalScaleSupportExponent a) hb hpH hz pick (termRealizer t)
    (continuous_termRealizer t).measurable
  have hband : (fun i => projectBall (e)ᶜ (x i)) = fun i => projectBall (e)ᶜ (y i) :=
    funext fun i => Subtype.ext (hcompl i)
  rw [term_modular_split_supportRatio hp a ha x t, term_modular_split_supportRatio hp a ha y t,
    funext hx, funext hy, hband, hterm]

end BooleanNakanoSpace
end
end NakanoLattices
