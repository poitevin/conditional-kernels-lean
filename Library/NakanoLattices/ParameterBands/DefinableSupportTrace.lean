import NakanoLattices.ParameterBands.DefinableClosureCriterion

/-! Supports of positive definable vectors and their traces (Corollary 7.16). -/

namespace NakanoLattices

open ConditionalKernelsNondividing ContinuousLogic GurarijBanachLattice MeasureTheory
  Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

universe u

variable {C : Type u} [CompleteBooleanAlgebra C]

local notation "joins" => fun f : ℕ → _ => ⨆ n, f n
local notation "joinLUB" => fun _ => isLUB_iSup
local instance traceIdeal (e : C) : CompleteBooleanAlgebra (Iic e) :=
  principalIdealCompleteBooleanAlgebra e

theorem restrictBooleanSubalgebra_restrict {c d e : C} (hcd : c ≤ d) (hde : d ≤ e)
    (H : BooleanSubalgebra (Iic e)) :
    restrictBooleanSubalgebra hcd (restrictBooleanSubalgebra hde H) =
      restrictBooleanSubalgebra (hcd.trans hde) H := by
  have he (x : Iic e) :
      relativeEventRestriction hcd (relativeEventRestriction hde x) =
        relativeEventRestriction (hcd.trans hde) x := by
    apply Subtype.ext
    simp only [relativeEventRestriction_val, ← inf_assoc, inf_eq_left.mpr hcd]
  apply le_antisymm
  · intro b
    rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, (he x).symm⟩
  · intro b
    rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, he x⟩

theorem restrictBooleanSubalgebra_sSup_mem {d e : C} (h : d ≤ e)
    (H : BooleanSubalgebra (Iic e)) (hH : ∀ T : Set (Iic e), T ⊆ H → sSup T ∈ H)
    {T : Set (Iic d)} (hT : T ⊆ restrictBooleanSubalgebra h H) :
    sSup T ∈ restrictBooleanSubalgebra h H := by
  let j := relativeEventRestriction h
  let U : Set (Iic e) := {b | b ∈ H ∧ j b ∈ T}
  have himg : j '' U = T := by
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hx.2
    · intro x hx
      obtain ⟨b, hb, rfl⟩ := hT hx
      exact ⟨b, ⟨hb, hx⟩, rfl⟩
  exact ⟨sSup U, hH U (fun _ hb => hb.1), (relativeEventRestriction_sSup h U).trans
    (congrArg sSup himg)⟩

namespace BooleanNakanoSpace

variable {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}

local notation "X" => BooleanNakanoSpace μ p
local notation "σ" => fun x : X => booleanScalarSupport joins joinLUB x.scalar

/-- The two global traces agree below the support of any vector in the
parameter band, and this common trace has all the original joins. -/
theorem parameterRatioAlgebra_traces_on_supportedVector (S : Set X) {K : Set ℝ}
    (hK : MeasurableSet K)
    (hp : (booleanScalarEvaluation joins joinLUB p.scalar).value K hK = ⊤)
    (a : X) (he : σ a ≤ parameterSupport S) :
    restrictBooleanSubalgebra he (parameterRatioAlgebra S hK) =
      restrictBooleanSubalgebra he (completeParameterRatioAlgebra S hK) ∧
    ∀ T : Set (Iic (σ a)), T ⊆ restrictBooleanSubalgebra he (parameterRatioAlgebra S hK) →
      sSup T ∈ restrictBooleanSubalgebra he (parameterRatioAlgebra S hK) := by
  obtain ⟨b, hb, hb₀, hcover, _⟩ := exists_parameterCoveringAnchor S (fun _ : Unit => a) (fun _ => he)
  have hab := hcover ()
  change a ∈ principalBand b at hab
  rw [principalBand_eq_supportBand, mem_eventBand_iff] at hab
  have hs := anchorSupport_le_parameterSupport hb
  obtain ⟨hσ, hc⟩ := parameterRatioAlgebra_restrictions S hK hp b hb hb₀
  rw [← restrictBooleanSubalgebra_restrict hab hs (parameterRatioAlgebra S hK),
    ← restrictBooleanSubalgebra_restrict hab hs (completeParameterRatioAlgebra S hK), hσ, hc]
  exact ⟨rfl, fun _ hT => restrictBooleanSubalgebra_sSup_mem hab (supportRatioAlgebra S b)
    (fun _ => supportRatioAlgebra_sSup_mem S b) hT⟩

variable {L : LanguageParameters} {K : CompactNakanoRange}
  (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀) (A : ∀ r, Set (ClosedBall (BooleanNakanoSpace μ p) r))

local notation "M" => originalBallStructure (m := μ) L hp
local notation "P" => (M).toPrestructure
local notation "Θ" => cutModular (m := μ) (p := p)
local notation "hb" => cutModular_toReal_le_modularBound (m := μ) L hp
local notation "hd" => abs_cutModular_toReal_sub_le_on_ball (m := μ) L hp
local notation "S" => realBallParameters A
local notation "H" => parameterRatioAlgebra S K.compact.measurableSet
local notation "D" => realDefinableClosure («Θ» := Θ) (hbound := hb) (hdiff := hd) A

/-- The definable vectors already form a closed sublattice. -/
theorem generated_realDefinableClosure_eq
    {κ : Cardinal.{u}} (hsat : IsSaturated P κ) (hhom : IsStronglyHomogeneous M κ)
    (hκ : Cardinal.aleph0 ≤ κ) (hA : Cardinal.mk (Σ r, LiftedSubsetNames M A r) < κ) :
    (ClosedBanachSublattice.generated D : Set X) = D := by
  let F := fixedRealSublattice («Θ» := Θ) (hbound := hb) (hdiff := hd) A
  have hD : D = (F : Set X) := realDefinableClosure_eq_fixedRealSublattice hsat hhom hκ A hA
  rw [hD]
  exact le_antisymm (ClosedBanachSublattice.generated_minimal F (fun _ hx => hx))
    (ClosedBanachSublattice.subset_generated (F : Set X))

/-- The support of a positive definable vector is in the original parameter
sigma algebra. This also includes the support of the zero vector. -/
theorem support_mem_parameterRatioAlgebra_of_realDefinableClosure
    (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    (hM : (atomlessCompactRangeTheory L K).Models P)
    (hfull : (booleanScalarEvaluation joins joinLUB p.scalar).value
      K.values K.compact.measurableSet = ⊤)
    {κ : Cardinal.{u}} (hsat : IsSaturated P κ) (hhom : IsStronglyHomogeneous M κ)
    (hκ : Cardinal.aleph0 < κ) (hA : Cardinal.mk (Σ r, LiftedSubsetNames M A r) < κ)
    (a : X) (ha₀ : 0 ≤ a) (ha : a ∈ D) :
    ∃ he : σ a ≤ parameterSupport S, (⟨σ a, he⟩ : Iic (parameterSupport S)) ∈ H := by
  have he := mem_eventBand_iff.mp
    (realDefinableClosure_subset_parameterBand hp hK hM hsat hκ A hhom hA ha)
  obtain ⟨b, hbs, hb₀, hcover, _⟩ := exists_parameterCoveringAnchor S (fun _ : Unit => a) (fun _ => he)
  have hab := hcover ()
  change a ∈ principalBand b at hab
  rw [principalBand_eq_supportBand, mem_eventBand_iff] at hab
  obtain ⟨x, hx, hcut⟩ := supportRatio_cut_mem_of_realDefinableClosure hp A hK hM hfull
    hsat hhom hκ hA b hb₀ hbs a ha 0
  have heq := congrArg Subtype.val hcut
  change σ b ⊓ x.1 = ((supportRatio b a).cut 0).1 at heq
  rw [supportRatio_cut_eq_support_posPart b a hb₀,
    Rat.cast_zero, zero_smul, sub_zero, show a⁺ = a from sup_eq_left.mpr ha₀,
    inf_eq_right.mpr hab] at heq
  refine ⟨he, ?_⟩
  have hmem := (H).inf_mem (support_mem_parameterRatioAlgebra S K.compact.measurableSet hfull hbs) hx
  exact (Subtype.ext heq : (⟨σ b, anchorSupport_le_parameterSupport hbs⟩ : Iic (parameterSupport S)) ⊓
    x = ⟨σ a, he⟩) ▸ hmem

end BooleanNakanoSpace
end
end NakanoLattices
