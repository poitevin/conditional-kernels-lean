import NakanoLattices.ParameterBands.RatioTrace

/-! Restrictions and arbitrary joins in the complete ratio algebra (Lemma 7.6). -/

namespace NakanoLattices.BooleanNakanoSpace

open GurarijBanachLattice Set

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joins" => fun a : ℕ → _ => ⨆ j, a j
local notation "joinLUB" => fun _ => isLUB_iSup
local instance completeRatioAlgebraRelative (e : C) : CompleteBooleanAlgebra (Iic e) :=
  principalIdealCompleteBooleanAlgebra e

variable {μ : BooleanSigmaMeasureData C (fun a : ℕ → C => ⨆ j, a j)}
  {p : BooleanNakanoExponent (fun a : ℕ → C => ⨆ j, a j) (fun _ => isLUB_iSup)}

local notation "X" => BooleanNakanoSpace μ p
local notation "σ" => fun x : X => booleanScalarSupport joins joinLUB x.scalar

private abbrev PositiveAnchor (S : Set X) :=
  {a : X // a ∈ ClosedBanachSublattice.generated S ∧ 0 ≤ a ∧ a ≠ 0}

private def positiveAnchorEvent (A : Set X) (a : PositiveAnchor (μ := μ) (p := p) A) :
    Iic (parameterSupport A) :=
  ⟨σ a.1, anchorSupport_le_parameterSupport (A := A) (a := a.1) a.2.1⟩

private theorem iSup_positiveAnchorEvents (A : Set X) :
    (⨆ a : PositiveAnchor (μ := μ) (p := p) A, positiveAnchorEvent A a) =
      (⊤ : Iic (parameterSupport A)) := by
  apply Subtype.ext
  rw [Set.Iic.coe_iSup]
  change (⨆ a : PositiveAnchor (μ := μ) (p := p) A, σ a.1) = parameterSupport (μ := μ) (p := p) A
  refine le_antisymm (iSup_le fun a => (positiveAnchorEvent A a).2) ?_
  change (⨆ b : A, σ b.1) ≤ ⨆ a : PositiveAnchor (μ := μ) (p := p) A, σ a.1
  apply iSup_le
  intro b
  by_cases h : b.1 = 0
  · have hz : σ b.1 = ⊥ := by
      change booleanScalarSupport joins joinLUB b.1.scalar = ⊥
      rw [h, booleanScalarSupport_eq_abs_cut_zero, ← scalar_abs, abs_zero, scalar_zero,
        booleanScalarConst_cut]
      simp
    rw [hz]
    exact bot_le
  · have hb := ClosedBanachSublattice.subset_generated A b.2
    have hn : |b.1| ≠ 0 := by
      intro hn
      apply h
      apply norm_eq_zero.mp
      rw [← norm_abs_eq_norm b.1, hn, norm_zero]
    let a : PositiveAnchor (μ := μ) (p := p) A :=
      ⟨|b.1|, (ClosedBanachSublattice.generated A).latticeAbs_mem hb, abs_nonneg _, hn⟩
    have hs : σ b.1 = σ a.1 := by
      change booleanScalarSupport joins joinLUB b.1.scalar =
        booleanScalarSupport joins joinLUB (|b.1|).scalar
      simp only [booleanScalarSupport_eq_abs_cut_zero, ← scalar_abs, abs_abs]
    rw [hs]
    exact le_iSup (fun x : PositiveAnchor (μ := μ) (p := p) A => σ x.1) a

variable {K : Set ℝ}

private theorem inf_positiveAnchorEvent_mem_of_trace (A : Set X)
    (hK : MeasurableSet K)
    (hp : (booleanScalarEvaluation joins joinLUB p.scalar).value K hK = ⊤)
    (c : Iic (parameterSupport A)) (a : PositiveAnchor (μ := μ) (p := p) A)
    (h : relativeEventRestriction (anchorSupport_le_parameterSupport (a := a.1) a.2.1) c ∈
      restrictBooleanSubalgebra (anchorSupport_le_parameterSupport (A := A) (a := a.1) a.2.1)
        (parameterRatioAlgebra A hK)) :
    c ⊓ positiveAnchorEvent A a ∈ parameterRatioAlgebra A hK := by
  obtain ⟨b, hb, he⟩ := h
  have hinf : b ⊓ positiveAnchorEvent A a = c ⊓ positiveAnchorEvent A a := by
    apply Subtype.ext
    have hval := congrArg Subtype.val he
    change σ a.1 ⊓ b.1 = σ a.1 ⊓ c.1 at hval
    change b.1 ⊓ σ a.1 = c.1 ⊓ σ a.1
    simpa only [inf_comm] using hval
  rw [← hinf]
  exact (parameterRatioAlgebra A hK).inf_mem hb (support_mem_parameterRatioAlgebra A hK hp a.2.1)

private theorem trace_mem_of_mem_complete (A : Set X)
    (hK : MeasurableSet K)
    (hp : (booleanScalarEvaluation joins joinLUB p.scalar).value K hK = ⊤)
    (c : Iic (parameterSupport A)) (hc : c ∈ completeParameterRatioAlgebra A hK)
    (a : X) (ha : a ∈ ClosedBanachSublattice.generated A) (ha₀ : 0 ≤ a) :
    relativeEventRestriction (anchorSupport_le_parameterSupport ha) c ∈
      restrictBooleanSubalgebra (anchorSupport_le_parameterSupport ha) (parameterRatioAlgebra A hK) := by
  obtain ⟨h₁, h₂⟩ := parameterRatioAlgebra_restrictions A hK hp a ha ha₀
  rw [h₁, ← h₂]
  exact ⟨c, hc, rfl⟩

private theorem exists_join_of_trace_mem (A : Set X)
    (hK : MeasurableSet K)
    (hp : (booleanScalarEvaluation joins joinLUB p.scalar).value K hK = ⊤)
    (c : Iic (parameterSupport A))
    (hc : ∀ (a : X) (ha : a ∈ ClosedBanachSublattice.generated A), 0 ≤ a → a ≠ 0 →
      relativeEventRestriction (anchorSupport_le_parameterSupport ha) c ∈
        restrictBooleanSubalgebra (anchorSupport_le_parameterSupport ha) (parameterRatioAlgebra A hK)) :
    ∃ T : Set (Iic (parameterSupport A)), T ⊆ parameterRatioAlgebra A hK ∧ sSup T = c := by
  let f (a : PositiveAnchor (μ := μ) (p := p) A) := c ⊓ positiveAnchorEvent A a
  refine ⟨range f, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact inf_positiveAnchorEvent_mem_of_trace A hK hp c a (hc a.1 a.2.1 a.2.2.1 a.2.2.2)
  · rw [sSup_range]
    change (⨆ a : PositiveAnchor (μ := μ) (p := p) A, c ⊓ positiveAnchorEvent A a) = c
    rw [← inf_iSup_eq, iSup_positiveAnchorEvents, inf_top_eq]

/-- The complete ratio algebra consists of all ambient joins of
subfamilies of the sigma ratio algebra. -/
theorem mem_completeParameterRatioAlgebra_iff_sSup (A : Set X)
    (hK : MeasurableSet K)
    (hp : (booleanScalarEvaluation joins joinLUB p.scalar).value K hK = ⊤)
    (c : Iic (parameterSupport A)) :
    c ∈ completeParameterRatioAlgebra A hK ↔
      ∃ T : Set (Iic (parameterSupport A)), T ⊆ parameterRatioAlgebra A hK ∧ sSup T = c := by
  constructor
  · intro hc
    exact exists_join_of_trace_mem A hK hp c fun a ha ha₀ _ =>
      trace_mem_of_mem_complete A hK hp c hc a ha ha₀
  · rintro ⟨T, hT, rfl⟩
    exact completeParameterRatioAlgebra_sSup_mem A hK
      (hT.trans (parameterRatioAlgebra_le_complete A hK))

/-- Membership in the complete algebra is equivalent to membership in the
sigma algebra after restriction to every nonzero positive anchor's support. -/
theorem mem_completeParameterRatioAlgebra_iff_restrictions (A : Set X)
    (hK : MeasurableSet K)
    (hp : (booleanScalarEvaluation joins joinLUB p.scalar).value K hK = ⊤)
    (c : Iic (parameterSupport A)) :
    c ∈ completeParameterRatioAlgebra A hK ↔
      ∀ (a : X) (ha : a ∈ ClosedBanachSublattice.generated A), 0 ≤ a → a ≠ 0 →
        relativeEventRestriction (anchorSupport_le_parameterSupport ha) c ∈
          restrictBooleanSubalgebra (anchorSupport_le_parameterSupport ha)
            (parameterRatioAlgebra A hK) := by
  constructor
  · exact fun hc a ha ha₀ _ => trace_mem_of_mem_complete A hK hp c hc a ha ha₀
  · intro hc
    exact (mem_completeParameterRatioAlgebra_iff_sSup A hK hp c).mpr
      (exists_join_of_trace_mem A hK hp c hc)

end
end NakanoLattices.BooleanNakanoSpace
