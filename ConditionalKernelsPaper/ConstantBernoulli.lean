import ConditionalKernelsPaper.BernoulliPartition
import ConditionalKernelsPaper.WeightedLaws

/-! The constant-exponent example at the start of §6. Naming a component
splits the conditioning algebra into exactly two atoms. -/

namespace NakanoLattices.BooleanNakanoSpace
open BernoulliPartition Set
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000

universe u
variable {C : Type u} [CompleteBooleanAlgebra C]
  {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}
  {a : BooleanNakanoSpace μ p}
local notation "j" => fun f : ℕ → _ => ⨆ n, f n
local notation "lub" => fun _ => isLUB_iSup
local notation "X" => BooleanNakanoSpace μ p
local notation "σ" => booleanScalarSupport j lub
local notation "evt" => Iic (σ a.scalar)
local instance constantIdeal (s : C) : CompleteBooleanAlgebra (Iic s) :=
  principalIdealCompleteBooleanAlgebra s
local notation "ν" => conditionalScaleSupportMeasure a
local notation "Θ" => cutModular a
local notation "part[" b "]" => eventProjection (b).1 a
local notation "A" => ({a} : Set X)
local notation "B[" b "]" => ({part[b],a} : Set X)
local notation "H[" b "]" => supportRatioAlgebra B[b] a
local notation "fair" => booleanScalarConst j lub (1/2)

private theorem total (a : X) : (conditionalScaleSupportMeasure a).mass ⊤ = cutModular a :=
  weightOn_mass_support a

private theorem total_ne_zero (ha : a ≠ 0) : (ν).mass ⊤ ≠ 0 := by
  rw [total]
  intro h
  exact ha (BooleanNakanoSpace.ext ((booleanNakanoModular_eq_zero_iff j lub μ p.scalar
    p.one_le_lower p.full a.scalar).mp h))

/-- The two quarter-mass tests of §6, in the relative Boolean algebra. -/
def QuarterMasses (a : X) (E F : Iic (σ a.scalar)) : Prop :=
  (conditionalScaleSupportMeasure a).mass (F ⊓ E) = cutModular a / 4 ∧
  (conditionalScaleSupportMeasure a).mass (F ⊓ Eᶜ) = cutModular a / 4

private theorem split_on_support (a : X)
    (hsplit : ∀ z : C, z ≠ ⊥ → ∃ y, ⊥ < y ∧ y < z)
    (z : Iic (σ a.scalar)) (hz : z ≠ ⊥) : ∃ y, ⊥ < y ∧ y < z := by
  obtain ⟨y,hy,hyz⟩ := hsplit z.1 (fun h => hz (Subtype.ext h))
  exact ⟨⟨y,hyz.le.trans z.2⟩,hy,hyz⟩

theorem exists_quarter_copy (hsplit : ∀ z : C, z ≠ ⊥ → ∃ y, ⊥ < y ∧ y < z)
    (E : evt) (hE : (ν).mass E = Θ / 2) : ∃ F, QuarterMasses a E F := by
  unfold QuarterMasses
  rw [← total] at hE ⊢
  exact exists_quarters ν (conditionalScaleSupportMeasure_finite a) (split_on_support a hsplit) hE

/-- Choose E by halving the entire support. Then choose F by halving the
two cells separately. No probability-space presentation is required. -/
theorem exists_constant_bernoulli_pair (a : X)
    (hsplit : ∀ z : C, z ≠ ⊥ → ∃ y, ⊥ < y ∧ y < z) :
    ∃ E F, (conditionalScaleSupportMeasure a).mass E = cutModular a / 2 ∧ QuarterMasses a E F := by
  obtain ⟨E,_,hE⟩ := exists_subevent_mass_eq j lub (conditionalScaleSupportMeasure a)
    (split_on_support a hsplit) (conditionalScaleSupportMeasure_finite a).lt_top ENNReal.half_le_self
  rw [total] at hE
  obtain ⟨F,hF⟩ := exists_quarter_copy hsplit E hE
  exact ⟨E,F,hE,hF⟩

theorem quarter_copy_ne (ha : a ≠ 0) {E F : evt} (h : QuarterMasses a E F) :
    part[F] ≠ part[E] := by
  intro he
  have hfe : F = E := by
    apply Subtype.ext
    have hs := congrArg (fun x : X => σ x.scalar) he
    dsimp only at hs
    rwa [support_eventProjection, support_eventProjection, inf_eq_left.mpr F.2, inf_eq_left.mpr E.2] at hs
  subst F
  have hz := h.2
  rw [inf_compl_eq_bot, ((ν).mass_eq_zero_iff _).mpr rfl, ← total] at hz
  exact (ENNReal.div_ne_zero.mpr ⟨total_ne_zero ha, by norm_num⟩) hz.symm

theorem quarter_copy_half {E F : evt} (h : QuarterMasses a E F) : (ν).mass F = Θ / 2 := by
  unfold QuarterMasses at h
  rw [← total] at h ⊢
  exact mass_of_quarters ν h.1 h.2

theorem fair_event_proper (ha : a ≠ 0) (E : evt) (hE : (ν).mass E = Θ / 2) :
    E ≠ ⊥ ∧ Eᶜ ≠ ⊥ := by
  rw [← total] at hE
  have hpos := (ENNReal.half_pos (total_ne_zero ha)).ne'
  exact ⟨((ν).mass_eq_zero_iff E).not.mp (hE ▸ hpos),
    ((ν).mass_eq_zero_iff Eᶜ).not.mp
      ((complement_half ν (conditionalScaleSupportMeasure_finite a) hE).trans_ne hpos)⟩

private theorem cell_mem (E : evt) : E ∈ H[E] := by
  have h : (supportRatio a part[E]).cut 0 ∈ H[E] :=
    subset_booleanSigmaClosure (Or.inr ⟨_,mem_insert _ _,0,rfl⟩)
  simpa [supportRatio_anchorComponent] using h

variable {K : CompactNakanoRange}
  (hfull : (booleanScalarEvaluation (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup) p.scalar).value
    K.values K.compact.measurableSet = ⊤)
  (hconst : K.values.Subsingleton)
include hfull hconst

/-- With singleton exponent range, every exponent event is empty or full. -/
theorem constant_singleton_algebra (z : evt) (hz : z ∈ supportRatioAlgebra A a) :
    z = ⊥ ∨ z = ⊤ := by
  obtain ⟨D,hD,rfl⟩ := (mem_supportRatioAlgebra_singleton_iff_exponentEvent a
    K.compact.measurableSet hfull z).mp hz
  let γ := positiveGeneratorExponentCoordinate a K.compact.measurableSet hfull
  rcases D.eq_empty_or_nonempty with he | ⟨x,hx⟩
  · subst D
    exact Or.inl γ.map_empty
  · have he : D = univ := eq_univ_of_forall fun y =>
      (show x = y from Subtype.ext (hconst x.2 y.2)) ▸ hx
    subst D
    exact Or.inr γ.map_univ

private theorem cells_whole (E D : evt) (h : E ∈ wholeCell D) : H[E] ≤ wholeCell D := by
  have hle : supportRatioAlgebra A a ≤ wholeCell D := by
    intro z hz
    rcases constant_singleton_algebra hfull hconst z hz with rfl|rfl
    · exact BooleanSubalgebra.bot_mem
    · exact BooleanSubalgebra.top_mem
  apply booleanSigmaClosure_le (wholeCell_closed D)
  rintro _ (⟨q,rfl⟩ | ⟨x,hx,q,rfl⟩)
  · exact hle (subset_booleanSigmaClosure (Or.inl (mem_range_self q)))
  · rcases hx with rfl | hx
    · rw [supportRatio_anchorComponent, booleanScalarIndicator_cut]
      split_ifs
      · exact BooleanSubalgebra.top_mem
      · exact h
      · exact BooleanSubalgebra.bot_mem
    · exact hle (subset_booleanSigmaClosure (Or.inr ⟨_,hx,q,rfl⟩))

/-- The atoms of the actual ratio algebra over {a,u}. -/
theorem constant_bernoulli_atoms (ha : a ≠ 0) (E : evt) (hE : (ν).mass E = Θ / 2) :
    E ∈ H[E] ∧ Eᶜ ∈ H[E] ∧ ∀ z : H[E], IsAtom z ↔ z.1 = E ∨ z.1 = Eᶜ := by
  obtain ⟨h₀,h₁⟩ := fair_event_proper ha E hE
  exact ⟨cell_mem E, (H[E]).compl_mem (cell_mem E),
    atoms (cell_mem E) h₀ h₁ (cells_whole hfull hconst E E (Or.inl le_rfl))
      (cells_whole hfull hconst E Eᶜ (Or.inr (by simp)))⟩

/-- The constant-exponent calculation of Example 1.2 for arbitrary E. -/
theorem constant_component_probability (ha : a ≠ 0) (E : evt) :
    componentProbability A a E = booleanScalarConst j lub (((ν).mass E / Θ).toReal) := by
  rw [← total]
  have ht := conditionalScaleSupportMeasure_finite a
  have hn := total_ne_zero ha
  have hle : (ν).mass E / (ν).mass ⊤ ≤ 1 := by
    rw [ENNReal.div_le_iff hn ht, one_mul]
    exact booleanMeasureMass_mono j lub ν le_top
  refine paper_constant_probability _ _ _ _ _ ENNReal.toReal_nonneg
    ((ENNReal.toReal_mono ENNReal.one_ne_top hle).trans_eq ENNReal.toReal_one) ?_
  intro z hz
  rcases constant_singleton_algebra hfull hconst z hz with rfl|rfl
  · simp [((ν).mass_eq_zero_iff ⊥).mpr rfl]
  · rw [top_inf_eq, ENNReal.ofReal_toReal (hle.trans_lt ENNReal.one_lt_top).ne,
      ENNReal.div_mul_cancel hn ht]

theorem constant_component_half (E : evt) (hE : (ν).mass E = Θ / 2) :
    componentProbability A a E = fair := by
  apply (booleanEventProbability_eq_half_iff _ _ _ _ _).mpr
  intro z hz
  rcases constant_singleton_algebra hfull hconst z hz with rfl|rfl
  · simp [((ν).mass_eq_zero_iff ⊥).mpr rfl]
  · rw [top_inf_eq, hE, total, ← ENNReal.mul_div_right_comm, one_mul]

/-- The law over B is fair precisely when F bisects both atoms. -/
theorem constant_probability_iff_quarters (E F : evt) (hE : (ν).mass E = Θ / 2) :
    componentProbability B[E] a F = fair ↔ QuarterMasses a E F := by
  unfold QuarterMasses
  rw [← total] at hE ⊢
  exact half_iff_quarters ν (conditionalScaleSupportMeasure_finite a) hE _ _ (cell_mem E)
    (cells_whole hfull hconst E E (Or.inl le_rfl))
    (cells_whole hfull hconst E Eᶜ (Or.inr (by simp))) F

/-- The criterion holds for the full conditional law, i.e. every bounded Borel test. -/
theorem constant_extension_iff_quarters (E F : evt) (hE : (ν).mass E = Θ / 2) :
    SupportConditionalLawAgreement A B[E] a (fun _ : Fin 1 => part[E]) (fun _ => part[F]) ↔
      QuarterMasses a E F := by
  rw [component_law_iff, constant_component_half hfull hconst E hE, eq_comm]
  exact constant_probability_iff_quarters hfull hconst E F hE

/-- Naming u changes its mass at one to the indicator of E. The law of
v remains the fair Bernoulli law for all bounded Borel tests. -/
theorem constant_bernoulli_laws (E F : evt) (hE : (ν).mass E = Θ / 2) (hF : QuarterMasses a E F) :
    componentProbability A a E = fair ∧ componentProbability A a F = fair ∧
    componentProbability B[E] a E = booleanScalarIndicator j lub E ∧
    componentProbability B[E] a F = fair ∧
    SupportConditionalLawAgreement A B[E] a (fun _ : Fin 1 => part[F]) (fun _ => part[F]) := by
  have hA := constant_component_half hfull hconst F (quarter_copy_half hF)
  have hB := (constant_probability_iff_quarters hfull hconst E F hE).mpr hF
  exact ⟨constant_component_half hfull hconst E hE, hA, component_probability_named (by simp),
    hB, component_law_iff.mpr (hA.trans hB.symm)⟩

end
end NakanoLattices.BooleanNakanoSpace
