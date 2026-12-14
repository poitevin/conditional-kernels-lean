import ConditionalKernelsPaper.ConstantBernoulli
import ConditionalKernelsPaper.WeightedTypes

/-! The equal types of §6 and the slices before and after naming u in §9. -/
namespace NakanoLattices.BooleanNakanoSpace
open ConditionalKernelsNondividing ContinuousLogic ContinuousLogic.CompleteTypeSpace
  GurarijBanachLattice Nakano.ContinuousLogic Set
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1600000

universe u
variable {C : Type u} [CompleteBooleanAlgebra C]
  {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}
  {L : LanguageParameters} (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)
  {K : CompactNakanoRange} (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
  (hM : (atomlessCompactRangeTheory L K).Models (originalBallStructure (m := μ) L hp).toPrestructure)
  (hfull : (booleanScalarEvaluation (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup) p.scalar).value
    K.values K.compact.measurableSet = ⊤)
  (hconst : K.values.Subsingleton)
  {κ : Cardinal.{u}} (hsat : IsSaturated (originalBallStructure (m := μ) L hp).toPrestructure κ)
  (hκ : Cardinal.aleph0 < κ) (hhom : IsStronglyHomogeneous (originalBallStructure (m := μ) L hp) κ)
  {r : BallRadius} (a : ClosedBall (BooleanNakanoSpace μ p) r) (ha : 0 ≤ a.1)

local instance sliceIdeal (s : C) : CompleteBooleanAlgebra (Iic s) :=
  principalIdealCompleteBooleanAlgebra s
local notation "X" => BooleanNakanoSpace μ p
local notation "M" => originalBallStructure (m := μ) L hp
local notation "P" => (M).toPrestructure
local notation "σ" => fun x : X => booleanScalarSupport (fun f : ℕ → C => ⨆ n, f n)
  (fun _ => isLUB_iSup) x.scalar
local notation "evt" => Iic (σ a.1)
local notation "part[" b "]" => eventProjection (b).1 a.1
local notation "A" => ({a.1} : Set X)
local notation "B[" b "]" => ({part[b],a.1} : Set X)
local notation "ν" => conditionalScaleSupportMeasure a.1
local notation "Θ" => cutModular a.1
local notation "tp[" b "]" => realizedType P (liftedSubsetParameter M (ballParametersOfVectors A))
  (show (P).Assignment (fun _ : Fin 1 => r) from fun _ => projectBall (b).1 a)

include hK hM hfull hsat hκ hhom ha hconst

/-- Distinct components with the same complete type over a. -/
theorem constant_bernoulli_types (hne : a.1 ≠ 0) (E F : evt)
    (hE : (ν).mass E = Θ / 2) (hF : QuarterMasses a.1 E F) :
    tp[F] = tp[E] ∧ part[F] ≠ part[E] := by
  have h := constant_bernoulli_laws hfull hconst E F hE hF
  exact ⟨(component_type_iff hp hK hM hfull hsat hκ hhom a ha F E).mpr
    (h.2.1.trans h.1.symm), quarter_copy_ne hne hF⟩

omit hconst in
private theorem fair_slice (S : Set X) (haS : a.1 ∈ S) (hs : S.Countable) (b : evt)
    (h : componentProbability S a.1 b =
      booleanScalarConst (fun f : ℕ → evt => ⨆ n, f n) (fun _ => isLUB_iSup) (1/2))
    (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    conditionalSlice S part[b] t ht ht' = if t ≤ 1/2 then 0 else a.1 := by
  rw [component_slice_at_anchor hp hK hM hfull hsat hκ hhom a ha S haS hs b,
    paper_bernoulli_slice S a.1 b h]
  split_ifs <;> first | rfl | linarith

/-- At the boundary t=1/2 the lower quantile is zero. After naming u,
all its slices are u, and every slice of v stays unchanged. -/
theorem constant_bernoulli_slices (E F : evt) (hE : (ν).mass E = Θ / 2)
    (hF : QuarterMasses a.1 E F) (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    conditionalSlice A part[E] t ht ht' = (if t ≤ 1/2 then 0 else a.1) ∧
    conditionalSlice A part[F] t ht ht' = (if t ≤ 1/2 then 0 else a.1) ∧
    conditionalSlice B[E] part[E] t ht ht' = part[E] ∧
    conditionalSlice B[E] part[F] t ht ht' = conditionalSlice A part[F] t ht ht' := by
  obtain ⟨hu,hv,_,hv',_⟩ := constant_bernoulli_laws hfull hconst E F hE hF
  have hA := fair_slice hp hK hM hfull hsat hκ hhom a ha A (mem_singleton _) (countable_singleton _)
  have hB : a.1 ∈ B[E] := by simp
  have hS : (B[E]).Countable := (countable_singleton _).insert _
  have hvA := hA F hv t ht ht'
  refine ⟨hA E hu t ht ht', hvA, ?_, ?_⟩
  · rw [component_slice_at_anchor hp hK hM hfull hsat hκ hhom a ha B[E] hB hS E]
    exact component_slice_named_at (by simp) t ht ht'
  · exact (fair_slice hp hK hM hfull hsat hκ hhom a ha B[E] hB hS F hv' t ht ht').trans hvA.symm

/-- Before naming u, the supports of its slices join to the whole support
of a, strictly larger than the support of u. -/
theorem constant_bernoulli_supports (hne : a.1 ≠ 0) (E : evt) (hE : (ν).mass E = Θ / 2) :
    (⨆ t : Ioo (0 : ℝ) 1, σ (conditionalSlice A part[E] t.1 t.2.1 t.2.2)) = σ a.1 ∧
    σ part[E] = E.1 ∧ E.1 < σ a.1 := by
  have hs := fair_slice hp hK hM hfull hsat hκ hhom a ha A (mem_singleton _) (countable_singleton _)
    E (constant_component_half hfull hconst E hE)
  refine ⟨le_antisymm (iSup_le fun t => ?_) ?_,
    (support_eventProjection _ _).trans (inf_eq_left.mpr E.2), lt_of_le_of_ne E.2 ?_⟩
  · rw [hs]
    split
    · change booleanScalarSupport _ _ (0 : X).scalar ≤ _
      rw [booleanScalarSupport_eq_abs_cut_zero, ← scalar_abs, abs_zero, scalar_zero,
        booleanScalarConst_cut]
      simp
    · exact le_rfl
  · apply le_iSup_of_le (⟨3/4, by constructor <;> norm_num⟩ : Ioo (0:ℝ) 1)
    rw [hs, if_neg (by norm_num)]
  · intro he
    have ht : E = ⊤ := Subtype.ext he
    exact (fair_event_proper hne E hE).2 (by rw [ht,compl_top])

end
end NakanoLattices.BooleanNakanoSpace
