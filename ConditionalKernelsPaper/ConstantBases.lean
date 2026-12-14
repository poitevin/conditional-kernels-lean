import ConditionalKernelsPaper.ConstantBernoulli
import ConditionalKernelsPaper.Opening
import NakanoLattices.CanonicalBases.ExponentRegionBases
import NakanoLattices.ParameterBands.PositiveGeneratorIsometry

/-! The constant-exponent specialization of Propositions 9.8 and 9.9. -/
namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing ContinuousLogic ContinuousLogic.CompleteTypeSpace
  GurarijBanachLattice MeasureTheory Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000

universe u
variable {C : Type u} [CompleteBooleanAlgebra C]
  {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}
  {K : CompactNakanoRange}
  (hfull : (booleanScalarEvaluation (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)
    p.scalar).value K.values K.compact.measurableSet = ⊤)
  (hconst : K.values.Subsingleton)

local notation "X" => BooleanNakanoSpace μ p
local notation "j" => fun f : ℕ → _ => ⨆ n, f n
local notation "lub" => fun _ => isLUB_iSup
local notation "Θ" => cutModular (m := μ) (p := p)
local notation "Law[" a "]" => booleanExponentDistribution j lub μ (a).scalar p.scalar K.values
local instance constantBaseIdeal (e : C) : CompleteBooleanAlgebra (Iic e) :=
  principalIdealCompleteBooleanAlgebra e

include hfull hconst

/-- The weighted exponent law puts its whole mass at the unique exponent. -/
theorem constant_exponent_law (a : X) (p₀ : K.values) :
    Law[a] = Θ a • Measure.dirac p₀ := by
  apply Measure.ext
  intro E _
  rcases E.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
  · simp
  · have hE : E = univ := eq_univ_of_forall fun x =>
      (show q = x from Subtype.ext (hconst q.2 x.2)) ▸ hq
    rw [hE, booleanExponentDistribution_univ j lub μ a.scalar p.scalar
      K.compact.measurableSet K.one_le hfull, Measure.smul_apply, Measure.dirac_apply_of_mem
      (mem_univ p₀), smul_eq_mul, mul_one]

variable {L : LanguageParameters} (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)
  (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
  (hM : (atomlessCompactRangeTheory L K).Models (originalBallStructure (m := μ) L hp).toPrestructure)
  {κ : Cardinal.{u}} (hsat : IsSaturated (originalBallStructure (m := μ) L hp).toPrestructure κ)
  (hκ : Cardinal.aleph0 < κ) (hhom : IsStronglyHomogeneous (originalBallStructure (m := μ) L hp) κ)

local notation "M" => originalBallStructure (m := μ) L hp
local notation "P" => (M).toPrestructure
local notation "bound" => cutModular_toReal_le_modularBound (m := μ) L hp
local notation "diffBound" => abs_cutModular_toReal_sub_le_on_ball (m := μ) L hp
local notation "dcl[" A "]" =>
  realDefinableClosure («Θ» := Θ) (hbound := bound) (hdiff := diffBound) A
local notation "names[" V "]" => ballParametersOfVectors V
local notation "A[" a "]" => names[({a} : Set X)]
local notation "line[" a "]" => (Submodule.span ℝ ({a} : Set X) : Set X)

include hK hM hsat hκ hhom

/-- In Proposition 9.8 every exponent function is constant almost everywhere
for the point mass, so the image of the generator isometry is the real line ℝa. -/
theorem constant_singleton_closure (a : X) (ha : 0 ≤ a) : dcl[A[a]] = line[a] := by
  let p₀ : K.values := ⟨K.lower, K.isLeast_lower.1⟩
  have hg (g : K.values → ℝ) : (fun _ => g p₀) =ᵐ[Law[a]] g := by
    rw [constant_exponent_law hfull hconst a p₀]
    apply Measure.ae_smul_measure
    simp
  have hsmall := singletonBallParameters_small hp hκ a
  have hsingle := realBallParameters_ballParametersOfVectors ({a} : Set X)
  apply Set.Subset.antisymm
  · rw [← range_positiveGeneratorIsometry_eq_realDefinableClosure a hfull hp A[a] ha
      hsingle hK hM hsat hhom hκ hsmall]
    rintro _ ⟨g, rfl⟩
    change positiveGeneratorVector a hfull g ∈ Submodule.span ℝ ({a} : Set X)
    refine Submodule.mem_span_singleton.mpr ⟨g.1 p₀, ?_⟩
    have hr : supportRatio a (g.1 p₀ • a) = supportRatio a (positiveGeneratorVector a hfull g) := by
      rw [supportRatio_smul, supportRatio_anchor, booleanScalarSmul_const, mul_one,
        booleanScalarConst_coordinate j lub
          (positiveGeneratorExponentCoordinate a K.compact.measurableSet hfull),
        positiveGeneratorVector_ratio]
      exact (positiveGeneratorExponentFunction_eq_iff a K.compact.measurableSet hfull _ _).mpr (hg g.1)
    have he := principalProjection_eq_of_supportRatio_eq a _ _ hr
    rwa [eventProjection_smul, (eventProjection_eq_self_iff _ a).mpr le_rfl,
      (eventProjection_eq_self_iff _ _).mpr (positiveGeneratorVector_support_le a hfull g)] at he
  · rw [← generated_nonnegative_singleton_eq_span a ha]
    simpa only [hsingle] using
      generated_realBallParameters_subset_realDefinableClosure hsat hhom hκ.le A[a] hsmall

/-- By Proposition 9.9 the definably closed subsets correspond to the
events of the conditioning algebra on the support of a, here just ⊥ and ⊤. -/
theorem constant_closed_bases_iff (a : X) (ha : 0 ≤ a) (V : Set X) :
    (V ⊆ dcl[A[a]] ∧ dcl[names[V]] = V) ↔ V = {(0 : X)} ∨ V = line[a] := by
  let H := supportRatioAlgebra ({a} : Set X) a
  let Φ := singletonExponentEventBasesOrderIso hp hK hM hfull hsat hκ hhom a ha
  let e₀ : H := ⟨⊥, H.bot_mem⟩
  let e₁ : H := ⟨⊤, H.top_mem⟩
  have h₀ : (Φ e₀).1 = {(0 : X)} := by
    change dcl[A[eventProjection (⊥ : C) a]] = _
    rw [eventProjection_eq_zero_iff.mpr (bot_inf_eq _),
      constant_singleton_closure hfull hconst hp hK hM hsat hκ hhom 0 le_rfl,
      Submodule.span_zero_singleton]
    rfl
  have h₁ : (Φ e₁).1 = line[a] := by
    change dcl[A[eventProjection (booleanScalarSupport j lub a.scalar) a]] = _
    rw [(eventProjection_eq_self_iff _ a).mpr le_rfl]
    exact constant_singleton_closure hfull hconst hp hK hM hsat hκ hhom a ha
  rw [← h₀, ← h₁]
  constructor
  · intro hV
    obtain ⟨e, he⟩ := Φ.surjective ⟨V, hV⟩
    have h : V = (Φ e).1 := congrArg Subtype.val he.symm
    rcases constant_singleton_algebra hfull hconst e.1 e.2 with hbot | htop
    · left
      rwa [show e = e₀ from Subtype.ext hbot] at h
    · right
      rwa [show e = e₁ from Subtype.ext htop] at h
  · rintro (rfl | rfl)
    · exact (Φ e₀).2
    · exact (Φ e₁).2

/-- The least real definably closed nondividing base of a finite tuple
over dcl(a) is either zero or the whole line. -/
theorem constant_least_real_base (a : X) (ha : 0 ≤ a)
    (hD : Cardinal.mk (Σ r, LiftedSubsetNames M (definableClosure M A[a]) r) < κ)
    {n : ℕ} {Γ : Context (nakanoSignature L) n} (v : (P).Assignment Γ) :
    let W := dcl[fullTermSliceParameters hp A[a] v]
    IsLeast {V : Set X | V ⊆ dcl[A[a]] ∧ dcl[names[V]] = V ∧
      DoesNotDivideOverInExtensions (liftedSubsetParameter M names[V])
        (realizedType P (liftedSubsetParameter M (definableClosure M A[a])) v)} W ∧
      (W = {(0 : X)} ∨ W = line[a]) := by
  intro W
  have h := isLeast_realDefinablyClosed_nondividingBase hp hK hM hfull hsat hκ hhom
    (singletonBallParameters_small hp hκ a) hD v
  exact ⟨h, (constant_closed_bases_iff hfull hconst hp hK hM hsat hκ hhom a ha W).mp
    ⟨h.1.1, h.1.2.1⟩⟩

end
end NakanoLattices.BooleanNakanoSpace
