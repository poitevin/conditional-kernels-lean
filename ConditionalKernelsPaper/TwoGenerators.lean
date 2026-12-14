import ConditionalKernelsPaper.Model
import ConditionalKernelsPaper.IntervalLp
import NakanoLattices.CanonicalBases.SliceFamilies
import NakanoLattices.MeasureAlgebras.CoordinateNakanoSeparability

/-! The last example in §9. Rational upper cuts of t/1 generate the
Lebesgue measure algebra and give definability of the elementary image. -/
namespace NakanoLattices.IntervalLp

open BooleanNakanoSpace ConditionalKernelsNondividing ContinuousLogic
  GurarijBanachLattice MeasureTheory Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000

local notation "ρ" => (volume : Measure unitInterval)
local notation "β" => canonicalCoordinate ρ
local notation "j" => coordinateModelCountableSup ρ
local notation "lub" => coordinateModelCountableSup_isLUB ρ
local notation "mass" => coordinateModelMeasureData ρ
local instance intervalEvents : CompleteBooleanAlgebra (MeasureAlgebra ρ) := coordinateModelBooleanAlgebra ρ
local instance intervalBoolean : BooleanAlgebra (MeasureAlgebra ρ) := intervalEvents.toBooleanAlgebra
local instance intervalLattice : CompleteLattice (MeasureAlgebra ρ) := intervalEvents.toCompleteLattice
local instance intervalIdeal {D : Type} [CompleteBooleanAlgebra D] (s : D) :
    CompleteBooleanAlgebra (Iic s) := principalIdealCompleteBooleanAlgebra s

variable {p₀ : ℝ} (hp₀ : 1 ≤ p₀)
local notation "X" => Space hp₀
local notation "u" => unitVector hp₀
local notation "τ" => timeVector hp₀
local notation "supp" => booleanScalarSupport j lub (u).scalar

private theorem unit_nonneg : (0 : X) ≤ u := by
  apply scalar_le_iff.mp
  rw [scalar_zero, booleanScalarConst_coordinate j lub (β), unit_scalar]
  exact coordinateScalar_le_of_le j lub (β) _ _ _ _ (fun _ => zero_le_one)

private theorem unit_support : supp = ⊤ := by
  rw [unit_scalar]
  dsimp only
  rw [booleanScalarSupport_coordinate]
  simpa only [ne_eq, one_ne_zero, not_false_eq_true, setOf_true] using (β).map_univ

/-- On the full support of 1 the ratio t/1 is the given interval coordinate. -/
theorem time_ratio :
    supportRatio u τ = (coordinateScalar (supportEvaluation u (β)) (fun _ => isLUB_iSup)
      (Subtype.val : unitInterval → ℝ) measurable_subtype_coe).toRational := by
  rw [supportRatio_coordinate u (β) (fun _ => 1) Subtype.val measurable_const
    measurable_subtype_coe τ (unit_scalar hp₀).symm (time_scalar hp₀).symm]
  simp only [div_one]

/-- Any Boolean σ-subalgebra containing the rational cuts of t/1
contains every event of the Lebesgue measure algebra. -/
theorem ratio_cuts_generate (H : BooleanSubalgebra (Iic supp))
    (hH : IsCountableSupClosed (fun f : ℕ → Iic supp => ⨆ n, f n) H)
    (hcuts : ∀ r : ℚ, (supportRatio u τ).cut r ∈ H) (b : Iic supp) : b ∈ H := by
  obtain ⟨U, hU, he⟩ := canonicalCoordinate_generates ρ b.1
  have hm : MeasurableSet (Subtype.val '' U) :=
    (MeasurableEmbedding.subtype_coe (measurableSet_Icc : MeasurableSet unitInterval)).measurableSet_image.mpr hU
  rw [time_ratio] at hcuts
  have h := conditioning_coordinateValue_mem (conditionalScaleSupportMeasure u)
    (conditionalScaleSupportMeasure_finite u) H hH (supportEvaluation u (β))
    Subtype.val measurable_subtype_coe hcuts hm
  simp only [Set.preimage_image_eq _ Subtype.val_injective] at h
  have hb : (supportEvaluation u (β)).value U hU = b := by
    apply Subtype.ext
    change supp ⊓ (β).value U hU = b.1
    rw [he, inf_eq_right.mpr b.2]
  rwa [hb] at h

variable {L : LanguageParameters} (hL : (2 : ℝ≥0∞) ^ p₀ ≤ L.k₀)
local notation "S" => originalBallStructure (m := mass) (p := exponent hp₀) L hL

/-- The interval model embeds elementarily into a sufficiently saturated
model of the same constant-exponent theory. -/
theorem exists_embedding {N : Structure.{0,0,0,0} (nakanoSignature L)}
    [∀ r, CompleteSpace (N.Carrier r)] {κ : Cardinal.{0}}
    (hN : (atomlessCompactRangeTheory L (intervalRange (interval hp₀))).Models N.toPrestructure)
    (hsat : IsSaturated N.toPrestructure κ) (hκ : Cardinal.aleph0 < κ) :
    Nonempty (ElementaryEmbedding (S).toPrestructure N.toPrestructure) := by
  have hsep : TopologicalSpace.SeparableSpace X :=
    (⟨exponent hp₀, fun _ => p₀, measurable_const, rfl, fun _ => ⟨le_rfl, le_rfl⟩⟩ :
      FiniteCoordinateExponent ρ).cutSpace_separable
  exact separable_model_embedding hL (models hp₀ hL) hsep hN hsat hκ

variable {C : Type} [CompleteBooleanAlgebra C]
  {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {q : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}
  (hq : (2 : ℝ≥0∞) ^ q.upper ≤ L.k₀)
  (e : ElementaryEmbedding
    (originalBallStructure (m := coordinateModelMeasureData (volume : Measure unitInterval))
      (p := exponent hp₀) L hL).toPrestructure
    (originalBallStructure (m := μ) L hq).toPrestructure)
local notation "M" => originalBallStructure (m := μ) L hq
local notation "J" => originalIsometry e
local notation "Y" => BooleanNakanoSpace μ q
local notation "G" => ({J u, J τ} : Set Y)
local notation "A" => ballParametersOfVectors G

/-- In every ball sort, the definable closure of the images of 1 and t
is exactly the elementary image of real L^{p₀}([0,1]). -/
theorem image_eq_definableClosure
    {κ : Cardinal.{0}} (hsat : IsSaturated (M).toPrestructure κ)
    (hhom : IsStronglyHomogeneous (M) κ) (hκ : Cardinal.aleph0 < κ) (r : BallRadius) :
    range (e r) = definableClosure (M) A r := by
  have hA : Cardinal.mk (Σ s, LiftedSubsetNames (M) A s) < κ :=
    (Cardinal.mk_le_aleph0_iff.mpr (countable_liftedNames_ballParametersOfVectors hq G
      ((countable_singleton _).insert _))).trans_lt hκ
  have hreal : realBallParameters A = G := realBallParameters_ballParametersOfVectors _
  have hu := unit_nonneg hp₀
  have ha : 0 ≤ J u := (J).map_zero.symm.le.trans ((J).toLatticeLinearMap.monotone hu)
  have hgen : J u ∈ ClosedBanachSublattice.generated (realBallParameters A) :=
    ClosedBanachSublattice.subset_generated _ (by rw [hreal]; exact mem_insert _ _)
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    have hJ (z : X) : cutModular (J z) = cutModular z :=
      modular_latticeIsometryOfModularBallEmbedding _ _ _ _ _ _ e.toEmbedding
        (fun y => y.finite_modular.ne) (fun y => y.finite_modular.ne) z
    have hproj : eventProjection supp x.1 = x.1 := by
      rw [unit_support]
      exact (eventProjection_eq_self_iff _ _).mpr le_top
    have hband : J x.1 ∈ principalBand (J u) := by
      rw [principalBand_eq_supportBand, mem_eventBand_iff, ← eventProjection_eq_self_iff]
      exact (map_principalProjection (J) u x.1 hu).symm.trans (congrArg (J) hproj)
    -- Pull the conditioning algebra back along the embedding. It contains
    -- the cuts of t/1, so it contains every cut of x/1.
    have hf := realDefinableClosure_of_measurable_supportRatio hq hsat hhom hκ.le A hA
      measurableSet_Icc q.full (J u) (J x.1) ha hgen hband (by
        intro z
        rw [(parameterRatioAlgebra_restrictions (realBallParameters A) measurableSet_Icc
          q.full (J u) hgen ha).1, hreal]
        apply (supportRatioAlgebra_pullback_ratioCut_iff (J) u hu G x.1 z).mp
        exact ratio_cuts_generate hp₀ _
          (supportRatioAlgebra_pullback_countablyClosed (J) u hu hJ G)
          (supportRatioAlgebra_pullback_parameterCut (J) u hu G (x := τ)
            (mem_insert_of_mem _ (mem_singleton _))) _)
    apply (ball_mem_definableClosure_iff_mem_fixedRealSublattice hsat hhom hκ.le A hA (e r x)).mpr
    rw [realDefinableClosure_eq_fixedRealSublattice hsat hhom hκ.le A hA] at hf
    rw [← originalIsometry_apply e r x]
    exact hf
  · letI (s : BallRadius) : CompleteSpace ((S).Carrier s) := by
      change CompleteSpace (ClosedBall X s)
      exact (isClosed_le continuous_norm continuous_const).completeSpace_coe
    apply e.definableClosure_subset_range A _ r
    intro s y hy
    have hsub : G ⊆ range (J) := pair_subset (mem_range_self _) (mem_range_self _)
    obtain ⟨z, hz⟩ := hsub (show y.1 ∈ G from hy)
    let b : (S).Carrier s := ⟨z, by rw [← (J).norm_map z, hz]; exact y.2⟩
    exact ⟨b, Subtype.ext ((originalIsometry_apply e s b).symm.trans hz)⟩

end
end NakanoLattices.IntervalLp
