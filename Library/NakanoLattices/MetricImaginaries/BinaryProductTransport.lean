import NakanoLattices.MetricImaginaries.BinaryProductCoefficients
import NakanoLattices.ConditionalLaws.SupportLawTransport
import NakanoLattices.ParameterBands.DefinableRatioNecessity
import NakanoLattices.ParameterBands.DefinableMeasurableRatios
import NakanoLattices.Signatures.OriginalBallEmbeddings

/-! Proposition 11.9. Transport the two coefficient formulas through the
elementary inclusion. The unit has full support in the product. Its
image need not have full support in the monster. -/

namespace NakanoLattices.MetricImaginaries.BinaryProduct

open ConditionalKernelsNondividing MeasureTheory Set
open scoped ENNReal

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

open BooleanNakanoSpace GurarijBanachLattice

variable (K : CompactNakanoRange)

attribute [local instance] productComplete productBoolean productLattice

local notation "β" => canonicalCoordinate (μ K)
local notation "joins" => coordinateModelCountableSup (μ K)
local notation "hj" => coordinateModelCountableSup_isLUB (μ K)
local notation "massData" => coordinateModelMeasureData (μ K)

local notation "χ" => booleanScalarIndicator joins hj
local notation "σ" => booleanScalarSupport joins hj

attribute [local instance] relative productCompleteLattice productInf productMin productSup productMax

open ContinuousLogic Nakano.ContinuousLogic

variable {D : Type} [CompleteBooleanAlgebra D]
    {ν : BooleanSigmaMeasureData D (fun f : ℕ → D => ⨆ n, f n)}
    {d : BooleanNakanoExponent (fun f : ℕ → D => ⨆ n, f n) (fun _ => isLUB_iSup)}
    {L : LanguageParameters} (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    (hp : (2 : ℝ≥0∞) ^ d.upper ≤ L.k₀)
    (e : ElementaryEmbedding (originalBallStructure (m := coordinateModelMeasureData (μ K))
      (p := exponent K) L hK).toPrestructure (originalBallStructure (m := ν) (p := d) L hp).toPrestructure)

local notation "X" => BooleanNakanoSpace ν d
local notation "M" => originalBallStructure (m := massData) (p := exponent K) L hK
local notation "N" => originalBallStructure (m := ν) (p := d) L hp
local notation "Θ" => cutModular (m := ν) (p := d)
local notation "bN" => cutModular_toReal_le_modularBound (m := ν) (p := d) L hp
local notation "dN" => abs_cutModular_toReal_sub_le_on_ball (m := ν) (p := d) L hp
local notation "dcl" => realDefinableClosure («Θ» := Θ) (hbound := bN) (hdiff := dN)
local notation "Ψ" => cutModular (m := massData) (p := exponent K)
local notation "bM" => cutModular_toReal_le_modularBound (m := massData) (p := exponent K) L hK
local notation "dM" => abs_cutModular_toReal_sub_le_on_ball (m := massData) (p := exponent K) L hK

def imageIsometry : LatticeLinearIsometry (Space K) X :=
  latticeIsometryOfModularBallEmbedding Ψ Θ bM bN dM dN e.toEmbedding

local notation "J" => imageIsometry K hK hp e

theorem image_ball (r : BallRadius) (x : (M).Carrier r) :
    J x.1 = (e r x).1 :=
  latticeIsometryOfModularBallEmbedding_apply_ball Ψ Θ bM bN dM dN e.toEmbedding r x

theorem image_modular (x : Space K) : Θ (J x) = cutModular x :=
  modular_latticeIsometryOfModularBallEmbedding Ψ Θ bM bN dM dN e.toEmbedding
    (fun y => y.finite_modular.ne) (fun y => y.finite_modular.ne) x

theorem image_band (x : Space K) : J x ∈ principalBand (J (a K)) := by
  have he := (map_principalProjection J (a K) x (unit_nonneg K)).symm
  have hs : σ x.scalar ≤ σ (a K).scalar := by rw [full_support]; exact le_top
  rw [(eventProjection_eq_self_iff _ _).mpr hs] at he
  exact (mem_principalBand_iff_support_le _ _).mpr ((eventProjection_eq_self_iff _ _).mp he)

/-- Definable closure stays inside the elementary image, independently
of the ball sorts used to name the parameters. -/
theorem closure_subset_image (B : ∀ r, Set (ClosedBall X r)) (S : Set (Space K))
    (hB : realBallParameters B = J '' S) : dcl B ⊆ range J := by
  letI (r : BallRadius) : CompleteSpace ((M).Carrier r) := by
    change CompleteSpace (ClosedBall (Space K) r)
    exact (isClosed_le continuous_norm continuous_const).completeSpace_coe
  have hcontained (r : BallRadius) : B r ⊆ range (e r) := by
    intro y hy
    have hy' : y.1 ∈ realBallParameters B := ⟨⟨r, y, hy⟩, rfl⟩
    rw [hB] at hy'
    obtain ⟨x, _, hval⟩ := hy'
    let z : (M).Carrier r := ⟨x, by
      rw [← (J).toLinearIsometry.norm_map x, hval]
      exact y.2⟩
    exact ⟨z, Subtype.ext ((image_ball K hK hp e r z).symm.trans hval)⟩
  refine (realDefinableClosure_subset_elementaryImage e B hcontained).trans ?_
  rintro _ ⟨⟨r, ⟨_, z, rfl⟩⟩, rfl⟩
  exact ⟨z.1, image_ball K hK hp e r z⟩

variable (hfull : (booleanScalarEvaluation (fun f : ℕ → D => ⨆ n, f n) (fun _ => isLUB_iSup)
    d.scalar).value K.values K.compact.measurableSet = ⊤)

include hfull in
theorem transported_cut (S : Set (Space K)) (x : Space K) (r : ℚ) :
    (supportRatio (J (a K)) (J x)).cut r ∈ supportRatioAlgebra (J '' S) (J (a K)) ↔
    (supportRatio (a K) x).cut r ∈ supportRatioAlgebra S (a K) := by
  rw [← supportEventHom_map_supportRatioAlgebra J (a K) (unit_nonneg K) (image_modular K hK hp e)
        S K.compact (exponent_full K) hfull,
      ← supportEventHom_ratioCut J (a K) x (unit_nonneg K)]
  constructor
  · rintro ⟨b, hb, he⟩
    rwa [← supportEventHom_injective J (a K) (unit_nonneg K) he]
  · exact fun h => ⟨_, h, rfl⟩

variable {κ : Cardinal.{0}}
    (hsat : IsSaturated (originalBallStructure (m := ν) (p := d) L hp).toPrestructure κ)
    (hhom : IsStronglyHomogeneous (originalBallStructure (m := ν) (p := d) L hp) κ)
    (hκ : Cardinal.aleph0 < κ)
    (hN : (atomlessCompactRangeTheory L K).Models
      (originalBallStructure (m := ν) (p := d) L hp).toPrestructure)

include hfull hsat hhom hκ hN

set_option maxHeartbeats 900000 in
theorem closure_from_cuts (B : ∀ r, Set (ClosedBall X r))
    (hsmall : Cardinal.mk (Σ r, LiftedSubsetNames (N) B r) < κ)
    (S V : Set (Space K)) (hB : realBallParameters B = J '' S)
    (hgen : J (a K) ∈ ClosedBanachSublattice.generated (realBallParameters B))
    (hcuts : ∀ x : Space K,
      (∀ r, (supportRatio (a K) x).cut r ∈ supportRatioAlgebra S (a K)) ↔ x ∈ V) :
    dcl B = J '' V := by
  have hpos : 0 ≤ J (a K) := (J).map_zero.symm.le.trans
    ((J).toLatticeLinearMap.monotone (unit_nonneg K))
  have htrace := (parameterRatioAlgebra_restrictions (realBallParameters B)
    K.compact.measurableSet hfull _ hgen hpos).1
  apply Set.Subset.antisymm
  · intro y hy
    obtain ⟨x, rfl⟩ := closure_subset_image K hK hp e B S hB hy
    refine ⟨x, (hcuts x).mp ?_, rfl⟩
    intro r
    have h := supportRatio_cut_mem_of_realDefinableClosure hp B hK hN hfull hsat hhom hκ
      hsmall _ hpos hgen _ hy r
    rw [htrace, hB] at h
    exact (transported_cut K hK hp e hfull S x r).mp h
  · rintro _ ⟨x, hx, rfl⟩
    refine realDefinableClosure_of_measurable_supportRatio hp hsat hhom hκ.le B hsmall
      K.compact.measurableSet hfull _ _ hpos hgen (image_band K hK hp e x) ?_
    intro r
    rw [htrace, hB]
    exact (transported_cut K hK hp e hfull S x r).mpr ((hcuts x).mpr hx r)

theorem ordered_closure (B : ∀ r, Set (ClosedBall X r))
    (hsmall : Cardinal.mk (Σ r, LiftedSubsetNames (N) B r) < κ)
    (hB : realBallParameters B = {J (u K), J (v K)}) :
    dcl B = J '' orderedVectors K := by
  refine closure_from_cuts K hK hp e hfull hsat hhom hκ hN B hsmall {u K, v K} _
    (by simp only [hB, image_insert_eq, image_singleton]) ?_ (ordered_cuts K)
  rw [hB, ← (components K).2.2.2.1, (J).map_add]
  exact (ClosedBanachSublattice.generated _).toClosedSubmodule.add_mem
    (ClosedBanachSublattice.subset_generated _ (by simp))
    (ClosedBanachSublattice.subset_generated _ (by simp))

theorem anchor_closure (B : ∀ r, Set (ClosedBall X r))
    (hsmall : Cardinal.mk (Σ r, LiftedSubsetNames (N) B r) < κ)
    (hB : realBallParameters B = {J (a K)}) :
    dcl B = J '' anchorVectors K := by
  refine closure_from_cuts K hK hp e hfull hsat hhom hκ hN B hsmall {a K} _
    (by simp only [hB, image_singleton]) ?_ (anchor_cuts K)
  exact ClosedBanachSublattice.subset_generated _ (by simp [hB])

end
end NakanoLattices.MetricImaginaries.BinaryProduct
