import NakanoLattices.CanonicalBases.ConditionalSlices
import NakanoLattices.Conditioning.ConditionalQuantileEquivariance
import NakanoLattices.ConditionalLaws.SupportLawTransport

/-! Transport of a conditional slice along an isometry of the original lattices. -/

namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing GurarijBanachLattice MeasureTheory Set
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

variable {C : Type*} [CompleteBooleanAlgebra C]
  {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}

local notation "joins" => fun f : ℕ → _ => ⨆ n, f n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "σ" => booleanScalarSupport joins joinLUB
local notation "eval" => booleanScalarEvaluation joins joinLUB
local notation "X" => BooleanNakanoSpace μ p

local instance sliceTransportIdeal {B : Type*} [CompleteBooleanAlgebra B] (b : B) :
    CompleteBooleanAlgebra (Iic b) := principalIdealCompleteBooleanAlgebra b

variable (J : LatticeLinearIsometry (BooleanNakanoSpace μ p) (BooleanNakanoSpace μ p))
  (honto : Function.Surjective J) (a : BooleanNakanoSpace μ p) (ha : 0 ≤ a)
  (hJ : ∀ x, cutModular (J x) = cutModular x)

local notation "j" => supportEventHom J a ha
local notation "mapScalar" => supportScalarMap J a ha hJ
local notation "E" => Iic (σ a.scalar)
local notation "F" => Iic (σ (J a).scalar)

set_option maxHeartbeats 500000 in
include honto ha in
private def sliceSupportOrderIso : E ≃o F := by
  have hsurj : Function.Surjective j :=
    fun b => (mem_range_supportEventHom_iff J a ha b).mpr (honto _)
  have hinj := supportEventHom_injective J a ha
  refine { Equiv.ofBijective j ⟨hinj, hsurj⟩ with map_rel_iff' := ?_ }
  intro b c
  change j b ≤ j c ↔ b ≤ c
  constructor
  · intro h
    apply inf_eq_left.mp (hinj ?_)
    rw [map_inf, inf_eq_left.mpr h]
  · intro h
    rw [← inf_eq_left, ← map_inf, inf_eq_left.mpr h]

set_option maxHeartbeats 500000 in
include ha in
/-- Transport preserves containment in the band of the anchor. -/
theorem support_le_map_anchor {v : X} (hv : σ v.scalar ≤ σ a.scalar) :
    σ (J v).scalar ≤ σ (J a).scalar := by
  apply (eventProjection_eq_self_iff _ _).mp
  rw [← map_principalProjection J a v ha, (eventProjection_eq_self_iff _ _).mpr hv]

include honto ha hJ in
set_option maxHeartbeats 1000000 in
/-- The Chapter 8 event isomorphism transports the lower quantile on
the weighted support and therefore transports the slice. -/
theorem conditionalSliceAtAnchor_map (S : Set X) {K : Set ℝ} (hK : IsCompact K)
    (hp : (eval p.scalar).value K hK.measurableSet = ⊤)
    (v : X) (hv : σ v.scalar ≤ σ a.scalar) (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    J (conditionalSliceAtAnchor S a v hv t ht₀ ht₁) =
      conditionalSliceAtAnchor (J '' S) (J a) (J v) (support_le_map_anchor J a ha hv) t ht₀ ht₁ := by
  let e := sliceSupportOrderIso J honto a ha
  let H := supportRatioAlgebra S a
  let hH := supportRatioAlgebra_countablyClosed S a
  let H' := supportRatioAlgebra (J '' S) (J a)
  let μₐ := conditionalScaleSupportMeasure a
  let hμₐ := conditionalScaleSupportMeasure_finite a
  let νₐ := conditionalScaleSupportMeasure (J a)
  let hνₐ := conditionalScaleSupportMeasure_finite (J a)
  have hm (b : E) : νₐ.mass (e b) = μₐ.mass b := supportEventHom_mass J a ha hJ b
  have hmap : H.map (booleanHomOfOrderIso e) = H' :=
    supportEventHom_map_supportRatioAlgebra J a ha hJ S hK hp hp
  have hscalar (s : IntrinsicRationalScalar E ⊥ ⊤) :
      intrinsicScalarOrderIsoOfBooleanIso e s = mapScalar s := by
    apply IntrinsicRationalScalar.ext
    intro r
    rw [intrinsicScalarOrderIsoOfBooleanIso_cut, supportScalarMap_cut]
    rfl
  have hQ := booleanConditionalLowerQuantile_transport μₐ hμₐ H hH νₐ hνₐ e hm
    (supportRatio a v) t ht₀ ht₁
  simp only [hscalar, supportScalarMap_ratio, hmap] at hQ
  let x := conditionalSliceAtAnchor S a v hv t ht₀ ht₁
  let y := conditionalSliceAtAnchor (J '' S) (J a) (J v) (support_le_map_anchor J a ha hv) t ht₀ ht₁
  have hratio : supportRatio (J a) (J x) = supportRatio (J a) y := by
    rw [← supportScalarMap_ratio J a x ha hJ]
    change (mapScalar (supportRatio a x)) = supportRatio (J a) y
    rw [show x = conditionalSliceAtAnchor S a v hv t ht₀ ht₁ from rfl, conditionalSliceAtAnchor_ratio,
      show y = conditionalSliceAtAnchor (J '' S) (J a) (J v) (support_le_map_anchor J a ha hv)
        t ht₀ ht₁ from rfl, conditionalSliceAtAnchor_ratio]
    exact hQ
  have hx : σ (J x).scalar ≤ σ (J a).scalar := support_le_map_anchor J a ha
    (conditionalSliceAtAnchor_support_le S a v hv t ht₀ ht₁)
  have hy : σ y.scalar ≤ σ (J a).scalar := conditionalSliceAtAnchor_support_le
    (J '' S) (J a) (J v) (support_le_map_anchor J a ha hv) t ht₀ ht₁
  have h := principalProjection_eq_of_supportRatio_eq (J a) (J x) y hratio
  rwa [(eventProjection_eq_self_iff _ _).mpr hx, (eventProjection_eq_self_iff _ _).mpr hy] at h

end
end NakanoLattices.BooleanNakanoSpace
