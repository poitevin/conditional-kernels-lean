import NakanoLattices.MeasureAlgebras.FiniteBooleanJoins
import NakanoLattices.MeasureAlgebras.IntrinsicMeasureMetric
import NakanoLattices.MeasureAlgebras.BooleanScalarTransport
import NakanoLattices.ParameterBands.SupportComponents

/-! The complete measure-preserving embedding on the support (Lemma 7.7). -/

namespace NakanoLattices.BooleanNakanoSpace

open Filter GurarijBanachLattice MeasureTheory Set
open scoped ENNReal symmDiff Topology

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

variable {C D : Type*} [CompleteBooleanAlgebra C] [CompleteBooleanAlgebra D]

local notation "joins" => fun u : ℕ → _ => ⨆ n, u n
local notation "joinLUB" => fun _ => isLUB_iSup
local instance supportTransportRelative {E : Type*} [CompleteBooleanAlgebra E] (e : E) :
    CompleteBooleanAlgebra (Iic e) := principalIdealCompleteBooleanAlgebra e

variable {μ : BooleanSigmaMeasureData C (fun u : ℕ → C => ⨆ n, u n)}
  {p : BooleanNakanoExponent (fun u : ℕ → C => ⨆ n, u n) (fun _ => isLUB_iSup)}
  {ν : BooleanSigmaMeasureData D (fun u : ℕ → D => ⨆ n, u n)}
  {q : BooleanNakanoExponent (fun u : ℕ → D => ⨆ n, u n) (fun _ => isLUB_iSup)}

local notation "X" => BooleanNakanoSpace μ p
local notation "Y" => BooleanNakanoSpace ν q
local notation "σ" => fun x : X => booleanScalarSupport joins joinLUB x.scalar
local notation "τ" => fun y : Y => booleanScalarSupport joins joinLUB y.scalar

variable (J : LatticeLinearIsometry (BooleanNakanoSpace (C := C) μ p)
  (BooleanNakanoSpace (C := D) ν q))

private theorem le_iff_image_le (x y : X) : J x ≤ J y ↔ x ≤ y := by
  constructor
  · intro h
    exact inf_eq_left.mp (J.toLinearIsometry.injective
      ((J.map_inf x y).trans (inf_eq_left.mpr h)))
  · exact fun h => J.toLatticeLinearMap.monotone h

private theorem image_nonneg {x : X} (hx : 0 ≤ x) : 0 ≤ J x := by
  rw [← J.map_zero, le_iff_image_le]
  exact hx

private def mapSupportComponent {a : X} (x : SupportComponents a) :
    SupportComponents (J a) :=
  ⟨J x.1, image_nonneg J x.2.1, (le_iff_image_le J _ _).mpr x.2.2.1, by
    rw [← J.map_sub, ← J.map_inf, x.2.2.2, J.map_zero]⟩

section Anchor

variable (a : BooleanNakanoSpace (C := C) μ p) (ha : 0 ≤ a)

local notation "A" => Iic (σ a)
local notation "B" => Iic (τ (J a))
local notation "E" => supportComponentOrderIso a ha
local notation "F" => supportComponentOrderIso (J a) (image_nonneg J ha)

include ha

private def supportEventImage (b : A) : B := (F).symm (mapSupportComponent J (E b))

private theorem image_projection (b : A) :
    eventProjection (supportEventImage J a ha b).1 (J a) = J (eventProjection b.1 a) :=
  congrArg Subtype.val ((F).apply_symm_apply (mapSupportComponent J (E b)))

/-- A lattice-linear isometry maps components to components and induces a
Boolean homomorphism on the original support algebras. -/
def supportEventHom : BoundedLatticeHom A B where
  toFun := supportEventImage J a ha
  map_top' := by
    apply (F).injective
    apply Subtype.ext
    change eventProjection _ (J a) = eventProjection _ (J a)
    rw [image_projection]
    exact (congrArg J ((eventProjection_eq_self_iff _ _).mpr le_rfl)).trans
      ((eventProjection_eq_self_iff _ _).mpr le_rfl).symm
  map_bot' := by
    have hbot : eventProjection (⊥ : C) a = 0 :=
      eventProjection_eq_zero_iff.mpr (bot_inf_eq _)
    have hbot' : eventProjection (⊥ : D) (J a) = 0 :=
      eventProjection_eq_zero_iff.mpr (bot_inf_eq _)
    apply (F).injective
    apply Subtype.ext
    change eventProjection _ (J a) = eventProjection _ (J a)
    rw [image_projection]
    change J (eventProjection (⊥ : C) a) = eventProjection (⊥ : D) (J a)
    rw [hbot, hbot', J.map_zero]
  map_sup' b c := by
    apply (F).injective
    apply Subtype.ext
    change eventProjection (supportEventImage J a ha (b ⊔ c)).1 (J a) =
      eventProjection ((supportEventImage J a ha b).1 ⊔ (supportEventImage J a ha c).1) (J a)
    rw [image_projection]
    change J (eventProjection (b.1 ⊔ c.1) a) = _
    rw [eventProjection_sup_events ha, J.map_sup,
      eventProjection_sup_events (image_nonneg J ha), image_projection, image_projection]
  map_inf' b c := by
    apply (F).injective
    apply Subtype.ext
    change eventProjection (supportEventImage J a ha (b ⊓ c)).1 (J a) =
      eventProjection ((supportEventImage J a ha b).1 ⊓ (supportEventImage J a ha c).1) (J a)
    rw [image_projection]
    change J (eventProjection (b.1 ⊓ c.1) a) = _
    rw [eventProjection_inf_events ha, J.map_inf,
      eventProjection_inf_events (image_nonneg J ha), image_projection, image_projection]

/-- The induced Boolean homomorphism intertwines the components of the anchor. -/
theorem supportEventHom_projection (b : A) :
    eventProjection (supportEventHom J a ha b).1 (J a) = J (eventProjection b.1 a) :=
  image_projection J a ha b

/-- The homomorphism is injective by injectivity of the lattice isometry. -/
theorem supportEventHom_injective : Function.Injective (supportEventHom J a ha) := by
  intro b c h
  have hz := congrArg (fun d : B => eventProjection d.1 (J a)) h
  simp only [supportEventHom_projection] at hz
  exact (E).injective (Subtype.ext (J.toLinearIsometry.injective hz))

/-- An event is in the image exactly when its component is in the image of
the lattice isometry. For an inclusion this means membership in the smaller lattice. -/
theorem mem_range_supportEventHom_iff (b : B) :
    b ∈ range (supportEventHom J a ha) ↔ eventProjection b.1 (J a) ∈ range J := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨eventProjection c.1 a, (supportEventHom_projection J a ha c).symm⟩
  · rintro ⟨x, hx⟩
    have hy := (F b).property
    rw [show (F b).1 = J x from hx.symm] at hy
    have hx₀ : 0 ≤ x := (le_iff_image_le J _ _).mp ((J.map_zero).trans_le hy.1)
    have hxa : x ≤ a := (le_iff_image_le J _ _).mp hy.2.1
    have hdis : x ⊓ (a - x) = 0 := J.toLinearIsometry.injective (by
      change J (x ⊓ (a - x)) = J 0
      rw [J.map_inf, J.map_sub, J.map_zero]
      exact hy.2.2)
    let c : SupportComponents a := ⟨x, hx₀, hxa, hdis⟩
    refine ⟨(E).symm c, (F).injective ?_⟩
    apply Subtype.ext
    change eventProjection (supportEventHom J a ha ((E).symm c)).1 (J a) = eventProjection b.1 (J a)
    rw [supportEventHom_projection,
      show eventProjection ((E).symm c).1 a = x from congrArg Subtype.val ((E).apply_symm_apply c)]
    exact hx

variable (hJ : ∀ x, cutModular (J x) = cutModular x)

include hJ in
/-- Modular preservation implies preservation of every weighted event mass. -/
theorem supportEventHom_mass (b : A) :
    (conditionalScaleSupportMeasure (J a)).mass (supportEventHom J a ha b) =
      (conditionalScaleSupportMeasure a).mass b := by
  rw [← cutModular_supportComponent, supportEventHom_projection, hJ, cutModular_supportComponent]

local notation "m" => conditionalScaleSupportMeasure a
local notation "n" => conditionalScaleSupportMeasure (J a)
local notation "hm" => conditionalScaleSupportMeasure_finite a
local notation "hn" => conditionalScaleSupportMeasure_finite (J a)
local notation "j" => supportEventHom J a ha

include hJ in
/-- The induced event map is an isometry for the original weighted measure metrics. -/
theorem supportEventHom_isometry :
    letI := intrinsicMeasureMetric m hm
    letI := intrinsicMeasureMetric n hn
    Isometry j := by
  letI := intrinsicMeasureMetric m hm
  letI := intrinsicMeasureMetric n hn
  apply Isometry.of_dist_eq
  intro b c
  rw [intrinsicMeasureMetric_dist, intrinsicMeasureMetric_dist]
  congr 1
  rw [← cutModular_sub_supportComponents (J a) (image_nonneg J ha),
    supportEventHom_projection, supportEventHom_projection, ← J.map_sub, hJ,
    cutModular_sub_supportComponents a ha]

include hJ in
private theorem supportEventHom_map_countableSup (f : ℕ → A) :
    j (⨆ k, f k) = ⨆ k, j (f k) := by
  letI := intrinsicMeasureMetric m hm
  letI := intrinsicMeasureMetric n hn
  let u := partialSups f
  let v := partialSups (fun k => j (f k))
  have hleft : Tendsto (fun k => j (u k)) atTop (𝓝 (j (⨆ k, u k))) :=
    (supportEventHom_isometry J a ha hJ).continuous.continuousAt.tendsto.comp
      (intrinsicMeasureMetric_tendsto_iSup m hm u u.monotone)
  have hright : Tendsto v atTop (𝓝 (⨆ k, v k)) :=
    intrinsicMeasureMetric_tendsto_iSup n hn v v.monotone
  have heq : (fun k => j (u k)) = v :=
    funext fun k => (map_partialSups j f k).symm
  rw [heq] at hleft
  simpa only [u, v, iSup_partialSups_eq] using tendsto_nhds_unique hleft hright

include hJ in
/-- The Boolean embedding preserves arbitrary joins computed in the original
relative algebras. -/
theorem supportEventHom_leftOrdContinuous : LeftOrdContinuous j :=
  finiteBoolean_leftOrdContinuous joins joinLUB m hm joins joinLUB j
    (supportEventHom_map_countableSup J a ha hJ)

local notation "S" => IntrinsicRationalScalar A ⊥ ⊤
local notation "T" => IntrinsicRationalScalar B ⊥ ⊤

include hJ in
/-- Transport a scalar on the support by applying the event embedding to its rational cuts. -/
def supportScalarMap : S → T :=
  intrinsicScalarMap j (supportEventHom_leftOrdContinuous J a ha hJ)

local notation "transport" => supportScalarMap J a ha hJ
local notation "hj" => supportEventHom_leftOrdContinuous J a ha hJ

theorem supportScalarMap_cut (f : S) (r : ℚ) : (transport f).cut r = j (f.cut r) :=
  intrinsicScalarMap_cut j hj f r

/-- Joint Borel values transport by the same original-algebra event map. -/
theorem supportScalarMap_jointBorelValue {ι : Type*} [Countable ι] (f : ι → S)
    {V : Set (ι → ℝ)} (hV : MeasurableSet V) :
    (intrinsicJointBorel joins joinLUB (fun i => transport (f i))).value V hV =
      j ((intrinsicJointBorel joins joinLUB f).value V hV) :=
  intrinsicScalarMap_jointBorelValue joins joins joinLUB joinLUB j hj f hV

/-- Nonnegative integrals, including infinite ones, are preserved on the weighted support. -/
theorem supportScalarMap_positiveIntegral (f : S) :
    booleanPositiveIntegral joins joinLUB n (transport f) =
      booleanPositiveIntegral joins joinLUB m f :=
  intrinsicScalarMap_booleanPositiveIntegral joins joins joinLUB joinLUB j hj m n
    (supportEventHom_mass J a ha hJ) f

/-- Signed tests on corresponding support events have the same integral. -/
theorem supportScalarMap_signedEventIntegral (f : S) (b : A) :
    booleanSignedEventIntegral n (transport f) (j b) = booleanSignedEventIntegral m f b := by
  have hw (g : S) :
      booleanWeightedEventMass joins joinLUB n (transport g) (j b) =
        booleanWeightedEventMass joins joinLUB m g b := by
    rw [booleanWeightedEventMass_eq_lintegral, booleanWeightedEventMass_eq_lintegral]
    apply lintegral_congr
    intro t
    change (n).mass (j b ⊓ (booleanScalarReal joins joinLUB (intrinsicScalarMap j hj g)).cut t) = _
    rw [intrinsicScalarMap_booleanRealCut joins joins joinLUB joinLUB j hj]
    exact (congrArg (n).mass (map_inf j b _).symm).trans (supportEventHom_mass J a ha hJ _)
  have hneg : transport (booleanScalarNeg joins joinLUB f) =
      booleanScalarNeg joins joinLUB (transport f) :=
    intrinsicScalarMap_jointBorelApply joins joins joinLUB joinLUB j hj
      (fun _ : Fin 1 => f) (fun z => -z 0) (measurable_pi_apply (0 : Fin 1)).neg
  rw [booleanSignedEventIntegral, booleanSignedEventIntegral, ← hneg, hw, hw]

end Anchor
end
end NakanoLattices.BooleanNakanoSpace
