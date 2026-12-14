import ConditionalKernelsNondividing.AnchoredScalarEncoding
import ConditionalKernelsNondividing.AnchoredModelAutomorphism

/-! Joint Borel calculus and actual transport of scalar AE classes. -/

namespace ConditionalKernelsNondividing

open Filter GurarijBanachLattice MeasureTheory Nakano.Analysis Set

noncomputable section

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}

/-- All joint Borel events of ANY finite scalar tuple transport through
the same native component map, including empty and unbounded tuples. -/
theorem map_anchorPart_scalarTuplePreimage
    (J : LatticeLinearIsometry (p.Space μ) (q.Space ν)) (a : p.Space μ) (ha : 0 ≤ a)
    {n : ℕ} (F : Fin n → Ω → ℝ) (hF : ∀ i, Measurable (F i))
    {s : Set (Fin n → ℝ)} (hs : MeasurableSet s) :
    J (Exponent.Space.indicatorPart p a ((fun ω i => F i ω) ⁻¹' s)
      ((measurable_pi_iff.mpr hF) hs)) =
      Exponent.Space.indicatorPart q (J a)
        ((fun y i => anchoredScalarImage J a (F i) (hF i) y) ⁻¹' s)
        ((measurable_pi_iff.mpr fun i => measurable_anchoredScalarImage J a (F i) (hF i)) hs) := by
  let u : Fin n → p.Space μ := fun i => anchorScalarCode a (F i) (hF i)
  let T : Set (Fin n → ℝ) := (fun z i => Real.tan (z i)) ⁻¹' s
  have hT : MeasurableSet T :=
    (measurable_pi_iff.mpr fun i => measurable_tan_for_anchorTransport.comp (measurable_pi_apply i)) hs
  have he : (fun ω i => F i ω) ⁻¹' s =ᵐ[anchorMeasure μ p a.1]
      anchoredRatios a u ⁻¹' T := by
    filter_upwards [ae_all_iff.mpr fun i => anchorScalarCode_ratio a ha (F i) (hF i)] with ω hω
    apply propext
    change (fun i => F i ω) ∈ s ↔ (fun i => Real.tan ((u i).1 ω / a.1 ω)) ∈ s
    have hz : (fun i => Real.tan ((u i).1 ω / a.1 ω)) = fun i => F i ω := by
      funext i
      rw [show (u i).1 ω / a.1 ω = Real.arctan (F i ω) from hω i, Real.tan_arctan]
    rw [hz]
  have hpart := (indicatorPart_eq_iff_ae_anchorMeasure a
    ((measurable_pi_iff.mpr hF) hs) (measurable_anchoredRatios a u hT)).mpr he
  rw [hpart, map_anchorPart_ratioPreimage_between J a ha u hT]
  rfl

/-- The constructed scalar image commutes with EVERY finite-variable
Borel function, as an actual equality modulo the target anchor weight. -/
theorem anchoredScalarImage_borel
    (J : LatticeLinearIsometry (p.Space μ) (q.Space ν)) (a : p.Space μ) (ha : 0 ≤ a)
    {n : ℕ} (F : Fin n → Ω → ℝ) (hF : ∀ i, Measurable (F i))
    (H : (Fin n → ℝ) → ℝ) (hH : Measurable H) :
    anchoredScalarImage J a (fun ω => H (fun i => F i ω))
        (hH.comp (measurable_pi_iff.mpr hF)) =ᵐ[anchorMeasure ν q (J a).1]
      fun y => H (fun i => anchoredScalarImage J a (F i) (hF i) y) := by
  apply ae_eq_of_anchorComponents_ratUpperCut_eq (J a)
    (measurable_anchoredScalarImage J a _ _)
    (hH.comp (measurable_pi_iff.mpr fun i => measurable_anchoredScalarImage J a (F i) (hF i)))
  intro r
  exact (map_anchorPart_scalarPreimage J a ha _ _ (s := Ioi (r : ℝ)) measurableSet_Ioi).symm.trans
    (map_anchorPart_scalarTuplePreimage J a ha F hF (s := H ⁻¹' Ioi (r : ℝ)) (hH measurableSet_Ioi))

/-- Scalar transport respects equality for the SOURCE anchor weight. -/
theorem anchoredScalarImage_ae_congr
    (J : LatticeLinearIsometry (p.Space μ) (q.Space ν)) (a : p.Space μ) (ha : 0 ≤ a)
    (F G : Ω → ℝ) (hF : Measurable F) (hG : Measurable G)
    (hFG : F =ᵐ[anchorMeasure μ p a.1] G) :
    anchoredScalarImage J a F hF =ᵐ[anchorMeasure ν q (J a).1] anchoredScalarImage J a G hG := by
  apply ae_eq_of_anchorComponents_ratUpperCut_eq (J a)
    (measurable_anchoredScalarImage J a F hF) (measurable_anchoredScalarImage J a G hG)
  intro r
  have hcuts : F ⁻¹' Ioi (r : ℝ) =ᵐ[anchorMeasure μ p a.1] G ⁻¹' Ioi (r : ℝ) :=
    hFG.mono fun _ h => congrArg (fun t : ℝ => t ∈ Ioi (r : ℝ)) h
  have hc := (indicatorPart_eq_iff_ae_anchorMeasure a
    (hF measurableSet_Ioi) (hG measurableSet_Ioi)).mpr hcuts
  exact (map_anchorPart_scalarPreimage J a ha F hF measurableSet_Ioi).symm.trans
    ((congrArg (fun f : p.Space μ => J f) hc).trans
      (map_anchorPart_scalarPreimage J a ha G hG measurableSet_Ioi))

/-- Transport on ACTUAL scalar AE classes over the finite anchor weights. -/
def anchoredScalarTransport
    (J : LatticeLinearIsometry (p.Space μ) (q.Space ν)) (a : p.Space μ)
    (F : Ω →ₘ[anchorMeasure μ p a.1] ℝ) : Y →ₘ[anchorMeasure ν q (J a).1] ℝ :=
  AEEqFun.mk (anchoredScalarImage J a F F.measurable)
    (measurable_anchoredScalarImage J a F F.measurable).aestronglyMeasurable

theorem anchoredScalarTransport_coe
    (J : LatticeLinearIsometry (p.Space μ) (q.Space ν)) (a : p.Space μ)
    (F : Ω →ₘ[anchorMeasure μ p a.1] ℝ) :
    (anchoredScalarTransport J a F : Y → ℝ) =ᵐ[anchorMeasure ν q (J a).1]
      anchoredScalarImage J a F F.measurable := AEEqFun.coeFn_mk _ _

/-- The quotient map agrees with the concrete construction for EVERY
measurable representative; no representative is supplied as a premise. -/
theorem anchoredScalarTransport_mk
    (J : LatticeLinearIsometry (p.Space μ) (q.Space ν)) (a : p.Space μ) (ha : 0 ≤ a)
    (F : Ω → ℝ) (hF : Measurable F) :
    anchoredScalarTransport J a (AEEqFun.mk F hF.aestronglyMeasurable) =
      AEEqFun.mk (anchoredScalarImage J a F hF)
        (measurable_anchoredScalarImage J a F hF).aestronglyMeasurable := by
  apply AEEqFun.ext
  exact (anchoredScalarTransport_coe J a _).trans
    ((anchoredScalarImage_ae_congr J a ha _ F (AEEqFun.measurable _) hF
      (AEEqFun.coeFn_mk F hF.aestronglyMeasurable)).trans (AEEqFun.coeFn_mk _ _).symm)

/-- The ACTUAL scalar quotient map extends the established Boolean event
embedding on every Borel preimage. -/
theorem anchorEventMap_anchoredScalarTransportPreimage
    (J : LatticeLinearIsometry (p.Space μ) (q.Space ν)) (a : p.Space μ) (ha : 0 ≤ a)
    (F : Ω →ₘ[anchorMeasure μ p a.1] ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    anchorEventMap J a (MeasureAlgebra.ofSet (anchorMeasure μ p a.1)
      ((F : Ω → ℝ) ⁻¹' s) (F.measurable hs)) =
      MeasureAlgebra.ofSet (anchorMeasure ν q (J a).1)
        ((anchoredScalarTransport J a F : Y → ℝ) ⁻¹' s)
        ((anchoredScalarTransport J a F).measurable hs) := by
  rw [anchorEventMap_scalarPreimage J a ha F F.measurable hs]
  apply (MeasureAlgebra.ofSet_eq_iff _ _ _).mpr
  exact (anchoredScalarTransport_coe J a F).symm.mono
    fun _ h => congrArg (fun t : ℝ => t ∈ s) h

/-- Borel evaluation of an actual finite tuple of scalar AE classes. -/
def scalarBorelApply {Z : Type*} [MeasurableSpace Z] {scalarMeasure : Measure Z} {n : ℕ}
    (F : Fin n → Z →ₘ[scalarMeasure] ℝ) (H : (Fin n → ℝ) → ℝ) (hH : Measurable H) :
    Z →ₘ[scalarMeasure] ℝ :=
  AEEqFun.mk (fun z => H (fun i => F i z))
    (hH.comp (measurable_pi_iff.mpr fun i => (F i).measurable)).aestronglyMeasurable

/-- The ACTUAL scalar quotient map commutes with every finite-variable
Borel operation, without boundedness or integrability of the scalars. -/
theorem anchoredScalarTransport_borel
    (J : LatticeLinearIsometry (p.Space μ) (q.Space ν)) (a : p.Space μ) (ha : 0 ≤ a)
    {n : ℕ} (F : Fin n → Ω →ₘ[anchorMeasure μ p a.1] ℝ)
    (H : (Fin n → ℝ) → ℝ) (hH : Measurable H) :
    anchoredScalarTransport J a (scalarBorelApply F H hH) =
      scalarBorelApply (fun i => anchoredScalarTransport J a (F i)) H hH := by
  change anchoredScalarTransport J a (AEEqFun.mk (fun ω => H (fun i => F i ω)) _) = _
  rw [anchoredScalarTransport_mk J a ha (fun ω => H (fun i => F i ω))
    (hH.comp (measurable_pi_iff.mpr fun i => (F i).measurable))]
  apply AEEqFun.ext
  have hL : ((AEEqFun.mk
      (anchoredScalarImage J a (fun ω => H (fun i => F i ω))
        (hH.comp (measurable_pi_iff.mpr fun i => (F i).measurable)))
        (measurable_anchoredScalarImage J a _ _).aestronglyMeasurable :
        Y →ₘ[anchorMeasure ν q (J a).1] ℝ) : Y → ℝ) =ᵐ[anchorMeasure ν q (J a).1]
      anchoredScalarImage J a (fun ω => H (fun i => F i ω))
        (hH.comp (measurable_pi_iff.mpr fun i => (F i).measurable)) := AEEqFun.coeFn_mk _ _
  have hR : (scalarBorelApply (fun i => anchoredScalarTransport J a (F i)) H hH : Y → ℝ)
      =ᵐ[anchorMeasure ν q (J a).1] fun y => H (fun i => anchoredScalarTransport J a (F i) y) :=
    AEEqFun.coeFn_mk _ _
  filter_upwards [hL, hR, anchoredScalarImage_borel J a ha (fun i ω => F i ω)
    (fun i => (F i).measurable) H hH,
    ae_all_iff.mpr (fun i => anchoredScalarTransport_coe J a (F i))] with y hL hR hB hF
  rw [hL, hR, hB]
  exact congrArg H (funext fun i => (hF i).symm)

/-- Characterize scalar transport by actual component transport of all
Borel events. This is a proved uniqueness principle, not an extra premise
in the construction of the scalar map. -/
theorem anchoredScalarTransport_eq_mk_of_eventTransport
    (J : LatticeLinearIsometry (p.Space μ) (q.Space ν)) (a : p.Space μ) (ha : 0 ≤ a)
    (F : Ω → ℝ) (hF : Measurable F) (G : Y → ℝ) (hG : Measurable G)
    (hFG : ∀ (s : Set ℝ) (hs : MeasurableSet s),
      J (Exponent.Space.indicatorPart p a (F ⁻¹' s) (hF hs)) =
        Exponent.Space.indicatorPart q (J a) (G ⁻¹' s) (hG hs)) :
    anchoredScalarTransport J a (AEEqFun.mk F hF.aestronglyMeasurable) =
      AEEqFun.mk G hG.aestronglyMeasurable := by
  rw [anchoredScalarTransport_mk J a ha F hF]
  apply AEEqFun.ext
  have hraw : anchoredScalarImage J a F hF =ᵐ[anchorMeasure ν q (J a).1] G := by
    apply ae_eq_of_anchorComponents_ratUpperCut_eq (J a)
      (measurable_anchoredScalarImage J a F hF) hG
    intro r
    exact (map_anchorPart_scalarPreimage J a ha F hF measurableSet_Ioi).symm.trans
      (hFG (Ioi (r : ℝ)) measurableSet_Ioi)
  exact (AEEqFun.coeFn_mk _ _).trans (hraw.trans (AEEqFun.coeFn_mk _ _).symm)

/-- The constructed ALL-scalar map transports every native vector ratio
to the literal ratio of its image. -/
theorem anchoredScalarTransport_ratio
    (J : LatticeLinearIsometry (p.Space μ) (q.Space ν)) (a : p.Space μ) (ha : 0 ≤ a)
    (f : p.Space μ) :
    anchoredScalarTransport J a (AEEqFun.mk (fun ω => f.1 ω / a.1 ω)
      (f.1.measurable.div a.1.measurable).aestronglyMeasurable) =
      AEEqFun.mk (fun y => (J f).1 y / (J a).1 y)
        ((J f).1.measurable.div (J a).1.measurable).aestronglyMeasurable := by
  apply anchoredScalarTransport_eq_mk_of_eventTransport J a ha
  intro s hs
  exact map_anchorPart_ratioPreimage_between J a ha (fun _ : Fin 1 => f)
    ((measurable_pi_apply (0 : Fin 1)) hs)

/-- Modular preservation identifies actual transport of the exponent
scalar with the target exponent, on the SAME anchor-weighted AE classes. -/
theorem anchoredScalarTransport_exponent
    (J : LatticeLinearIsometry (p.Space μ) (q.Space ν))
    (hmod : ∀ f, q.modular ν (J f).1 = p.modular μ f.1)
    (a : p.Space μ) (ha : 0 ≤ a) :
    anchoredScalarTransport J a (AEEqFun.mk (p : Ω → ℝ) p.measurable_toFun.aestronglyMeasurable) =
      AEEqFun.mk (q : Y → ℝ) q.measurable_toFun.aestronglyMeasurable := by
  apply anchoredScalarTransport_eq_mk_of_eventTransport J a ha
  intro s hs
  exact map_indicatorPart_exponentPreimage J hmod a hs

/-- The constructed scalar quotient map is injective, as required for
the induced scalar embedding of the anchored measure algebras. -/
theorem anchoredScalarTransport_injective
    (J : LatticeLinearIsometry (p.Space μ) (q.Space ν)) (a : p.Space μ) (ha : 0 ≤ a) :
    Function.Injective (anchoredScalarTransport J a) := by
  intro F G h
  apply AEEqFun.ext
  apply ae_eq_of_anchorComponents_ratUpperCut_eq a F.measurable G.measurable
  intro r
  have hF := anchoredScalarTransport_coe J a F
  rw [h] at hF
  have hraw := hF.symm.trans (anchoredScalarTransport_coe J a G)
  have hcuts : anchoredScalarImage J a F F.measurable ⁻¹' Ioi (r : ℝ)
      =ᵐ[anchorMeasure ν q (J a).1] anchoredScalarImage J a G G.measurable ⁻¹' Ioi (r : ℝ) :=
    hraw.mono fun _ hω => congrArg (fun t : ℝ => t ∈ Ioi (r : ℝ)) hω
  have hc := (indicatorPart_eq_iff_ae_anchorMeasure (J a)
    (measurable_anchoredScalarImage J a F F.measurable measurableSet_Ioi)
    (measurable_anchoredScalarImage J a G G.measurable measurableSet_Ioi)).mpr hcuts
  apply J.toLinearIsometry.injective
  exact (map_anchorPart_scalarPreimage J a ha F F.measurable measurableSet_Ioi).trans
    (hc.trans (map_anchorPart_scalarPreimage J a ha G G.measurable measurableSet_Ioi).symm)

end

end ConditionalKernelsNondividing
