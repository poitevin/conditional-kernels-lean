import NakanoFoundations.CutOperations
import NakanoLattices.MeasureAlgebras.RationalCutsQuotient

/-! Coordinate distributions and the integral formula on the original Boolean algebra. -/

namespace NakanoLattices

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {Z C : Type*} [MeasurableSpace Z] [BooleanAlgebra C] {cSup : (ℕ → C) → C}
  (β : SigmaBooleanEvaluation Z C cSup) (hcSup : ∀ f, IsLUB (range f) (cSup f))

include hcSup in
/-- The distribution sends a measurable set of coordinate values to the mass of
its original Boolean value. -/
def coordinateDistribution (m : BooleanSigmaMeasureData C cSup) : Measure Z :=
  Measure.ofMeasurable (fun s hs => m.mass (β.value s hs))
    ((m.mass_eq_zero_iff _).mpr β.map_empty)
    (by
      intro s hs hd
      change m.mass (β.value (⋃ i, s i) (MeasurableSet.iUnion hs)) =
        ∑' i, m.mass (β.value (s i) (hs i))
      rw [β.map_iUnion s hs]
      apply m.mass_disjointSup
      intro i j hij
      apply disjoint_iff.mpr
      rw [← β.map_inter hcSup _ _ (hs i) (hs j)]
      calc
        β.value (s i ∩ s j) ((hs i).inter (hs j)) = β.value ∅ MeasurableSet.empty := by
          congr 1
          exact Set.disjoint_iff_inter_eq_empty.mp (hd hij)
        _ = ⊥ := β.map_empty)

theorem coordinateDistribution_apply (m : BooleanSigmaMeasureData C cSup)
    {s : Set Z} (hs : MeasurableSet s) :
    coordinateDistribution β hcSup m s = m.mass (β.value s hs) :=
  Measure.ofMeasurable_apply s hs

@[simp] theorem coordinateDistribution_univ (m : BooleanSigmaMeasureData C cSup) :
    coordinateDistribution β hcSup m univ = m.mass ⊤ := by
  rw [coordinateDistribution_apply β hcSup m MeasurableSet.univ, β.map_univ]

/-- The real-cut scalar obtained by applying a measurable function to a coordinate. -/
def coordinateScalar (h : Z → ℝ) (hh : Measurable h) : IntrinsicRealScalar C ⊥ ⊤ := by
  let γ := β.comap h hh
  refine {
    cut := fun t => γ.value (Ioi t) measurableSet_Ioi
    antitone_cut := ?_
    rounded := ?_
    exhaustive := ?_
    finite := ?_ }
  · intro u v huv
    have hsub : Ioi v ⊆ Ioi u := fun _ hx => huv.trans_lt hx
    have heq : γ.value (Ioi v ∩ Ioi u) (measurableSet_Ioi.inter measurableSet_Ioi) =
        γ.value (Ioi v) measurableSet_Ioi := by
      congr 1
      exact inter_eq_left.mpr hsub
    exact inf_eq_left.mp ((γ.map_inter hcSup _ _ measurableSet_Ioi measurableSet_Ioi).symm.trans heq)
  · intro u
    letI : Nonempty {q : ℚ // u < (q : ℝ)} :=
      let ⟨q, hq⟩ := exists_rat_gt u
      ⟨⟨q, hq⟩⟩
    have hU : (⋃ q : {q : ℚ // u < (q : ℝ)}, Ioi (q.1 : ℝ)) = Ioi u := by
      ext x
      simp only [mem_iUnion, mem_Ioi]
      constructor
      · rintro ⟨q, hq⟩
        exact q.2.trans hq
      · intro hx
        obtain ⟨q, huq, hqx⟩ := exists_rat_btwn hx
        exact ⟨⟨q, huq⟩, hqx⟩
    simpa only [hU] using coordinate_isLUB_iUnion γ hcSup
      (fun q : {q : ℚ // u < (q : ℝ)} => Ioi (q.1 : ℝ)) (fun _ => measurableSet_Ioi)
  · have hU : (⋃ q : ℚ, Ioi (q : ℝ)) = univ := by
      ext x
      simpa only [mem_iUnion, mem_Ioi, mem_univ, iff_true] using exists_rat_lt x
    simpa only [hU, γ.map_univ] using coordinate_isLUB_iUnion γ hcSup
      (fun q : ℚ => Ioi (q : ℝ)) (fun _ => measurableSet_Ioi)
  · have hU : (⋃ q : ℚ, (Ioi (q : ℝ))ᶜ) = univ := by
      ext x
      simp only [mem_iUnion, mem_compl_iff, mem_Ioi, mem_univ, iff_true]
      obtain ⟨q, hq⟩ := exists_rat_gt x
      exact ⟨q, hq.not_gt⟩
    have htop : IsLUB (range fun q : ℚ => γ.value (Ioi (q : ℝ))ᶜ measurableSet_Ioi.compl) ⊤ := by
      simpa only [hU, γ.map_univ] using coordinate_isLUB_iUnion γ hcSup
        (fun q : ℚ => (Ioi (q : ℝ))ᶜ) (fun _ => measurableSet_Ioi.compl)
    refine ⟨fun _ _ => bot_le, fun a ha => ?_⟩
    have hle : (⊤ : C) ≤ aᶜ := htop.2 (by
      rintro _ ⟨q, rfl⟩
      change γ.value (Ioi (q : ℝ))ᶜ measurableSet_Ioi.compl ≤ aᶜ
      rw [γ.map_compl _ measurableSet_Ioi]
      exact compl_le_compl (ha (mem_range_self q)))
    simpa only [compl_compl, compl_top] using compl_le_compl hle

@[simp] theorem coordinateScalar_cut (h : Z → ℝ) (hh : Measurable h) (t : ℝ) :
    (coordinateScalar β hcSup h hh).cut t = β.value (h ⁻¹' Ioi t) (hh measurableSet_Ioi) :=
  rfl

/-- Coordinate factorization requires only that the cuts lie in the range of the coordinate. -/
theorem exists_coordinateScalar_of_liftable_rationalCuts
    (f : IntrinsicRationalScalar C ⊥ ⊤)
    (hf : ∀ q, ∃ A : Set Z, ∃ hA : MeasurableSet A, β.value A hA = f.cut q) :
    ∃ g : Z → ℝ, ∃ hg : Measurable g, (coordinateScalar β hcSup g hg).toRational = f := by
  obtain ⟨g, hg, hcut⟩ := exists_measurable_of_liftable_rationalCuts hcSup β f hf
  exact ⟨g, hg, IntrinsicRationalScalar.ext hcut⟩

/-- The intrinsic integral of a nonnegative coordinate function equals its integral
against the coordinate distribution. For arbitrary real functions this compares
their positive parts. -/
theorem coordinateIntegral_eq_lintegral (m : BooleanSigmaMeasureData C cSup)
    (h : Z → ℝ) (hh : Measurable h) :
    intrinsicPositiveIntegral m.mass (coordinateScalar β hcSup h hh) =
      ∫⁻ x, ENNReal.ofReal (h x) ∂coordinateDistribution β hcSup m := by
  rw [lintegral_ofReal_eq_distribution (coordinateDistribution β hcSup m) h hh]
  apply lintegral_congr
  intro t
  exact (coordinateDistribution_apply β hcSup m (hh (measurableSet_Ioi (a := t)))).symm

end
end NakanoLattices
