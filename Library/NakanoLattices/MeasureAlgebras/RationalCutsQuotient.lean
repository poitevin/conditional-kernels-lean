import NakanoFoundations.CutOperations

/-! Lift rational cuts through a given sigma-Boolean evaluation. -/

namespace NakanoLattices

open MeasureTheory Set

noncomputable section

variable {Z C : Type*} [MeasurableSpace Z] [BooleanAlgebra C]
  {cSup : (ℕ → C) → C} (hcSup : ∀ a, IsLUB (range a) (cSup a))
  (β : SigmaBooleanEvaluation Z C cSup)

theorem coordinate_isLUB_iUnion
    (evaluation : SigmaBooleanEvaluation Z C cSup) (hasSup : ∀ a, IsLUB (range a) (cSup a))
    {ι : Type*} [Countable ι] [Nonempty ι]
    (s : ι → Set Z) (hs : ∀ i, MeasurableSet (s i)) :
    IsLUB (range fun i => evaluation.value (s i) (hs i))
      (evaluation.value (⋃ i, s i) (MeasurableSet.iUnion hs)) := by
  obtain ⟨f, hf⟩ := exists_surjective_nat ι
  have hset : (⋃ i, s (f i)) = ⋃ i, s i := hf.iUnion_comp s
  have hvalue : evaluation.value (⋃ i, s i) (MeasurableSet.iUnion hs) =
      evaluation.value (⋃ i, s (f i)) (MeasurableSet.iUnion fun i => hs (f i)) := by
    congr 1
    exact hset.symm
  rw [← hf.range_comp (fun i => evaluation.value (s i) (hs i)), hvalue, evaluation.map_iUnion]
  exact hasSup _

include hcSup

private theorem value_iInter_eq_top {ι : Type*} [Countable ι] [Nonempty ι]
    (A : ι → Set Z) (hA : ∀ i, MeasurableSet (A i))
    (hfull : ∀ i, β.value (A i) (hA i) = ⊤) :
    β.value (⋂ i, A i) (MeasurableSet.iInter hA) = ⊤ := by
  have hn := coordinate_isLUB_iUnion β hcSup (fun i => (A i)ᶜ) (fun i => (hA i).compl)
  have hx (i : ι) : β.value (A i)ᶜ (hA i).compl = ⊥ := by
    rw [β.map_compl (A i) (hA i), hfull i, compl_top]
  rw [show (fun i => β.value (A i)ᶜ (hA i).compl) = fun _ : ι => ⊥ from funext hx,
    range_const] at hn
  have hz := hn.unique isLUB_singleton
  have h := β.map_compl (⋃ i, (A i)ᶜ) (MeasurableSet.iUnion fun i => (hA i).compl)
  simpa only [compl_iUnion, compl_compl, hz, compl_bot] using h

private theorem value_congr_on_full {A B E : Set Z}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hE : MeasurableSet E)
    (hfull : β.value E hE = ⊤) (h : ∀ x ∈ E, x ∈ A ↔ x ∈ B) :
    β.value A hA = β.value B hB := by
  have hEq : A ∩ E = B ∩ E := by
    ext x
    exact ⟨fun hx => ⟨(h x hx.2).mp hx.1, hx.2⟩,
      fun hx => ⟨(h x hx.2).mpr hx.1, hx.2⟩⟩
  have heq : β.value (A ∩ E) (hA.inter hE) = β.value (B ∩ E) (hB.inter hE) := by
    congr 1
  rw [β.map_inter hcSup A E hA hE, β.map_inter hcSup B E hB hE, hfull,
    inf_top_eq, inf_top_eq] at heq
  exact heq

/-- A lift exists whenever each of the original rational cuts has a preimage.
No measure or additional representation is part of the hypothesis. -/
theorem exists_measurable_of_liftable_rationalCuts
    (f : IntrinsicRationalScalar C ⊥ ⊤)
    (hf : ∀ q, ∃ A : Set Z, ∃ hA : MeasurableSet A, β.value A hA = f.cut q) :
    ∃ g : Z → ℝ, ∃ hg : Measurable g, ∀ q : ℚ,
      β.value (g ⁻¹' Ioi (q : ℝ)) (hg measurableSet_Ioi) = f.cut q := by
  classical
  choose A hA hv using hf
  let U (q : ℚ) := ⋃ r : {r : ℚ // q < r}, A r.1
  have hmU (q : ℚ) : MeasurableSet (U q) := MeasurableSet.iUnion fun r => hA r.1
  have hU (q : ℚ) : β.value (U q) (hmU q) = f.cut q := by
    letI : Nonempty {r : ℚ // q < r} := ⟨⟨q + 1, lt_add_one q⟩⟩
    apply (coordinate_isLUB_iUnion β hcSup (fun r : {r : ℚ // q < r} => A r.1)
      (fun r => hA r.1)).unique
    simpa only [hv] using f.rounded q
  let D (q : ℚ) := (A q ∩ U q) ∪ ((A q)ᶜ ∩ (U q)ᶜ)
  have hmD (q : ℚ) : MeasurableSet (D q) :=
    ((hA q).inter (hmU q)).union ((hA q).compl.inter (hmU q).compl)
  have hD (q : ℚ) : β.value (D q) (hmD q) = ⊤ := by
    change β.value (A q ∩ U q ∪ ((A q)ᶜ ∩ (U q)ᶜ)) (hmD q) = ⊤
    rw [β.map_union hcSup _ _ ((hA q).inter (hmU q)) ((hA q).compl.inter (hmU q).compl),
      β.map_inter hcSup _ _ (hA q) (hmU q),
      β.map_inter hcSup _ _ (hA q).compl (hmU q).compl,
      β.map_compl (A q) (hA q), β.map_compl (U q) (hmU q), hv q, hU q,
      inf_idem, inf_idem, sup_compl_eq_top]
  let L := ⋃ q, A q
  let H := ⋃ q, (A q)ᶜ
  have hmL : MeasurableSet L := MeasurableSet.iUnion hA
  have hmH : MeasurableSet H := MeasurableSet.iUnion fun q => (hA q).compl
  have hL : β.value L hmL = ⊤ := by
    apply (coordinate_isLUB_iUnion β hcSup A hA).unique
    simpa only [hv] using f.exhaustive
  have hH : β.value H hmH = ⊤ := by
    have hb := coordinate_isLUB_iUnion β hcSup (fun q => (A q)ᶜ) (fun q => (hA q).compl)
    have hx (q : ℚ) : β.value (A q)ᶜ (hA q).compl = (f.cut q)ᶜ := by
      rw [β.map_compl (A q) (hA q), hv q]
    rw [show (fun q => β.value (A q)ᶜ (hA q).compl) = fun q => (f.cut q)ᶜ from funext hx] at hb
    have hf' : IsLUB (Compl.compl '' range f.cut) (⊥ : C)ᶜ :=
      (OrderIso.compl C).isGLB_image'.mpr f.finite
    apply hb.unique
    simpa only [compl_bot, ← range_comp, Function.comp_def] using hf'
  let E := (L ∩ H) ∩ ⋂ q, D q
  have hmE : MeasurableSet E := (hmL.inter hmH).inter (MeasurableSet.iInter hmD)
  have hE : β.value E hmE = ⊤ := by
    change β.value (L ∩ H ∩ ⋂ q, D q) hmE = ⊤
    rw [β.map_inter hcSup _ _ (hmL.inter hmH) (MeasurableSet.iInter hmD),
      β.map_inter hcSup L H hmL hmH, hL, hH, value_iInter_eq_top hcSup β D hmD hD]
    simp only [inf_idem]
  have hsys (x : Z) (hx : x ∈ E) : RationalUpperCutSystem (fun q => x ∈ A q) := by
    have he (q : ℚ) : x ∈ A q ↔ x ∈ U q := by
      have h := mem_iInter.mp hx.2 q
      rcases h with h | h
      · exact ⟨fun _ => h.2, fun _ => h.1⟩
      · exact ⟨fun ha => (h.1 ha).elim, fun hu => (h.2 hu).elim⟩
    refine ⟨mem_iUnion.mp hx.1.1, mem_iUnion.mp hx.1.2, ?_, ?_⟩
    · intro q r hqr hr
      exact (he q).mpr (mem_iUnion.mpr ⟨⟨r, hqr⟩, hr⟩)
    · intro q hq
      obtain ⟨r, hr⟩ := mem_iUnion.mp ((he q).mp hq)
      exact ⟨r.1, r.2, hr⟩
  let g (x : Z) := if hx : x ∈ E then (hsys x hx).exists_real.choose else 0
  have hcut (q : ℚ) (x : Z) (hx : x ∈ E) : (q : ℝ) < g x ↔ x ∈ A q := by
    simpa only [g, dif_pos hx] using ((hsys x hx).exists_real.choose_spec q).symm
  have hpre (q : ℚ) : MeasurableSet (g ⁻¹' Ioi (q : ℝ)) := by
    have heq : g ⁻¹' Ioi (q : ℝ) = (E ∩ A q) ∪ (if (q : ℝ) < 0 then Eᶜ else ∅) := by
      ext x
      change (q : ℝ) < g x ↔ _
      by_cases hx : x ∈ E
      · rw [hcut q x hx]
        split_ifs <;> simp [hx]
      · simp only [g, dif_neg hx]
        split_ifs with h <;> simp [hx, h]
    rw [heq]
    apply (hmE.inter (hA q)).union
    split_ifs
    · exact hmE.compl
    · exact MeasurableSet.empty
  have hg : Measurable g := by
    change @Measurable Z ℝ _ (borel ℝ) g
    rw [Real.borel_eq_generateFrom_Ioi_rat]
    apply measurable_generateFrom
    intro B hB
    obtain ⟨q, hq⟩ := mem_iUnion.mp hB
    obtain rfl := mem_singleton_iff.mp hq
    exact hpre q
  refine ⟨g, hg, fun q => ?_⟩
  rw [← hv q]
  exact value_congr_on_full hcSup β (hg measurableSet_Ioi) (hA q) hmE hE (hcut q)

/-- Rational cuts in a given surjective quotient, as stated in Chapter 1. -/
theorem exists_measurable_of_rationalCuts_quotient
    (hβ : ∀ b : C, ∃ A : Set Z, ∃ hA : MeasurableSet A, β.value A hA = b)
    (f : IntrinsicRationalScalar C ⊥ ⊤) :
    ∃ g : Z → ℝ, ∃ hg : Measurable g, ∀ q : ℚ,
      β.value (g ⁻¹' Ioi (q : ℝ)) (hg measurableSet_Ioi) = f.cut q :=
  exists_measurable_of_liftable_rationalCuts hcSup β f (fun q => hβ (f.cut q))

end
end NakanoLattices
