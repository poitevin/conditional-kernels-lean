import ConditionalKernelsNondividing.BooleanScalarTransport
import ConditionalKernelsNondividing.RationalScalarReconstruction

/-! Constructing scalar lifts of Boolean sigma maps. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Set

noncomputable section

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  {μ : Measure Ω} {ν : Measure Y}

namespace SigmaEventMorphism

/-- The sigma law applies to EVERY countable index type, not only Nat. -/
theorem map_countableUnion (j : SigmaEventMorphism μ ν)
    {ι : Type*} [Countable ι]
    (s : ι → Set Ω) (hs : ∀ i, MeasurableSet (s i))
    (t : ι → Set Y) (ht : ∀ i, MeasurableSet (t i))
    (h : ∀ i, j (MeasureAlgebra.ofSet μ (s i) (hs i)) =
      MeasureAlgebra.ofSet ν (t i) (ht i)) :
    j (MeasureAlgebra.ofSet μ (⋃ i, s i) (MeasurableSet.iUnion hs)) =
      MeasureAlgebra.ofSet ν (⋃ i, t i) (MeasurableSet.iUnion ht) := by
  cases isEmpty_or_nonempty ι with
  | inl hempty =>
    have hs0 : (⋃ i, s i) = ∅ := by ext x; simp
    have ht0 : (⋃ i, t i) = ∅ := by ext x; simp
    simpa only [hs0, ht0] using j.map_empty
  | inr hnonempty =>
    obtain ⟨e, he⟩ := exists_surjective_nat ι
    have hmap := j.map_iUnion (s ∘ e) (fun i => hs (e i))
      (t ∘ e) (fun i => ht (e i)) (fun i => h (e i))
    simpa only [Function.comp_def, he.iUnion_comp] using hmap

/-- The Boolean map sends the whole event to the whole event. -/
theorem map_univ (j : SigmaEventMorphism μ ν) :
    j (MeasureAlgebra.ofSet μ univ MeasurableSet.univ) =
      MeasureAlgebra.ofSet ν univ MeasurableSet.univ := by
  simpa only [compl_empty] using j.map_compl ∅ MeasurableSet.empty ∅ MeasurableSet.empty j.map_empty

/-- Binary union preservation is derived from the sigma law. -/
theorem map_union_of_eq (j : SigmaEventMorphism μ ν)
    (s u : Set Ω) (hs : MeasurableSet s) (hu : MeasurableSet u)
    (t v : Set Y) (ht : MeasurableSet t) (hv : MeasurableSet v)
    (h₁ : j (MeasureAlgebra.ofSet μ s hs) = MeasureAlgebra.ofSet ν t ht)
    (h₂ : j (MeasureAlgebra.ofSet μ u hu) = MeasureAlgebra.ofSet ν v hv) :
    j (MeasureAlgebra.ofSet μ (s ∪ u) (hs.union hu)) =
      MeasureAlgebra.ofSet ν (t ∪ v) (ht.union hv) := by
  have hmap := j.map_countableUnion ![s, u] (by intro i; fin_cases i <;> assumption)
    ![t, v] (by intro i; fin_cases i <;> assumption)
    (by intro i; fin_cases i; exact h₁; exact h₂)
  have hsU : (⋃ i, ![s, u] i) = s ∪ u := by ext x; simp [Fin.exists_fin_succ]
  have htU : (⋃ i, ![t, v] i) = t ∪ v := by ext x; simp [Fin.exists_fin_succ]
  simpa only [hsU, htU] using hmap

/-- Inclusion of source events forces inclusion almost everywhere of
ANY target representatives of their images. -/
theorem ae_subset_of_subset (j : SigmaEventMorphism μ ν)
    (s u : Set Ω) (hs : MeasurableSet s) (hu : MeasurableSet u)
    (t v : Set Y) (ht : MeasurableSet t) (hv : MeasurableSet v)
    (h₁ : j (MeasureAlgebra.ofSet μ s hs) = MeasureAlgebra.ofSet ν t ht)
    (h₂ : j (MeasureAlgebra.ofSet μ u hu) = MeasureAlgebra.ofSet ν v hv)
    (hsub : s ⊆ u) : t ≤ᵐ[ν] v := by
  have hmap := j.map_union_of_eq s u hs hu t v ht hv h₁ h₂
  simp only [union_eq_right.mpr hsub, h₂] at hmap
  have he := (MeasureAlgebra.ofSet_eq_iff ν hv (ht.union hv)).mp hmap
  exact he.mono fun _ h hv' => h.symm ▸ (Or.inl hv')

/-- Arbitrary measurable representatives of the images of the source
rational cuts satisfy ALL finite-real cut axioms on one conull set. -/
theorem ae_rationalCutSystem_of_images (j : SigmaEventMorphism μ ν)
    (F : Ω → ℝ) (hF : Measurable F)
    (cuts : ℚ → Set Y) (hcuts : ∀ r, MeasurableSet (cuts r))
    (himage : ∀ r : ℚ,
      j (MeasureAlgebra.ofSet μ (F ⁻¹' Ioi (r : ℝ)) (hF measurableSet_Ioi)) =
        MeasureAlgebra.ofSet ν (cuts r) (hcuts r)) :
    ∀ᵐ y ∂ν, RationalUpperCutSystem (fun r => y ∈ cuts r) := by
  have hcover : (⋃ r : ℚ, F ⁻¹' Ioi (r : ℝ)) = univ := by
    ext ω
    simp only [mem_iUnion, mem_preimage, mem_Ioi, mem_univ, iff_true]
    exact exists_rat_lt (F ω)
  have hcoverComplement : (⋃ r : ℚ, (F ⁻¹' Ioi (r : ℝ))ᶜ) = univ := by
    ext ω
    simp only [mem_iUnion, mem_compl_iff, mem_preimage, mem_Ioi, mem_univ, iff_true]
    obtain ⟨r, hr⟩ := exists_rat_gt (F ω)
    exact ⟨r, not_lt_of_gt hr⟩
  have hlower := j.map_countableUnion (fun r : ℚ => F ⁻¹' Ioi (r : ℝ))
    (fun _ => hF measurableSet_Ioi) cuts hcuts himage
  simp only [hcover, j.map_univ] at hlower
  have hnonempty : ∀ᵐ y ∂ν, ∃ r, y ∈ cuts r := by
    have he := (MeasureAlgebra.ofSet_eq_iff ν MeasurableSet.univ
      (MeasurableSet.iUnion hcuts)).mp hlower
    exact he.mono fun _ h => mem_iUnion.mp ((Iff.of_eq h).mp trivial)
  have hupper := j.map_countableUnion (fun r : ℚ => (F ⁻¹' Ioi (r : ℝ))ᶜ)
    (fun _ => (hF measurableSet_Ioi).compl) (fun r => (cuts r)ᶜ)
    (fun r => (hcuts r).compl)
    (fun r => j.map_compl _ _ _ _ (himage r))
  simp only [hcoverComplement, j.map_univ] at hupper
  have hproper : ∀ᵐ y ∂ν, ∃ r, y ∉ cuts r := by
    have he := (MeasureAlgebra.ofSet_eq_iff ν MeasurableSet.univ
      (MeasurableSet.iUnion fun r => (hcuts r).compl)).mp hupper
    exact he.mono fun _ h => mem_iUnion.mp ((Iff.of_eq h).mp trivial)
  have hdown : ∀ (r s : ℚ), ∀ᵐ y ∂ν, r < s → y ∈ cuts s → y ∈ cuts r := by
    intro r s
    by_cases hrs : r < s
    · have hs := j.ae_subset_of_subset (F ⁻¹' Ioi (s : ℝ)) (F ⁻¹' Ioi (r : ℝ))
        (hF measurableSet_Ioi) (hF measurableSet_Ioi)
        (cuts s) (cuts r) (hcuts s) (hcuts r) (himage s) (himage r)
        (fun _ h => (show (r : ℝ) < s by exact_mod_cast hrs).trans h)
      exact hs.mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => False.elim (hrs h)
  have hrounded : ∀ r : ℚ, ∀ᵐ y ∂ν, y ∈ cuts r → ∃ s, r < s ∧ y ∈ cuts s := by
    intro r
    let Index := {s : ℚ // r < s}
    have hsource : (⋃ s : Index, F ⁻¹' Ioi (s.1 : ℝ)) = F ⁻¹' Ioi (r : ℝ) := by
      ext ω
      simp only [mem_iUnion, mem_preimage, mem_Ioi]
      constructor
      · rintro ⟨s, hs⟩
        exact (show (r : ℝ) < s.1 by exact_mod_cast s.2).trans hs
      · intro h
        obtain ⟨s, hrs, hsF⟩ := exists_rat_btwn h
        exact ⟨⟨s, by exact_mod_cast hrs⟩, hsF⟩
    have hmap := j.map_countableUnion (fun s : Index => F ⁻¹' Ioi (s.1 : ℝ))
      (fun _ => hF measurableSet_Ioi) (fun s : Index => cuts s.1)
      (fun s => hcuts s.1) (fun s => himage s.1)
    simp only [hsource, himage] at hmap
    have he := (MeasureAlgebra.ofSet_eq_iff ν (hcuts r)
      (MeasurableSet.iUnion fun s : Index => hcuts s.1)).mp hmap
    exact he.mono fun y h hy => by
      obtain ⟨s, hs⟩ := mem_iUnion.mp ((Iff.of_eq h).mp hy)
      exact ⟨s.1, s.2, hs⟩
  filter_upwards [hnonempty, hproper,
    ae_all_iff.mpr (fun r => ae_all_iff.mpr (hdown r)),
    ae_all_iff.mpr hrounded] with y hn hp hd hr
  exact ⟨hn, hp, hd, hr⟩

/-- An actual scalar lift EXISTS for every Boolean sigma map, with no
finite-measure, standard-Borel-source or injectivity assumption. -/
theorem exists_scalar_image (j : SigmaEventMorphism μ ν) (F : Ω →ₘ[μ] ℝ) :
    ∃ G : Y →ₘ[ν] ℝ, ∀ r : ℚ,
      j (MeasureAlgebra.ofSet μ ((F : Ω → ℝ) ⁻¹' Ioi (r : ℝ))
        (F.measurable measurableSet_Ioi)) =
      MeasureAlgebra.ofSet ν ((G : Y → ℝ) ⁻¹' Ioi (r : ℝ))
        (G.measurable measurableSet_Ioi) := by
  let cuts (r : ℚ) := MeasureAlgebra.representative ν
    (j (MeasureAlgebra.ofSet μ ((F : Ω → ℝ) ⁻¹' Ioi (r : ℝ))
      (F.measurable measurableSet_Ioi)))
  have himage (r : ℚ) : j (MeasureAlgebra.ofSet μ ((F : Ω → ℝ) ⁻¹' Ioi (r : ℝ))
      (F.measurable measurableSet_Ioi)) = MeasureAlgebra.ofSet ν (cuts r).1 (cuts r).2 :=
    (MeasureAlgebra.ofSet_representative ν _).symm
  obtain ⟨G, hG⟩ := exists_scalar_of_ae_rationalCutSystem (fun r => (cuts r).1)
    (fun r => (cuts r).2)
    (j.ae_rationalCutSystem_of_images F F.measurable (fun r => (cuts r).1)
      (fun r => (cuts r).2) himage)
  exact ⟨G, fun r => (himage r).trans (hG r).symm⟩

/-- The scalar map is CONSTRUCTED from the Boolean map. -/
def scalarLift (j : SigmaEventMorphism μ ν) (F : Ω →ₘ[μ] ℝ) : Y →ₘ[ν] ℝ :=
  (j.exists_scalar_image F).choose

theorem scalarLift_transportsRatUpperCuts (j : SigmaEventMorphism μ ν) :
    j.TransportsRatUpperCuts j.scalarLift :=
  fun F => (j.exists_scalar_image F).choose_spec

/-- The constructed scalar map is the UNIQUE map inducing the original
Boolean map on rational cuts. No representative choices remain in its value. -/
theorem scalarLift_unique (j : SigmaEventMorphism μ ν)
    (S : (Ω →ₘ[μ] ℝ) → (Y →ₘ[ν] ℝ)) (hS : j.TransportsRatUpperCuts S) :
    S = j.scalarLift := by
  funext F
  apply scalar_eq_of_rat_upper_events_eq
  intro r
  exact (hS F r).symm.trans (j.scalarLift_transportsRatUpperCuts F r)

/-- ALL finite Borel calculus for the constructed lift, without any
supplied scalar map or cut-transport assumption. -/
theorem scalarLift_borel (j : SigmaEventMorphism μ ν)
    {n : ℕ} (F : Fin n → Ω →ₘ[μ] ℝ)
    (H : (Fin n → ℝ) → ℝ) (hH : Measurable H) :
    j.scalarLift (scalarBorelApply F H hH) =
      scalarBorelApply (fun i => j.scalarLift (F i)) H hH :=
  j.scalarMap_borel j.scalarLift j.scalarLift_transportsRatUpperCuts F H hH

end SigmaEventMorphism

end
end ConditionalKernelsNondividing
