import ConditionalKernelsNondividing.IntrinsicBorelBoxes
import ConditionalKernelsNondividing.IntrinsicBorelSubspaceTransport

/-! Literal Borel-subspace inverse-image cuts, uniqueness and
composition. The operations are the previously constructed intrinsic
operations, and no scalar transport or representation is assumed anew. -/

namespace ConditionalKernelsNondividing

open MeasureTheory Set

noncomputable section

/-- The preimage of a Borel output set under a Borel subspace function,
viewed as an event in the original finite-dimensional ambient space. -/
theorem measurableSet_borelSubspacePreimage {n : ℕ}
    (S : Set (Fin n → ℝ)) (hS : MeasurableSet S)
    (h : S → ℝ) (hh : Measurable h) {D : Set ℝ} (hD : MeasurableSet D) :
    MeasurableSet (((↑) : S → (Fin n → ℝ)) '' (h ⁻¹' D)) :=
  (MeasurableEmbedding.subtype_coe hS).measurableSet_image' (hh hD)

variable {Ω C : Type*} [MeasurableSpace Ω] [BooleanAlgebra C] (μ : Measure Ω)
  (e : C ≃o MeasureAlgebra μ)
  (he0 : e ⊥ = MeasureAlgebra.ofSet μ ∅ MeasurableSet.empty)
  (he1 : e ⊤ = MeasureAlgebra.ofSet μ univ MeasurableSet.univ)
  (cSup : (ℕ → C) → C) (hcSup : ∀ c, IsLUB (range c) (cSup c))

/-- The manuscript's EXACT Borel-subspace cut identity for EVERY
Borel output D. The right hand event is literally h inverse image D
inside S, rather than a total extension's off-domain values. -/
theorem intrinsicBorelSubspaceApply_borelCut {n : ℕ}
    (f : Fin n → IntrinsicRationalScalar C ⊥ ⊤)
    (S : Set (Fin n → ℝ)) (hS : MeasurableSet S)
    (h : S → ℝ) (hh : Measurable h)
    (hfull : (intrinsicBorelEvaluation μ e he0 he1 cSup hcSup f).value S hS = ⊤)
    {D : Set ℝ} (hD : MeasurableSet D) :
    (intrinsicUnaryBorelEvaluation μ e he0 he1 cSup hcSup
      (intrinsicBorelSubspaceApply μ e he0 he1 f S hS h hh)).value D hD =
    (intrinsicBorelEvaluation μ e he0 he1 cSup hcSup f).value
      (((↑) : S → (Fin n → ℝ)) '' (h ⁻¹' D))
      (measurableSet_borelSubspacePreimage S hS h hh hD) := by
  have hset : (((↑) : S → (Fin n → ℝ)) '' (h ⁻¹' D)) =
      S ∩ (borelSubspaceExtend S h ⁻¹' D) := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.property, by simpa only [mem_preimage, borelSubspaceExtend_coe] using hw⟩
    · rintro ⟨hz, hD⟩
      change borelSubspaceExtend S h z ∈ D at hD
      rw [borelSubspaceExtend_coe S h ⟨z, hz⟩] at hD
      exact ⟨⟨z, hz⟩, hD, rfl⟩
  have hi := (intrinsicBorelEvaluation μ e he0 he1 cSup hcSup f).map_inter hcSup
    S (borelSubspaceExtend S h ⁻¹' D) hS ((measurable_borelSubspaceExtend hS h hh) hD)
  rw [hfull, top_inf_eq] at hi
  have hi' : (intrinsicBorelEvaluation μ e he0 he1 cSup hcSup f).value
      (((↑) : S → (Fin n → ℝ)) '' (h ⁻¹' D))
      (measurableSet_borelSubspacePreimage S hS h hh hD) =
    (intrinsicBorelEvaluation μ e he0 he1 cSup hcSup f).value
      (borelSubspaceExtend S h ⁻¹' D) ((measurable_borelSubspaceExtend hS h hh) hD) := by
    simpa only [← hset] using hi
  exact (intrinsicBorelApply_borelCut μ e he0 he1 cSup hcSup f
    (borelSubspaceExtend S h) (measurable_borelSubspaceExtend hS h hh) hD).trans hi'.symm

/-- There is at most one intrinsic scalar with ALL the required
Borel-subspace inverse-image cuts. No uniqueness certificate is input. -/
theorem intrinsicBorelSubspaceApply_unique {n : ℕ}
    (f : Fin n → IntrinsicRationalScalar C ⊥ ⊤)
    (S : Set (Fin n → ℝ)) (hS : MeasurableSet S)
    (h : S → ℝ) (hh : Measurable h)
    (hfull : (intrinsicBorelEvaluation μ e he0 he1 cSup hcSup f).value S hS = ⊤)
    (g : IntrinsicRationalScalar C ⊥ ⊤)
    (hcuts : ∀ (D : Set ℝ) (hD : MeasurableSet D),
      (intrinsicUnaryBorelEvaluation μ e he0 he1 cSup hcSup g).value D hD =
      (intrinsicBorelEvaluation μ e he0 he1 cSup hcSup f).value
        (((↑) : S → (Fin n → ℝ)) '' (h ⁻¹' D))
        (measurableSet_borelSubspacePreimage S hS h hh hD)) :
    g = intrinsicBorelSubspaceApply μ e he0 he1 f S hS h hh := by
  apply IntrinsicRationalScalar.ext
  intro r
  exact (intrinsicBorelEvaluation_coordinateCut μ e he0 he1 cSup hcSup
    (fun _ : Fin 1 => g) 0 r).symm.trans
    ((hcuts (Ioi (r : ℝ)) measurableSet_Ioi).trans
      ((intrinsicBorelSubspaceApply_borelCut μ e he0 he1 cSup hcSup f S hS h hh hfull
        measurableSet_Ioi).symm.trans
        (intrinsicBorelEvaluation_coordinateCut μ e he0 he1 cSup hcSup
          (fun _ : Fin 1 => intrinsicBorelSubspaceApply μ e he0 he1 f S hS h hh) 0 r)))

include cSup hcSup in
/-- Composition through an arbitrary Borel subspace, evaluated on a
Boolean-full source domain. No choices of total extensions are input. -/
theorem intrinsicBorelSubspaceApply_comp {n k : ℕ}
    (f : Fin n → IntrinsicRationalScalar C ⊥ ⊤)
    (S : Set (Fin n → ℝ)) (hS : MeasurableSet S)
    (T : Set (Fin k → ℝ)) (hT : MeasurableSet T)
    (F : S → T) (hF : Measurable F) (G : T → ℝ) (hG : Measurable G)
    (hfull : (intrinsicBorelEvaluation μ e he0 he1 cSup hcSup f).value S hS = ⊤) :
    intrinsicBorelSubspaceApply μ e he0 he1
      (fun i => intrinsicBorelSubspaceApply μ e he0 he1 f S hS
        (fun z => (F z).val i) ((measurable_pi_apply i).comp (measurable_subtype_coe.comp hF)))
      T hT G hG =
    intrinsicBorelSubspaceApply μ e he0 he1 f S hS (fun z => G (F z)) (hG.comp hF) := by
  unfold intrinsicBorelSubspaceApply
  rw [intrinsicBorelApply_comp μ e he0 he1]
  apply intrinsicBorelApply_eq_on_full μ e he0 he1 cSup hcSup f hS hfull
  intro z hz
  have hvec : (fun i => borelSubspaceExtend S (fun w => (F w).val i) z) = (F ⟨z, hz⟩).val := by
    funext i
    exact borelSubspaceExtend_coe S (fun w => (F w).val i) ⟨z, hz⟩
  rw [hvec, borelSubspaceExtend_coe,
    borelSubspaceExtend_coe S (fun z => G (F z)) ⟨z, hz⟩]

end
end ConditionalKernelsNondividing
