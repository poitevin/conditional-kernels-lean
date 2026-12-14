import ConditionalKernelsNondividing.IntrinsicBooleanBorelTransport
import ConditionalKernelsNondividing.BorelSubspaceScalar

/-! Borel subspace calculus and extension independence for the SAME
constructed intrinsic Boolean scalar map, on arbitrary represented
measures. No supplied scalar lift or subspace transport certificate. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Set

noncomputable section

variable {Ω C : Type*} [MeasurableSpace Ω] [BooleanAlgebra C] (μ : Measure Ω)
  (e : C ≃o MeasureAlgebra μ)
  (he0 : e ⊥ = MeasureAlgebra.ofSet μ ∅ MeasurableSet.empty)
  (he1 : e ⊤ = MeasureAlgebra.ofSet μ univ MeasurableSet.univ)
  (cSup : (ℕ → C) → C) (hcSup : ∀ c, IsLUB (range c) (cSup c))

/-- Intrinsic Boolean value ONE is exactly almost-everywhere membership
for the DERIVED scalar representatives, on arbitrary measures. -/
theorem intrinsicBorelEvaluation_top_iff {n : ℕ}
    (f : Fin n → IntrinsicRationalScalar C ⊥ ⊤)
    {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) :
    (intrinsicBorelEvaluation μ e he0 he1 cSup hcSup f).value S hS = ⊤ ↔
      ∀ᵐ ω ∂μ, (fun i => intrinsicScalarRepresentation μ e he0 he1 (f i) ω) ∈ S := by
  constructor
  · intro h
    have hE := congrArg e h
    change e (e.symm (MeasureAlgebra.ofSet μ _ _)) = e ⊤ at hE
    rw [e.apply_symm_apply, he1] at hE
    exact ((MeasureAlgebra.ofSet_eq_iff μ _ _).mp hE).mono
      fun _ h => (Iff.of_eq h).mpr trivial
  · intro h
    apply e.injective
    change e (e.symm (MeasureAlgebra.ofSet μ _ _)) = e ⊤
    rw [e.apply_symm_apply, he1]
    apply (MeasureAlgebra.ofSet_eq_iff μ _ _).mpr
    exact h.mono fun _ h => propext ⟨fun _ => trivial, fun _ => h⟩

include cSup hcSup in
/-- The intrinsic Borel scalar value is independent of every choice
of measurable total extension on a Boolean-full Borel tuple domain. -/
theorem intrinsicBorelApply_eq_on_full {n : ℕ}
    (f : Fin n → IntrinsicRationalScalar C ⊥ ⊤)
    {S : Set (Fin n → ℝ)} (hS : MeasurableSet S)
    (hfull : (intrinsicBorelEvaluation μ e he0 he1 cSup hcSup f).value S hS = ⊤)
    (H K : (Fin n → ℝ) → ℝ) (hH : Measurable H) (hK : Measurable K)
    (hagree : ∀ z ∈ S, H z = K z) :
    intrinsicBorelApply μ e he0 he1 f H hH = intrinsicBorelApply μ e he0 he1 f K hK := by
  apply (intrinsicScalarRepresentation μ e he0 he1).injective
  change (intrinsicScalarRepresentation μ e he0 he1)
      ((intrinsicScalarRepresentation μ e he0 he1).symm _) =
    (intrinsicScalarRepresentation μ e he0 he1)
      ((intrinsicScalarRepresentation μ e he0 he1).symm _)
  rw [OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]
  exact scalarBorelApply_eq_of_ae_mem _
    ((intrinsicBorelEvaluation_top_iff μ e he0 he1 cSup hcSup f hS).mp hfull)
    H K hH hK hagree

/-- ACTUAL intrinsic evaluation by the measurable zero extension of a
Borel function on a Borel subspace. Nonzero-at-zero functions are allowed. -/
def intrinsicBorelSubspaceApply {n : ℕ} (f : Fin n → IntrinsicRationalScalar C ⊥ ⊤)
    (S : Set (Fin n → ℝ)) (hS : MeasurableSet S) (h : S → ℝ) (hh : Measurable h) :
    IntrinsicRationalScalar C ⊥ ⊤ :=
  intrinsicBorelApply μ e he0 he1 f (borelSubspaceExtend S h) (measurable_borelSubspaceExtend hS h hh)

include cSup hcSup in
theorem intrinsicBorelSubspaceApply_eq_extension {n : ℕ}
    (f : Fin n → IntrinsicRationalScalar C ⊥ ⊤)
    (S : Set (Fin n → ℝ)) (hS : MeasurableSet S) (h : S → ℝ) (hh : Measurable h)
    (hfull : (intrinsicBorelEvaluation μ e he0 he1 cSup hcSup f).value S hS = ⊤)
    (H : (Fin n → ℝ) → ℝ) (hH : Measurable H) (hext : ∀ z : S, H z.1 = h z) :
    intrinsicBorelSubspaceApply μ e he0 he1 f S hS h hh = intrinsicBorelApply μ e he0 he1 f H hH := by
  apply intrinsicBorelApply_eq_on_full μ e he0 he1 cSup hcSup f hS hfull
  intro z hz
  exact (borelSubspaceExtend_coe S h ⟨z, hz⟩).trans (hext ⟨z, hz⟩).symm

variable {Y D : Type*} [MeasurableSpace Y] [BooleanAlgebra D]
  (ν : Measure Y) (d : D ≃o MeasureAlgebra ν)
  (hd0 : d ⊥ = MeasureAlgebra.ofSet ν ∅ MeasurableSet.empty)
  (hd1 : d ⊤ = MeasureAlgebra.ofSet ν univ MeasurableSet.univ)
  (dSup : (ℕ → D) → D) (hdSup : ∀ z, IsLUB (range z) (dSup z))
  (j : BoundedLatticeHom C D) (hj : LeftOrdContinuous j)

theorem intrinsicScalarMap_full_domain {n : ℕ}
    (f : Fin n → IntrinsicRationalScalar C ⊥ ⊤)
    {S : Set (Fin n → ℝ)} (hS : MeasurableSet S)
    (hfull : (intrinsicBorelEvaluation μ e he0 he1 cSup hcSup f).value S hS = ⊤) :
    (intrinsicBorelEvaluation ν d hd0 hd1 dSup hdSup (fun i => intrinsicScalarMap j hj (f i))).value S hS = ⊤ := by
  rw [← intrinsicScalarMap_borelValue μ ν e d he0 he1 hd0 hd1 cSup dSup hcSup hdSup j hj f hS,
    hfull]
  exact j.map_top'

include cSup dSup hcSup hdSup in
/-- Source and target may use DIFFERENT total extensions. Agreement
only on the original Boolean-full subspace suffices for transport. -/
theorem intrinsicScalarMap_borel_extensions {n : ℕ}
    (f : Fin n → IntrinsicRationalScalar C ⊥ ⊤)
    {S : Set (Fin n → ℝ)} (hS : MeasurableSet S)
    (hfull : (intrinsicBorelEvaluation μ e he0 he1 cSup hcSup f).value S hS = ⊤)
    (H K : (Fin n → ℝ) → ℝ) (hH : Measurable H) (hK : Measurable K)
    (hagree : ∀ z ∈ S, H z = K z) :
    intrinsicScalarMap j hj (intrinsicBorelApply μ e he0 he1 f H hH) =
      intrinsicBorelApply ν d hd0 hd1 (fun i => intrinsicScalarMap j hj (f i)) K hK :=
  (intrinsicScalarMap_borel μ ν e d he0 he1 hd0 hd1 cSup dSup hcSup hdSup j hj f H hH).trans
    (intrinsicBorelApply_eq_on_full ν d hd0 hd1 dSup hdSup _ hS
      (intrinsicScalarMap_full_domain μ e he0 he1 cSup hcSup ν d hd0 hd1 dSup hdSup j hj f hS hfull)
      H K hH hK hagree)

include cSup dSup hcSup hdSup in
theorem intrinsicScalarMap_borelSubspace {n : ℕ}
    (f : Fin n → IntrinsicRationalScalar C ⊥ ⊤)
    (S : Set (Fin n → ℝ)) (hS : MeasurableSet S) (h : S → ℝ) (hh : Measurable h) :
    intrinsicScalarMap j hj (intrinsicBorelSubspaceApply μ e he0 he1 f S hS h hh) =
      intrinsicBorelSubspaceApply ν d hd0 hd1 (fun i => intrinsicScalarMap j hj (f i)) S hS h hh :=
  intrinsicScalarMap_borel μ ν e d he0 he1 hd0 hd1 cSup dSup hcSup hdSup j hj f _ _

end
end ConditionalKernelsNondividing
