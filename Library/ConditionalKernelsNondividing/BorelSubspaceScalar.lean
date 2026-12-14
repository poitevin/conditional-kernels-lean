import ConditionalKernelsNondividing.BooleanScalarEquiv
import Mathlib.MeasureTheory.MeasurableSpace.Embedding

/-! Borel scalar functions on conull Borel subspaces: actual zero
extensions, independence of extensions and transport by constructed lifts. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Set

noncomputable section

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  {μ : Measure Ω} {ν : Measure Y}

/-- A literal zero extension from a Borel subspace. -/
def borelSubspaceExtend {n : ℕ} (S : Set (Fin n → ℝ)) (h : S → ℝ) :
    (Fin n → ℝ) → ℝ :=
  Function.extend ((↑) : S → (Fin n → ℝ)) h (fun _ => 0)

theorem measurable_borelSubspaceExtend {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : MeasurableSet S) (h : S → ℝ) (hh : Measurable h) :
    Measurable (borelSubspaceExtend S h) :=
  (MeasurableEmbedding.subtype_coe hS).measurable_extend hh measurable_const

theorem borelSubspaceExtend_coe {n : ℕ} (S : Set (Fin n → ℝ)) (h : S → ℝ) (z : S) :
    borelSubspaceExtend S h z.1 = h z :=
  Subtype.coe_injective.extend_apply h (fun _ => 0) z

theorem borelSubspaceExtend_outside {n : ℕ} (S : Set (Fin n → ℝ)) (h : S → ℝ)
    (z : Fin n → ℝ) (hz : z ∉ S) : borelSubspaceExtend S h z = 0 := by
  apply Function.extend_apply'
  rintro ⟨w, hw⟩
  exact hz (hw ▸ w.property)

/-- Any two total Borel functions agreeing on a conull tuple domain
give the SAME actual scalar AE class. -/
theorem scalarBorelApply_eq_of_ae_mem {n : ℕ} (F : Fin n → Ω →ₘ[μ] ℝ)
    {S : Set (Fin n → ℝ)}
    (hF : ∀ᵐ ω ∂μ, (fun i => F i ω) ∈ S)
    (H K : (Fin n → ℝ) → ℝ) (hH : Measurable H) (hK : Measurable K)
    (hagree : ∀ z ∈ S, H z = K z) :
    scalarBorelApply F H hH = scalarBorelApply F K hK := by
  apply AEEqFun.ext
  have hleft : (scalarBorelApply F H hH : Ω → ℝ) =ᵐ[μ] fun ω => H (fun i => F i ω) :=
    AEEqFun.coeFn_mk _ _
  have hright : (scalarBorelApply F K hK : Ω → ℝ) =ᵐ[μ] fun ω => K (fun i => F i ω) :=
    AEEqFun.coeFn_mk _ _
  filter_upwards [hleft, hright, hF] with ω hl hr hω
  exact hl.trans ((hagree _ hω).trans hr.symm)

/-- Evaluation of a Borel function defined only on a Borel subspace. -/
def scalarBorelSubspaceApply {n : ℕ} (F : Fin n → Ω →ₘ[μ] ℝ)
    (S : Set (Fin n → ℝ)) (hS : MeasurableSet S) (h : S → ℝ) (hh : Measurable h) :
    Ω →ₘ[μ] ℝ :=
  scalarBorelApply F (borelSubspaceExtend S h) (measurable_borelSubspaceExtend hS h hh)

/-- The actual zero-extension construction agrees with EVERY measurable
total extension whenever the tuple belongs to the domain almost everywhere. -/
theorem scalarBorelSubspaceApply_eq_extension {n : ℕ} (F : Fin n → Ω →ₘ[μ] ℝ)
    (S : Set (Fin n → ℝ)) (hS : MeasurableSet S) (h : S → ℝ) (hh : Measurable h)
    (hF : ∀ᵐ ω ∂μ, (fun i => F i ω) ∈ S)
    (H : (Fin n → ℝ) → ℝ) (hH : Measurable H) (hext : ∀ z : S, H z.1 = h z) :
    scalarBorelSubspaceApply F S hS h hh = scalarBorelApply F H hH := by
  apply scalarBorelApply_eq_of_ae_mem F hF
  intro z hz
  exact (borelSubspaceExtend_coe S h ⟨z, hz⟩).trans (hext ⟨z, hz⟩).symm

/-- A Boolean sigma map preserving top sends a conull Borel tuple-domain
to a conull domain for the ACTUAL constructed scalar lift. -/
theorem SigmaEventMorphism.scalarLift_ae_mem
    (j : SigmaEventMorphism μ ν) {n : ℕ} (F : Fin n → Ω →ₘ[μ] ℝ)
    {S : Set (Fin n → ℝ)} (hS : MeasurableSet S)
    (hF : ∀ᵐ ω ∂μ, (fun i => F i ω) ∈ S) :
    ∀ᵐ y ∂ν, (fun i => j.scalarLift (F i) y) ∈ S := by
  have hsource : MeasureAlgebra.ofSet μ ((fun ω i => F i ω) ⁻¹' S)
      ((measurable_pi_iff.mpr fun i => (F i).measurable) hS) =
      MeasureAlgebra.ofSet μ univ MeasurableSet.univ := by
    apply (MeasureAlgebra.ofSet_eq_iff μ _ _).mpr
    exact hF.mono fun _ h => propext ⟨fun _ => trivial, fun _ => h⟩
  have htransport := j.scalarTuple_preimage_eq j.scalarLift
    j.scalarLift_transportsRatUpperCuts F hS
  have htarget := htransport.symm.trans ((congrArg j hsource).trans j.map_univ)
  have he := (MeasureAlgebra.ofSet_eq_iff ν _ _).mp htarget
  exact he.mono fun _ h => (Iff.of_eq h).mpr trivial

/-- Borel functions on a conull subspace transport independently of the
chosen source and target extensions. No scalar action is assumed. -/
theorem SigmaEventMorphism.scalarLift_borel_extensions
    (j : SigmaEventMorphism μ ν) {n : ℕ} (F : Fin n → Ω →ₘ[μ] ℝ)
    {S : Set (Fin n → ℝ)} (hS : MeasurableSet S)
    (hF : ∀ᵐ ω ∂μ, (fun i => F i ω) ∈ S)
    (H K : (Fin n → ℝ) → ℝ) (hH : Measurable H) (hK : Measurable K)
    (hagree : ∀ z ∈ S, H z = K z) :
    j.scalarLift (scalarBorelApply F H hH) =
      scalarBorelApply (fun i => j.scalarLift (F i)) K hK :=
  (j.scalarLift_borel F H hH).trans
    (scalarBorelApply_eq_of_ae_mem _ (j.scalarLift_ae_mem F hS hF) H K hH hK hagree)

/-- In particular, the constructed subspace evaluation commutes with
the constructed scalar lift, including functions nonzero at zero. -/
theorem SigmaEventMorphism.scalarLift_borelSubspace
    (j : SigmaEventMorphism μ ν) {n : ℕ} (F : Fin n → Ω →ₘ[μ] ℝ)
    (S : Set (Fin n → ℝ)) (hS : MeasurableSet S) (h : S → ℝ) (hh : Measurable h) :
    j.scalarLift (scalarBorelSubspaceApply F S hS h hh) =
      scalarBorelSubspaceApply (fun i => j.scalarLift (F i)) S hS h hh :=
  j.scalarLift_borel F _ _

end
end ConditionalKernelsNondividing
