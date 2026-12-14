import ConditionalKernelsNondividing.IntrinsicScalarRepresentation
import ConditionalKernelsNondividing.BorelEventUniqueness

/-! Constructing sigma-Boolean Borel evaluation of intrinsic scalars
from a GIVEN Boolean event representation. The scalar representation is
derived from rational cuts; no finite measure or arbitrary joins are used. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Set

noncomputable section

variable {Ω C : Type*} [MeasurableSpace Ω] [BooleanAlgebra C] (μ : Measure Ω)
  (e : C ≃o MeasureAlgebra μ)
  (hzero : e ⊥ = MeasureAlgebra.ofSet μ ∅ MeasurableSet.empty)
  (hone : e ⊤ = MeasureAlgebra.ofSet μ univ MeasurableSet.univ)

include hzero hone

/-- Complement transport follows from the event ORDER representation;
it is not an additional Boolean/scalar transport assumption. -/
theorem eventRepresentation_compl (s : Set Ω) (hs : MeasurableSet s) :
    e.symm (MeasureAlgebra.ofSet μ sᶜ hs.compl) =
      (e.symm (MeasureAlgebra.ofSet μ s hs))ᶜ := by
  let a := e.symm (MeasureAlgebra.ofSet μ s hs)
  let b := e.symm (MeasureAlgebra.ofSet μ sᶜ hs.compl)
  apply eq_compl_iff_isCompl.mpr
  constructor
  · apply disjoint_iff.mpr
    apply le_antisymm _ bot_le
    apply e.le_iff_le.mp
    rw [hzero, ← MeasureAlgebra.ofSet_representative μ (e (b ⊓ a)),
      MeasureAlgebra.ofSet_le_iff]
    have h₁ : (MeasureAlgebra.representative μ (e (b ⊓ a))).1 ≤ᵐ[μ] sᶜ := by
      apply (MeasureAlgebra.ofSet_le_iff μ
        (MeasureAlgebra.representative μ (e (b ⊓ a))).2 hs.compl).mp
      simpa only [MeasureAlgebra.ofSet_representative, b, e.apply_symm_apply] using
        e.monotone (show b ⊓ a ≤ b from inf_le_left)
    have h₂ : (MeasureAlgebra.representative μ (e (b ⊓ a))).1 ≤ᵐ[μ] s := by
      apply (MeasureAlgebra.ofSet_le_iff μ
        (MeasureAlgebra.representative μ (e (b ⊓ a))).2 hs).mp
      simpa only [MeasureAlgebra.ofSet_representative, a, e.apply_symm_apply] using
        e.monotone (show b ⊓ a ≤ a from inf_le_right)
    filter_upwards [h₁, h₂] with ω h₁ h₂
    exact fun h => (h₁ h) (h₂ h)
  · apply codisjoint_iff.mpr
    apply le_antisymm le_top
    apply e.le_iff_le.mp
    rw [hone, ← MeasureAlgebra.ofSet_representative μ (e (b ⊔ a)),
      MeasureAlgebra.ofSet_le_iff]
    have h₁ : sᶜ ≤ᵐ[μ] (MeasureAlgebra.representative μ (e (b ⊔ a))).1 := by
      apply (MeasureAlgebra.ofSet_le_iff μ hs.compl
        (MeasureAlgebra.representative μ (e (b ⊔ a))).2).mp
      simpa only [MeasureAlgebra.ofSet_representative, b, e.apply_symm_apply] using
        e.monotone (show b ≤ b ⊔ a from le_sup_left)
    have h₂ : s ≤ᵐ[μ] (MeasureAlgebra.representative μ (e (b ⊔ a))).1 := by
      apply (MeasureAlgebra.ofSet_le_iff μ hs
        (MeasureAlgebra.representative μ (e (b ⊔ a))).2).mp
      simpa only [MeasureAlgebra.ofSet_representative, a, e.apply_symm_apply] using
        e.monotone (show a ≤ b ⊔ a from le_sup_right)
    filter_upwards [h₁, h₂] with ω h₁ h₂
    intro _
    by_cases h : ω ∈ s
    · exact h₂ h
    · exact h₁ h

/-- Every measurable observable yields an ACTUAL sigma-Boolean
evaluation in the intrinsic event algebra. Only countable joins are
supplied; arbitrary lattice completeness and finite measure are absent. -/
def representedSigmaBooleanEvaluation
    (omegaSup : (ℕ → C) → C) (hSup : ∀ c, IsLUB (range c) (omegaSup c))
    {Z : Type*} [MeasurableSpace Z] (F : Ω → Z) (hF : Measurable F) :
    SigmaBooleanEvaluation Z C omegaSup where
  value s hs := e.symm (MeasureAlgebra.ofSet μ (F ⁻¹' s) (hF hs))
  map_empty := by
    change e.symm (MeasureAlgebra.ofSet μ ∅ MeasurableSet.empty) = ⊥
    rw [← hzero, e.symm_apply_apply]
  map_compl s hs := by
    simpa only [preimage_compl] using
      eventRepresentation_compl μ e hzero hone (F ⁻¹' s) (hF hs)
  map_iUnion s hs := by
    have h := (e.symm.isLUB_image').mpr (MeasureAlgebra.isLUB_ofSet_iUnion μ
      (fun i => F ⁻¹' s i) (fun i => hF (hs i)))
    have h' : IsLUB (range (fun i => e.symm (MeasureAlgebra.ofSet μ (F ⁻¹' s i) (hF (hs i)))))
        (e.symm (MeasureAlgebra.ofSet μ (F ⁻¹' ⋃ i, s i) (hF (MeasurableSet.iUnion hs)))) := by
      simpa only [← range_comp, Function.comp_def, preimage_iUnion] using h
    exact h'.unique (hSup _)

/-- Borel event evaluation EXISTS for every finite tuple of intrinsic
cut scalars as soon as an EVENT representation is given. Measurable
scalar representatives and sigma preservation are both constructed. -/
def intrinsicBorelEvaluation
    (omegaSup : (ℕ → C) → C) (hSup : ∀ c, IsLUB (range c) (omegaSup c))
    {n : ℕ} (f : Fin n → IntrinsicRationalScalar C ⊥ ⊤) :
    SigmaBooleanEvaluation (Fin n → ℝ) C omegaSup :=
  representedSigmaBooleanEvaluation μ e hzero hone omegaSup hSup
    (fun ω i => intrinsicScalarRepresentation μ e hzero hone (f i) ω)
    (measurable_pi_iff.mpr fun i =>
      (intrinsicScalarRepresentation μ e hzero hone (f i)).measurable)

/-- The constructed joint evaluation has the ORIGINAL intrinsic
rational coordinate cuts; its scalar representatives are not inputs. -/
theorem intrinsicBorelEvaluation_coordinateCut
    (omegaSup : (ℕ → C) → C) (hSup : ∀ c, IsLUB (range c) (omegaSup c))
    {n : ℕ} (f : Fin n → IntrinsicRationalScalar C ⊥ ⊤) (i : Fin n) (r : ℚ) :
    (intrinsicBorelEvaluation μ e hzero hone omegaSup hSup f).value
        ((fun z : Fin n → ℝ => z i) ⁻¹' Ioi (r : ℝ))
        ((measurable_pi_apply i) measurableSet_Ioi) = (f i).cut r := by
  change e.symm (MeasureAlgebra.ofSet μ _ _) = (f i).cut r
  apply e.injective
  rw [e.apply_symm_apply]
  exact (intrinsicScalarRepresentation_cut μ e hzero hone (f i) r).symm

/-- A finite-valued Borel operation constructs an intrinsic cut scalar
via the DERIVED scalar representation of the given event representation. -/
def intrinsicBorelApply {n : ℕ} (f : Fin n → IntrinsicRationalScalar C ⊥ ⊤)
    (H : (Fin n → ℝ) → ℝ) (hH : Measurable H) : IntrinsicRationalScalar C ⊥ ⊤ :=
  (intrinsicScalarRepresentation μ e hzero hone).symm
    (scalarBorelApply (fun i => intrinsicScalarRepresentation μ e hzero hone (f i)) H hH)

/-- Its rational cuts are exactly the preimages under the constructed
sigma-Boolean joint Borel evaluation. -/
theorem intrinsicBorelApply_cut
    (omegaSup : (ℕ → C) → C) (hSup : ∀ c, IsLUB (range c) (omegaSup c))
    {n : ℕ} (f : Fin n → IntrinsicRationalScalar C ⊥ ⊤)
    (H : (Fin n → ℝ) → ℝ) (hH : Measurable H) (r : ℚ) :
    (intrinsicBorelApply μ e hzero hone f H hH).cut r =
      (intrinsicBorelEvaluation μ e hzero hone omegaSup hSup f).value
        (H ⁻¹' Ioi (r : ℝ)) (hH measurableSet_Ioi) := by
  let R := intrinsicScalarRepresentation μ e hzero hone
  have hcut := intrinsicScalarRepresentation_cut μ e hzero hone
    (intrinsicBorelApply μ e hzero hone f H hH) r
  have hR : R (intrinsicBorelApply μ e hzero hone f H hH) =
      scalarBorelApply (fun i => R (f i)) H hH := R.apply_symm_apply _
  change e ((intrinsicBorelApply μ e hzero hone f H hH).cut r) =
    MeasureAlgebra.ofSet μ ((R (intrinsicBorelApply μ e hzero hone f H hH) : Ω → ℝ)
      ⁻¹' Ioi (r : ℝ)) _ at hcut
  rw [hR] at hcut
  apply e.injective
  change e ((intrinsicBorelApply μ e hzero hone f H hH).cut r) = e (e.symm _)
  rw [e.apply_symm_apply]
  refine hcut.trans ((MeasureAlgebra.ofSet_eq_iff μ _ _).mpr ?_)
  exact (AEEqFun.coeFn_mk _ _).mono
    fun _ h => congrArg (fun x : ℝ => x ∈ Ioi (r : ℝ)) h

/-- The constructed intrinsic operations compose for arbitrary Borel
functions and finite tuples, without boundedness or integrability. -/
theorem intrinsicBorelApply_comp {n m : ℕ}
    (f : Fin n → IntrinsicRationalScalar C ⊥ ⊤)
    (H : Fin m → (Fin n → ℝ) → ℝ) (hH : ∀ i, Measurable (H i))
    (G : (Fin m → ℝ) → ℝ) (hG : Measurable G) :
    intrinsicBorelApply μ e hzero hone
        (fun i => intrinsicBorelApply μ e hzero hone f (H i) (hH i)) G hG =
      intrinsicBorelApply μ e hzero hone f (fun z => G (fun i => H i z))
        (hG.comp (measurable_pi_iff.mpr hH)) := by
  apply (intrinsicScalarRepresentation μ e hzero hone).injective
  simp only [intrinsicBorelApply, OrderIso.apply_symm_apply]
  exact scalarBorelApply_comp _ H hH G hG

end
end ConditionalKernelsNondividing
