import NakanoLattices.MeasureAlgebras.BooleanScalarOrder
import Mathlib.Order.Disjointed
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The positive distribution integral and monotone convergence on the original algebra. -/

namespace NakanoLattices

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

variable {C : Type*} [BooleanAlgebra C]
  (cSup : (ℕ → C) → C) (hcSup : ∀ a, IsLUB (range a) (cSup a))
  (m : BooleanSigmaMeasureData C cSup)

private theorem mass_bot : m.mass ⊥ = 0 := (m.mass_eq_zero_iff _).mpr rfl

include hcSup in
theorem booleanMeasureMass_sup_of_disjoint {a b : C} (hd : Disjoint a b) :
    m.mass (a ⊔ b) = m.mass a + m.mass b := by
  classical
  let u : ℕ → C := fun n => if n = 0 then a else if n = 1 then b else ⊥
  have hu : IsLUB (range u) (a ⊔ b) := by
    constructor
    · rintro _ ⟨n, rfl⟩
      by_cases h0 : n = 0 <;> by_cases h1 : n = 1 <;> simp [u, h0, h1, le_sup_left, le_sup_right]
    · intro d h
      exact sup_le (by simpa [u] using h (mem_range_self 0)) (by simpa [u] using h (mem_range_self 1))
  have hdis : Pairwise fun i j => Disjoint (u i) (u j) := by
    intro i j hij
    by_cases hi₀ : i = 0 <;> by_cases hi₁ : i = 1 <;>
      by_cases hj₀ : j = 0 <;> by_cases hj₁ : j = 1 <;>
        simp_all [u, hd.symm]
  have hs : ∑' n, m.mass (u n) = m.mass a + m.mass b := by
    rw [tsum_eq_sum (s := Finset.range 2)]
    · simp [Finset.sum_range_succ, u]
    · intro n hn
      have h0 : n ≠ 0 := fun h => hn (by simp [h])
      have h1 : n ≠ 1 := fun h => hn (by simp [h])
      simp [u, h0, h1, mass_bot cSup m]
  rw [← (hcSup u).unique hu, m.mass_disjointSup u hdis, hs]

include hcSup in
theorem booleanMeasureMass_mono {a b : C} (h : a ≤ b) : m.mass a ≤ m.mass b := by
  have he : a ⊔ (b \ a) = b := sup_sdiff_cancel_right h
  rw [← he, booleanMeasureMass_sup_of_disjoint cSup hcSup m disjoint_sdiff_self_right]
  exact le_self_add

include hcSup in
/-- The mass of a finite disjoint join is the sum of the original event masses. -/
theorem booleanMeasureMass_finset_sup {ι : Type*} (a : ι → C)
    (ha : Pairwise fun i j => Disjoint (a i) (a j)) (s : Finset ι) :
    m.mass (s.sup a) = ∑ i ∈ s, m.mass (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mass_bot cSup m]
  | @insert i s hi ih =>
    have hd : Disjoint (a i) (s.sup a) := Finset.disjoint_sup_right.mpr fun j hj =>
      ha (fun hij => hi (hij ▸ hj))
    rw [Finset.sup_insert, booleanMeasureMass_sup_of_disjoint cSup hcSup m hd, Finset.sum_insert hi, ih]

include hcSup in
theorem booleanMeasureMass_monotone_iSup (a : ℕ → C) (ha : Monotone a) :
    m.mass (cSup a) = ⨆ n, m.mass (a n) := by
  let d := disjointed a
  have hd : Pairwise fun i j => Disjoint (d i) (d j) := disjoint_disjointed a
  have hp (n : ℕ) : (Finset.range (n + 1)).sup d = a n := by
    rw [← partialSups_eq_sup_range, partialSups_disjointed, ha.partialSups_eq]
  have hsup : IsLUB (range d) (cSup a) := by
    constructor
    · rintro _ ⟨i, rfl⟩
      exact (disjointed_le a i).trans ((hcSup a).1 (mem_range_self i))
    · intro b hb
      apply (hcSup a).2
      rintro _ ⟨i, rfl⟩
      rw [← hp i]
      exact Finset.sup_le fun j _ => hb (mem_range_self j)
  rw [← (hcSup d).unique hsup, m.mass_disjointSup d hd, ENNReal.tsum_eq_iSup_nat]
  apply le_antisymm
  · apply iSup_le
    rintro (_ | n)
    · simp
    · rw [← booleanMeasureMass_finset_sup cSup hcSup m d hd, hp n]
      exact le_iSup (fun n => m.mass (a n)) n
  · apply iSup_le
    intro n
    rw [← hp n, booleanMeasureMass_finset_sup cSup hcSup m d hd]
    exact le_iSup (fun n => ∑ i ∈ Finset.range n, m.mass (d i)) (n + 1)

local notation "S" => IntrinsicRationalScalar C ⊥ ⊤

/-- Integral of the positive part, computed from the original real cuts. -/
def booleanPositiveIntegral (f : S) : ℝ≥0∞ :=
  intrinsicPositiveIntegral m.mass (booleanScalarReal cSup hcSup f)

/-- The signed integral is the difference of the two positive-part integrals. -/
def booleanSignedIntegral (f : S) : ℝ :=
  (booleanPositiveIntegral cSup hcSup m f).toReal -
    (booleanPositiveIntegral cSup hcSup m (booleanScalarNeg cSup hcSup f)).toReal

theorem booleanPositiveIntegral_mono {f g : S} (h : f ≤ g) :
    booleanPositiveIntegral cSup hcSup m f ≤ booleanPositiveIntegral cSup hcSup m g :=
  lintegral_mono fun t => booleanMeasureMass_mono cSup hcSup m
    (booleanScalarReal_cut_le cSup hcSup h t)

/-- Monotone convergence is the interchange of the supremum with the integral over cut levels. -/
theorem booleanPositiveIntegral_monotone_isLUB (f : ℕ → S) {g : S}
    (hf : Monotone f) (hg : IsLUB (range f) g) :
    booleanPositiveIntegral cSup hcSup m g = ⨆ n, booleanPositiveIntegral cSup hcSup m (f n) := by
  let a n t := (booleanScalarReal cSup hcSup (f n)).cut t
  let b n t := m.mass (a n t)
  have hmono (t : ℝ) : Monotone (fun n => a n t) :=
    fun _ _ h => booleanScalarReal_cut_le cSup hcSup (hf h) t
  have hmeas (n : ℕ) : Measurable (b n) :=
    (show Antitone (b n) from fun _ _ h => booleanMeasureMass_mono cSup hcSup m
      ((booleanScalarReal cSup hcSup (f n)).antitone_cut h)).measurable
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), ⨆ n, b n t := by
      apply lintegral_congr
      intro t
      change m.mass ((booleanScalarReal cSup hcSup g).cut t) = _
      rw [booleanScalar_isLUB_realCut cSup hcSup f hg]
      exact booleanMeasureMass_monotone_iSup cSup hcSup m (fun n => a n t) (hmono t)
    _ = _ := lintegral_iSup hmeas (fun _ _ h t => booleanMeasureMass_mono cSup hcSup m (hmono t h))

section Coordinate

variable {Z : Type*} [MeasurableSpace Z] (β : SigmaBooleanEvaluation Z C cSup)

local notation "F" => fun h hh => IntrinsicRealScalar.toRational (coordinateScalar β hcSup h hh)
local notation "μ" => coordinateDistribution β hcSup m

theorem booleanPositiveIntegral_coordinate (h : Z → ℝ) (hh : Measurable h) :
    booleanPositiveIntegral cSup hcSup m (F h hh) = ∫⁻ z, ENNReal.ofReal (h z) ∂μ := by
  unfold booleanPositiveIntegral
  rw [booleanScalarReal_coordinate cSup hcSup β h hh]
  exact coordinateIntegral_eq_lintegral β hcSup m h hh

private theorem ae_nonneg_coordinate (h : Z → ℝ) (hh : Measurable h)
    (h₀ : booleanScalarConst cSup hcSup 0 ≤ F h hh) : 0 ≤ᵐ[μ] h := by
  rw [booleanScalarConst_coordinate cSup hcSup β 0] at h₀
  have hbot := (coordinateScalar_le_iff cSup hcSup β (fun _ => 0) h measurable_const hh).mp h₀
  change ∀ᵐ z ∂μ, 0 ≤ h z
  rw [ae_iff]
  have hs : {z | ¬ (0 : ℝ) ≤ h z} = {z | h z < 0} := by ext; simp [not_le]
  rw [hs, coordinateDistribution_apply β hcSup m (measurableSet_lt hh measurable_const),
    hbot, mass_bot cSup m]

/-- The signed cut integral of an integrable coordinate function is its distribution integral. -/
theorem booleanSignedIntegral_coordinate (h : Z → ℝ) (hh : Measurable h) (hi : Integrable h μ) :
    booleanSignedIntegral cSup hcSup m (F h hh) = ∫ z, h z ∂μ := by
  rw [booleanSignedIntegral, booleanScalarNeg_coordinate cSup hcSup β,
    booleanPositiveIntegral_coordinate cSup hcSup m β, booleanPositiveIntegral_coordinate cSup hcSup m β]
  exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi).symm

end Coordinate

theorem booleanPositiveIntegral_add {f g : S}
    (hf : booleanScalarConst cSup hcSup 0 ≤ f) (hg : booleanScalarConst cSup hcSup 0 ≤ g) :
    booleanPositiveIntegral cSup hcSup m (booleanScalarAdd cSup hcSup f g) =
      booleanPositiveIntegral cSup hcSup m f + booleanPositiveIntegral cSup hcSup m g := by
  let u : Fin 2 → S := ![f, g]
  let β := intrinsicJointBorel cSup hcSup u
  let x : (Fin 2 → ℝ) → ℝ := Function.eval 0
  let y : (Fin 2 → ℝ) → ℝ := Function.eval 1
  have hx : Measurable x := measurable_pi_apply 0
  have hy : Measurable y := measurable_pi_apply 1
  have hfx : (coordinateScalar β hcSup x hx).toRational = f :=
    IntrinsicRationalScalar.ext (fun q => intrinsicJointBorel_coordinateCut cSup hcSup u 0 q)
  have hgy : (coordinateScalar β hcSup y hy).toRational = g :=
    IntrinsicRationalScalar.ext (fun q => intrinsicJointBorel_coordinateCut cSup hcSup u 1 q)
  rw [← hfx] at hf ⊢
  rw [← hgy] at hg ⊢
  rw [booleanScalarAdd_coordinate cSup hcSup β,
    booleanPositiveIntegral_coordinate cSup hcSup m β,
    booleanPositiveIntegral_coordinate cSup hcSup m β,
    booleanPositiveIntegral_coordinate cSup hcSup m β]
  rw [← lintegral_add_left hx.ennreal_ofReal (fun z => ENNReal.ofReal (y z))]
  apply lintegral_congr_ae
  filter_upwards [ae_nonneg_coordinate cSup hcSup m β x hx hf,
    ae_nonneg_coordinate cSup hcSup m β y hy hg] with z h₁ h₂
  exact ENNReal.ofReal_add h₁ h₂

/-- The signed-integral error is bounded by the positive integral of the absolute error. -/
theorem booleanSignedIntegral_abs_sub_le (f g : S)
    (hf : booleanPositiveIntegral cSup hcSup m (booleanScalarAbs cSup hcSup f) < ∞)
    (hg : booleanPositiveIntegral cSup hcSup m (booleanScalarAbs cSup hcSup g) < ∞) :
    |booleanSignedIntegral cSup hcSup m f - booleanSignedIntegral cSup hcSup m g| ≤
      (booleanPositiveIntegral cSup hcSup m
        (booleanScalarAbs cSup hcSup (booleanScalarSub cSup hcSup f g))).toReal := by
  let u : Fin 2 → S := ![f, g]
  let β := intrinsicJointBorel cSup hcSup u
  let x : (Fin 2 → ℝ) → ℝ := Function.eval 0
  let y : (Fin 2 → ℝ) → ℝ := Function.eval 1
  have hx : Measurable x := measurable_pi_apply 0
  have hy : Measurable y := measurable_pi_apply 1
  have hfx : (coordinateScalar β hcSup x hx).toRational = f :=
    IntrinsicRationalScalar.ext (fun q => intrinsicJointBorel_coordinateCut cSup hcSup u 0 q)
  have hgy : (coordinateScalar β hcSup y hy).toRational = g :=
    IntrinsicRationalScalar.ext (fun q => intrinsicJointBorel_coordinateCut cSup hcSup u 1 q)
  rw [← hfx] at hf ⊢
  rw [← hgy] at hg ⊢
  rw [booleanScalarAbs_coordinate cSup hcSup β, booleanPositiveIntegral_coordinate cSup hcSup m β] at hf hg
  have hi : Integrable x (coordinateDistribution β hcSup m) :=
    ⟨hx.aestronglyMeasurable, (hasFiniteIntegral_iff_norm x).mpr (by
      simpa only [Real.norm_eq_abs] using hf)⟩
  have hj : Integrable y (coordinateDistribution β hcSup m) :=
    ⟨hy.aestronglyMeasurable, (hasFiniteIntegral_iff_norm y).mpr (by
      simpa only [Real.norm_eq_abs] using hg)⟩
  rw [booleanSignedIntegral_coordinate cSup hcSup m β x hx hi,
    booleanSignedIntegral_coordinate cSup hcSup m β y hy hj,
    ← integral_sub hi hj, booleanScalarSub_coordinate cSup hcSup β,
    booleanScalarAbs_coordinate cSup hcSup β, booleanPositiveIntegral_coordinate cSup hcSup m β]
  change |∫ z, (x - y) z ∂coordinateDistribution β hcSup m| ≤
    (∫⁻ z, ENNReal.ofReal |(x - y) z| ∂coordinateDistribution β hcSup m).toReal
  rw [← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => abs_nonneg ((x - y) z))
    ((hx.sub hy).abs.aestronglyMeasurable)]
  exact abs_integral_le_integral_abs

end
end NakanoLattices
