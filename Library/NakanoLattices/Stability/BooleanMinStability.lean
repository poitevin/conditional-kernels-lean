import NakanoFoundations.StableRelation
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import NakanoLattices.MeasureAlgebras.BooleanScalarIntegral
import NakanoLattices.Stability.HilbertOrderPatterns

/-! Stability of integrals of minima on the original Boolean algebra.
Finite comparisons use the distribution of just their finitely many scalars. -/

namespace NakanoLattices

open ContinuousLogic MeasureTheory Set
open scoped ENNReal InnerProductSpace

noncomputable section

section Subgraphs

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The vertical interval of length `f ω`. -/
private def subgraph (f : Ω → ℝ) : Set (Ω × ℝ) := {z | 0 < z.2 ∧ z.2 < f z.1}

private theorem measurableSet_subgraph {f : Ω → ℝ} (hf : Measurable f) : MeasurableSet (subgraph f) :=
  (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd (hf.comp measurable_fst))

omit [MeasurableSpace Ω] in
private theorem subgraph_inter (f g : Ω → ℝ) :
    subgraph f ∩ subgraph g = subgraph (fun x => min (f x) (g x)) := by
  ext z
  simp only [subgraph, mem_inter_iff, mem_setOf_eq, lt_min_iff]
  tauto

private theorem prod_subgraph (f : Ω → ℝ) (hf : Measurable f) :
    (μ.prod (volume : Measure ℝ)) (subgraph f) = ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  rw [Measure.prod_apply (measurableSet_subgraph hf)]
  apply lintegral_congr
  intro x
  change volume (Ioo 0 (f x)) = _
  rw [Real.volume_Ioo, sub_zero]

private def subgraphIndicator (f : Ω → ℝ) (hf : Measurable f)
    (hfin : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≠ ∞) : Lp ℝ 2 (μ.prod (volume : Measure ℝ)) :=
  indicatorConstLp (μ := μ.prod (volume : Measure ℝ)) 2 (measurableSet_subgraph hf) ((prod_subgraph (μ := μ) f hf).trans_ne hfin) 1

private theorem inner_subgraphIndicator (f g : Ω → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hf₀ : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≠ ∞) (hg₀ : (∫⁻ x, ENNReal.ofReal (g x) ∂μ) ≠ ∞) :
    ⟪subgraphIndicator f hf hf₀, subgraphIndicator g hg hg₀⟫_ℝ =
      (∫⁻ x, ENNReal.ofReal (min (f x) (g x)) ∂μ).toReal := by
  rw [subgraphIndicator, subgraphIndicator,
    L2.real_inner_indicatorConstLp_one_indicatorConstLp_one (measurableSet_subgraph hf)
      (measurableSet_subgraph hg) ((prod_subgraph (μ := μ) f hf).trans_ne hf₀)
      ((prod_subgraph (μ := μ) g hg).trans_ne hg₀),
    measureReal_def, subgraph_inter, prod_subgraph _ (hf.min hg)]

private theorem norm_sq_subgraphIndicator (f : Ω → ℝ) (hf : Measurable f)
    (hfin : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≠ ∞) :
    ‖subgraphIndicator f hf hfin‖ ^ 2 = (∫⁻ x, ENNReal.ofReal (f x) ∂μ).toReal := by
  simpa only [real_inner_self_eq_norm_sq, min_self] using inner_subgraphIndicator f f hf hf hfin hfin

end Subgraphs

variable {C : Type*} [BooleanAlgebra C] {cSup : (ℕ → C) → C}
  {hcSup : ∀ u, IsLUB (range u) (cSup u)} {m : BooleanSigmaMeasureData C cSup}

local notation "S" => IntrinsicRationalScalar C ⊥ ⊤
local notation "I" => booleanPositiveIntegral cSup hcSup m

theorem booleanScalarInf_coordinate {Ω : Type*} [MeasurableSpace Ω]
    (γ : SigmaBooleanEvaluation Ω C cSup) (f g : Ω → ℝ) (hf : Measurable f) (hg : Measurable g) :
    booleanScalarInf cSup hcSup (coordinateScalar γ hcSup f hf).toRational
      (coordinateScalar γ hcSup g hg).toRational =
        (coordinateScalar γ hcSup (fun z => min (f z) (g z)) (hf.min hg)).toRational := by
  apply IntrinsicRationalScalar.ext
  intro q
  rw [booleanScalarInf_cut]
  change γ.value (f ⁻¹' Ioi (q : ℝ)) (hf measurableSet_Ioi) ⊓
      γ.value (g ⁻¹' Ioi (q : ℝ)) (hg measurableSet_Ioi) =
    γ.value ((fun z => min (f z) (g z)) ⁻¹' Ioi (q : ℝ)) ((hf.min hg) measurableSet_Ioi)
  rw [← γ.map_inter hcSup _ _ (hf measurableSet_Ioi) (hg measurableSet_Ioi)]
  congr 1
  ext z
  change ((q : ℝ) < f z ∧ (q : ℝ) < g z) ↔ (q : ℝ) < min (f z) (g z)
  exact lt_min_iff.symm

/-- Normalize the integral of the minimum of two cut scalars by a common
bound on their positive integrals. -/
def normalizedBooleanMinIntegral (R : ℝ) (hR : 0 < R) (f g : S)
    (hf : I f ≤ ENNReal.ofReal R) : TruthValue :=
  ⟨(I (booleanScalarInf cSup hcSup f g)).toReal / R, div_nonneg ENNReal.toReal_nonneg hR.le,
    (div_le_one hR).2 (by
      have hle : booleanScalarInf cSup hcSup f g ≤ f := fun q => by
        rw [booleanScalarInf_cut]
        exact inf_le_left
      rw [← ENNReal.toReal_ofReal hR.le]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top ((booleanPositiveIntegral_mono _ _ _ hle).trans hf))⟩

/-- The normalized integral of the minimum is a stable relation. The proof
uses bounded inner products of interval indicators for each finite matrix. -/
theorem isStableRelation_normalizedBooleanMinIntegral {A B : Type*}
    (R : ℝ) (hR : 0 < R) (f : A → S) (g : B → S)
    (hf : ∀ a, I (f a) ≤ ENNReal.ofReal R) (hg : ∀ b, I (g b) ≤ ENNReal.ofReal R) :
    IsStableRelation (fun a b => normalizedBooleanMinIntegral R hR (f a) (g b) (hf a)) := by
  intro l u hlu
  have hgap : l * R < u * R := mul_lt_mul_of_pos_right hlu hR
  obtain ⟨n, hn⟩ := exists_size_no_bounded_pairing_pattern (R + 1) (l * R) (u * R) (by positivity) hgap
  refine ⟨n, ?_⟩
  rintro ⟨a, b, hlo, hhi⟩
  let v : Fin n ⊕ Fin n → S := Sum.elim (f ∘ a) (g ∘ b)
  let γ := intrinsicJointBorel cSup hcSup v
  let μ := coordinateDistribution γ hcSup m
  let U (i : Fin n ⊕ Fin n) : (Fin n ⊕ Fin n → ℝ) → ℝ := Function.eval i
  have hU (i : Fin n ⊕ Fin n) : Measurable (U i) := measurable_pi_apply i
  have he (i : Fin n ⊕ Fin n) : (coordinateScalar γ hcSup (U i) (hU i)).toRational = v i :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut cSup hcSup v i)
  have hInt (i : Fin n ⊕ Fin n) : (∫⁻ z, ENNReal.ofReal (U i z) ∂μ) = I (v i) := by
    rw [← he i, booleanPositiveIntegral_coordinate]
  have hbnd (i : Fin n ⊕ Fin n) : (∫⁻ z, ENNReal.ofReal (U i z) ∂μ) ≤ ENNReal.ofReal R := by
    rw [hInt]
    cases i with
    | inl i => exact hf (a i)
    | inr i => exact hg (b i)
  let w (i : Fin n ⊕ Fin n) :=
    subgraphIndicator (μ := μ) (U i) (hU i) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbnd i))
  have hnorm (i : Fin n ⊕ Fin n) : ‖w i‖ ≤ R + 1 := by
    have hw₂ : ‖w i‖ ^ 2 ≤ R := by
      dsimp only [w]
      rw [norm_sq_subgraphIndicator, ← ENNReal.toReal_ofReal hR.le]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbnd i)
    nlinarith [norm_nonneg (w i), sq_nonneg R]
  have heval (i j : Fin n) :
      ⟪w (.inl i), w (.inr j)⟫_ℝ = (I (booleanScalarInf cSup hcSup (f (a i)) (g (b j)))).toReal := by
    dsimp only [w]
    rw [inner_subgraphIndicator]
    rw [← show _ = f (a i) from he (.inl i), ← show _ = g (b j) from he (.inr j),
      booleanScalarInf_coordinate, booleanPositiveIntegral_coordinate]
  apply hn (H := Lp ℝ 2 (μ.prod (volume : Measure ℝ)))
  refine ⟨fun i => w (.inl i), fun j => w (.inr j), fun _ => hnorm _, fun _ => hnorm _, ?_, ?_⟩
  · intro i j hij
    rw [heval]
    exact (div_le_iff₀ hR).mp (hlo i j hij)
  · intro i j hij
    rw [heval]
    exact (le_div_iff₀ hR).mp (hhi i j hij)

end
end NakanoLattices
