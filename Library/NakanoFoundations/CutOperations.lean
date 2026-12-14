import NakanoFoundations.CutData
import NakanoFoundations.Mass
import Mathlib.Order.BooleanSubalgebra
import Mathlib.Order.Hom.BoundedLattice
import Mathlib.Order.Hom.Set
import Mathlib.Order.OrdContinuous
import Mathlib.MeasureTheory.Integral.Layercake

/-! Real cuts, distribution integrals, restriction of mass and transport of Boolean values. -/

namespace NakanoLattices
open MeasureTheory Set
open Filter (Eventually)
open scoped ENNReal
noncomputable section

/-- The full real-cut definition: decreasing cuts, rational rounding at
EVERY real threshold, and finite endpoint bounds on rational cuts. -/
structure IntrinsicRealScalar (C : Type*) [PartialOrder C] (zero one : C) where
  cut : ℝ → C
  antitone_cut : Antitone cut
  rounded : ∀ a : ℝ,
    IsLUB (range (fun q : {q : ℚ // a < (q : ℝ)} => cut (q.1 : ℝ))) (cut a)
  exhaustive : IsLUB (range (fun q : ℚ => cut (q : ℝ))) one
  finite : IsGLB (range (fun q : ℚ => cut (q : ℝ))) zero

namespace IntrinsicRealScalar

variable {C : Type*} [PartialOrder C] {zero one : C}

/-- Full real cuts are determined by their rational restrictions. -/
@[ext] theorem ext_rat {f g : IntrinsicRealScalar C zero one}
    (h : ∀ q : ℚ, f.cut (q : ℝ) = g.cut (q : ℝ)) : f = g := by
  have hreal : f.cut = g.cut := funext fun a =>
    (f.rounded a).unique (by simpa only [h] using g.rounded a)
  cases f
  cases g
  congr

/-- Restriction to rational thresholds gives the actual intrinsic
rational-cut scalar, with exactly the same endpoint and order data. -/
def toRational (f : IntrinsicRealScalar C zero one) : IntrinsicRationalScalar C zero one where
  cut q := f.cut (q : ℝ)
  antitone_cut := by
    intro q r hqr
    exact f.antitone_cut (by exact_mod_cast hqr)
  rounded q := by
    have hset : range (fun r : {r : ℚ // q < r} => f.cut (r.1 : ℝ)) =
        range (fun r : {r : ℚ // (q : ℝ) < (r : ℝ)} => f.cut (r.1 : ℝ)) := by
      ext c
      constructor
      · rintro ⟨r, rfl⟩
        exact ⟨⟨r.1, by exact_mod_cast r.2⟩, rfl⟩
      · rintro ⟨r, rfl⟩
        exact ⟨⟨r.1, by exact_mod_cast r.2⟩, rfl⟩
    rw [hset]
    exact f.rounded (q : ℝ)
  exhaustive := f.exhaustive
  finite := f.finite

@[simp] theorem toRational_cut (f : IntrinsicRealScalar C zero one) (q : ℚ) :
    f.toRational.cut q = f.cut (q : ℝ) := rfl

theorem toRational_injective : Function.Injective (toRational (C := C) (zero := zero) (one := one)) := by
  intro f g h
  exact ext_rat fun q => congrArg (fun r => r.cut q) h

end IntrinsicRealScalar

/-- Distribution integral of the positive part of an intrinsic scalar.
For nonnegative scalars this is exactly the manuscript's positive integral. -/
def intrinsicPositiveIntegral {C : Type*} [PartialOrder C] {zero one : C}
    (mass : C → ℝ≥0∞) (f : IntrinsicRealScalar C zero one) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), mass (f.cut t)

/-- Layer cake for the positive part of ANY measurable real function;
the source measure can be arbitrary and the integral can be infinite. -/
theorem lintegral_ofReal_eq_distribution {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F : Ω → ℝ) (hF : Measurable F) :
    (∫⁻ ω, ENNReal.ofReal (F ω) ∂μ) = ∫⁻ t in Ioi (0 : ℝ), μ {ω | t < F ω} := by
  have h := lintegral_eq_lintegral_meas_lt μ
    (Eventually.of_forall fun ω => le_max_right (F ω) 0)
    ((hF.max measurable_const).aemeasurable)
  have hleft : (∫⁻ ω, ENNReal.ofReal (max (F ω) 0) ∂μ) =
      ∫⁻ ω, ENNReal.ofReal (F ω) ∂μ := by
    apply lintegral_congr
    intro ω
    simp only [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left (zero_le _)]
  rw [hleft] at h
  refine h.trans (lintegral_congr_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  apply congrArg μ
  ext ω
  simp only [mem_setOf_eq, lt_max_iff]
  exact or_iff_left (not_lt.mpr ht.le)

section
variable {C : Type*} [BooleanAlgebra C]

def IsCountableSupClosed (cSup : (ℕ → C) → C) (S : BooleanSubalgebra C) : Prop :=
  ∀ f : ℕ → C, (∀ n, f n ∈ S) → cSup f ∈ S

def sigmaBooleanSubalgebraSup (cSup : (ℕ → C) → C) (S : BooleanSubalgebra C)
    (hS : IsCountableSupClosed cSup S) (f : ℕ → S) : S :=
  ⟨cSup (fun n => (f n).1), hS _ (fun n => (f n).2)⟩

theorem sigmaBooleanSubalgebraSup_isLUB (cSup : (ℕ → C) → C)
    (hcSup : ∀ f, IsLUB (range f) (cSup f)) (S : BooleanSubalgebra C)
    (hS : IsCountableSupClosed cSup S) (f : ℕ → S) :
    IsLUB (range f) (sigmaBooleanSubalgebraSup cSup S hS f) := by
  constructor
  · rintro _ ⟨n, rfl⟩
    exact (hcSup _).1 (mem_range_self n)
  · intro b hb
    exact (hcSup _).2 (by rintro _ ⟨n, rfl⟩; exact hb (mem_range_self n))

theorem sigmaBooleanSubalgebraSup_coe (cSup : (ℕ → C) → C) (S : BooleanSubalgebra C)
    (hS : IsCountableSupClosed cSup S) (f : ℕ → S) :
    (sigmaBooleanSubalgebraSup cSup S hS f).1 = cSup (fun n => (f n).1) := rfl

/-- Restrict ORIGINAL mass to the SAME sigma-subalgebra event classes. -/
def sigmaBooleanSubalgebraMeasureData (cSup : (ℕ → C) → C)
    (m : BooleanSigmaMeasureData C cSup) (S : BooleanSubalgebra C)
    (hS : IsCountableSupClosed cSup S) :
    BooleanSigmaMeasureData S (sigmaBooleanSubalgebraSup cSup S hS) where
  mass a := m.mass a.1
  mass_eq_zero_iff a := by
    rw [m.mass_eq_zero_iff]
    constructor
    · exact fun h => Subtype.ext h
    · exact fun h => congrArg Subtype.val h
  mass_disjointSup f hf := by
    apply m.mass_disjointSup (fun n => (f n).1)
    intro i j hij
    exact disjoint_iff.mpr (congrArg Subtype.val (disjoint_iff.mp (hf hij)))
end

section
variable {C D E : Type*} [BooleanAlgebra C] [BooleanAlgebra D] [BooleanAlgebra E]

/-- Complement preservation turns upper order continuity of a Boolean
homomorphism into lower order continuity, WITHOUT completeness assumptions. -/
theorem booleanHom_rightOrdContinuous (j : BoundedLatticeHom C D)
    (hj : LeftOrdContinuous j) : RightOrdContinuous j := by
  intro s a ha
  have hcompl : IsLUB (Compl.compl '' s) aᶜ :=
    (OrderIso.compl C).isGLB_image'.mpr ha
  have hmap := hj hcompl
  have hback : IsGLB (Compl.compl '' (j '' (Compl.compl '' s))) (j aᶜ)ᶜ :=
    (OrderIso.compl D).isLUB_image'.mpr hmap
  simpa only [image_image, Function.comp_def, map_compl', compl_compl] using hback

/-- The induced finite-real scalar is constructed by postcomposing
each ORIGINAL rational cut with the Boolean homomorphism. All scalar
cut axioms, including finiteness, are derived from order continuity. -/
def intrinsicScalarMap (j : BoundedLatticeHom C D) (hj : LeftOrdContinuous j)
    (f : IntrinsicRationalScalar C ⊥ ⊤) : IntrinsicRationalScalar D ⊥ ⊤ where
  cut r := j (f.cut r)
  antitone_cut := hj.mono.comp_antitone f.antitone_cut
  rounded r := by
    simpa only [← range_comp, Function.comp_def] using hj (f.rounded r)
  exhaustive := by
    simpa only [← range_comp, Function.comp_def, map_top] using hj f.exhaustive
  finite := by
    simpa only [← range_comp, Function.comp_def, map_bot] using
      booleanHom_rightOrdContinuous j hj f.finite

@[simp] theorem intrinsicScalarMap_cut (j : BoundedLatticeHom C D)
    (hj : LeftOrdContinuous j) (f : IntrinsicRationalScalar C ⊥ ⊤) (r : ℚ) :
    (intrinsicScalarMap j hj f).cut r = j (f.cut r) := rfl

/-- The cut-induced scalar image is UNIQUE. This is a conclusion,
not an assumed scalar lift or assumed existence certificate. -/
theorem intrinsicScalarMap_unique (j : BoundedLatticeHom C D) (hj : LeftOrdContinuous j)
    (f : IntrinsicRationalScalar C ⊥ ⊤) (g : IntrinsicRationalScalar D ⊥ ⊤)
    (hcut : ∀ r, g.cut r = j (f.cut r)) : g = intrinsicScalarMap j hj f :=
  IntrinsicRationalScalar.ext hcut

theorem intrinsicScalarMap_monotone (j : BoundedLatticeHom C D)
    (hj : LeftOrdContinuous j) : Monotone (intrinsicScalarMap j hj) :=
  fun _ _ h r => hj.mono (h r)
end

namespace SigmaBooleanEvaluation
/-- Postcompose an intrinsic Borel evaluation with an arbitrary Boolean
homomorphism. Countable-join preservation is DERIVED from order continuity. -/
def map {Z C D : Type*} [MeasurableSpace Z] [BooleanAlgebra C] [BooleanAlgebra D]
    {cSup : (ℕ → C) → C} (dSup : (ℕ → D) → D)
    (hcSup : ∀ c, IsLUB (range c) (cSup c)) (hdSup : ∀ d, IsLUB (range d) (dSup d))
    (beta : SigmaBooleanEvaluation Z C cSup)
    (j : BoundedLatticeHom C D) (hj : LeftOrdContinuous j) : SigmaBooleanEvaluation Z D dSup where
  value s hs := j (beta.value s hs)
  map_empty := by rw [beta.map_empty, map_bot]
  map_compl s hs := by rw [beta.map_compl, map_compl']
  map_iUnion s hs := by
    rw [beta.map_iUnion]
    have h : IsLUB (range (fun i => j (beta.value (s i) (hs i))))
        (j (cSup (fun i => beta.value (s i) (hs i)))) := by
      simpa only [← range_comp, Function.comp_def] using hj (hcSup _)
    exact h.unique (hdSup _)

/-- Completely intrinsic transport criterion: agreement of ORIGINAL
rational coordinate cuts implies agreement on EVERY joint Borel event.
No representation or assumed joint-calculus identity occurs in the input. -/
theorem map_value_eq_of_coordinateRatUpperCuts
    {C D : Type*} [BooleanAlgebra C] [BooleanAlgebra D]
    {cSup : (ℕ → C) → C} {dSup : (ℕ → D) → D}
    (hcSup : ∀ c, IsLUB (range c) (cSup c)) (hdSup : ∀ d, IsLUB (range d) (dSup d))
    (j : BoundedLatticeHom C D) (hj : LeftOrdContinuous j) {n : ℕ}
    (first : SigmaBooleanEvaluation (Fin n → ℝ) C cSup)
    (second : SigmaBooleanEvaluation (Fin n → ℝ) D dSup)
    (hcut : ∀ (i : Fin n) (r : ℚ),
      j (first.value ((fun z : Fin n → ℝ => z i) ⁻¹' Ioi (r : ℝ))
          ((measurable_pi_apply i) measurableSet_Ioi)) =
        second.value ((fun z : Fin n → ℝ => z i) ⁻¹' Ioi (r : ℝ))
          ((measurable_pi_apply i) measurableSet_Ioi))
    {s : Set (Fin n → ℝ)} (hs : MeasurableSet s) :
    j (first.value s hs) = second.value s hs :=
  (first.map dSup hcSup hdSup j hj).value_eq_of_coordinateRatUpperCuts second hcut hs

variable {Z C : Type*} [MeasurableSpace Z] [BooleanAlgebra C]
  {cSup : (ℕ → C) → C} (beta : SigmaBooleanEvaluation Z C cSup)
  (hSup : ∀ c, IsLUB (range c) (cSup c))

theorem map_univ : beta.value univ MeasurableSet.univ = ⊤ := by
  simpa only [compl_empty, beta.map_empty, compl_bot] using
    beta.map_compl ∅ MeasurableSet.empty

include hSup

theorem map_union (s t : Set Z) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    beta.value (s ∪ t) (hs.union ht) = beta.value s hs ⊔ beta.value t ht := by
  have hU : (⋃ k : ℕ, if k = 0 then s else t) = s ∪ t := by
    ext z
    constructor
    · intro hz
      obtain ⟨k, hk⟩ := mem_iUnion.mp hz
      by_cases h : k = 0
      · exact Or.inl (by simpa only [if_pos h] using hk)
      · exact Or.inr (by simpa only [if_neg h] using hk)
    · intro hz
      rcases hz with hz | hz
      · exact mem_iUnion.mpr ⟨0, by simpa using hz⟩
      · exact mem_iUnion.mpr ⟨1, by simpa using hz⟩
  have hm (k : ℕ) : MeasurableSet (if k = 0 then s else t) := by
    split_ifs <;> assumption
  have hv : (fun k => beta.value (if k = 0 then s else t) (hm k)) =
      (fun k : ℕ => if k = 0 then beta.value s hs else beta.value t ht) := by
    funext k
    split_ifs <;> rfl
  have hlub : IsLUB (range (fun k : ℕ =>
      if k = 0 then beta.value s hs else beta.value t ht))
      (beta.value s hs ⊔ beta.value t ht) := by
    constructor
    · rintro _ ⟨k, rfl⟩
      dsimp only
      split_ifs
      · exact le_sup_left
      · exact le_sup_right
    · intro b hb
      exact sup_le (hb ⟨0, by simp⟩) (hb ⟨1, by simp⟩)
  calc
    beta.value (s ∪ t) (hs.union ht) =
        beta.value (⋃ k : ℕ, if k = 0 then s else t) (MeasurableSet.iUnion hm) := by
      congr 1
      exact hU.symm
    _ = cSup (fun k => beta.value (if k = 0 then s else t) (hm k)) := beta.map_iUnion _ hm
    _ = cSup (fun k : ℕ => if k = 0 then beta.value s hs else beta.value t ht) := congrArg cSup hv
    _ = beta.value s hs ⊔ beta.value t ht := (hSup _).unique hlub

theorem map_inter (s t : Set Z) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    beta.value (s ∩ t) (hs.inter ht) = beta.value s hs ⊓ beta.value t ht := by
  have h := beta.map_compl (sᶜ ∪ tᶜ) (hs.compl.union ht.compl)
  rw [beta.map_union hSup sᶜ tᶜ hs.compl ht.compl, beta.map_compl s hs, beta.map_compl t ht,
    compl_sup, compl_compl, compl_compl] at h
  simpa only [compl_union, compl_compl] using h

/-- Finite intersections map to the ACTUAL finite meet in C. -/
theorem map_finset_iInter {ι : Type*} (I : Finset ι)
    (s : ι → Set Z) (hs : ∀ i, MeasurableSet (s i)) :
    beta.value (⋂ i ∈ I, s i) (MeasurableSet.biInter (Set.to_countable _) fun i _ => hs i) =
      I.inf (fun i => beta.value (s i) (hs i)) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using beta.map_univ
  | @insert i I hi ih =>
    simpa only [Finset.set_biInter_insert, Finset.inf_insert] using
      (beta.map_inter hSup (s i) (⋂ j ∈ I, s j) (hs i)
        (MeasurableSet.biInter (Set.to_countable _) fun j _ => hs j)).trans
          (congrArg (fun a => beta.value (s i) (hs i) ⊓ a) ih)

/-- Finite products evaluate as the meet of their coordinate events,
including the empty product, whose value is top. -/
theorem map_pi {n : ℕ} (beta : SigmaBooleanEvaluation (Fin n → ℝ) C cSup)
    (s : Fin n → Set ℝ) (hs : ∀ i, MeasurableSet (s i)) :
    beta.value (Set.pi univ s) (MeasurableSet.univ_pi hs) =
      Finset.univ.inf (fun i => beta.value ((fun z : Fin n → ℝ => z i) ⁻¹' s i)
        ((measurable_pi_apply i) (hs i))) := by
  have hset : Set.pi univ s =
      ⋂ i ∈ (Finset.univ : Finset (Fin n)), (fun z : Fin n → ℝ => z i) ⁻¹' s i := by
    ext z
    simp only [mem_pi, mem_univ, forall_const, mem_iInter, Finset.mem_univ, mem_preimage]
  simpa only [← hset] using beta.map_finset_iInter hSup Finset.univ
    (fun i => (fun z : Fin n → ℝ => z i) ⁻¹' s i)
    (fun i => (measurable_pi_apply i) (hs i))

end SigmaBooleanEvaluation
end
end NakanoLattices
