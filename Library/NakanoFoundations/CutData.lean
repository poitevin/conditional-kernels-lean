import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.Order.Bounds.OrderIso

/-! Rational cuts and Boolean values on a Boolean algebra with countable joins. -/

namespace NakanoLattices
open MeasureTheory Set
noncomputable section

/-- Nonempty, proper, downward and rounded rational lower sections are
exactly the strict rational lower sections of finite real numbers. -/
structure RationalUpperCutSystem (P : ℚ → Prop) : Prop where
  nonempty : ∃ r, P r
  proper : ∃ r, ¬ P r
  downward : ∀ r s, r < s → P s → P r
  rounded : ∀ r, P r → ∃ s, r < s ∧ P s

theorem RationalUpperCutSystem.exists_real {P : ℚ → Prop}
    (h : RationalUpperCutSystem P) : ∃ x : ℝ, ∀ r : ℚ, P r ↔ (r : ℝ) < x := by
  let S : Set ℝ := (fun r : ℚ => (r : ℝ)) '' {r | P r}
  have hne : S.Nonempty := by
    obtain ⟨r, hr⟩ := h.nonempty
    exact ⟨r, r, hr, rfl⟩
  have hbd : BddAbove S := by
    obtain ⟨b, hb⟩ := h.proper
    refine ⟨(b : ℝ), ?_⟩
    rintro x ⟨r, hr, rfl⟩
    have hrb : r ≤ b := le_of_not_gt (fun hbr => hb (h.downward b r hbr hr))
    change (r : ℝ) ≤ (b : ℝ)
    exact_mod_cast hrb
  refine ⟨sSup S, fun r => ?_⟩
  constructor
  · intro hr
    obtain ⟨s, hrs, hs⟩ := h.rounded r hr
    have hle : (s : ℝ) ≤ sSup S := le_csSup hbd ⟨s, hs, rfl⟩
    exact (show (r : ℝ) < s by exact_mod_cast hrs).trans_le hle
  · intro hr
    obtain ⟨x, hx, hrx⟩ := (lt_csSup_iff hbd hne).mp hr
    obtain ⟨s, hs, rfl⟩ := hx
    change (r : ℝ) < (s : ℝ) at hrx
    exact h.downward r s (by exact_mod_cast hrx) hs

/-- Rational cuts for an intrinsic finite real scalar. The endpoints are
explicit, so this definition also applies to represented event orders
without imposing finite measure to obtain a complete-lattice instance. -/
structure IntrinsicRationalScalar (C : Type*) [PartialOrder C] (zero one : C) where
  cut : ℚ → C
  antitone_cut : Antitone cut
  rounded : ∀ r : ℚ, IsLUB (range (fun s : {s : ℚ // r < s} => cut s.1)) (cut r)
  exhaustive : IsLUB (range cut) one
  finite : IsGLB (range cut) zero

namespace IntrinsicRationalScalar

variable {C D : Type*} [PartialOrder C] [PartialOrder D] {zero one : C}

@[ext] theorem ext {f g : IntrinsicRationalScalar C zero one}
    (h : ∀ r, f.cut r = g.cut r) : f = g := by
  cases f
  cases g
  congr
  exact funext h

instance : LE (IntrinsicRationalScalar C zero one) := ⟨fun f g => ∀ r, f.cut r ≤ g.cut r⟩

instance : PartialOrder (IntrinsicRationalScalar C zero one) where
  le_refl f r := le_rfl
  le_trans _ _ _ hfg hgh r := (hfg r).trans (hgh r)
  le_antisymm _ _ hfg hgf := ext fun r => le_antisymm (hfg r) (hgf r)

/-- An event order isomorphism transports the cut axioms themselves;
no scalar representation or scalar map is an input. -/
def map (e : C ≃o D) (f : IntrinsicRationalScalar C zero one) :
    IntrinsicRationalScalar D (e zero) (e one) where
  cut r := e (f.cut r)
  antitone_cut := e.monotone.comp_antitone f.antitone_cut
  rounded r := by
    simpa only [← range_comp, Function.comp_def] using
      (e.isLUB_image').mpr (f.rounded r)
  exhaustive := by
    simpa only [← range_comp, Function.comp_def] using
      (e.isLUB_image').mpr f.exhaustive
  finite := by
    simpa only [← range_comp, Function.comp_def] using
      (e.isGLB_image').mpr f.finite

@[simp] theorem map_cut (e : C ≃o D) (f : IntrinsicRationalScalar C zero one) (r : ℚ) :
    (f.map e).cut r = e (f.cut r) := rfl

/-- Replacing only the named zero/top endpoints does not change any cut. -/
def castEndpoints {zero' one' : C} (hzero : zero = zero') (hone : one = one')
    (f : IntrinsicRationalScalar C zero one) : IntrinsicRationalScalar C zero' one' where
  cut := f.cut
  antitone_cut := f.antitone_cut
  rounded := f.rounded
  exhaustive := hone ▸ f.exhaustive
  finite := hzero ▸ f.finite

@[simp] theorem castEndpoints_cut {zero' one' : C} (hzero : zero = zero') (hone : one = one')
    (f : IntrinsicRationalScalar C zero one) (r : ℚ) :
    (f.castEndpoints hzero hone).cut r = f.cut r := rfl

/-- A Boolean representation therefore identifies the intrinsic scalar
orders by cut transport alone, before any Borel calculus is chosen. -/
def orderIso (e : C ≃o D) {zero' one' : D}
    (hzero : e zero = zero') (hone : e one = one') :
    IntrinsicRationalScalar C zero one ≃o IntrinsicRationalScalar D zero' one' where
  toFun f := (f.map e).castEndpoints hzero hone
  invFun g := (g.map e.symm).castEndpoints
    (by rw [← hzero, e.symm_apply_apply]) (by rw [← hone, e.symm_apply_apply])
  left_inv f := ext fun r => e.symm_apply_apply (f.cut r)
  right_inv g := ext fun r => e.apply_symm_apply (g.cut r)
  map_rel_iff' := by
    intro f g
    change (∀ r, e (f.cut r) ≤ e (g.cut r)) ↔ ∀ r, f.cut r ≤ g.cut r
    simp only [e.le_iff_le]

end IntrinsicRationalScalar

/-- Sigma-Boolean evaluation on measurable sets in an arbitrary Boolean
target. A countable join is specified explicitly; no arbitrary-completeness
or representation hypothesis is imposed on the Boolean algebra. -/
structure SigmaBooleanEvaluation (Z C : Type*) [MeasurableSpace Z] [BooleanAlgebra C]
    (omegaSup : (ℕ → C) → C) where
  value : ∀ s : Set Z, MeasurableSet s → C
  map_empty : value ∅ MeasurableSet.empty = ⊥
  map_compl : ∀ (s : Set Z) (hs : MeasurableSet s), value sᶜ hs.compl = (value s hs)ᶜ
  map_iUnion : ∀ (s : ℕ → Set Z) (hs : ∀ i, MeasurableSet (s i)),
    value (⋃ i, s i) (MeasurableSet.iUnion hs) = omegaSup (fun i => value (s i) (hs i))

namespace SigmaBooleanEvaluation

/-- The intrinsic sigma-algebra uniqueness argument needs only equality
on generators, complement preservation and countable-join preservation. -/
theorem value_eq_of_generators
    {Z C : Type*} [mZ : MeasurableSpace Z] [BooleanAlgebra C]
    {omegaSup : (ℕ → C) → C} (first second : SigmaBooleanEvaluation Z C omegaSup)
    (generators : Set (Set Z)) (hgen : mZ = MeasurableSpace.generateFrom generators)
    (hagrees : ∀ s ∈ generators, ∀ hs : MeasurableSet s,
      first.value s hs = second.value s hs)
    {s : Set Z} (hs : MeasurableSet s) : first.value s hs = second.value s hs := by
  have build : ∀ t, MeasurableSet[MeasurableSpace.generateFrom generators] t →
      ∃ ht : MeasurableSet t, first.value t ht = second.value t ht := by
    intro t ht
    induction ht with
    | basic t hbasic =>
      have hstd : MeasurableSet t :=
        hgen ▸ MeasurableSpace.measurableSet_generateFrom hbasic
      exact ⟨hstd, hagrees t hbasic hstd⟩
    | empty => exact ⟨MeasurableSet.empty, first.map_empty.trans second.map_empty.symm⟩
    | compl t ht ih =>
      obtain ⟨hstd, heq⟩ := ih
      exact ⟨hstd.compl, (first.map_compl t hstd).trans
        ((congrArg Compl.compl heq).trans (second.map_compl t hstd).symm)⟩
    | iUnion t ht ih =>
      choose hstd heq using ih
      exact ⟨MeasurableSet.iUnion hstd, (first.map_iUnion t hstd).trans
        ((congrArg omegaSup (funext heq)).trans (second.map_iUnion t hstd).symm)⟩
  exact (build s (hgen ▸ hs)).choose_spec

/-- Pull back the arguments of a sigma-Boolean evaluation along a
measurable map. The Boolean target and countable joins stay fixed. -/
def comap {Z W C : Type*} [MeasurableSpace Z] [MeasurableSpace W] [BooleanAlgebra C]
    {omegaSup : (ℕ → C) → C} (beta : SigmaBooleanEvaluation Z C omegaSup)
    (g : Z → W) (hg : Measurable g) : SigmaBooleanEvaluation W C omegaSup where
  value s hs := beta.value (g ⁻¹' s) (hg hs)
  map_empty := beta.map_empty
  map_compl s hs := by simpa only [preimage_compl] using beta.map_compl _ (hg hs)
  map_iUnion s hs := by
    simpa only [preimage_iUnion] using beta.map_iUnion (fun i => g ⁻¹' s i) (fun i => hg (hs i))

/-- Rational upper cuts determine EVERY one-variable Borel value in
an arbitrary Boolean target, with no representation assumption. -/
theorem value_eq_of_ratUpperCuts {C : Type*} [BooleanAlgebra C]
    {omegaSup : (ℕ → C) → C} (first second : SigmaBooleanEvaluation ℝ C omegaSup)
    (hcut : ∀ r : ℚ, first.value (Ioi (r : ℝ)) measurableSet_Ioi =
      second.value (Ioi (r : ℝ)) measurableSet_Ioi)
    {s : Set ℝ} (hs : MeasurableSet s) : first.value s hs = second.value s hs := by
  apply first.value_eq_of_generators second (⋃ r : ℚ, {Ioi (r : ℝ)})
    Real.borel_eq_generateFrom_Ioi_rat _ hs
  intro t ht hmeas
  obtain ⟨r, hr⟩ := mem_iUnion.mp ht
  have heq : t = Ioi (r : ℝ) := mem_singleton_iff.mp hr
  subst t
  exact hcut r

/-- The joint sigma-Boolean map is determined by the ORIGINAL rational
upper cuts of its coordinates. No box/intersection hypothesis, target
representation, finite measure or arbitrary completeness is needed. -/
theorem value_eq_of_coordinateRatUpperCuts {C : Type*} [BooleanAlgebra C]
    {omegaSup : (ℕ → C) → C} {n : ℕ}
    (first second : SigmaBooleanEvaluation (Fin n → ℝ) C omegaSup)
    (hcut : ∀ (i : Fin n) (r : ℚ),
      first.value ((fun z : Fin n → ℝ => z i) ⁻¹' Ioi (r : ℝ))
          ((measurable_pi_apply i) measurableSet_Ioi) =
        second.value ((fun z : Fin n → ℝ => z i) ⁻¹' Ioi (r : ℝ))
          ((measurable_pi_apply i) measurableSet_Ioi))
    {s : Set (Fin n → ℝ)} (hs : MeasurableSet s) :
    first.value s hs = second.value s hs := by
  apply first.value_eq_of_generators second
    {B | ∃ (i : Fin n) (A : Set ℝ), MeasurableSet A ∧ Function.eval i ⁻¹' A = B}
    MeasurableSpace.pi_eq_generateFrom_projections _ hs
  rintro t ⟨i, A, hA, rfl⟩ hmeas
  exact (first.comap (Function.eval i) (measurable_pi_apply i)).value_eq_of_ratUpperCuts
    (second.comap (Function.eval i) (measurable_pi_apply i)) (hcut i) hA

end SigmaBooleanEvaluation

end
end NakanoLattices
