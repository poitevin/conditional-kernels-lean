import NakanoLattices.MeasureAlgebras.IntrinsicJointBorel

/-! The Boolean strict-cut criterion for almost-everywhere convergence. -/

namespace NakanoLattices

open MeasureTheory Set

noncomputable section

variable {C : Type*} [BooleanAlgebra C]
  (cSup : (ℕ → C) → C) (hcSup : ∀ a, IsLUB (range a) (cSup a))

local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤

/-- The countable meet in a Boolean algebra with specified countable joins. -/
def booleanCountableInf (a : ℕ → C) : C :=
  (cSup (fun n => (a n)ᶜ))ᶜ

include hcSup in
theorem isGLB_booleanCountableInf (a : ℕ → C) :
    IsGLB (range a) (booleanCountableInf cSup a) := by
  constructor
  · rintro _ ⟨n, rfl⟩
    simpa only [booleanCountableInf, compl_compl] using
      compl_le_compl ((hcSup (fun n => (a n)ᶜ)).1 (mem_range_self n))
  · intro b hb
    have h : cSup (fun n => (a n)ᶜ) ≤ bᶜ := (hcSup _).2 (by
      rintro _ ⟨n, rfl⟩
      exact compl_le_compl (hb (mem_range_self n)))
    simpa only [booleanCountableInf, compl_compl] using compl_le_compl h

def strictErrorSet (t : ℝ) : Set (Fin 2 → ℝ) := {z | t < |z 0 - z 1|}

theorem measurableSet_strictErrorSet (t : ℝ) : MeasurableSet (strictErrorSet t) := by
  have hdiff : Continuous (fun z : Fin 2 → ℝ => z 0 - z 1) :=
    (continuous_apply (0 : Fin 2)).sub (continuous_apply (1 : Fin 2))
  exact measurableSet_lt measurable_const (continuous_abs.comp hdiff).measurable

/-- The original Boolean value of `t < |f - g|`, using the joint Borel calculus. -/
def booleanStrictErrorCut (f g : Scalar) (t : ℝ) : C :=
  (intrinsicJointBorel cSup hcSup ![f, g]).value (strictErrorSet t)
    (measurableSet_strictErrorSet t)

def errorLevel (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

/-- Chapter 1's countable meet of eventual small-error events.
Index `k` uses tolerance `1/(k+1)`, and `N+n` enumerates the tail starting at `N`. -/
def BooleanAEConverges (f : ℕ → Scalar) (g : Scalar) : Prop :=
  booleanCountableInf cSup
    (fun k => cSup (fun N => booleanCountableInf cSup
      (fun n => (booleanStrictErrorCut cSup hcSup (f (N + n)) g (errorLevel k))ᶜ))) = ⊤

/-- The complementary form says that the limsup of the strict error cuts is bottom at each tolerance. -/
theorem booleanAEConverges_iff_strictCuts (f : ℕ → Scalar) (g : Scalar) :
    BooleanAEConverges cSup hcSup f g ↔
      ∀ k : ℕ, booleanCountableInf cSup
        (fun N => cSup (fun n => booleanStrictErrorCut cSup hcSup
          (f (N + n)) g (1 / ((k : ℝ) + 1)))) = ⊥ := by
  unfold BooleanAEConverges
  simp only [booleanCountableInf, compl_compl, compl_eq_top, errorLevel]
  constructor
  · intro h k
    exact bot_unique (h ▸ (hcSup _).1 (mem_range_self k))
  · intro h
    apply bot_unique
    apply (hcSup _).2
    rintro _ ⟨k, rfl⟩
    exact (h k).le

end
end NakanoLattices
