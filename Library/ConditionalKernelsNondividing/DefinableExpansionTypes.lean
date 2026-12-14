import ConditionalKernelsNondividing.SignatureMorphism

/-! Complete types for a language expansion whose formulas are uniformly
approximable in the reduct over the specified original parameters.

This is a generic language-transfer result. It does not assert modular
definability in the Banach-lattice reduct or nondividing transfer. -/

namespace ContinuousLogic.SignatureMorphism

open CompleteTypeSpace Set

noncomputable section

universe u v w u' v' w' x y z

variable {L : Signature.{u, v, w}} {K : Signature.{u', v', w'}}
  (I : SignatureMorphism L K) (M : Prestructure.{u', v', w', x} K)
  {Names : L.SortType → Type y} {OtherNames : K.SortType → Type z}
  (name : ∀ s, Names s → OtherNames (I.sort s))
  (parameter : ∀ s, OtherNames s → M.Carrier s)
  {n : ℕ} {Γ : Context L n}

/-- Actual uniform formula approximation in the reduct, retaining the
original parameter names. This is data to be proved for an application. -/
def HasUniformReductFormulaApproximation : Prop :=
  ∀ (φ : ParameterizedFormula K OtherNames (I.sort ∘ Γ)) (ε : ℝ), 0 < ε →
    ∃ ψ : ParameterizedFormula L Names Γ,
      ∀ a : (I.reduct M).Assignment Γ,
        dist (ψ.value (I.reduct M) (fun s p => parameter (I.sort s) (name s p)) a)
          (φ.value M parameter a) < ε

/-- Restriction preserves the complete type of the SAME actual tuple. -/
theorem restrictType_realizedType (a : (I.reduct M).Assignment Γ) :
    I.restrictType M name parameter (realizedType M parameter a) =
      realizedType (I.reduct M) (fun s p => parameter (I.sort s) (name s p)) a := by
  apply CompleteTypeSpace.ext
  intro ψ
  exact I.value_liftParameterizedFormula M name ψ parameter a

/-- Every reduct complete type extends to the expansion. Compactness
and density of actual tuples suffice, with no definability premise. -/
theorem restrictType_surjective : Function.Surjective (I.restrictType (Γ := Γ) M name parameter) := by
  let restriction := I.restrictType (Γ := Γ) M name parameter
  let small := fun s p => parameter (I.sort s) (name s p)
  have hclosed : IsClosed (range restriction) :=
    (isCompact_range (I.continuous_restrictType (Γ := Γ) M name parameter)).isClosed
  have hrealized : range (realizedType (I.reduct M) small (domain := Γ)) ⊆ range restriction := by
    rintro _ ⟨a, rfl⟩
    exact ⟨realizedType M parameter a, I.restrictType_realizedType M name parameter a⟩
  intro q
  have hq : q ∈ closure (range (realizedType (I.reduct M) small (domain := Γ))) := by
    rw [(denseRange_realizedType (I.reduct M) small).closure_eq]
    exact mem_univ q
  have hq' := closure_mono hrealized hq
  rw [hclosed.closure_eq] at hq'
  exact hq'

/-- Uniform reduct formula approximation makes the expanded complete
type uniquely determined by the reduct type, including unrealized types. -/
theorem restrictType_injective_of_uniformApproximation
    (happrox : I.HasUniformReductFormulaApproximation (Γ := Γ) M name parameter) :
    Function.Injective (I.restrictType (Γ := Γ) M name parameter) := by
  intro q r heq
  apply CompleteTypeSpace.ext
  intro φ
  apply eq_of_dist_eq_zero
  refine le_antisymm (le_of_not_gt fun hpos => ?_) dist_nonneg
  let ε := dist (q.1 φ) (r.1 φ) / 3
  have hε : 0 < ε := div_pos hpos (by norm_num)
  obtain ⟨ψ, hψ⟩ := happrox φ ε hε
  let f := I.liftParameterizedFormula name ψ
  have hbound (t : CompleteTypeSpace M parameter (I.sort ∘ Γ)) :
      dist (t.1 f) (t.1 φ) ≤ ε := by
    refine (denseRange_realizedType (domain := I.sort ∘ Γ) M parameter).induction_on t
      (p := fun s => dist (s.1 f) (s.1 φ) ≤ ε)
      (isClosed_le ((continuous_evaluation f).dist (continuous_evaluation φ)) continuous_const) ?_
    intro a
    change dist (f.value M parameter a) (φ.value M parameter a) ≤ ε
    rw [show f = I.liftParameterizedFormula name ψ from rfl, I.value_liftParameterizedFormula]
    exact (hψ a).le
  have heval : q.1 f = r.1 f := congrFun (congrArg Subtype.val heq) ψ
  have htri := dist_triangle (q.1 φ) (q.1 f) (r.1 φ)
  rw [dist_comm (q.1 φ) (q.1 f)] at htri
  have hleft := hbound q
  have hright := hbound r
  rw [← heval] at hright
  dsimp [ε] at hleft hright
  linarith

/-- Restriction is a HOMEOMORPHISM under actual uniform formula
approximation. No stability, QE, saturation or size bounds are used. -/
def typeHomeomorph_of_uniformApproximation
    (happrox : I.HasUniformReductFormulaApproximation (Γ := Γ) M name parameter) :
    CompleteTypeSpace M parameter (I.sort ∘ Γ) ≃ₜ
      CompleteTypeSpace (I.reduct M) (fun s p => parameter (I.sort s) (name s p)) Γ := by
  have hc := I.continuous_restrictType (Γ := Γ) M name parameter
  exact (Equiv.ofBijective (I.restrictType (Γ := Γ) M name parameter)
    ⟨I.restrictType_injective_of_uniformApproximation M name parameter happrox,
      I.restrictType_surjective M name parameter⟩).toHomeomorphOfContinuousClosed hc hc.isClosedMap

end
end ContinuousLogic.SignatureMorphism
