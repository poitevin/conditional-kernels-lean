import ConditionalKernelsNondividing.CopyTypeConsistency
import ConditionalKernelsNondividing.SignatureRestrictionNaturality

/-! Simultaneous copied-type consistency across a language inclusion.
The SAME reduct approximating formula must work at EVERY parameter
assignment. Concrete modular approximation remains an application obligation. -/

namespace ContinuousLogic.CompleteTypeSpace

universe u v w x z

/-- An actual uniform tuple bound holds on every complete type. -/
theorem dist_evaluation_le_of_uniform_bound
    {L : Signature.{u, v, w}} {M : Prestructure.{u, v, w, x} L}
    {Names : L.SortType → Type z} (parameter : ∀ s, Names s → M.Carrier s)
    {n : ℕ} {Γ : Context L n} (φ ψ : ParameterizedFormula L Names Γ) (ε : ℝ)
    (hbound : ∀ a : M.Assignment Γ, dist (φ.value M parameter a) (ψ.value M parameter a) ≤ ε)
    (q : CompleteTypeSpace M parameter Γ) : dist (q.1 φ) (q.1 ψ) ≤ ε := by
  exact (denseRange_realizedType (domain := Γ) M parameter).induction_on q
    (p := fun t => dist (t.1 φ) (t.1 ψ) ≤ ε)
    (isClosed_le ((continuous_evaluation φ).dist (continuous_evaluation ψ)) continuous_const) hbound

end ContinuousLogic.CompleteTypeSpace

namespace ContinuousLogic.SignatureMorphism

open CompleteTypeSpace

noncomputable section

universe u v w u' v' w' x z t

variable {L : Signature.{u, v, w}} {K : Signature.{u', v', w'}}
  (I : SignatureMorphism L K) (M : Prestructure.{u', v', w', x} K)
  {Names : K.SortType → Type z} {ι : Type t}
  {n : ℕ} {Γ : Context L n}

/-- Uniform approximation using ONE original-name formula at ALL
parameter interpretations, so it also works at every copied position. -/
def HasUniformParameterReductFormulas : Prop :=
  ∀ (φ : ParameterizedFormula K Names (I.sort ∘ Γ)) (ε : ℝ), 0 < ε →
    ∃ ψ : ParameterizedFormula L (fun s => Names (I.sort s)) Γ,
      ∀ (parameter : ∀ s, Names s → M.Carrier s) (a : (I.reduct M).Assignment Γ),
        dist (ψ.value (I.reduct M) (fun s => parameter (I.sort s)) a)
          (φ.value M parameter a) < ε

/-- The literal complete-type consistency condition for ALL indexed
copies agrees in the two languages under uniform parameter approximation.
Only profiles are compared across differently interpreted copied bases. -/
theorem completeCopyTypes_iff_of_uniformParameterReductFormulas
    (happrox : I.HasUniformParameterReductFormulas (Γ := Γ) (Names := Names) M)
    {parameter : ∀ s, Names s → M.Carrier s}
    (p : CompleteTypeSpace M parameter (I.sort ∘ Γ))
    (copies : ι → ∀ s, Names s → M.Carrier s) :
    (∃ Q : CompleteTypeSpace M (fun s (b : ι × Names s) => copies b.1 s b.2) (I.sort ∘ Γ),
      ∀ i, CompleteTypeProfile.restrictParameters (fun _ b => (i, b)) Q.1 = p.1) ↔
    (∃ q : CompleteTypeSpace (I.reduct M)
        (fun s (b : ι × Names (I.sort s)) => copies b.1 (I.sort s) b.2) Γ,
      ∀ i, CompleteTypeProfile.restrictParameters (fun _ b => (i, b)) q.1 =
        (I.restrictType M (fun _ a => a) parameter p).1) := by
  let combined (s : K.SortType) (b : ι × Names s) := copies b.1 s b.2
  constructor
  · rintro ⟨Q, hQ⟩
    refine ⟨I.restrictType M (fun _ a => a) combined Q, ?_⟩
    intro i
    funext ψ
    have hnat := I.restrictType_parameterRestriction (Γ := Γ) M (fun _ b => (i, b)) combined Q
    have hvalue := congrFun (congrArg Subtype.val hnat) ψ
    exact hvalue.symm.trans (congrFun (hQ i) (I.liftParameterizedFormula (fun _ a => a) ψ))
  · rintro ⟨q, hq⟩
    obtain ⟨Q, hQ⟩ := I.restrictType_surjective (Γ := Γ) M
      (fun s (b : ι × Names (I.sort s)) => b) combined q
    refine ⟨Q, ?_⟩
    intro i
    funext φ
    let Qi := parameterRestriction (fun _ b => (i, b)) M combined Q
    change Qi.1 φ = p.1 φ
    apply eq_of_dist_eq_zero
    refine le_antisymm (le_of_not_gt fun hpos => ?_) dist_nonneg
    let ε := dist (Qi.1 φ) (p.1 φ) / 3
    have hε : 0 < ε := div_pos hpos (by norm_num)
    obtain ⟨ψ, hψ⟩ := happrox φ ε hε
    let f := I.liftParameterizedFormula (fun _ a => a) ψ
    have bound (param : ∀ s, Names s → M.Carrier s)
        (r : CompleteTypeSpace M param (I.sort ∘ Γ)) : dist (r.1 f) (r.1 φ) ≤ ε := by
      apply dist_evaluation_le_of_uniform_bound param f φ ε _ r
      intro a
      rw [show f = I.liftParameterizedFormula (fun _ a => a) ψ from rfl,
        I.value_liftParameterizedFormula]
      exact (hψ param a).le
    have hnat := I.restrictType_parameterRestriction (Γ := Γ) M (fun _ b => (i, b)) combined Q
    rw [hQ] at hnat
    have hmiddle : Qi.1 f = p.1 f :=
      (congrFun (congrArg Subtype.val hnat) ψ).trans (congrFun (hq i) ψ)
    have hleft := bound (fun s b => copies i s b) Qi
    have hright := bound parameter p
    rw [← hmiddle] at hright
    have htri := dist_triangle (Qi.1 φ) (Qi.1 f) (p.1 φ)
    rw [dist_comm (Qi.1 φ) (Qi.1 f)] at htri
    dsimp [ε] at hleft hright
    linarith

/-- Consistency in ACTUAL elementary extensions agrees for the entire
indexed family, with the original target universe on either side. -/
theorem realizingCopies_iff_of_uniformParameterReductFormulas
    (happrox : I.HasUniformParameterReductFormulas (Γ := Γ) (Names := Names) M)
    {parameter : ∀ s, Names s → M.Carrier s}
    (p : CompleteTypeSpace M parameter (I.sort ∘ Γ))
    (copies : ι → ∀ s, Names s → M.Carrier s) :
    (∃ (N : Prestructure.{u', v', w', max u' v' w' x} K)
        (e : ElementaryEmbedding M N) (a : N.Assignment (I.sort ∘ Γ)),
      ∀ i, realizedCompleteTypeProfile N (fun s b => e s (copies i s b)) a = p.1) ↔
    (∃ (N : Prestructure.{u, v, w, max u v w x} L)
        (e : ElementaryEmbedding (I.reduct M) N) (a : N.Assignment Γ),
      ∀ i, realizedCompleteTypeProfile N (fun s b => e s (copies i (I.sort s) b)) a =
        (I.restrictType M (fun _ b => b) parameter p).1) := by
  have expanded := exists_realizingCopies_iff_exists_completeCopyType
    (M := M) (Γ := I.sort ∘ Γ) p.1 copies
  have reduced := exists_realizingCopies_iff_exists_completeCopyType
    (M := I.reduct M) (Γ := Γ)
    (I.restrictType M (fun _ b => b) parameter p).1 (fun i s => copies i (I.sort s))
  have transfer := I.completeCopyTypes_iff_of_uniformParameterReductFormulas
    (Γ := Γ) M happrox p copies
  constructor
  · intro hreal
    exact reduced.mpr (transfer.mp (expanded.mp hreal))
  · intro hreal
    exact expanded.mpr (transfer.mpr (reduced.mp hreal))

/-- Expanded indiscernibility always implies reduct indiscernibility;
this direction requires neither approximation nor a surjective sort map. -/
theorem isIndiscernibleOver_reduct
    {Base : K.SortType → Type t} (base : ∀ s, Base s → M.Carrier s)
    (copies : ℕ → ∀ s, Names s → M.Carrier s) (hind : IsIndiscernibleOver base copies) :
    IsIndiscernibleOver (M := I.reduct M) (fun s => base (I.sort s))
      (fun i s => copies i (I.sort s)) := by
  intro k first second hfirst hsecond m Δ φ names
  simpa only [I.realize_liftFormula] using
    hind k first second hfirst hsecond (I.liftFormula φ) names

/-- Ambient reduct nondividing implies expanded nondividing under the
actual uniform parameter approximation. The conclusion uses the original
common-realization definition, not a weaker finite-test substitute. -/
theorem doesNotDivideOver_of_reduct
    (happrox : I.HasUniformParameterReductFormulas (Γ := Γ) (Names := Names) M)
    {Base : K.SortType → Type t} (base : ∀ s, Base s → M.Carrier s)
    {parameter : ∀ s, Names s → M.Carrier s}
    (p : CompleteTypeSpace M parameter (I.sort ∘ Γ))
    (hnd : DoesNotDivideOver (M := I.reduct M) (fun s => base (I.sort s))
      (I.restrictType M (fun _ a => a) parameter p)) : DoesNotDivideOver base p := by
  intro copies hzero hind
  have hzero' : (fun s => copies 0 (I.sort s)) = (fun s => parameter (I.sort s)) :=
    congrArg (fun c => fun s => c (I.sort s)) hzero
  have hreal := hnd (fun i s => copies i (I.sort s)) hzero'
    (I.isIndiscernibleOver_reduct M base copies hind)
  exact (I.realizingCopies_iff_of_uniformParameterReductFormulas (Γ := Γ) M happrox p copies).mpr hreal

end
end ContinuousLogic.SignatureMorphism
