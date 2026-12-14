import ConditionalKernelsNondividing.DefinableExpansionTypes
import ConditionalKernelsNondividing.Nondividing

/-! Parameter types and actual indiscernibility under a sort-surjective
language inclusion with parameter-free uniform formula approximation.
The approximation property remains an explicit application obligation. -/

namespace ContinuousLogic.SignatureMorphism

noncomputable section

universe u v w u' v' w' x z z'

variable {L : Signature.{u, v, w}} {K : Signature.{u', v', w'}}
  (I : SignatureMorphism L K) (M : Prestructure.{u', v', w', x} K)

/-- Every expanded formula on original sorts is uniformly approximable
by a parameter-free reduct formula on the SAME original context. -/
def HasUniformReductFormulas : Prop :=
  ∀ {n : ℕ} (Γ : Context L n) (φ : Formula K (I.sort ∘ Γ)) (ε : ℝ), 0 < ε →
    ∃ ψ : Formula L Γ, ∀ a : (I.reduct M).Assignment Γ,
      dist (ψ.realize (I.reduct M) a) (φ.realize M a) < ε

/-- Equality of ACTUAL parameter-family types is unchanged. Surjectivity
of the sort map allows every expanded finite context to be tested. -/
theorem parameterInterpretationsHaveSameType_iff_of_uniformReductFormulas
    (hsort : Function.Surjective I.sort) (happrox : I.HasUniformReductFormulas M)
    {Params : K.SortType → Type z}
    (source target : ∀ s, Params s → M.Carrier s) :
    ParameterInterpretationsHaveSameType (I.reduct M) (I.reduct M)
        (fun s => source (I.sort s)) (fun s => target (I.sort s)) ↔
      ParameterInterpretationsHaveSameType M M source target := by
  constructor
  · intro hsame k Δ φ names
    obtain ⟨Γ, hΓ⟩ : ∃ Γ : Context L k, I.sort ∘ Γ = Δ := by
      choose d hd using fun i => hsort (Δ i)
      exact ⟨d, funext hd⟩
    subst Δ
    apply eq_of_dist_eq_zero
    refine le_antisymm (le_of_not_gt fun hpos => ?_) dist_nonneg
    let a : (I.reduct M).Assignment Γ := fun i => source (I.sort (Γ i)) (names i)
    let b : (I.reduct M).Assignment Γ := fun i => target (I.sort (Γ i)) (names i)
    change 0 < dist (φ.realize M a) (φ.realize M b) at hpos
    let ε := dist (φ.realize M a) (φ.realize M b) / 3
    have hε : 0 < ε := div_pos hpos (by norm_num)
    obtain ⟨ψ, hψ⟩ := happrox Γ φ ε hε
    have hmiddle : ψ.realize (I.reduct M) a = ψ.realize (I.reduct M) b := hsame ψ names
    have hleft := hψ a
    have hright := hψ b
    rw [← hmiddle] at hright
    have htri := dist_triangle (φ.realize M a) (ψ.realize (I.reduct M) a) (φ.realize M b)
    rw [dist_comm (φ.realize M a) (ψ.realize (I.reduct M) a)] at htri
    dsimp [ε] at hleft hright
    linarith
  · intro hsame k Γ ψ names
    simpa only [I.realize_liftFormula] using hsame (I.liftFormula ψ) names

/-- The original definition of indiscernibility, with ALL increasing
finite selections and every formula, agrees in the two languages. -/
theorem isIndiscernibleOver_iff_of_uniformReductFormulas
    (hsort : Function.Surjective I.sort) (happrox : I.HasUniformReductFormulas M)
    {Base : K.SortType → Type z} {Names : K.SortType → Type z'}
    (base : ∀ s, Base s → M.Carrier s) (copies : ℕ → ∀ s, Names s → M.Carrier s) :
    IsIndiscernibleOver (M := I.reduct M) (fun s => base (I.sort s))
        (fun i s => copies i (I.sort s)) ↔ IsIndiscernibleOver (M := M) base copies := by
  constructor
  · intro hseq k first second hfirst hsecond
    exact (I.parameterInterpretationsHaveSameType_iff_of_uniformReductFormulas M hsort happrox
      (fun s => Sum.elim (base s) (fun i : Fin k × Names s => copies (first i.1) s i.2))
      (fun s => Sum.elim (base s) (fun i : Fin k × Names s => copies (second i.1) s i.2))).mp
        (hseq k first second hfirst hsecond)
  · intro hseq k first second hfirst hsecond
    exact (I.parameterInterpretationsHaveSameType_iff_of_uniformReductFormulas M hsort happrox
      (fun s => Sum.elim (base s) (fun i : Fin k × Names s => copies (first i.1) s i.2))
      (fun s => Sum.elim (base s) (fun i : Fin k × Names s => copies (second i.1) s i.2))).mpr
        (hseq k first second hfirst hsecond)

end
end ContinuousLogic.SignatureMorphism
