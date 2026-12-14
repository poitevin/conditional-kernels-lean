import ConditionalKernelsNondividing.UniformControlScales
import NakanoLattices.Signatures.BooleanNakanoBalls
import NakanoLattices.Stability.LuxemburgComparison

/-! Uniform comparison of quantifier-free formulas in §5.3 on the original balls. -/

namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing ContinuousLogic GurarijBanachLattice Nakano.ContinuousLogic Set
open scoped ENNReal NNReal

noncomputable section

variable {C : Type*} [BooleanAlgebra C] {cSup : (ℕ → C) → C}
  {hcSup : ∀ u, IsLUB (Set.range u) (cSup u)} {m : BooleanSigmaMeasureData C cSup}
  {p q : BooleanNakanoExponent cSup hcSup} {L : LanguageParameters} {n : ℕ}
  {Γ : Context (nakanoSignature L) n}

/-- Apply the exponent change in the declared sort of each variable. -/
def originalExponentChangeAssignment (p q : BooleanNakanoExponent cSup hcSup)
    (a : ∀ i, ClosedBall (BooleanNakanoSpace m p) (Γ i)) :
    ∀ i, ClosedBall (BooleanNakanoSpace m q) (Γ i) :=
  fun i => exponentChangeBallEquiv p q (Γ i) (a i)

/-- Forget the sort bounds and inclusions so the scaled term estimate applies. -/
def eraseBallTerm {r : BallRadius} (t : Term (nakanoSignature L) Γ r) :
    NumericalRealLatticeTerm n := by
  refine Term.rec (motive := fun _ _ => NumericalRealLatticeTerm n) ?_ ?_ t
  · intro _ v
    cases v with | ofIndex i => exact .variable i
  · intro k Δ r symbol args ih
    change BanachLatticeFunction _ _ at symbol
    cases symbol with
    | zero => exact .zero
    | inclusion => exact ih 0
    | smul c => exact .smul (c : ℝ) (ih 0)
    | add => exact .add (ih 0) (ih 1)
    | inf => exact .latticeInf (ih 0) (ih 1)
    | sup => exact .latticeSup (ih 0) (ih 1)
    | abs => exact .latticeAbs (ih 0)

/-- Erasing the ball bounds preserves the underlying vector value. -/
theorem eraseBallTerm_eval (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)
    (a : ∀ i, ClosedBall (BooleanNakanoSpace m p) (Γ i)) {r : BallRadius}
    (t : Term (nakanoSignature L) Γ r) :
    (eraseBallTerm t).eval (fun i => (a i).1) =
      (t.realize (originalBallStructure L hp).toPrestructure a).1 := by
  refine Term.rec (motive := fun _ t =>
    (eraseBallTerm t).eval (fun i => (a i).1) =
      (t.realize (originalBallStructure L hp).toPrestructure a).1) ?_ ?_ t
  · intro _ v
    cases v
    rfl
  · intro k Δ r symbol args ih
    change BanachLatticeFunction _ _ at symbol
    cases symbol with
    | zero => rfl
    | inclusion => exact ih 0
    | smul c => exact congrArg (fun x => (c : ℝ) • x) (ih 0)
    | add => exact congrArg₂ (· + ·) (ih 0) (ih 1)
    | inf => exact congrArg₂ (· ⊓ ·) (ih 0) (ih 1)
    | sup => exact congrArg₂ (· ⊔ ·) (ih 0) (ih 1)
    | abs => exact congrArg (fun x => |x|) (ih 0)

/-- The raw distance is the norm of a difference. Its truth-value atom divides by the diameter. -/
theorem originalBallStructure_normalizedDistance (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)
    (r : BallRadius) (x y : ClosedBall (BooleanNakanoSpace m p) r) :
    (normalizedDistance (originalBallStructure L hp).toPrestructure r x y : ℝ) =
      ‖x.1 - y.1‖ / (2 * (r : ℕ)) := by
  rw [normalizedDistance_coe, NNReal.coe_div]
  change dist x.1 y.1 / (2 * (r : ℕ)) = _
  rw [dist_eq_norm]

private theorem div_gap_lt {x y d ε : ℝ} (hd : 0 < d) (h : |x - y| < ε * d) :
    |x / d - y / d| < ε := by
  rw [← sub_div, abs_div, abs_of_pos hd]
  exact (div_lt_iff₀ hd).mpr h

private theorem const_le_const {a b : ℝ} (h : a ≤ b) :
    booleanScalarConst cSup hcSup a ≤ booleanScalarConst cSup hcSup b := by
  intro k
  simp only [booleanScalarConst_cut]
  by_cases hk : (k : ℝ) < a
  · simp [hk, hk.trans_le h]
  · simp [hk]

private theorem norm_sub_le_ballDiameter (r : BallRadius)
    (x y : ClosedBall (BooleanNakanoSpace m p) r) :
    ‖x.1 - y.1‖ ≤ 2 * (r : ℕ) :=
  (norm_sub_le _ _).trans ((add_le_add x.2 y.2).trans_eq (two_mul _).symm)

/-- One exponent tolerance controls a quantifier-free formula on the original
Boolean Nakano balls, uniformly in the algebra, measure and assignment. -/
theorem exists_uniform_quantifierFree_exponentChange
    {φ : Formula (nakanoSignature L) Γ} (hφ : φ.IsQuantifierFree) (s : ℝ) :
    ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
    ∀ {D : Type*} [BooleanAlgebra D]
      (joins : (ℕ → D) → D) (hjoins : ∀ u, IsLUB (range u) (joins u))
      (mass : BooleanSigmaMeasureData D joins) (p q : BooleanNakanoExponent joins hjoins),
    p.upper ≤ s → q.upper ≤ s →
    ∀ (hpL : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀) (hqL : (2 : ℝ≥0∞) ^ q.upper ≤ L.k₀),
    booleanScalarAbs joins hjoins (booleanScalarSub joins hjoins p.scalar q.scalar) ≤
      booleanScalarConst joins hjoins η →
    ∀ (f : ∀ i, ClosedBall (BooleanNakanoSpace mass p) (Γ i)),
      dist (φ.realize (originalBallStructure (m := mass) L hpL).toPrestructure f)
        (φ.realize (originalBallStructure (m := mass) L hqL).toPrestructure
          (originalExponentChangeAssignment p q f)) < ε := by
  induction hφ with
  | @distance r left right =>
    intro ε hε
    change BallRadius at r
    let R : ℝ := 2 * (r : ℕ)
    have hr : (1 : ℝ) ≤ (r : ℕ) := by exact_mod_cast r.pos
    have hR : 0 < R := by dsimp [R]; linarith
    let term := (eraseBallTerm left).sub (eraseBallTerm right)
    obtain ⟨η, hη, hnorm⟩ := exists_uniform_termNorm_exponentChange Γ term s R hR hε
    refine ⟨η, hη, ?_⟩
    intro D inst joins hjoins mass p q hp hq hpL hqL hpq f
    let M := (originalBallStructure (m := mass) L hpL).toPrestructure
    let N := (originalBallStructure (m := mass) L hqL).toPrestructure
    let g := originalExponentChangeAssignment p q f
    have h := hnorm joins hjoins mass p q hp hq hpq f
    change ‖term.eval (fun i => (f i).1)‖ ≤ R →
      ‖term.eval (fun i => (g i).1)‖ ≤ R →
      |‖term.eval (fun i => (f i).1)‖ - ‖term.eval (fun i => (g i).1)‖| < ε at h
    simp only [term, NumericalRealLatticeTerm.eval_sub, eraseBallTerm_eval hpL f,
      eraseBallTerm_eval hqL g] at h
    have hgap := h (norm_sub_le_ballDiameter r (left.realize M f) (right.realize M f))
      (norm_sub_le_ballDiameter r (left.realize N g) (right.realize N g))
    change |(normalizedDistance M r (left.realize M f) (right.realize M f) : ℝ) -
      (normalizedDistance N r (left.realize N g) (right.realize N g) : ℝ)| < ε
    rw [originalBallStructure_normalizedDistance, originalBallStructure_normalizedDistance]
    apply div_gap_lt hR (hgap.trans_le ?_)
    exact le_mul_of_one_le_right hε.le (by dsimp [R]; linarith)
  | predicate symbol args =>
    intro ε hε
    change NakanoPredicate _ at symbol
    cases symbol with
    | norm r =>
      let term := args 0
      have hr : (0 : ℝ) < (r : ℕ) := by exact_mod_cast r.pos
      obtain ⟨η, hη, hnorm⟩ := exists_uniform_termNorm_exponentChange Γ (eraseBallTerm term)
        s (r : ℕ) hr (mul_pos hε hr)
      refine ⟨η, hη, ?_⟩
      intro D inst joins hjoins mass p q hp hq hpL hqL hpq f
      let M := (originalBallStructure (m := mass) L hpL).toPrestructure
      let N := (originalBallStructure (m := mass) L hqL).toPrestructure
      let g := originalExponentChangeAssignment p q f
      have h := hnorm joins hjoins mass p q hp hq hpq f
      change ‖(eraseBallTerm term).eval (fun i => (f i).1)‖ ≤ (r : ℕ) →
        ‖(eraseBallTerm term).eval (fun i => (g i).1)‖ ≤ (r : ℕ) →
        |‖(eraseBallTerm term).eval (fun i => (f i).1)‖ -
          ‖(eraseBallTerm term).eval (fun i => (g i).1)‖| < ε * (r : ℕ) at h
      rw [eraseBallTerm_eval hpL f, eraseBallTerm_eval hqL g] at h
      change |‖(term.realize M f).1‖ / (r : ℕ) - ‖(term.realize N g).1‖ / (r : ℕ)| < ε
      exact div_gap_lt hr (h (term.realize M f).2 (term.realize N g).2)
    | modular r =>
      let term := args 0
      have hb : 0 < (modularBound L r : ℝ) := by exact_mod_cast modularBound_pos L r
      obtain ⟨η, hη, hmod⟩ := exists_uniform_scaledTermModular Γ (eraseBallTerm term) s 1
        (mul_pos hε hb)
      refine ⟨η, hη, ?_⟩
      intro D inst joins hjoins mass p q hp hq hpL hqL hpq f
      let M := (originalBallStructure (m := mass) L hpL).toPrestructure
      let N := (originalBallStructure (m := mass) L hqL).toPrestructure
      let g := originalExponentChangeAssignment p q f
      have h := hmod joins hjoins mass p q hp hq hpq f 1 ⟨zero_le_one, le_rfl⟩
      simp only [one_smul] at h
      change |(cutModular ((eraseBallTerm term).eval (fun i => (f i).1))).toReal -
        (cutModular ((eraseBallTerm term).eval (fun i => (g i).1))).toReal| <
        ε * (modularBound L r : ℝ) at h
      rw [eraseBallTerm_eval hpL f, eraseBallTerm_eval hqL g] at h
      change |(cutModular (term.realize M f).1).toReal / (modularBound L r : ℝ) -
        (cutModular (term.realize N g).1).toReal / (modularBound L r : ℝ)| < ε
      exact div_gap_lt hb h
  | constant value =>
    intro ε hε
    refine ⟨1, zero_lt_one, ?_⟩
    intro D inst joins hjoins mass p q hp hq hpL hqL hpq f
    change dist value value < ε
    simpa only [dist_self] using hε
  | connective gate children _ ih =>
    intro ε hε
    obtain ⟨δ, hδ, hgate⟩ := Metric.uniformContinuous_iff.mp gate.uniformContinuous ε hε
    choose ηi hηi hchild using fun i => ih i (δ / 2) (half_pos hδ)
    obtain ⟨η, hη, hbound⟩ := exists_pos_forall_le_finset Finset.univ ηi (fun i _ => hηi i)
    refine ⟨η, hη, ?_⟩
    intro D inst joins hjoins mass p q hp hq hpL hqL hpq f
    let sourceValues := fun i => (children i).realize (originalBallStructure (m := mass) L hpL).toPrestructure f
    let targetValues := fun i => (children i).realize (originalBallStructure (m := mass) L hqL).toPrestructure
      (originalExponentChangeAssignment p q f)
    have hinputs : dist sourceValues targetValues ≤ δ / 2 := by
      apply (dist_pi_le_iff (half_pos hδ).le).mpr
      intro i
      exact (hchild i joins hjoins mass p q hp hq hpL hqL
        (hpq.trans (const_le_const (hbound i (Finset.mem_univ i)))) f).le
    exact hgate (hinputs.trans_lt (half_lt_self hδ))

end
end NakanoLattices.BooleanNakanoSpace
