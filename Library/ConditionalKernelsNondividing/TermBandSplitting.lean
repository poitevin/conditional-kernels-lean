import ConditionalKernelsNondividing.CoveringAnchor
import ConditionalKernelsNondividing.TermRealizers
import Nakano.Analysis.FiniteDisjointSpan

/-! Term evaluation on disjoint supported and residual assignments. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter GurarijBanachLattice MeasureTheory Nakano.Analysis Nakano.ContinuousLogic

variable {Ω : Type*} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}
  {parameters : LanguageParameters} {n : ℕ} {Γ : Context (nakanoSignature parameters) n}

variable (hp : parameters.Compatible p)

local notation "Assignments" => Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ
local notation "M" => Structure.toPrestructure (standardNakanoStructure parameters p μ hp)

private theorem termRealizer_zero {r : BallRadius} (t : Term (nakanoSignature parameters) Γ r) :
    termRealizer t 0 = 0 := by
  simpa only [zero_smul, zero_mul] using termRealizer_smul t (0 : Fin n → ℝ) (c := 0) le_rfl

private theorem ae_assignmentValues_eq_zero_or (x y : Assignments)
    (hxy : ∀ i j, LatticeDisjoint (x i).1 (y j).1) :
    ∀ᵐ ω ∂μ, assignmentValues x ω = 0 ∨ assignmentValues y ω = 0 := by
  have hpoints : ∀ᵐ ω ∂μ, ∀ i j : Fin n, (x i).1.1 ω = 0 ∨ (y j).1.1 ω = 0 :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => latticeDisjoint_iff_ae_eq_zero_or.mp (hxy i j)
  filter_upwards [hpoints] with ω hω
  by_cases hx : ∀ i, (x i).1.1 ω = 0
  · exact Or.inl (funext hx)
  · push Not at hx
    obtain ⟨i, hi⟩ := hx
    exact Or.inr (funext fun j => (hω i j).resolve_left hi)

/-- A lattice term on the sum of two disjoint assignments is the sum of
the term evaluations on the two assignments. -/
theorem realize_term_add_of_disjoint_assignments (u x y : Assignments)
    (hu : ∀ i, (u i).1 = (x i).1 + (y i).1) (hxy : ∀ i j, LatticeDisjoint (x i).1 (y j).1)
    {r : BallRadius} (t : Term (nakanoSignature parameters) Γ r) :
    (t.realize M u).1 = (t.realize M x).1 + (t.realize M y).1 := by
  have hsum₀ (i : Fin n) : (fun ω => (u i).1.1 ω) =ᵐ[μ] fun ω => (x i).1.1 ω + (y i).1.1 ω := by
    rw [hu i]
    exact AEEqFun.coeFn_add _ _
  have hsum : ∀ᵐ ω ∂μ, assignmentValues u ω = assignmentValues x ω + assignmentValues y ω :=
    (ae_all_iff.mpr hsum₀).mono fun ω hω => funext hω
  apply Subtype.ext
  apply AEEqFun.ext
  filter_upwards [ae_termRealizer hp u t, ae_termRealizer hp x t, ae_termRealizer hp y t,
    AEEqFun.coeFn_add (t.realize M x).1.1 (t.realize M y).1.1, hsum,
    ae_assignmentValues_eq_zero_or x y hxy] with ω huω hxω hyω hadd hs hd
  change (t.realize M u).1.1 ω = (((t.realize M x).1.1 + (t.realize M y).1.1) : Ω →ₘ[μ] ℝ) ω
  rw [huω, hadd, Pi.add_apply, hxω, hyω, hs]
  rcases hd with h | h <;> simp [h, termRealizer_zero]

private theorem ae_realizedTerms_eq_zero_or (x y : Assignments)
    (hxy : ∀ i j, LatticeDisjoint (x i).1 (y j).1)
    {r s : BallRadius} (t : Term (nakanoSignature parameters) Γ r)
    (u : Term (nakanoSignature parameters) Γ s) :
    ∀ᵐ ω ∂μ, ((t.realize M x).1.1 ω = 0 ∧ (u.realize M x).1.1 ω = 0) ∨
      ((t.realize M y).1.1 ω = 0 ∧ (u.realize M y).1.1 ω = 0) := by
  filter_upwards [ae_termRealizer hp x t, ae_termRealizer hp x u, ae_termRealizer hp y t,
    ae_termRealizer hp y u, ae_assignmentValues_eq_zero_or x y hxy] with ω htx hux hty huy hd
  rcases hd with h | h
  · exact Or.inl ⟨by rw [htx, h, termRealizer_zero], by rw [hux, h, termRealizer_zero]⟩
  · exact Or.inr ⟨by rw [hty, h, termRealizer_zero], by rw [huy, h, termRealizer_zero]⟩

/-- Term evaluations on disjoint assignments remain disjoint. -/
theorem latticeDisjoint_realize_term_of_disjoint_assignments
    (x y : Assignments) (hxy : ∀ i j, LatticeDisjoint (x i).1 (y j).1)
    {r : BallRadius} (t : Term (nakanoSignature parameters) Γ r) :
    LatticeDisjoint (t.realize M x).1 (t.realize M y).1 :=
  latticeDisjoint_iff_ae_eq_zero_or.mpr
    ((ae_realizedTerms_eq_zero_or hp x y hxy t t).mono fun _ h => h.imp And.left And.left)

/-- Differences of term evaluations on the two disjoint assignments
remain disjoint, as needed to compare atomic distances. -/
theorem latticeDisjoint_sub_realize_terms_of_disjoint_assignments
    (x y : Assignments) (hxy : ∀ i j, LatticeDisjoint (x i).1 (y j).1)
    {r : BallRadius} (s t : Term (nakanoSignature parameters) Γ r) :
    LatticeDisjoint ((s.realize M x).1 - (t.realize M x).1)
      ((s.realize M y).1 - (t.realize M y).1) := by
  apply latticeDisjoint_iff_ae_eq_zero_or.mpr
  filter_upwards [ae_realizedTerms_eq_zero_or hp x y hxy s t,
    AEEqFun.coeFn_sub (s.realize M x).1.1 (t.realize M x).1.1,
    AEEqFun.coeFn_sub (s.realize M y).1.1 (t.realize M y).1.1] with ω hd hx hy
  rcases hd with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · exact Or.inl (by exact hx.trans (by rw [Pi.sub_apply, hs, ht, sub_self]))
  · exact Or.inr (by exact hy.trans (by rw [Pi.sub_apply, hs, ht, sub_self]))

/-- The modular of the scaled sum of disjoint vectors splits into the
modulars of the scaled summands. -/
theorem modular_smul_add_of_latticeDisjoint {f g : p.Space μ} (hfg : LatticeDisjoint f g) (c : ℝ) :
    p.modular μ (c • (f + g) : p.Space μ).1 =
      p.modular μ (c • f : p.Space μ).1 + p.modular μ (c • g : p.Space μ).1 := by
  rw [smul_add]
  apply modular_add_of_disjoint
  have hscaled : LatticeDisjoint (c • f) (c • g) := latticeDisjoint_iff_ae_eq_zero_or.mpr (by
    filter_upwards [latticeDisjoint_iff_ae_eq_zero_or.mp hfg,
      AEEqFun.coeFn_smul c f.1, AEEqFun.coeFn_smul c g.1] with ω hω hf hg
    change ((c • f.1 : Ω →ₘ[μ] ℝ) : Ω → ℝ) ω = 0 ∨ ((c • g.1 : Ω →ₘ[μ] ℝ) : Ω → ℝ) ω = 0
    rw [hf, hg, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    rcases hω with h | h
    · exact Or.inl (by rw [h, mul_zero])
    · exact Or.inr (by rw [h, mul_zero]))
  exact congrArg Subtype.val hscaled

end ConditionalKernelsNondividing
