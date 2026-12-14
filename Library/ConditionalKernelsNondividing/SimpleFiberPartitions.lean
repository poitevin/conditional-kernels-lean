import ConditionalKernelsNondividing.SimpleAnchorApproximation
import Nakano.Analysis.FiniteDisjointSpan

/-! The finite fibers of a simple function partition every anchor.
Weighted sums give exactly the corresponding simple anchor multiple. -/

namespace ConditionalKernelsNondividing

open GurarijBanachLattice MeasureTheory Nakano.Analysis
open scoped BigOperators Classical

noncomputable section

variable {β : Type*} {Ω : Type*} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}

def simpleFiberPart (a : p.Space μ) (s : SimpleFunc Ω β) (i : ↥s.range) : p.Space μ :=
  Exponent.Space.indicatorPart p a (s ⁻¹' {i.1}) (s.measurableSet_fiber i.1)

theorem ae_simpleFiberPart (a : p.Space μ) (s : SimpleFunc Ω β) (i : ↥s.range) :
    ((simpleFiberPart a s i).1 : Ω → ℝ) =ᵐ[μ]
      fun ω => if s ω = i.1 then a.1 ω else 0 := by
  simpa only [simpleFiberPart, Exponent.Space.coe_indicatorPart, Set.indicator_apply,
    Set.mem_preimage, Set.mem_singleton_iff] using
    aeIndicator_coeFn (s ⁻¹' {i.1}) (s.measurableSet_fiber i.1) a.1

/-- Any coefficient function on the finite fibers evaluates at the
unique fiber containing the point. -/
theorem ae_simpleFiberPart_combination (a : p.Space μ) (s : SimpleFunc Ω β)
    (c : ↥s.range → ℝ) :
    ((∑ i, c i • simpleFiberPart a s i).1 : Ω → ℝ) =ᵐ[μ]
      fun ω => c ⟨s ω, s.mem_range_self ω⟩ * a.1 ω := by
  classical
  have hsum : ((∑ i, c i • simpleFiberPart a s i).1 : Ω → ℝ) =ᵐ[μ]
      fun ω => ∑ i, (c i • simpleFiberPart a s i : p.Space μ).1 ω := by
    simpa only [Submodule.coe_sum] using aeEqFun_coe_finset_sum μ
      (fun i : ↥s.range => (c i • simpleFiberPart a s i : p.Space μ).1) Finset.univ
  have hparts : ∀ᵐ ω ∂μ, ∀ i : ↥s.range,
      (c i • simpleFiberPart a s i : p.Space μ).1 ω =
        if s ω = i.1 then c i * a.1 ω else 0 := by
    apply ae_all_iff.mpr
    intro i
    filter_upwards [ae_simpleFiberPart a s i,
      AEEqFun.coeFn_smul (c i) (simpleFiberPart a s i).1] with ω hp hsmul
    change ((c i) • (simpleFiberPart a s i).1 : Ω →ₘ[μ] ℝ) ω = _
    simp only [hsmul, Pi.smul_apply, smul_eq_mul, hp]
    split_ifs <;> simp only [mul_zero]
  filter_upwards [hsum, hparts] with ω hsumω hpartsω
  rw [hsumω]
  simp only [hpartsω]
  let i₀ : ↥s.range := ⟨s ω, s.mem_range_self ω⟩
  rw [Finset.sum_eq_single i₀]
  · simp [i₀]
  · intro i _ hi
    exact if_neg (fun h => hi (Subtype.ext h.symm))
  · intro h
    exact (h (Finset.mem_univ i₀)).elim

theorem simpleFiberPart_sum (a : p.Space μ) (s : SimpleFunc Ω β) :
    ∑ i, simpleFiberPart a s i = a := by
  apply Subtype.ext
  apply AEEqFun.ext
  simpa only [one_smul, one_mul] using ae_simpleFiberPart_combination a s (fun _ => 1)

theorem simpleFiberPart_nonneg (a : p.Space μ) (ha : 0 ≤ a) (s : SimpleFunc Ω β)
    (i : ↥s.range) : 0 ≤ simpleFiberPart a s i :=
  Exponent.Space.indicatorPart_nonneg p ha _ _

theorem simpleFiberPart_pairwise (a : p.Space μ) (s : SimpleFunc Ω β) :
    Pairwise fun i j : ↥s.range => |simpleFiberPart a s i| ⊓ |simpleFiberPart a s j| = 0 := by
  intro i j hij
  apply latticeDisjoint_iff_ae_eq_zero_or.mpr
  filter_upwards [ae_simpleFiberPart a s i, ae_simpleFiberPart a s j] with ω hi hj
  by_cases h : s ω = i.1
  · right
    rw [hj, if_neg]
    intro h'
    exact hij (Subtype.ext (h.symm.trans h'))
  · left
    rw [hi, if_neg h]

/-- Enumerate the same fibers by a finite ordinal, independently of
the anchor. This index can be shared by every parent in a tuple. -/
def simpleFiberPartFin (a : p.Space μ) (s : SimpleFunc Ω β)
    (i : Fin (Fintype.card ↥s.range)) : p.Space μ :=
  simpleFiberPart a s ((Fintype.equivFin ↥s.range).symm i)

def simpleFiberValueFin (s : SimpleFunc Ω β)
    (i : Fin (Fintype.card ↥s.range)) : β :=
  ((Fintype.equivFin ↥s.range).symm i).1

theorem simpleFiberPartFin_nonneg (a : p.Space μ) (ha : 0 ≤ a) (s : SimpleFunc Ω β)
    (i : Fin (Fintype.card ↥s.range)) : 0 ≤ simpleFiberPartFin a s i :=
  simpleFiberPart_nonneg a ha s _

theorem simpleFiberPartFin_pairwise (a : p.Space μ) (s : SimpleFunc Ω β) :
    Pairwise fun i j => |simpleFiberPartFin a s i| ⊓ |simpleFiberPartFin a s j| = 0 := by
  intro i j hij
  exact simpleFiberPart_pairwise a s (fun h => hij ((Fintype.equivFin ↥s.range).symm.injective h))

theorem simpleFiberPartFin_sum (a : p.Space μ) (s : SimpleFunc Ω β) :
    ∑ i, simpleFiberPartFin a s i = a := by
  exact ((Fintype.equivFin ↥s.range).symm.sum_comp (simpleFiberPart a s)).trans
    (simpleFiberPart_sum a s)

theorem ae_simpleFiberPartFin_weighted_sum (a : p.Space μ) (s : SimpleFunc Ω ℝ) :
    ((∑ i, simpleFiberValueFin s i • simpleFiberPartFin a s i).1 : Ω → ℝ) =ᵐ[μ]
      fun ω => a.1 ω * s ω := by
  have heq : (∑ i, simpleFiberValueFin s i • simpleFiberPartFin a s i) =
      ∑ i : ↥s.range, i.1 • simpleFiberPart a s i :=
    (Fintype.equivFin ↥s.range).symm.sum_comp (fun i => i.1 • simpleFiberPart a s i)
  rw [heq]
  simpa only [mul_comm] using ae_simpleFiberPart_combination a s (fun i => i.1)

end
end ConditionalKernelsNondividing
