import ConditionalKernelsNondividing.SublatticeSimpleFibers
import Mathlib.Data.Fintype.Pi

/-! Simultaneous dominated approximation of an arbitrary finite sublattice
tuple by real combinations of one finite positive disjoint family. The
common fibers come from all the signed simple anchor ratios at once. -/

namespace ConditionalKernelsNondividing

open Filter GurarijBanachLattice MeasureTheory Nakano.Analysis Set
open scoped BigOperators Topology

noncomputable section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}

/-- A finite tuple of simple real functions, with their common fibers. -/
def simpleFunctionTuple {m : ℕ} (s : Fin m → SimpleFunc Ω ℝ) :
    SimpleFunc Ω (Fin m → ℝ) where
  toFun ω i := s i ω
  measurableSet_fiber' v :=
    (measurable_pi_iff.mpr fun i => (s i).measurable) (measurableSet_singleton v)
  finite_range' := (Set.Finite.pi' (fun i => (s i).finite_range)).subset (by
    rintro _ ⟨ω, rfl⟩ i
    exact mem_range_self ω)

/-- A coordinate combination of common fiber pieces is its simple
coordinate function times the anchor, almost everywhere. -/
theorem ae_simpleFiberPartFin_coordinate_sum {m : ℕ}
    (a : p.Space μ) (s : SimpleFunc Ω (Fin m → ℝ)) (i : Fin m) :
    ((∑ l, simpleFiberValueFin s l i • simpleFiberPartFin a s l).1 : Ω → ℝ) =ᵐ[μ]
      fun ω => a.1 ω * s ω i := by
  have heq : (∑ l, simpleFiberValueFin s l i • simpleFiberPartFin a s l) =
      ∑ j : ↥s.range, j.1 i • simpleFiberPart a s j :=
    (Fintype.equivFin ↥s.range).symm.sum_comp (fun j => j.1 i • simpleFiberPart a s j)
  rw [heq]
  simpa only [mul_comm] using ae_simpleFiberPart_combination a s (fun j => j.1 i)

local instance tupleApproxNakanoRealBanachLattice : RealBanachLattice (p.Space μ) where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

/-- Every finite tuple in a closed Nakano sublattice has simultaneous
finite positive disjoint approximants inside that same sublattice.
Each coordinate is dominated by the original vector at every stage,
so every original many-ball bound is preserved. -/
theorem exists_finiteDisjointSublatticeApproximation
    (S : ClosedBanachSublattice (p.Space μ)) {m : ℕ}
    (b : Fin m → p.Space μ) (hb : ∀ i, b i ∈ S) :
    ∃ K : ℕ → ℕ, ∃ f : ∀ n, Fin (K n) → p.Space μ,
      ∃ c : ∀ n, Fin m → Fin (K n) → ℝ, ∃ u : ℕ → Fin m → p.Space μ,
        (∀ n l, f n l ∈ S) ∧
        (∀ n l, 0 ≤ f n l) ∧
        (∀ n, Pairwise fun l j => |f n l| ⊓ |f n j| = 0) ∧
        (∀ n, ∑ l, f n l = ∑ i, |b i|) ∧
        (∀ n i, u n i = ∑ l, c n i l • f n l) ∧
        (∀ n i, |u n i| ≤ |b i|) ∧
        (∀ n i, ‖u n i‖ ≤ ‖b i‖) ∧
        (∀ i, Tendsto (fun n => u n i) atTop (𝓝 (b i))) := by
  classical
  let a : p.Space μ := ∑ i, |b i|
  have ha : 0 ≤ a := Finset.sum_nonneg (fun i _ => abs_nonneg (b i))
  have haS : a ∈ S :=
    S.toClosedSubmodule.sum_mem (fun i _ => S.latticeAbs_mem (hb i))
  have hab (i : Fin m) : |b i| ≤ |a| := by
    rw [abs_of_nonneg ha]
    exact Finset.single_le_sum (fun j _ => abs_nonneg (b j)) (Finset.mem_univ i)
  have hband (i : Fin m) : b i ∈ principalBand a :=
    principalBand_mono_of_abs_le (hab i) (generator_mem_principalBand (b i))
  let r (i : Fin m) (ω : Ω) := (b i).1 ω / a.1 ω
  have hr (i : Fin m) : Measurable (r i) := (b i).1.measurable.div a.1.measurable
  have hprod (i : Fin m) : ((b i).1 : Ω → ℝ) =ᵐ[μ] fun ω => a.1 ω * r i ω := by
    filter_upwards [mem_principalBand_iff_ae_vanishes.mp (hband i)] with ω hω
    by_cases hz : a.1 ω = 0
    · simp only [r, hz, hω hz, zero_div, mul_zero]
    · dsimp [r]
      field_simp
  let s (n : ℕ) := simpleFunctionTuple (fun i => signedSimpleApprox (r i) n)
  have hs (n : ℕ) : Measurable[sublatticeAnchorEvents S a ha haS]
      (s n : Ω → Fin m → ℝ) := by
    have hi (i : Fin m) : Measurable[sublatticeAnchorEvents S a ha haS]
        (fun ω => s n ω i) :=
      measurable_signedSimpleApprox_of_le (sublatticeAnchorEvents_le_ambient S a ha haS)
        (r i) (measurable_ratio_sublatticeAnchorEvents S ha haS (hb i)) n
    letI : MeasurableSpace Ω := sublatticeAnchorEvents S a ha haS
    exact measurable_pi_iff.mpr hi
  let K (n : ℕ) := Fintype.card ↥(s n).range
  let f (n : ℕ) (l : Fin (K n)) := simpleFiberPartFin a (s n) l
  let c (n : ℕ) (i : Fin m) (l : Fin (K n)) := simpleFiberValueFin (s n) l i
  let u (n : ℕ) (i : Fin m) : p.Space μ := ∑ l, c n i l • f n l
  have hu (n : ℕ) (i : Fin m) : ((u n i).1 : Ω → ℝ) =ᵐ[μ]
      fun ω => a.1 ω * signedSimpleApprox (r i) n ω :=
    ae_simpleFiberPartFin_coordinate_sum a (s n) i
  have hbound (n : ℕ) (i : Fin m) : ∀ᵐ ω ∂μ, |(u n i).1 ω| ≤ |(b i).1 ω| := by
    filter_upwards [hu n i, hprod i] with ω huω hbω
    rw [huω, hbω, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_signedSimpleApprox_le (r i) (hr i) n ω) (abs_nonneg _)
  have hdom (n : ℕ) (i : Fin m) : |u n i| ≤ |b i| := by
    change |(u n i).1| ≤ |(b i).1|
    apply AEEqFun.coeFn_le.mp
    filter_upwards [hbound n i, AEEqFun.coeFn_abs (u n i).1,
      AEEqFun.coeFn_abs (b i).1] with ω hω huω hbω
    simpa only [huω, hbω] using hω
  refine ⟨K, f, c, u, ?_, ?_, ?_, ?_, fun _ _ => rfl, hdom,
    fun n i => norm_le_norm_of_abs_le_abs (hdom n i), ?_⟩
  · exact fun n l => simpleFiberPartFin_mem_closedBanachSublattice S ha haS (s n) (hs n) l
  · exact fun n l => simpleFiberPartFin_nonneg a ha (s n) l
  · exact fun n => simpleFiberPartFin_pairwise a (s n)
  · exact fun n => simpleFiberPartFin_sum a (s n)
  · intro i
    let error (n : ℕ) : p.Space μ := u n i - b i
    have herrbound (n : ℕ) : ∀ᵐ ω ∂μ,
        |(error n).1 ω| ≤ |((2 : ℝ) • b i : p.Space μ).1 ω| := by
      filter_upwards [hbound n i, AEEqFun.coeFn_sub (u n i).1 (b i).1,
        AEEqFun.coeFn_smul (2 : ℝ) (b i).1] with ω hω hsub hsmul
      change |((u n i).1 - (b i).1) ω| ≤ |((2 : ℝ) • (b i).1) ω|
      rw [hsub, hsmul, Pi.smul_apply, smul_eq_mul, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact (abs_sub _ _).trans (by linarith)
    have hall : ∀ᵐ ω ∂μ, ∀ n, (u n i).1 ω = a.1 ω * signedSimpleApprox (r i) n ω :=
      ae_all_iff.mpr (fun n => hu n i)
    have hsuball : ∀ᵐ ω ∂μ, ∀ n, (error n).1 ω = (u n i).1 ω - (b i).1 ω :=
      ae_all_iff.mpr (fun n => AEEqFun.coeFn_sub (u n i).1 (b i).1)
    have herrlim : ∀ᵐ ω ∂μ, Tendsto (fun n => (error n).1 ω) atTop (𝓝 0) := by
      filter_upwards [hall, hsuball, hprod i] with ω huω hsubω hbω
      have h := ((tendsto_signedSimpleApprox (r i) (hr i) ω).const_mul (a.1 ω)).sub_const ((b i).1 ω)
      simpa only [hsubω, huω, hbω, sub_self] using h
    have herr := tendsto_zero_of_ae_tendsto_zero_of_dominated error
      ((2 : ℝ) • b i) herrbound herrlim
    simpa only [error, sub_add_cancel, zero_add] using herr.add (tendsto_const_nhds (x := b i))

end
end ConditionalKernelsNondividing
