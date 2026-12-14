import NakanoLattices.MetricImaginaries.CompactOrbits
import ConditionalKernelsNondividing.UnorderedPairImaginary
import Mathlib.Data.Fintype.Perm

/-! The application of Lemma 11.3 to the definable two-matching formula.
The concrete sort is the closure of the distance profiles of ordered pairs. -/

namespace NakanoLattices.MetricImaginaries.PairOrbits

open ContinuousLogic ContinuousLogic.UnorderedPairImaginary Filter MulAction
open scoped NNReal CompactOrbits

noncomputable section
set_option autoImplicit false

universe u v w x
variable {L : Signature.{u, v, w}} (A : Structure.{u, v, w, x} L) (s : L.SortType)
local notation "M" => A.toPrestructure
local notation "T" => A.Assignment (pairContext s)
local notation "R" => (L.metricBound s : ℝ)
local notation "G" => Equiv.Perm (Fin 2)

private theorem radius_pos : 0 < R := NNReal.coe_pos.mpr (L.metricBound_pos s)

/-- Ordered representatives with the normalized maximum metric. -/
def Ordered := T

def coords (p : Ordered A s) : A.Carrier s × A.Carrier s := ((show T from p) 0, (show T from p) 1)

private theorem ordered_formula (p q : T) :
    orderedDistance M s p q = dist (coords A s p) (coords A s q) / R := by
  simp only [orderedDistance, normalizedDistance_coe, NNReal.coe_div, coe_nndist,
    max_div_div_right (radius_pos s).le, Prod.dist_eq, coords]

private theorem separated (x y : A.Carrier s) (h : dist x y ≤ 0) : x = y :=
  A.eq_of_nndist_eq_zero (NNReal.eq (le_antisymm h dist_nonneg))

instance : MetricSpace (Ordered A s) where
  dist p q := orderedDistance M s p q
  dist_self p := by rw [ordered_formula, dist_self, zero_div]
  dist_comm p q := by rw [ordered_formula, ordered_formula, dist_comm]
  dist_triangle p q r := by
    simp only [ordered_formula, ← add_div]
    exact div_le_div_of_nonneg_right (dist_triangle _ _ _) (radius_pos s).le
  eq_of_dist_eq_zero := by
    intro p q h
    rw [ordered_formula, div_eq_zero_iff] at h
    have hz := (h.resolve_right (radius_pos s).ne').le
    rw [Prod.dist_eq, max_le_iff] at hz
    change (show T from p) = (show T from q)
    funext i
    fin_cases i
    · exact separated A s _ _ hz.1
    · exact separated A s _ _ hz.2

theorem ordered_dist (p q : Ordered A s) :
    dist p q = dist (coords A s p) (coords A s q) / R := ordered_formula A s p q

instance [CompleteSpace (A.Carrier s)] : CompleteSpace (Ordered A s) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro p hp
  have hR := radius_pos s
  have hc : CauchySeq (fun n => coords A s (p n)) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hp (ε / R) (div_pos hε hR)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h := hN m hm n hn
    rwa [ordered_dist, div_lt_div_iff_of_pos_right hR] at h
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hc
  let q : Ordered A s := ![z.1, z.2]
  have hq : coords A s q = z := rfl
  refine ⟨q, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hz _ (mul_pos hε hR)] with n hn
  rwa [ordered_dist, hq, div_lt_iff₀ hR]

private theorem two_permutations (g : G) : g = 1 ∨ g = Equiv.swap 0 1 := by
  have h : ∀ k : G, k = 1 ∨ k = Equiv.swap 0 1 := by decide
  exact h g

instance : MulAction G (Ordered A s) where
  smul g p := (fun i => (show T from p) (g⁻¹ i) : T)
  one_smul _ := rfl
  mul_smul g h p := by
    change (fun i => (show T from p) ((g * h)⁻¹ i) : T) =
      (fun i => (show T from p) (h⁻¹ (g⁻¹ i)) : T)
    rw [mul_inv_rev]
    rfl

theorem transpose (p : T) :
    (Equiv.swap 0 1 : G) • (show Ordered A s from p) = swap M s p := by
  change (fun i => p ((Equiv.swap 0 1 : G)⁻¹ i) : T) = swap M s p
  funext i
  fin_cases i <;> simp [swap, Fin.rev, Equiv.swap_apply_def]

instance : IsIsometricSMul G (Ordered A s) where
  isometry_smul g := by
    apply Isometry.of_dist_eq
    intro p q
    rcases two_permutations g with rfl | rfl
    · simp only [one_smul]
    · rw [transpose, transpose]
      exact max_comm _ _

local instance permTopology : TopologicalSpace G := ⊥
local instance permDiscrete : DiscreteTopology G := ⟨rfl⟩

instance : ContinuousSMul G (Ordered A s) :=
  ⟨continuous_prod_of_discrete_left.mpr fun g => (isometry_smul (Ordered A s) g).continuous⟩

def orbit (p : T) : orbitRel.Quotient G (Ordered A s) := CompactOrbits.project G p

theorem orbit_distance (p q : T) :
    dist (orbit A s p) (orbit A s q) = pairDistance M s p q := by
  have hm := CompactOrbits.distance_formula G (show Ordered A s from p) (show Ordered A s from q)
  have hswap : dist (show Ordered A s from p) ((Equiv.swap 0 1 : G) • (show Ordered A s from q)) =
      orderedDistance M s p (swap M s q) := by rw [transpose]; rfl
  refine le_antisymm (le_min ?_ ?_) ?_
  · exact hm.2 ⟨1, by rw [one_smul]; rfl⟩
  · exact hm.2 ⟨Equiv.swap 0 1, hswap⟩
  · obtain ⟨g, hg⟩ := hm.1
    rcases two_permutations g with rfl | rfl
    · rw [one_smul] at hg
      exact (min_le_left _ _).trans_eq hg
    · exact (min_le_right _ _).trans_eq (hswap.symm.trans hg)

theorem orbit_eq_iff (p q : T) :
    orbit A s p = orbit A s q ↔ p = q ∨ p = swap M s q := by
  rw [orbit, orbit, CompactOrbits.project, CompactOrbits.project, Quotient.eq, orbitRel_apply,
    mem_orbit_iff]
  constructor
  · rintro ⟨g, hg⟩
    rcases two_permutations g with rfl | rfl
    · exact Or.inl ((one_smul _ _).symm.trans hg).symm
    · exact Or.inr (hg.symm.trans (transpose A s q))
  · rintro (rfl | rfl)
    · exact ⟨1, one_smul _ _⟩
    · exact ⟨Equiv.swap 0 1, transpose A s _⟩

theorem zero_iff (p q : T) :
    pairDistance M s p q = 0 ↔ p = q ∨ p = swap M s q := by
  rw [← orbit_distance, dist_eq_zero, orbit_eq_iff]

theorem same_code (p q : T) :
    code M s p = code M s q ↔ p = q ∨ p = swap M s q := by
  rw [← dist_eq_zero, dist_code, zero_iff]

-- Use the topology of the orbit metric for the closed-image argument.
private theorem closed_image {X Y : Type*} [MetricSpace X] [CompleteSpace X] [MetricSpace Y]
    {f : X → Y} (hi : Isometry f) : IsClosed (Set.range f) :=
  hi.isClosedEmbedding.isClosed_range

/-- Every point of the completed quotient is already represented by a pair.
The orbit space is complete by Lemma 11.3, so the dense image is closed. -/
theorem code_surjective [CompleteSpace (A.Carrier s)] :
    Function.Surjective (code M s) := by
  letI : CompleteSpace (orbitRel.Quotient G (Ordered A s)) := CompactOrbits.complete G (Ordered A s)
  let f : orbitRel.Quotient G (Ordered A s) → PredicateCanonicalParameterSpace
      (fun _ : ℕ => distancePredicate s) M := Quotient.lift (fun p => code M s p) (by
    intro p q h
    exact (same_code A s p q).mpr ((orbit_eq_iff A s p q).mp (Quotient.sound h)))
  have hi : Isometry f := by
    apply Isometry.of_dist_eq
    intro x y
    refine Quotient.inductionOn₂ x y fun p q => ?_
    exact (dist_code M s p q).trans (orbit_distance A s p q).symm
  have hr : Set.range f = Set.range (code M s) := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact Quotient.inductionOn x fun p => ⟨p, rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨orbit A s p, rfl⟩
  have hc := closed_image hi
  rw [hr] at hc
  have hd : DenseRange (code M s) := (isPseudometric M s).denseRange_parameterCode
  exact Set.range_eq_univ.mp (hc.closure_eq.symm.trans hd.closure_range)

/-- In the literal completion every point is the image of a zero-distance class. -/
theorem completed_representative [CompleteSpace (A.Carrier s)]
    (e : (isPseudometric M s).CompletedQuotient) :
    ∃ p : (isPseudometric M s).Point, (↑(SeparationQuotient.mk p) :
      (isPseudometric M s).CompletedQuotient) = e := by
  let h := isPseudometric M s
  obtain ⟨p, hp⟩ := code_surjective A s (h.completedQuotientEquiv e)
  refine ⟨p, h.completedQuotientEquiv.injective ?_⟩
  rw [h.completedQuotientEquiv_coe, h.quotientCode_mk]
  exact hp

end
end NakanoLattices.MetricImaginaries.PairOrbits
