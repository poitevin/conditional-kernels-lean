import NakanoLattices.Reconstruction.OrderBandSimpleCoordinates
import NakanoLattices.MeasureAlgebras.BooleanSimpleApproximation
import NakanoLattices.Reconstruction.OrderBandAddition

/-! Positive simple approximations by indicators of the original bands. -/

namespace NakanoLattices.BandEvents

open Axioms2 ConditionalKernelsNondividing Filter GurarijBanachLattice Set
open scoped Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ConditionallyCompleteLattice E] [RealBanachLattice E]

attribute [local instance] orderCompleteBooleanAlgebra

/-- A nonnegative simple vector is a finite disjoint sum of nonnegative multiples
of the order-defined indicators. We include a zero coefficient on any remaining cell. -/
def IsNonnegativeSimple (u x : E) : Prop :=
  ∃ (n : ℕ) (a : Fin n → BandEvents E) (c : Fin n → ℝ),
    (Pairwise fun i j => Disjoint (a i) (a j)) ∧ (⨆ i, a i) = ⊤ ∧
      (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • (a i).positiveProjection u

theorem IsNonnegativeSimple.nonneg {u x : E} (hu : 0 ≤ u)
    (hx : IsNonnegativeSimple u x) : 0 ≤ x := by
  obtain ⟨_, a, c, _, _, hc, rfl⟩ := hx
  exact Finset.sum_nonneg fun i _ => smul_nonneg (hc i) (((a i).positiveProjection_spec hu).2.1)

local notation "S" => IntrinsicRationalScalar (BandEvents E) ⊥ ⊤
local notation "joins" => fun a : ℕ → BandEvents E => ⨆ n, a n
local notation "joinsLUB" => fun _ => isLUB_iSup

theorem cutScalar_zero (u : E) (hu : 0 ≤ u) (hweak : ∀ w : E, LatticeDisjoint w u → w = 0) :
    cutScalar u hu hweak 0 = booleanScalarConst joins joinsLUB 0 := by
  classical
  let a : Fin 1 → BandEvents E := fun _ => ⊤
  have hdis : Pairwise fun i j => Disjoint (a i) (a j) :=
    fun i j h => (h (Subsingleton.elim i j)).elim
  have hcover : (⨆ i, a i) = ⊤ := by simp [a]
  apply IntrinsicRationalScalar.ext
  intro q
  have h := BandEvents.upperCut_sum_indicator_of_cover (u := u) hu hweak a hdis hcover (fun _ => (0 : ℝ)) q
  rw [booleanScalarConst_cut]
  change BandEvents.upperCut u 0 q = _
  simpa only [zero_smul, Finset.sum_const_zero, a, iSup_const] using h

/-- A nonnegative simple scalar lifts to the weighted sum of the corresponding
order-defined indicators. -/
theorem exists_nonnegativeSimple_cutScalar_eq (u : E) (hu : 0 ≤ u)
    (hweak : ∀ y : E, LatticeDisjoint y u → y = 0) {f : S} (hf : IsBooleanNonnegativeSimple f) :
    ∃ x : E, IsNonnegativeSimple u x ∧ cutScalar u hu hweak x = f := by
  classical
  obtain ⟨n, a, c, ha, htop, hc, hcut⟩ := hf
  have hcover : (⨆ i, a i) = ⊤ := isLUB_iSup.unique htop
  refine ⟨∑ i, c i • (a i).positiveProjection u, ⟨n + 1, a, c, ha, hcover, hc, rfl⟩, ?_⟩
  apply IntrinsicRationalScalar.ext
  intro q
  change upperCut u (∑ i, c i • (a i).positiveProjection u) q = f.cut q
  rw [upperCut_sum_indicator_of_cover hu hweak a ha hcover c]
  exact isLUB_iSup.unique (hcut q)

/-- Each nonnegative scalar is the supremum of the coordinates of an increasing
sequence of nonnegative simple vectors in the original band. -/
theorem exists_monotoneSimple_preimages (u : E) (hu : 0 ≤ u)
    (hweak : ∀ y : E, LatticeDisjoint y u → y = 0) (f : S)
    (hf : booleanScalarConst joins joinsLUB 0 ≤ f) :
    ∃ x : ℕ → E, (∀ n, IsNonnegativeSimple u (x n)) ∧ Monotone x ∧
      IsLUB (range (fun n => cutScalar u hu hweak (x n))) f := by
  obtain ⟨s, hs, hsup, hsimple⟩ := exists_booleanSimpleApproximation joins joinsLUB f hf
  choose x hx hcoords using fun n => exists_nonnegativeSimple_cutScalar_eq u hu hweak (hsimple n)
  refine ⟨x, hx, fun i j hij => (cutScalar_le_iff u hu hweak _ _).mp ?_, ?_⟩
  · change cutScalar u hu hweak (x i) ≤ cutScalar u hu hweak (x j)
    rw [hcoords, hcoords]
    exact hs hij
  · rwa [funext hcoords]

/-- Lift the increasing dyadic simple approximations of the cut scalar.
Order reflection identifies their supremum, and order continuity gives norm convergence. -/
theorem exists_monotone_nonnegativeSimple (horder : DisjointSequencesAreNormNull E)
    {u x : E} (hu : 0 ≤ u) (hweak : ∀ y : E, LatticeDisjoint y u → y = 0) (hx : 0 ≤ x) :
    ∃ y : ℕ → E, (∀ n, IsNonnegativeSimple u (y n)) ∧ Monotone y ∧
      Tendsto y atTop (𝓝 x) ∧ IsLUB (range y) x := by
  have hpos : booleanScalarConst joins joinsLUB 0 ≤ cutScalar u hu hweak x := by
    rw [← cutScalar_zero u hu hweak]
    exact (cutScalar_le_iff u hu hweak _ _).mpr hx
  obtain ⟨y, hy, hmono, hsup⟩ := exists_monotoneSimple_preimages u hu hweak _ hpos
  have hle (n : ℕ) : y n ≤ x :=
    (cutScalar_le_iff u hu hweak _ _).mp (hsup.1 (mem_range_self n))
  have hlub : IsLUB (range y) x := by
    refine ⟨forall_mem_range.mpr hle, fun z hz => (cutScalar_le_iff u hu hweak _ _).mp ?_⟩
    exact hsup.2 (forall_mem_range.mpr fun n =>
      (cutScalar_le_iff u hu hweak _ _).mpr (hz (mem_range_self n)))
  obtain ⟨z, hlim⟩ := tendsto_of_monotone_bddAbove horder hmono ⟨x, hle⟩
  have heq := (isLUB_of_tendsto_atTop hmono hlim).unique hlub
  exact ⟨y, hy, hmono, heq ▸ hlim, hlub⟩

end
end NakanoLattices.BandEvents
