import NakanoLattices.Reconstruction.OrderBandSimpleCoordinates
import NakanoLattices.Reconstruction.OrderBandScalarOperations

/-! Ratio-cut components in a norm-closed sublattice of the original model. -/

namespace NakanoLattices.BandEvents

open Axioms2 ConditionalKernelsNondividing Filter GurarijBanachLattice Set
open scoped Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ConditionallyCompleteLattice E] [RealBanachLattice E]

attribute [local instance] orderCompleteBooleanAlgebra

/-- The clipped positive multiples of a ratio threshold test converge to the
original component selected by the strict rational cut. -/
theorem tendsto_upperCut_positiveProjection
    (h : DisjointSequencesAreNormNull E) {u : E} (hu : 0 ≤ u) (x : E) (q : ℚ) :
    Tendsto (fun n : ℕ => u ⊓ (n : ℝ) • (x - (q : ℝ) • u)⁺) atTop
      (𝓝 ((upperCut u x q).positiveProjection u)) := by
  let v := (x - (q : ℝ) • u)⁺
  have hv : 0 ≤ v := posPart_nonneg _
  let f (n : ℕ) := u ⊓ (n : ℝ) • v
  have hf : Monotone f := fun _ _ hij =>
    inf_le_inf_left u (smul_le_smul_of_nonneg_right (by exact_mod_cast hij) hv)
  have hb : BddAbove (range f) := ⟨u, by rintro _ ⟨n, rfl⟩; exact inf_le_left⟩
  obtain ⟨w, hw⟩ := tendsto_of_monotone_bddAbove h hf ⟨u, fun _ => inf_le_left⟩
  have hp : (upperCut u x q).positiveProjection u = sSup (range f) := by
    change (generated v).positiveProjection u = _
    rw [positiveProjection_eq_principal v u hv hu, principalBandProjection_eq_csSup hv hu]
  have heq : w = (upperCut u x q).positiveProjection u := by
    rw [hp]
    exact (isLUB_of_tendsto_atTop hf hw).unique (isLUB_csSup (range_nonempty _) hb)
  exact heq ▸ hw

/-- A rational ratio-cut component belongs to every norm-closed sublattice
containing the anchor and the numerator. -/
theorem upperCut_positiveProjection_mem
    (h : DisjointSequencesAreNormNull E) (D : ClosedBanachSublattice E)
    {u x : E} (hu : 0 ≤ u) (huD : u ∈ D) (hxD : x ∈ D) (q : ℚ) :
    (upperCut u x q).positiveProjection u ∈ D := by
  apply D.toClosedSubmodule.isClosed.mem_of_tendsto (tendsto_upperCut_positiveProjection h hu x q)
  apply Eventually.of_forall
  intro n
  have hdiff := D.toClosedSubmodule.sub_mem hxD (D.toClosedSubmodule.smul_mem (q : ℝ) huD)
  have hpos : (x - (q : ℝ) • u)⁺ ∈ D :=
    ((⟨x - (q : ℝ) • u, hdiff⟩ : D.Space) ⊔ 0).property
  exact ((⟨u, huD⟩ : D.Space) ⊓
    ⟨_, D.toClosedSubmodule.smul_mem (n : ℝ) hpos⟩).property

/-- Intersecting two events takes the meet of their components of the anchor. -/
theorem positiveProjection_inf (A B : BandEvents E) {u : E} (hu : 0 ≤ u) :
    (A ⊓ B).positiveProjection u = A.positiveProjection u ⊓ B.positiveProjection u := by
  apply le_antisymm
  · exact le_inf (positiveProjection_mono_band hu inf_le_left)
      (positiveProjection_mono_band hu inf_le_right)
  · obtain ⟨ha, ha₀, hleA, _⟩ := A.positiveProjection_spec hu
    obtain ⟨hb, hb₀, _, _⟩ := B.positiveProjection_spec hu
    have hg := le_inf ha₀ hb₀
    have hm : A.positiveProjection u ⊓ B.positiveProjection u ∈ (A ⊓ B).1 := by
      apply mem_inf.mpr
      refine ⟨A.2.solid ha ?_, B.2.solid hb ?_⟩
      · rw [abs_of_nonneg hg, abs_of_nonneg ha₀]
        exact inf_le_left
      · rw [abs_of_nonneg hg, abs_of_nonneg hb₀]
        exact inf_le_right
    exact (le_csSup ⟨u, fun _ hz => hz.2.2⟩ ⟨hm, hg, inf_le_left.trans hleA⟩ :
      A.positiveProjection u ⊓ B.positiveProjection u ≤ (A ⊓ B).positiveProjection u)

/-- Complementing an event subtracts its component from the anchor. -/
theorem positiveProjection_compl (A : BandEvents E) {u : E} (hu : 0 ≤ u) :
    (Aᶜ).positiveProjection u = u - A.positiveProjection u := by
  have h := positiveProjection_sup_of_disjoint hu (disjoint_compl_right (a := A))
  rw [sup_compl_eq_top] at h
  change wholeBand.positiveProjection u = _ at h
  rw [positiveProjection_wholeBand hu] at h
  exact eq_sub_of_add_eq' h.symm

/-- In coordinates normalized by the named weak unit, the unit is the constant one. -/
theorem cutScalar_unit (u : E) (hu : 0 ≤ u) (hweak : ∀ y : E, LatticeDisjoint y u → y = 0) :
    cutScalar u hu hweak u = booleanScalarConst (fun a : ℕ → BandEvents E => ⨆ i, a i) (fun _ => isLUB_iSup) 1 := by
  classical
  let a : Fin 1 → BandEvents E := fun _ => ⊤
  have hd : Pairwise fun i j => Disjoint (a i) (a j) :=
    fun i j h => (h (Subsingleton.elim i j)).elim
  have ht : (⨆ i, a i) = ⊤ := by simp [a]
  apply IntrinsicRationalScalar.ext
  intro q
  rw [booleanScalarConst_cut]
  have h := upperCut_sum_indicator_of_cover hu hweak a hd ht (fun _ => (1 : ℝ)) q
  have htop : (⊤ : BandEvents E).positiveProjection u = u := positiveProjection_wholeBand hu
  change upperCut u u q = _
  simpa [a, htop] using h

end

end NakanoLattices.BandEvents
