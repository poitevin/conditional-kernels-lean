import NakanoLattices.Conditioning.RelativeGridCompletionMass
import Mathlib.Topology.Order.MonotoneConvergence

/-! Joins and the countably additive measure on the relative grid completion. -/

namespace NakanoLattices.RelativeGridCompletion

open Filter Set
open scoped Classical ENNReal Topology

noncomputable section

variable {C : Type*} [CompleteBooleanAlgebra C]
  (μ : BooleanSigmaMeasureData C (fun a : ℕ → C => ⨆ n, a n)) (hμ : μ.mass ⊤ ≠ ∞)
  (H : BooleanSubalgebra C) (hH : IsCountableSupClosed (fun a : ℕ → C => ⨆ n, a n) H)

local notation "P" => RelativeGridCompletion μ hμ H hH
local notation "m" => mass μ hμ H hH

instance : OrderClosedTopology P := ⟨isClosed_order μ hμ H hH⟩

/-- Any increasing net of relative events converges to the join of its values.
Its masses converge in the reals, and for nested events the metric distance
is the difference in mass. -/
theorem exists_tendsto_isLUB_of_monotone {ι : Type*} [Nonempty ι] [SemilatticeSup ι]
    (u : ι → P) (hu : Monotone u) : ∃ a, Tendsto u atTop (𝓝 a) ∧ IsLUB (range u) a := by
  have hs : Tendsto (fun i => m (u i)) atTop (𝓝 (⨆ i, m (u i))) :=
    tendsto_atTop_ciSup ((mass_mono μ hμ H hH).comp hu)
      ⟨m ⊤, by rintro _ ⟨i, rfl⟩; exact mass_mono μ hμ H hH le_top⟩
  have hc : CauchySeq u := Metric.cauchySeq_iff'.mpr (by
    intro ε hε
    obtain ⟨i, hi⟩ := Metric.cauchySeq_iff'.mp hs.cauchySeq ε hε
    refine ⟨i, fun j hij => ?_⟩
    rw [dist_comm, dist_eq_mass_sub μ hμ H hH (hu hij)]
    have hj := hi j hij
    rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (mass_mono μ hμ H hH (hu hij)))] at hj)
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨a, ha, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ge_of_tendsto ha ((eventually_ge_atTop i).mono fun _ hij => hu hij)
  · intro b hb
    exact le_of_tendsto' ha fun i => hb (mem_range_self i)

private theorem exists_isLUB (s : Set P) : ∃ a, IsLUB s a := by
  let u (t : Finset s) : P := t.sup Subtype.val
  have hu : Monotone u := fun _ _ ht => Finset.sup_mono ht
  obtain ⟨a, _, ha⟩ := exists_tendsto_isLUB_of_monotone μ hμ H hH u hu
  refine ⟨a, ?_, ?_⟩
  · intro b hb
    simpa only [u, Finset.sup_singleton] using ha.1 (mem_range_self ({⟨b, hb⟩} : Finset s))
  · intro b hb
    apply ha.2
    rintro _ ⟨t, rfl⟩
    exact Finset.sup_le fun x _ => hb x.property

private def joinSet (s : Set P) : P := (exists_isLUB μ hμ H hH s).choose

/-- The Boolean operations extend to arbitrary joins and meets. The join
is the metric limit of the finite joins of events in the set. -/
instance instCompleteBooleanAlgebra : CompleteBooleanAlgebra P where
  __ := instBooleanAlgebra μ hμ H hH
  sSup := joinSet μ hμ H hH
  sInf s := joinSet μ hμ H hH (lowerBounds s)
  isLUB_sSup s := (exists_isLUB μ hμ H hH s).choose_spec
  isGLB_sInf s := by
    have h := (exists_isLUB μ hμ H hH (lowerBounds s)).choose_spec
    exact ⟨fun _ hx => h.2 (fun _ hy => hy hx), h.1⟩

theorem tendsto_iSup_of_monotone {ι : Type*} [Nonempty ι] [SemilatticeSup ι]
    (u : ι → P) (hu : Monotone u) : Tendsto u atTop (𝓝 (⨆ i, u i)) := by
  obtain ⟨a, ha, h⟩ := exists_tendsto_isLUB_of_monotone μ hμ H hH u hu
  rwa [h.unique isLUB_iSup] at ha

theorem mass_finset_sup_of_disjoint {ι : Type*} (a : ι → P)
    (ha : Pairwise fun i j => Disjoint (a i) (a j)) (t : Finset ι) :
    m (t.sup a) = ∑ i ∈ t, m (a i) := by
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sup_empty, mass_bot, Finset.sum_empty]
  | insert i t hi ht =>
    have hd : Disjoint (a i) (t.sup a) :=
      Finset.disjoint_sup_right.mpr (fun j hj => ha (fun he => hi (he ▸ hj)))
    rw [Finset.sup_insert, mass_sup_of_disjoint μ hμ H hH hd, ht, Finset.sum_insert hi]

/-- The completed mass is strictly positive and countably additive, with the
countable join taken in the same completed Boolean algebra. -/
def sigmaMeasure : BooleanSigmaMeasureData P (fun a : ℕ → P => ⨆ i, a i) where
  mass a := ENNReal.ofReal (m a)
  mass_eq_zero_iff a := by
    rw [ENNReal.ofReal_eq_zero, ← mass_eq_zero_iff μ hμ H hH a]
    exact ⟨fun h => le_antisymm h (mass_nonneg μ hμ H hH a), fun h => h.le⟩
  mass_disjointSup a ha := by
    let u (n : ℕ) : P := (Finset.range n).sup a
    have hu : Monotone u := fun _ _ hn => Finset.sup_mono (Finset.range_mono hn)
    have hsup : (⨆ n, u n) = ⨆ i, a i := le_antisymm
      (iSup_le fun _ => Finset.sup_le fun i _ => le_iSup a i)
      (iSup_le fun i => (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_self i))).trans
        (le_iSup u (i + 1)))
    have ht := ENNReal.tendsto_ofReal
      ((continuous_mass μ hμ H hH).continuousAt.tendsto.comp
        (tendsto_iSup_of_monotone μ hμ H hH u hu))
    rw [hsup] at ht
    apply tendsto_nhds_unique ht
    convert ENNReal.tendsto_nat_tsum (fun i => ENNReal.ofReal (m (a i))) using 1
    ext n
    simp only [Function.comp_apply]
    rw [show m (u n) = ∑ i ∈ Finset.range n, m (a i) from
        mass_finset_sup_of_disjoint μ hμ H hH a ha _,
      ENNReal.ofReal_sum_of_nonneg (fun i _ => mass_nonneg μ hμ H hH (a i))]

@[simp] theorem sigmaMeasure_mass_top : (sigmaMeasure μ hμ H hH).mass ⊤ = μ.mass ⊤ := by
  change ENNReal.ofReal (m ⊤) = _
  rw [mass_top, ENNReal.ofReal_toReal hμ]

end

end NakanoLattices.RelativeGridCompletion
