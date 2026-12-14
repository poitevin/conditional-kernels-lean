import NakanoLattices.MeasureAlgebras.BooleanCoordinateConvergence
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! The original Boolean tail formula from the joint value law of a sequence and its limit. -/

namespace NakanoLattices

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joins" => fun f : ℕ → _ => ⨆ n, f n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤

private theorem coordinateValue_le_of_ae_imp {Z : Type*} [MeasurableSpace Z]
    (β : SigmaBooleanEvaluation Z C (fun f : ℕ → C => ⨆ n, f n))
    (m : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n))
    {D E : Set Z} (hD : MeasurableSet D) (hE : MeasurableSet E)
    (h : ∀ᵐ z ∂coordinateDistribution β joinLUB m, z ∈ D → z ∈ E) :
    β.value D hD ≤ β.value E hE := by
  have hn : coordinateDistribution β joinLUB m (D ∩ Eᶜ) = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr (h.mono fun _ hz hmem => hmem.2 (hz hmem.1))
  rw [coordinateDistribution_apply _ _ _ (hD.inter hE.compl),
    (m.mass_eq_zero_iff _), β.map_inter joinLUB _ _ hD hE.compl, β.map_compl E hE] at hn
  have hd : Disjoint (β.value D hD) (β.value E hE)ᶜ := disjoint_iff.mpr hn
  simpa only [compl_compl] using le_compl_iff_disjoint_right.mpr hd

/-- Convergence of strict error masses gives a subsequence whose cuts
recover the limit by the original countable tail joins and meets. The only
pointwise convergence used is on the Borel value law of the given sequence
and its limit. -/
theorem exists_subsequence_cut_eq_tailJoins
    (m : BooleanSigmaMeasureData C (fun u : ℕ → C => ⨆ n, u n)) (u : ℕ → Scalar) (v : Scalar)
    (h : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => m.mass (booleanStrictErrorCut joins joinLUB (u n) v ε)) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ q : ℚ, v.cut q = ⨆ t : {t : ℚ // q < t}, ⨆ N : ℕ, ⨅ n : ℕ, (u (k (N + n))).cut t.1 := by
  let all : Option ℕ → Scalar := fun i => i.elim v u
  let β := intrinsicJointBorel joins joinLUB all
  let ρ := coordinateDistribution β joinLUB m
  let F (n : ℕ) : (Option ℕ → ℝ) → ℝ := Function.eval (some n)
  let G : (Option ℕ → ℝ) → ℝ := Function.eval none
  have hF (n : ℕ) : Measurable (F n) := measurable_pi_apply _
  have hG : Measurable G := measurable_pi_apply _
  have hcoord (i : Option ℕ) :
      (coordinateScalar β joinLUB (Function.eval i) (measurable_pi_apply i)).toRational = all i :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut joins joinLUB all i)
  have hstrict (δ : ℝ) (n : ℕ) :
      ρ {z | δ < |F n z - G z|} =
        m.mass (booleanStrictErrorCut joins joinLUB (u n) v δ) := by
    rw [show ρ _ = m.mass (β.value {z | δ < |F n z - G z|}
      (measurableSet_lt measurable_const ((hF n).sub hG).abs)) from
        coordinateDistribution_apply β joinLUB m
          (measurableSet_lt measurable_const ((hF n).sub hG).abs),
      ← booleanStrictErrorCut_coordinate joins joinLUB β (F n) G (hF n) hG δ,
      show (coordinateScalar β joinLUB (F n) (hF n)).toRational = u n from hcoord (some n),
      show (coordinateScalar β joinLUB G hG).toRational = v from hcoord none]
  have hmeasure : TendstoInMeasure ρ F atTop G := by
    apply tendstoInMeasure_iff_dist.mpr
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h (ε / 2) (half_pos hε)) (fun _ => bot_le) (fun n => ?_)
    rw [← hstrict (ε / 2) n]
    exact measure_mono fun z hz => (half_lt_self hε).trans_le (by
      simpa only [mem_setOf_eq, Real.dist_eq] using hz)
  obtain ⟨k, hk, hconv⟩ := hmeasure.exists_seq_tendsto_ae
  refine ⟨k, hk, fun q => ?_⟩
  let T := {t : ℚ // q < t}
  letI : Nonempty T := ⟨⟨q + 1, lt_add_of_pos_right _ zero_lt_one⟩⟩
  obtain ⟨levels, hlevels⟩ := exists_surjective_nat T
  let D (j N n : ℕ) := F (k (N + n)) ⁻¹' Ioi ((levels j).1 : ℝ)
  have hD (j N n : ℕ) : MeasurableSet (D j N n) := hF _ measurableSet_Ioi
  let S := ⋃ j, ⋃ N, ⋂ n, D j N n
  have hS : MeasurableSet S :=
    MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun N => MeasurableSet.iInter (hD j N)
  let E := G ⁻¹' Ioi (q : ℝ)
  have hE : MeasurableSet E := hG measurableSet_Ioi
  have hae : ∀ᵐ z ∂ρ, z ∈ E ↔ z ∈ S := by
    filter_upwards [hconv] with z hz
    simp only [E, S, D, mem_preimage, mem_Ioi, mem_iUnion, mem_iInter]
    constructor
    · intro hq
      obtain ⟨t, hqt, htg⟩ := exists_rat_btwn hq
      obtain ⟨j, hj⟩ := hlevels ⟨t, by exact_mod_cast hqt⟩
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hz.eventually (lt_mem_nhds htg))
      refine ⟨j, N, fun n => ?_⟩
      rw [hj]
      exact hN (N + n) (Nat.le_add_right N n)
    · rintro ⟨j, N, hN⟩
      have hle : ((levels j).1 : ℝ) ≤ G z := ge_of_tendsto hz (eventually_atTop.mpr
        ⟨N, fun n hn => by simpa only [Nat.add_sub_of_le hn] using (hN (n - N)).le⟩)
      have hqt : (q : ℝ) < ((levels j).1 : ℝ) := by exact_mod_cast (levels j).2
      exact hqt.trans_le hle
  have hES : β.value E hE = β.value S hS := le_antisymm
    (coordinateValue_le_of_ae_imp β m hE hS (hae.mono fun _ hz => hz.mp))
    (coordinateValue_le_of_ae_imp β m hS hE (hae.mono fun _ hz => hz.mpr))
  have htail (j N : ℕ) :
      β.value (⋂ n, D j N n) (MeasurableSet.iInter (hD j N)) =
        ⨅ n, (u (k (N + n))).cut (levels j).1 := by
    calc
      _ = (β.value (⋃ n, (D j N n)ᶜ)
        (MeasurableSet.iUnion fun n => (hD j N n).compl))ᶜ := by
        rw [← β.map_compl]
        congr 1
        simp only [compl_iUnion, compl_compl]
      _ = _ := by
        rw [β.map_iUnion _ (fun n => (hD j N n).compl), compl_iSup]
        congr 1
        funext n
        change (β.value (D j N n)ᶜ (hD j N n).compl)ᶜ = _
        rw [β.map_compl (D j N n) (hD j N n), compl_compl]
        exact intrinsicJointBorel_coordinateCut joins joinLUB all (some (k (N + n))) (levels j).1
  have hEcut : β.value E hE = v.cut q :=
    intrinsicJointBorel_coordinateCut joins joinLUB all none q
  have hsomeTail (j : ℕ) :
      β.value (⋃ N, ⋂ n, D j N n)
        (MeasurableSet.iUnion fun N => MeasurableSet.iInter (hD j N)) =
        ⨆ N : ℕ, ⨅ n : ℕ, (u (k (N + n))).cut (levels j).1 := by
    rw [β.map_iUnion _ (fun N => MeasurableSet.iInter (hD j N))]
    exact congrArg iSup (funext (htail j))
  rw [← hEcut, hES, show β.value S hS =
    ⨆ j, β.value (⋃ N, ⋂ n, D j N n)
      (MeasurableSet.iUnion fun N => MeasurableSet.iInter (hD j N)) from
      β.map_iUnion _ (fun j => MeasurableSet.iUnion fun N => MeasurableSet.iInter (hD j N))]
  simp_rw [hsomeTail]
  exact hlevels.iSup_comp (fun t => ⨆ N : ℕ, ⨅ n : ℕ, (u (k (N + n))).cut t.1)

end
end NakanoLattices
