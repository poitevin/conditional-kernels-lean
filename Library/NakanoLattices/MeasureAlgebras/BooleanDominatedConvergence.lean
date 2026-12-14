import NakanoLattices.MeasureAlgebras.BooleanConvergenceCuts
import NakanoLattices.MeasureAlgebras.BooleanScalarIntegral

/-! Dominated convergence by tail suprema on the original Boolean algebra. -/

namespace NakanoLattices

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

variable {C : Type*} [BooleanAlgebra C]
  (cSup : (ℕ → C) → C) (hcSup : ∀ a, IsLUB (range a) (cSup a))

local notation "S" => IntrinsicRationalScalar C ⊥ ⊤
local notation "zero" => booleanScalarConst cSup hcSup 0
local notation "absS" => booleanScalarAbs cSup hcSup
local notation "subS" => booleanScalarSub cSup hcSup
local notation "addS" => booleanScalarAdd cSup hcSup
local notation "realS" => booleanScalarReal cSup hcSup

private theorem sub_order (b x y : S) : subS b x ≤ subS b y ↔ y ≤ x := by
  let f : Fin 3 → S := ![b, x, y]
  let β := intrinsicJointBorel cSup hcSup f
  let T (i : Fin 3) := (coordinateScalar β hcSup (Function.eval i) (measurable_pi_apply i)).toRational
  have h (i : Fin 3) : T i = f i := IntrinsicRationalScalar.ext
    (intrinsicJointBorel_coordinateCut cSup hcSup f i)
  change subS (f 0) (f 1) ≤ subS (f 0) (f 2) ↔ f 2 ≤ f 1
  rw [← h 0, ← h 1, ← h 2]
  unfold T
  rw [booleanScalarSub_coordinate cSup hcSup β, booleanScalarSub_coordinate cSup hcSup β,
    coordinateScalar_le_iff cSup hcSup β, coordinateScalar_le_iff cSup hcSup β]
  have hset : {z : Fin 3 → ℝ | z 0 - z 2 < z 0 - z 1} = {z | z 1 < z 2} := by
    ext z
    simp only [mem_setOf_eq]
    exact sub_lt_sub_iff_left _
  have he : β.value {z : Fin 3 → ℝ | z 0 - z 2 < z 0 - z 1}
      (measurableSet_lt ((measurable_pi_apply (0 : Fin 3)).sub (measurable_pi_apply 2))
        ((measurable_pi_apply (0 : Fin 3)).sub (measurable_pi_apply 1))) =
      β.value {z | z 1 < z 2} (measurableSet_lt
        (measurable_pi_apply (1 : Fin 3)) (measurable_pi_apply 2)) := by congr 1
  rw [he]

private theorem sub_self_scalar (b : S) : subS b b = zero := by
  let β := intrinsicJointBorel cSup hcSup (fun _ : Fin 1 => b)
  let h : (Fin 1 → ℝ) → ℝ := Function.eval 0
  have hm : Measurable h := measurable_pi_apply 0
  have hb : (coordinateScalar β hcSup h hm).toRational = b :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut cSup hcSup _ 0)
  rw [← hb, booleanScalarSub_coordinate cSup hcSup β, booleanScalarConst_coordinate cSup hcSup β]
  apply IntrinsicRationalScalar.ext
  intro q
  simp only [IntrinsicRealScalar.toRational, coordinateScalar_cut, sub_self]

private theorem sub_zero_scalar (b : S) : subS b zero = b := by
  let β := intrinsicJointBorel cSup hcSup (fun _ : Fin 1 => b)
  let h : (Fin 1 → ℝ) → ℝ := Function.eval 0
  have hm : Measurable h := measurable_pi_apply 0
  have hb : (coordinateScalar β hcSup h hm).toRational = b :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut cSup hcSup _ 0)
  rw [← hb, booleanScalarConst_coordinate cSup hcSup β, booleanScalarSub_coordinate cSup hcSup β]
  apply IntrinsicRationalScalar.ext
  intro q
  simp only [IntrinsicRealScalar.toRational, coordinateScalar_cut, sub_zero]

private theorem add_sub_scalar (b x : S) : addS x (subS b x) = b := by
  let f : Fin 2 → S := ![b, x]
  let β := intrinsicJointBorel cSup hcSup f
  let T (i : Fin 2) := (coordinateScalar β hcSup (Function.eval i) (measurable_pi_apply i)).toRational
  have h (i : Fin 2) : T i = f i := IntrinsicRationalScalar.ext
    (intrinsicJointBorel_coordinateCut cSup hcSup f i)
  change addS (f 1) (subS (f 0) (f 1)) = f 0
  rw [← h 0, ← h 1]
  unfold T
  rw [booleanScalarSub_coordinate cSup hcSup β, booleanScalarAdd_coordinate cSup hcSup β]
  apply IntrinsicRationalScalar.ext
  intro q
  simp only [IntrinsicRealScalar.toRational, coordinateScalar_cut, add_sub_cancel]

/-- The error in the Boolean convergence criterion is the real cut of the absolute error. -/
theorem booleanStrictErrorCut_realCut (f g : S) (t : ℝ) :
    booleanStrictErrorCut cSup hcSup f g t = (realS (absS (subS f g))).cut t := by
  let u : Fin 2 → S := ![f, g]
  let β := intrinsicJointBorel cSup hcSup u
  let T (i : Fin 2) := (coordinateScalar β hcSup (Function.eval i) (measurable_pi_apply i)).toRational
  have h (i : Fin 2) : T i = u i := IntrinsicRationalScalar.ext
    (intrinsicJointBorel_coordinateCut cSup hcSup u i)
  change β.value (strictErrorSet t) (measurableSet_strictErrorSet t) =
    (realS (absS (subS (u 0) (u 1)))).cut t
  rw [← h 0, ← h 1]
  unfold T
  rw [booleanScalarSub_coordinate cSup hcSup β, booleanScalarAbs_coordinate cSup hcSup β,
    booleanScalarReal_coordinate cSup hcSup β]
  rfl

private theorem scalar_le_zero_of_small_cuts (f : S)
    (hf : ∀ k, (realS f).cut (errorLevel k) = ⊥) : f ≤ zero := by
  intro q
  rw [booleanScalarConst_cut]
  split_ifs with h
  · exact le_top
  · apply le_trans _ (show (⊥ : C) ≤ ⊥ from le_rfl)
    apply (f.rounded q).2
    rintro _ ⟨r, rfl⟩
    have hr : (0 : ℝ) < (r.1 : ℝ) := (le_of_not_gt h).trans_lt (by exact_mod_cast r.2)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr
    have hle := (realS f).antitone_cut (show errorLevel k ≤ (r.1 : ℝ) from hk.le)
    rw [booleanScalarReal_rat, hf k] at hle
    exact hle

/-- The Boolean convergence criterion gives the bound on the limit and the common
nonnegative bound for the errors. The events used here are all on the original algebra. -/
private theorem dominated_error_bounds (f : ℕ → S) (g b : S)
    (hlim : BooleanAEConverges cSup hcSup f g) (hdom : ∀ n, absS (f n) ≤ b) :
    absS g ≤ b ∧ ∀ n, zero ≤ absS (subS (f n) g) ∧ absS (subS (f n) g) ≤ addS b b := by
  let ι := Option (Option ℕ)
  let u : ι → S := fun
    | none => b
    | some none => g
    | some (some n) => f n
  let β := intrinsicJointBorel cSup hcSup u
  let B : (ι → ℝ) → ℝ := Function.eval none
  let G : (ι → ℝ) → ℝ := Function.eval (some none)
  let W (n : ℕ) : (ι → ℝ) → ℝ := Function.eval (some (some n))
  have hB : Measurable B := measurable_pi_apply none
  have hG : Measurable G := measurable_pi_apply (some none)
  have hW (n : ℕ) : Measurable (W n) := measurable_pi_apply (some (some n))
  have hproj (i : ι) :
      (coordinateScalar β hcSup (Function.eval i) (measurable_pi_apply i)).toRational = u i :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut cSup hcSup u i)
  have hb' : (coordinateScalar β hcSup B hB).toRational = b := hproj none
  have hg' : (coordinateScalar β hcSup G hG).toRational = g := hproj (some none)
  have hw' (n : ℕ) : (coordinateScalar β hcSup (W n) (hW n)).toRational = f n :=
    hproj (some (some n))
  have hdom' (n : ℕ) : β.value {z | B z < |W n z|} (measurableSet_lt hB (hW n).abs) = ⊥ := by
    have hn := hdom n
    rw [← hw' n, ← hb', booleanScalarAbs_coordinate cSup hcSup β,
      coordinateScalar_le_iff cSup hcSup β] at hn
    exact hn
  have herr (n : ℕ) (t : ℝ) :
      booleanStrictErrorCut cSup hcSup (f n) g t =
        β.value {z | t < |W n z - G z|}
          (measurableSet_lt measurable_const ((hW n).sub hG).abs) := by
    rw [booleanStrictErrorCut_realCut, ← hw' n, ← hg',
      booleanScalarSub_coordinate cSup hcSup β, booleanScalarAbs_coordinate cSup hcSup β,
      booleanScalarReal_coordinate cSup hcSup β]
    rfl
  have htails := (booleanAEConverges_iff_strictCuts cSup hcSup f g).mp hlim
  have hbound : β.value {z | B z < |G z|} (measurableSet_lt hB hG.abs) = ⊥ := by
    let E (k : ℕ) := {z | B z + errorLevel k < |G z|}
    have hE (k : ℕ) : MeasurableSet (E k) := measurableSet_lt (hB.add measurable_const) hG.abs
    have hzero (k : ℕ) : β.value (E k) (hE k) = ⊥ := by
      apply le_antisymm _ bot_le
      have ht (N : ℕ) : β.value (E k) (hE k) ≤
          cSup (fun n => booleanStrictErrorCut cSup hcSup (f (N + n)) g (errorLevel k)) := by
        have hsub : E k ⊆ {z | B z < |W N z|} ∪ {z | errorLevel k < |W N z - G z|} := by
          intro z hz
          by_cases h : B z < |W N z|
          · exact Or.inl h
          · refine Or.inr ?_
            have ht : |G z| ≤ |W N z| + |W N z - G z| := by
              calc
                |G z| = |W N z + (G z - W N z)| := by congr 1; ring
                _ ≤ |W N z| + |G z - W N z| := abs_add_le _ _
                _ = _ := by rw [abs_sub_comm (G z) (W N z)]
            change B z + errorLevel k < |G z| at hz
            change errorLevel k < |W N z - G z|
            linarith [le_of_not_gt h]
        have hd := coordinateValue_mono cSup hcSup β (hE k)
          ((measurableSet_lt hB (hW N).abs).union
            (measurableSet_lt measurable_const ((hW N).sub hG).abs)) hsub
        rw [β.map_union hcSup _ _ (measurableSet_lt hB (hW N).abs)
          (measurableSet_lt measurable_const ((hW N).sub hG).abs), hdom' N, bot_sup_eq,
          ← herr] at hd
        refine hd.trans ((hcSup _).1 ⟨0, ?_⟩)
        simp
      have hmeet := (isGLB_booleanCountableInf cSup hcSup
        (fun N => cSup fun n => booleanStrictErrorCut cSup hcSup (f (N + n)) g (errorLevel k))).2
        (by rintro _ ⟨N, rfl⟩; exact ht N)
      exact hmeet.trans (le_of_eq (htails k))
    have hset : (⋃ k, E k) = {z | B z < |G z|} := by
      ext z
      simp only [mem_iUnion, mem_setOf_eq]
      constructor
      · rintro ⟨k, hk⟩
        change B z + errorLevel k < |G z| at hk
        have hp : 0 < errorLevel k := by unfold errorLevel; positivity
        linarith
      · intro hz
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hz)
        exact ⟨k, (lt_sub_iff_add_lt'.mp hk)⟩
    have hvalue : β.value (⋃ k, E k) (MeasurableSet.iUnion hE) =
        β.value {z | B z < |G z|} (measurableSet_lt hB hG.abs) := by congr 1
    rw [← hvalue, β.map_iUnion E hE, funext hzero]
    exact (hcSup _).unique (by simpa only [range_const] using (isLUB_singleton (a := (⊥ : C))))
  have hgdom : absS g ≤ b := by
    rw [← hg', ← hb', booleanScalarAbs_coordinate cSup hcSup β, coordinateScalar_le_iff cSup hcSup β]
    exact hbound
  refine ⟨hgdom, fun n => ?_⟩
  rw [← hw' n, ← hg', ← hb', booleanScalarSub_coordinate cSup hcSup β,
    booleanScalarAbs_coordinate cSup hcSup β, booleanScalarAdd_coordinate cSup hcSup β,
    booleanScalarConst_coordinate cSup hcSup β]
  constructor
  · exact coordinateScalar_le_of_le cSup hcSup β _ _ _ _ (fun z => abs_nonneg _)
  · rw [coordinateScalar_le_iff cSup hcSup β]
    apply le_antisymm _ bot_le
    have hsub : {z | B z + B z < |W n z - G z|} ⊆ {z | B z < |W n z|} ∪ {z | B z < |G z|} := by
      intro z hz
      by_cases h : B z < |W n z|
      · exact Or.inl h
      · apply Or.inr
        have ht : |W n z - G z| ≤ |W n z| + |G z| := by
          simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (W n z) (-G z)
        change B z + B z < |W n z - G z| at hz
        change B z < |G z|
        linarith [le_of_not_gt h]
    have hle := coordinateValue_mono cSup hcSup β
      (measurableSet_lt (hB.add hB) ((hW n).sub hG).abs)
      ((measurableSet_lt hB (hW n).abs).union
      (measurableSet_lt hB hG.abs)) hsub
    rwa [β.map_union hcSup _ _ (measurableSet_lt hB (hW n).abs)
      (measurableSet_lt hB hG.abs), hdom' n, hbound, bot_sup_eq] at hle

variable (m : BooleanSigmaMeasureData C cSup)
local notation "I" => booleanPositiveIntegral cSup hcSup m
local notation "J" => booleanSignedIntegral cSup hcSup m

/-- Dominated convergence by Boolean tail suprema and monotone convergence of the
original distribution integrals. The positive-integral error is an extended real. -/
theorem booleanDominatedConvergence (f : ℕ → S) (g b : S)
    (hlim : BooleanAEConverges cSup hcSup f g) (hb : zero ≤ b) (hfin : I b < ∞)
    (hdom : ∀ n, absS (f n) ≤ b) :
    absS g ≤ b ∧ (∀ n, I (absS (f n)) < ∞) ∧ I (absS g) < ∞ ∧
      Tendsto (fun n => I (absS (subS (f n) g))) atTop (𝓝 0) ∧
      Tendsto (fun n => J (f n)) atTop (𝓝 (J g)) := by
  let w n := absS (subS (f n) g)
  let B := addS b b
  obtain ⟨hg, hw⟩ := dominated_error_bounds cSup hcSup f g b hlim hdom
  have hfint (n : ℕ) : I (absS (f n)) < ∞ :=
    (booleanPositiveIntegral_mono cSup hcSup m (hdom n)).trans_lt hfin
  have hgint : I (absS g) < ∞ := (booleanPositiveIntegral_mono cSup hcSup m hg).trans_lt hfin
  have hB : I B < ∞ := by
    rw [booleanPositiveIntegral_add cSup hcSup m hb hb]
    exact ENNReal.add_lt_top.mpr ⟨hfin, hfin⟩
  have hsup (N : ℕ) : ∃ s : S, IsLUB (range fun n => w (N + n)) s := by
    obtain ⟨s, hs, _⟩ := exists_booleanScalar_isLUB cSup hcSup (fun n => w (N + n)) B
      (fun n => (hw (N + n)).2)
    exact ⟨s, hs⟩
  choose s hs using hsup
  have hnonneg (N : ℕ) : zero ≤ s N := (hw (N + 0)).1.trans ((hs N).1 (mem_range_self 0))
  have hbound (N : ℕ) : s N ≤ B := (hs N).2 (by rintro _ ⟨n, rfl⟩; exact (hw _).2)
  have hanti : Antitone s := by
    intro N M hNM
    apply (hs M).2
    rintro _ ⟨n, rfl⟩
    refine (hs N).1 ⟨M - N + n, ?_⟩
    change w (N + (M - N + n)) = w (M + n)
    rw [← Nat.add_assoc, Nat.add_sub_cancel' hNM]
  have hzero : IsGLB (range s) zero := by
    refine ⟨by rintro _ ⟨n, rfl⟩; exact hnonneg n, ?_⟩
    intro z hz
    apply scalar_le_zero_of_small_cuts cSup hcSup z
    intro k
    apply le_antisymm _ bot_le
    have ht (N : ℕ) : (realS z).cut (errorLevel k) ≤
        cSup (fun n => booleanStrictErrorCut cSup hcSup (f (N + n)) g (errorLevel k)) := by
      have hl := booleanScalarReal_cut_le cSup hcSup (hz (mem_range_self N)) (errorLevel k)
      rw [booleanScalar_isLUB_realCut cSup hcSup _ (hs N)] at hl
      simpa only [w, ← booleanStrictErrorCut_realCut] using hl
    exact ((isGLB_booleanCountableInf cSup hcSup _).2
      (by rintro _ ⟨N, rfl⟩; exact ht N)).trans
      (le_of_eq ((booleanAEConverges_iff_strictCuts cSup hcSup _ _).mp hlim k))
  let v N := subS B (s N)
  have hv₀ (N : ℕ) : zero ≤ v N := by
    rw [← sub_self_scalar cSup hcSup B]
    exact (sub_order cSup hcSup _ _ _).mpr (hbound N)
  have hvmono : Monotone v := fun N M h => (sub_order cSup hcSup _ _ _).mpr (hanti h)
  have hv : IsLUB (range v) B := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨N, rfl⟩
      rw [← sub_zero_scalar cSup hcSup B]
      exact (sub_order cSup hcSup _ _ _).mpr (hnonneg N)
    · intro a ha
      have hback : subS B (subS B a) = a := by
        let f : Fin 2 → S := ![B, a]
        let β := intrinsicJointBorel cSup hcSup f
        let T (i : Fin 2) :=
          (coordinateScalar β hcSup (Function.eval i) (measurable_pi_apply i)).toRational
        have h (i : Fin 2) : T i = f i := IntrinsicRationalScalar.ext
          (intrinsicJointBorel_coordinateCut cSup hcSup f i)
        change subS (f 0) (subS (f 0) (f 1)) = f 1
        rw [← h 0, ← h 1]
        unfold T
        rw [booleanScalarSub_coordinate cSup hcSup β, booleanScalarSub_coordinate cSup hcSup β]
        apply IntrinsicRationalScalar.ext
        intro q
        simp only [IntrinsicRealScalar.toRational, coordinateScalar_cut, sub_sub_cancel]
      have hlow : subS B a ≤ zero := hzero.2 (by
        rintro _ ⟨N, rfl⟩
        have h := ha (mem_range_self N)
        rw [← hback] at h
        exact (sub_order cSup hcSup _ _ _).mp h)
      calc
        B = subS B zero := (sub_zero_scalar cSup hcSup B).symm
        _ ≤ subS B (subS B a) := (sub_order cSup hcSup _ _ _).mpr hlow
        _ = a := hback
  have hsfin (n : ℕ) : I (s n) < ∞ := (booleanPositiveIntegral_mono cSup hcSup m (hbound n)).trans_lt hB
  have hvfin (n : ℕ) : I (v n) < ∞ :=
    (booleanPositiveIntegral_mono cSup hcSup m (hv.1 (mem_range_self n))).trans_lt hB
  have hsum (n : ℕ) : I (s n) + I (v n) = I B := by
    rw [← booleanPositiveIntegral_add cSup hcSup m (hnonneg n) (hv₀ n)]
    exact congrArg I (add_sub_scalar cSup hcSup B (s n))
  have hconv : Tendsto (fun n => I (v n)) atTop (𝓝 (I B)) := by
    rw [booleanPositiveIntegral_monotone_isLUB cSup hcSup m v hvmono hv]
    exact tendsto_atTop_iSup (fun _ _ h => booleanPositiveIntegral_mono cSup hcSup m (hvmono h))
  have hconvR : Tendsto (fun n => (I (v n)).toReal) atTop (𝓝 (I B).toReal) :=
    (ENNReal.tendsto_toReal hB.ne).comp hconv
  have htailR : Tendsto (fun n => (I (s n)).toReal) atTop (𝓝 0) := by
    have hdiff (n : ℕ) : (I B).toReal - (I (v n)).toReal = (I (s n)).toReal := by
      rw [← hsum n, ENNReal.toReal_add (hsfin n).ne (hvfin n).ne, add_sub_cancel_right]
    have hconst : Tendsto (fun _ : ℕ => (I B).toReal) atTop (𝓝 (I B).toReal) :=
      tendsto_const_nhds
    simpa only [hdiff, sub_self] using hconst.sub hconvR
  have hwfin n : I (w n) < ∞ := (booleanPositiveIntegral_mono cSup hcSup m (hw n).2).trans_lt hB
  have herrorR : Tendsto (fun n => (I (w n)).toReal) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => ENNReal.toReal_nonneg) _ htailR
    intro n
    apply ENNReal.toReal_mono (hsfin n).ne
    apply booleanPositiveIntegral_mono cSup hcSup m
    exact (hs n).1 ⟨0, congrArg w (Nat.add_zero n)⟩
  refine ⟨hg, hfint, hgint, (ENNReal.tendsto_toReal_zero_iff (fun n => (hwfin n).ne)).mp herrorR, ?_⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq]
  exact squeeze_zero (fun _ => abs_nonneg _) (fun n =>
    booleanSignedIntegral_abs_sub_le cSup hcSup m (f n) g (hfint n) hgint) herrorR

end
end NakanoLattices
