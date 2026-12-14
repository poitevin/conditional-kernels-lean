import NakanoLattices.MeasureAlgebras.IntrinsicBorelOperations
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.Tactic.FinCases

/-! Order, finite real arithmetic, and bounded countable suprema on the original cuts. -/

namespace NakanoLattices

open MeasureTheory Set

noncomputable section

variable {C : Type*} [BooleanAlgebra C]
  (cSup : (ℕ → C) → C) (hcSup : ∀ a, IsLUB (range a) (cSup a))

local notation "S" => IntrinsicRationalScalar C ⊥ ⊤

/-- The real cuts obtained from the one-coordinate Borel evaluation. -/
def booleanScalarReal (f : S) : IntrinsicRealScalar C ⊥ ⊤ :=
  coordinateScalar (intrinsicJointBorel cSup hcSup (fun _ : Fin 1 => f)) hcSup
    (Function.eval 0) (measurable_pi_apply 0)

@[simp] theorem booleanScalarReal_rat (f : S) (q : ℚ) :
    (booleanScalarReal cSup hcSup f).cut (q : ℝ) = f.cut q :=
  intrinsicJointBorel_coordinateCut cSup hcSup _ 0 q

theorem booleanScalarReal_cut_le {f g : S} (h : f ≤ g) (t : ℝ) :
    (booleanScalarReal cSup hcSup f).cut t ≤ (booleanScalarReal cSup hcSup g).cut t := by
  apply ((booleanScalarReal cSup hcSup f).rounded t).2
  rintro _ ⟨q, rfl⟩
  change (booleanScalarReal cSup hcSup f).cut (q.1 : ℝ) ≤ _
  rw [booleanScalarReal_rat]
  exact (h q.1).trans (by simpa only [booleanScalarReal_rat] using
    ((booleanScalarReal cSup hcSup g).rounded t).1 (mem_range_self q))

include hcSup in
/-- A bounded sequence has a least upper bound, formed by joining its rational cuts. -/
theorem exists_booleanScalar_isLUB (f : ℕ → S) (b : S) (hb : ∀ n, f n ≤ b) :
    ∃ s : S, IsLUB (range f) s ∧ ∀ q : ℚ, s.cut q = cSup (fun n => (f n).cut q) := by
  let a (q : ℚ) := cSup (fun n => (f n).cut q)
  have ha (q : ℚ) := hcSup (fun n => (f n).cut q)
  have hle (n : ℕ) (q : ℚ) : (f n).cut q ≤ a q := (ha q).1 (mem_range_self n)
  let s : S := {
    cut := a
    antitone_cut := by
      intro q r h
      apply (ha r).2
      rintro _ ⟨n, rfl⟩
      exact ((f n).antitone_cut h).trans (hle n q)
    rounded := by
      intro q
      constructor
      · rintro _ ⟨r, rfl⟩
        apply (ha r.1).2
        rintro _ ⟨n, rfl⟩
        exact (((f n).rounded q).1 (mem_range_self r)).trans (hle n q)
      · intro d hd
        apply (ha q).2
        rintro _ ⟨n, rfl⟩
        apply ((f n).rounded q).2
        rintro _ ⟨r, rfl⟩
        exact (hle n r.1).trans (hd (mem_range_self r))
    exhaustive := by
      refine ⟨fun _ _ => le_top, fun d hd => (f 0).exhaustive.2 ?_⟩
      rintro _ ⟨q, rfl⟩
      exact (hle 0 q).trans (hd (mem_range_self q))
    finite := by
      refine ⟨fun _ _ => bot_le, fun d hd => b.finite.2 ?_⟩
      rintro _ ⟨q, rfl⟩
      refine (hd (mem_range_self q)).trans ((ha q).2 ?_)
      rintro _ ⟨n, rfl⟩
      exact hb n q }
  refine ⟨s, ⟨?_, ?_⟩, fun _ => rfl⟩
  · rintro _ ⟨n, rfl⟩ q
    exact hle n q
  · intro u hu q
    apply (ha q).2
    rintro _ ⟨n, rfl⟩
    exact hu (mem_range_self n) q

theorem booleanScalar_isLUB_realCut (f : ℕ → S) {s : S} (hs : IsLUB (range f) s) (t : ℝ) :
    (booleanScalarReal cSup hcSup s).cut t =
      cSup (fun n => (booleanScalarReal cSup hcSup (f n)).cut t) := by
  obtain ⟨v, hv, hcut⟩ := exists_booleanScalar_isLUB cSup hcSup f s fun n => hs.1 (mem_range_self n)
  rw [hs.unique hv]
  apply le_antisymm
  · apply ((booleanScalarReal cSup hcSup v).rounded t).2
    rintro _ ⟨q, rfl⟩
    change (booleanScalarReal cSup hcSup v).cut (q.1 : ℝ) ≤ _
    rw [booleanScalarReal_rat, hcut]
    apply (hcSup _).2
    rintro _ ⟨n, rfl⟩
    have hq := ((booleanScalarReal cSup hcSup (f n)).rounded t).1 (mem_range_self q)
    change (booleanScalarReal cSup hcSup (f n)).cut (q.1 : ℝ) ≤ _ at hq
    rw [booleanScalarReal_rat] at hq
    exact hq.trans ((hcSup _).1 (mem_range_self n))
  · apply (hcSup _).2
    rintro _ ⟨n, rfl⟩
    exact booleanScalarReal_cut_le cSup hcSup (hv.1 (mem_range_self n)) t

/-- A constant cut scalar, obtained by Borel evaluation of a constant function. -/
def booleanScalarConst (r : ℝ) : S :=
  intrinsicJointBorelApply cSup hcSup (fun i : Fin 0 => Fin.elim0 i) (fun _ => r) measurable_const

def booleanScalarNeg (f : S) : S :=
  intrinsicJointBorelApply cSup hcSup (fun _ : Fin 1 => f) (fun z => -z 0)
    (measurable_pi_apply (0 : Fin 1)).neg

def booleanScalarAbs (f : S) : S :=
  intrinsicJointBorelApply cSup hcSup (fun _ : Fin 1 => f) (fun z => |z 0|)
    (measurable_pi_apply (0 : Fin 1)).abs

/-- Scalar multiplication computed by Borel evaluation on the original cuts. -/
def booleanScalarSmul (t : ℝ) (f : S) : S :=
  intrinsicJointBorelApply cSup hcSup (fun _ : Fin 1 => f) (fun z => t * z 0)
    (measurable_const.mul (measurable_pi_apply (0 : Fin 1)))

@[simp] theorem booleanScalarSmul_one (f : S) : booleanScalarSmul cSup hcSup 1 f = f := by
  apply IntrinsicRationalScalar.ext
  intro q
  simpa only [booleanScalarSmul, intrinsicJointBorelApply_cut, one_mul] using
    intrinsicJointBorel_coordinateCut cSup hcSup (fun _ : Fin 1 => f) 0 q

def booleanScalarAdd (f g : S) : S :=
  intrinsicJointBorelApply cSup hcSup ![f, g] (fun z => z 0 + z 1)
    ((measurable_pi_apply (0 : Fin 2)).add (measurable_pi_apply (1 : Fin 2)))

def booleanScalarSub (f g : S) : S :=
  intrinsicJointBorelApply cSup hcSup ![f, g] (fun z => z 0 - z 1)
    ((measurable_pi_apply (0 : Fin 2)).sub (measurable_pi_apply (1 : Fin 2)))

/-- The meet of two scalars by direct Borel evaluation. -/
def booleanScalarInf (f g : S) : S :=
  intrinsicJointBorelApply cSup hcSup ![f, g] (fun z => z 0 ⊓ z 1)
    ((measurable_pi_apply (0 : Fin 2)).inf (measurable_pi_apply (1 : Fin 2)))

@[simp] theorem booleanScalarInf_cut (f g : S) (q : ℚ) :
    (booleanScalarInf cSup hcSup f g).cut q = f.cut q ⊓ g.cut q := by
  let u : Fin 2 → S := ![f, g]
  let β := intrinsicJointBorel cSup hcSup u
  let A := (Function.eval (0 : Fin 2) : (Fin 2 → ℝ) → ℝ) ⁻¹' Ioi (q : ℝ)
  let D := (Function.eval (1 : Fin 2) : (Fin 2 → ℝ) → ℝ) ⁻¹' Ioi (q : ℝ)
  have hA : MeasurableSet A := measurable_pi_apply _ measurableSet_Ioi
  have hD : MeasurableSet D := measurable_pi_apply _ measurableSet_Ioi
  have hset : (fun z : Fin 2 → ℝ => z 0 ⊓ z 1) ⁻¹' Ioi (q : ℝ) = A ∩ D := by
    ext z
    change ((q : ℝ) < z 0 ⊓ z 1) ↔ (q : ℝ) < z 0 ∧ (q : ℝ) < z 1
    exact lt_inf_iff
  calc
    _ = β.value (A ∩ D) (hA.inter hD) := by
      rw [booleanScalarInf, intrinsicJointBorelApply_cut]
      congr 1
    _ = _ := by
      rw [β.map_inter hcSup A D hA hD]
      exact congrArg₂ (· ⊓ ·) (intrinsicJointBorel_coordinateCut cSup hcSup u 0 q)
        (intrinsicJointBorel_coordinateCut cSup hcSup u 1 q)

/-- One-variable Borel values obtained directly from a scalar's rational cuts. -/
def booleanScalarEvaluation (f : S) : SigmaBooleanEvaluation ℝ C cSup :=
  (intrinsicJointBorel cSup hcSup (fun _ : Fin 1 => f)).comap
    (Function.eval 0) (measurable_pi_apply 0)

theorem booleanScalarEvaluation_cut (f : S) (q : ℚ) :
    (booleanScalarEvaluation cSup hcSup f).value (Ioi (q : ℝ)) measurableSet_Ioi = f.cut q :=
  intrinsicJointBorel_coordinateCut cSup hcSup (fun _ : Fin 1 => f) 0 q

/-- The original Boolean event on which a cut scalar is nonzero. -/
def booleanScalarSupport (f : S) : C :=
  (booleanScalarEvaluation cSup hcSup f).value {x | x ≠ 0}
    (measurableSet_singleton (0 : ℝ)).compl

theorem booleanScalarSupport_eq_abs_cut_zero (f : S) :
    booleanScalarSupport cSup hcSup f = (booleanScalarAbs cSup hcSup f).cut 0 := by
  rw [booleanScalarSupport, booleanScalarEvaluation, booleanScalarAbs, intrinsicJointBorelApply_cut]
  let β := intrinsicJointBorel cSup hcSup (fun _ : Fin 1 => f)
  change β.value ((Function.eval 0) ⁻¹' {x : ℝ | x ≠ 0})
    (measurable_pi_apply (0 : Fin 1) (measurableSet_singleton (0 : ℝ)).compl) =
    β.value ((fun z => |z 0|) ⁻¹' Ioi ((0 : ℚ) : ℝ))
      ((measurable_pi_apply (0 : Fin 1)).abs measurableSet_Ioi)
  congr 1
  ext z
  simp [Function.eval, abs_pos]

section Coordinate

variable {Z : Type*} [MeasurableSpace Z] (β : SigmaBooleanEvaluation Z C cSup)

local notation "F" => fun h hh => IntrinsicRealScalar.toRational (coordinateScalar β hcSup h hh)

/-- A tuple of coordinate functions has the direct joint evaluation given by preimages. -/
theorem intrinsicJointBorel_of_coordinate {ι : Type*} [Countable ι]
    (H : ι → Z → ℝ) (hH : ∀ i, Measurable (H i)) :
    intrinsicJointBorel cSup hcSup (fun i => (coordinateScalar β hcSup (H i) (hH i)).toRational) =
      β.comap (fun x i => H i x) (measurable_pi_iff.mpr hH) := by
  symm
  apply SigmaBooleanEvaluation.eq_of_values cSup
  exact funext fun _ => funext fun hA =>
    intrinsicJointBorel_unique cSup hcSup _ _ (fun _ _ => rfl) hA

theorem booleanScalarSupport_coordinate (f : Z → ℝ) (hf : Measurable f) :
    booleanScalarSupport cSup hcSup (F f hf) =
      β.value {z | f z ≠ 0} (hf (measurableSet_singleton (0 : ℝ)).compl) := by
  rw [booleanScalarSupport, booleanScalarEvaluation,
    intrinsicJointBorel_of_coordinate cSup hcSup β (fun _ : Fin 1 => f) (fun _ => hf)]
  rfl

/-- Composition through a coordinate is ordinary pointwise composition. -/
theorem intrinsicJointBorelApply_of_coordinate {ι : Type*} [Countable ι]
    (H : ι → Z → ℝ) (hH : ∀ i, Measurable (H i)) (G : (ι → ℝ) → ℝ) (hG : Measurable G) :
    intrinsicJointBorelApply cSup hcSup (fun i => F (H i) (hH i)) G hG =
      F (fun z => G fun i => H i z) (hG.comp (measurable_pi_iff.mpr hH)) := by
  apply IntrinsicRationalScalar.ext
  intro q
  rw [intrinsicJointBorelApply_cut, intrinsicJointBorel_of_coordinate cSup hcSup β H hH]
  rfl

theorem booleanScalarReal_coordinate (H : Z → ℝ) (hH : Measurable H) :
    booleanScalarReal cSup hcSup (F H hH) = coordinateScalar β hcSup H hH := by
  apply IntrinsicRealScalar.ext_rat
  intro q
  exact booleanScalarReal_rat cSup hcSup _ q

theorem booleanScalarConst_coordinate (r : ℝ) :
    booleanScalarConst cSup hcSup r = F (fun _ => r) measurable_const := by
  let H (i : Fin 0) : Z → ℝ := Fin.elim0 i
  have hH (i : Fin 0) : Measurable (H i) := Fin.elim0 i
  have he : (fun i => F (H i) (hH i)) = fun i : Fin 0 => Fin.elim0 i :=
    funext fun i => Fin.elim0 i
  unfold booleanScalarConst
  rw [← he]
  exact intrinsicJointBorelApply_of_coordinate cSup hcSup β H hH _ measurable_const

theorem booleanScalarNeg_coordinate (h : Z → ℝ) (hh : Measurable h) :
    booleanScalarNeg cSup hcSup (F h hh) = F (fun z => -h z) hh.neg :=
  intrinsicJointBorelApply_of_coordinate cSup hcSup β (fun _ : Fin 1 => h) (fun _ => hh) _ _

theorem booleanScalarAbs_coordinate (h : Z → ℝ) (hh : Measurable h) :
    booleanScalarAbs cSup hcSup (F h hh) = F (fun z => |h z|) hh.abs :=
  intrinsicJointBorelApply_of_coordinate cSup hcSup β (fun _ : Fin 1 => h) (fun _ => hh) _ _

theorem booleanScalarSmul_coordinate (t : ℝ) (f : Z → ℝ) (hf : Measurable f) :
    booleanScalarSmul cSup hcSup t (F f hf) = F (fun z => t * f z) (hf.const_mul t) :=
  intrinsicJointBorelApply_of_coordinate cSup hcSup β (fun _ : Fin 1 => f) (fun _ => hf) _ _

theorem booleanScalarAdd_coordinate (f g : Z → ℝ) (hf : Measurable f) (hg : Measurable g) :
    booleanScalarAdd cSup hcSup (F f hf) (F g hg) = F (fun z => f z + g z) (hf.add hg) := by
  let H : Fin 2 → Z → ℝ := ![f, g]
  have hH (i : Fin 2) : Measurable (H i) := by fin_cases i <;> assumption
  have he : (fun i => F (H i) (hH i)) = ![F f hf, F g hg] := by
    funext i
    fin_cases i <;> rfl
  unfold booleanScalarAdd
  rw [← he]
  exact intrinsicJointBorelApply_of_coordinate cSup hcSup β H hH _ _

theorem booleanScalarSub_coordinate (f g : Z → ℝ) (hf : Measurable f) (hg : Measurable g) :
    booleanScalarSub cSup hcSup (F f hf) (F g hg) = F (fun z => f z - g z) (hf.sub hg) := by
  let H : Fin 2 → Z → ℝ := ![f, g]
  have hH (i : Fin 2) : Measurable (H i) := by fin_cases i <;> assumption
  have he : (fun i => F (H i) (hH i)) = ![F f hf, F g hg] := by
    funext i
    fin_cases i <;> rfl
  unfold booleanScalarSub
  rw [← he]
  exact intrinsicJointBorelApply_of_coordinate cSup hcSup β H hH _ _

include hcSup in
theorem coordinateValue_mono {A B : Set Z} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : A ⊆ B) : β.value A hA ≤ β.value B hB := by
  have he : β.value (A ∩ B) (hA.inter hB) = β.value A hA := by
    congr 1
    exact inter_eq_left.mpr h
  rw [β.map_inter hcSup A B hA hB] at he
  exact inf_eq_left.mp he

/-- Cut order is equivalent to vanishing of the original strict comparison event. -/
theorem coordinateScalar_le_iff (f g : Z → ℝ) (hf : Measurable f) (hg : Measurable g) :
    F f hf ≤ F g hg ↔ β.value {x | g x < f x} (measurableSet_lt hg hf) = ⊥ := by
  let A (q : ℚ) := (f ⁻¹' Ioi (q : ℝ)) ∩ (g ⁻¹' Ioi (q : ℝ))ᶜ
  have hA (q : ℚ) : MeasurableSet (A q) :=
    (hf measurableSet_Ioi).inter (hg measurableSet_Ioi).compl
  have hset : (⋃ q, A q) = {z | g z < f z} := by
    ext z
    simp only [mem_iUnion, mem_setOf_eq]
    constructor
    · rintro ⟨q, hi, hj⟩
      exact (le_of_not_gt (show ¬ (q : ℝ) < g z from hj)).trans_lt hi
    · intro hz
      obtain ⟨q, hjq, hqi⟩ := exists_rat_btwn hz
      exact ⟨q, hqi, not_lt_of_gt hjq⟩
  have hvalue (q : ℚ) : β.value (A q) (hA q) = (F f hf).cut q ⊓ ((F g hg).cut q)ᶜ := by
    unfold A
    rw [β.map_inter hcSup _ _ (hf measurableSet_Ioi) (hg measurableSet_Ioi).compl,
      β.map_compl _ (hg measurableSet_Ioi)]
    rfl
  have hlub := coordinate_isLUB_iUnion β hcSup A hA
  have hval : β.value (⋃ q, A q) (MeasurableSet.iUnion hA) =
      β.value {z | g z < f z} (measurableSet_lt hg hf) := by congr 1
  rw [hval, funext hvalue] at hlub
  constructor
  · intro h
    apply le_antisymm (hlub.2 ?_) bot_le
    rintro _ ⟨q, rfl⟩
    exact disjoint_iff_inf_le.mp (disjoint_compl_right_iff.mpr (h q))
  · intro hz q
    have h := hlub.1 (mem_range_self q)
    rw [hz] at h
    exact disjoint_compl_right_iff.mp (disjoint_iff_inf_le.mpr h)

theorem coordinateScalar_le_of_le (f g : Z → ℝ) (hf : Measurable f) (hg : Measurable g)
    (h : f ≤ g) : F f hf ≤ F g hg := by
  apply (coordinateScalar_le_iff cSup hcSup β f g hf hg).mpr
  have he : {z | g z < f z} = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz => (not_lt_of_ge (h z)) hz
  have hv : β.value {z | g z < f z} (measurableSet_lt hg hf) = β.value ∅ MeasurableSet.empty := by
    congr 1
  exact hv.trans β.map_empty

/-- A pointwise countable supremum of finite real values gives the supremum of
the corresponding scalars on the original Boolean algebra. -/
theorem coordinateScalar_isLUB (f : ℕ → Z → ℝ) (g : Z → ℝ)
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (hsup : ∀ z, IsLUB (range fun n => f n z) (g z)) :
    IsLUB (range fun n => F (f n) (hf n)) (F g hg) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact coordinateScalar_le_of_le cSup hcSup β (f n) g (hf n) hg
      (fun z => (hsup z).1 (mem_range_self n))
  · intro u hu q
    let A (n : ℕ) := f n ⁻¹' Ioi (q : ℝ)
    have hA (n : ℕ) : MeasurableSet (A n) := hf n measurableSet_Ioi
    have hcut : g ⁻¹' Ioi (q : ℝ) = ⋃ n, A n := by
      ext z
      simp only [mem_preimage, mem_Ioi, mem_iUnion, A]
      constructor
      · intro h
        by_contra! hn
        exact h.not_ge ((hsup z).2 (by rintro _ ⟨n, rfl⟩; exact hn n))
      · rintro ⟨n, hn⟩
        exact hn.trans_le ((hsup z).1 (mem_range_self n))
    have h := coordinate_isLUB_iUnion β hcSup A hA
    change β.value (g ⁻¹' Ioi (q : ℝ)) (hg measurableSet_Ioi) ≤ u.cut q
    simpa only [← hcut] using h.2 (by
      rintro _ ⟨n, rfl⟩
      exact hu (mem_range_self n) q)

end Coordinate

@[simp] theorem booleanScalarConst_cut (r : ℝ) (q : ℚ) :
    (booleanScalarConst cSup hcSup r).cut q = if (q : ℝ) < r then ⊤ else ⊥ := by
  classical
  rw [booleanScalarConst, intrinsicJointBorelApply_cut]
  let β := intrinsicJointBorel cSup hcSup (fun i : Fin 0 => Fin.elim0 i)
  split_ifs with h
  · have hs : (fun _ : Fin 0 → ℝ => r) ⁻¹' Ioi (q : ℝ) = univ := by ext; simp [h]
    have hv : β.value ((fun _ : Fin 0 → ℝ => r) ⁻¹' Ioi (q : ℝ)) (measurable_const measurableSet_Ioi) =
        β.value univ MeasurableSet.univ := by congr 1
    exact hv.trans β.map_univ
  · have hs : (fun _ : Fin 0 → ℝ => r) ⁻¹' Ioi (q : ℝ) = ∅ := by ext; simp [h]
    have hv : β.value ((fun _ : Fin 0 → ℝ => r) ⁻¹' Ioi (q : ℝ)) (measurable_const measurableSet_Ioi) =
        β.value ∅ MeasurableSet.empty := by congr 1
    exact hv.trans β.map_empty

end
end NakanoLattices
