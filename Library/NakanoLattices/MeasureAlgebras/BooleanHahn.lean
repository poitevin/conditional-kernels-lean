import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Order.CompleteBooleanAlgebra
import NakanoLattices.MeasureAlgebras.BooleanScalarIntegral

/-! Hahn comparison events for two finite measures on an abstract Boolean algebra. -/

namespace NakanoLattices

open Filter Set
open scoped ENNReal Topology

noncomputable section

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joinSeq" => fun a : ℕ → C => ⨆ n, a n
local notation "MData" => BooleanSigmaMeasureData C joinSeq

theorem booleanMass_ne_top (μ : MData) (hμ : μ.mass ⊤ ≠ ∞) (a : C) :
    μ.mass a ≠ ∞ :=
  ne_top_of_le_ne_top hμ (booleanMeasureMass_mono joinSeq (fun _ => isLUB_iSup) μ le_top)

theorem booleanMass_toReal_eq_zero_iff (μ : MData) (hμ : μ.mass ⊤ ≠ ∞) (a : C) :
    (μ.mass a).toReal = 0 ↔ a = ⊥ := by
  rw [ENNReal.toReal_eq_zero_iff, or_iff_left (booleanMass_ne_top μ hμ a), μ.mass_eq_zero_iff]

theorem booleanMass_toReal_mono (μ : MData) (hμ : μ.mass ⊤ ≠ ∞) :
    Monotone fun a => (μ.mass a).toReal :=
  fun _ b hab => ENNReal.toReal_mono (booleanMass_ne_top μ hμ b)
    (booleanMeasureMass_mono joinSeq (fun _ => isLUB_iSup) μ hab)

theorem booleanMass_toReal_sup (μ : MData) (hμ : μ.mass ⊤ ≠ ∞) {a b : C}
    (h : Disjoint a b) :
    (μ.mass (a ⊔ b)).toReal = (μ.mass a).toReal + (μ.mass b).toReal := by
  rw [booleanMeasureMass_sup_of_disjoint joinSeq (fun _ => isLUB_iSup) μ h,
    ENNReal.toReal_add (booleanMass_ne_top μ hμ a) (booleanMass_ne_top μ hμ b)]

theorem tendsto_booleanMass_toReal_iSup (μ : MData) (hμ : μ.mass ⊤ ≠ ∞)
    (a : ℕ → C) (ha : Monotone a) :
    Tendsto (fun n => (μ.mass (a n)).toReal) atTop (𝓝 ((μ.mass (⨆ n, a n)).toReal)) := by
  have hm : Monotone (fun n => μ.mass (a n)) :=
    fun _ _ h => booleanMeasureMass_mono joinSeq (fun _ => isLUB_iSup) μ (ha h)
  have hlim := tendsto_atTop_iSup hm
  rw [← booleanMeasureMass_monotone_iSup joinSeq (fun _ => isLUB_iSup) μ a ha] at hlim
  exact (ENNReal.tendsto_toReal (booleanMass_ne_top μ hμ _)).comp hlim

private theorem exists_greatest_charge (f : C → ℝ)
    (hadd : ∀ ⦃a b⦄, Disjoint a b → f (a ⊔ b) = f a + f b)
    (hbound : BddAbove (range f))
    (hlim : ∀ a : ℕ → C, Monotone a → Tendsto (f ∘ a) atTop (𝓝 (f (⨆ n, a n)))) :
    ∃ p, ∀ a, f a ≤ f p := by
  classical
  let M := sSup (range f)
  have hM (a : C) : f a ≤ M := le_csSup hbound (mem_range_self a)
  have hmod (a b : C) : f (a ⊔ b) + f (a ⊓ b) = f a + f b := by
    have hb : (a ⊓ b) ⊔ (b \ a) = b := by
      rw [inf_comm, sdiff_eq, ← inf_sup_left, sup_compl_eq_top, inf_top_eq]
    have hd : Disjoint (a ⊓ b) (b \ a) :=
      disjoint_sdiff_self_right.mono_left inf_le_left
    have he : f b = f (a ⊓ b) + f (b \ a) := (congrArg f hb.symm).trans (hadd hd)
    have hsup := hadd (disjoint_sdiff_self_right : Disjoint a (b \ a))
    rw [sup_sdiff_self_right] at hsup
    linarith
  let ε (n : ℕ) := (1 / 2 : ℝ) ^ n
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have ha (n : ℕ) : ∃ a, M - ε n < f a := by
    obtain ⟨v, ⟨a, rfl⟩, hv⟩ := exists_lt_of_lt_csSup (range_nonempty f)
      (sub_lt_self M (hε n))
    exact ⟨a, hv⟩
  choose a ha using ha
  let T (n : ℕ) := ⨆ k : ℕ, a (n + k)
  have hTanti : Antitone T := by
    intro n k hnk
    apply iSup_le
    intro i
    have he : n + (k - n + i) = k + i := by omega
    exact he ▸ le_iSup (fun j => a (n + j)) (k - n + i)
  have hT (n : ℕ) : M - 2 * ε n ≤ f (T n) := by
    let b := partialSups (fun k : ℕ => a (n + k))
    have hb (k : ℕ) : M - 2 * ε n + ε (n + k) ≤ f (b k) := by
      induction k with
      | zero =>
          change M - 2 * ε n + ε (n + 0) ≤ f (partialSups (fun k : ℕ => a (n + k)) 0)
          rw [partialSups_zero, Nat.add_zero]
          linarith [ha n]
      | succ k ih =>
          change M - 2 * ε n + ε (n + (k + 1)) ≤ f (partialSups (fun k : ℕ => a (n + k)) (k + 1))
          rw [show partialSups (fun k : ℕ => a (n + k)) (k + 1) = b k ⊔ a (n + (k + 1)) from partialSups_succ _ _]
          have hε' : ε (n + (k + 1)) = ε (n + k) / 2 := by
            simp only [ε, ← Nat.add_assoc, pow_succ, div_eq_mul_inv, one_mul]
          linarith [hmod (b k) (a (n + (k + 1))), hM (b k ⊓ a (n + (k + 1))),
            ha (n + (k + 1)), hε']
    have ht := hlim b b.monotone
    rw [iSup_partialSups_eq] at ht
    apply ge_of_tendsto ht
    apply Eventually.of_forall
    intro k
    change M - 2 * ε n ≤ f (b k)
    linarith [hb k, hε (n + k)]
  let p := ⨅ n, T n
  have hcomp (x : C) : f x = f ⊤ - f xᶜ := by
    have h := hadd (disjoint_compl_right : Disjoint x xᶜ)
    rw [sup_compl_eq_top] at h
    linarith
  have hlimT : Tendsto (fun n => f (T n)) atTop (𝓝 (f p)) := by
    have h := hlim (fun n => (T n)ᶜ) (fun _ _ hj => compl_le_compl (hTanti hj))
    have h' := (tendsto_const_nhds (x := f ⊤)).sub h
    rw [← compl_iInf] at h'
    exact (hcomp p) ▸ h'.congr (fun n => (hcomp (T n)).symm)
  have hlimε : Tendsto ε atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlo : Tendsto (fun n => M - 2 * ε n) atTop (𝓝 M) := by
    simpa using (tendsto_const_nhds (x := M)).sub (hlimε.const_mul 2)
  have hp : M ≤ f p := le_of_tendsto_of_tendsto hlo hlimT (Eventually.of_forall hT)
  exact ⟨p, fun x => (hM x).trans hp⟩

/-- An event on which the signed difference of two finite masses is nonnegative,
with nonpositive difference on its complement. -/
theorem exists_booleanHahnEvent (μ ν : MData) (hμ : μ.mass ⊤ ≠ ∞) (hν : ν.mass ⊤ ≠ ∞)
    (t : ℝ) :
    ∃ p : C, (∀ a ≤ p, t * (ν.mass a).toReal ≤ (μ.mass a).toReal) ∧
      (∀ a ≤ pᶜ, (μ.mass a).toReal ≤ t * (ν.mass a).toReal) := by
  let f (a : C) := (μ.mass a).toReal - t * (ν.mass a).toReal
  have hadd {a b : C} (h : Disjoint a b) : f (a ⊔ b) = f a + f b := by
    dsimp [f]
    rw [booleanMass_toReal_sup μ hμ h, booleanMass_toReal_sup ν hν h]
    ring
  have hbound : BddAbove (range f) := by
    refine ⟨(μ.mass ⊤).toReal + |t| * (ν.mass ⊤).toReal, ?_⟩
    rintro _ ⟨a, rfl⟩
    dsimp [f]
    have h := mul_le_mul (neg_le_abs t) (booleanMass_toReal_mono ν hν (show a ≤ ⊤ from le_top))
      ENNReal.toReal_nonneg (abs_nonneg t)
    linarith [booleanMass_toReal_mono μ hμ (show a ≤ ⊤ from le_top),
      neg_mul t ((ν.mass a).toReal)]
  have hlim (a : ℕ → C) (ha : Monotone a) :
      Tendsto (f ∘ a) atTop (𝓝 (f (⨆ i, a i))) :=
    (tendsto_booleanMass_toReal_iSup μ hμ a ha).sub
      ((tendsto_booleanMass_toReal_iSup ν hν a ha).const_mul t)
  obtain ⟨p, hp⟩ := exists_greatest_charge f (fun {_ _} h => hadd h) hbound hlim
  refine ⟨p, ?_, ?_⟩
  · intro a ha
    have he : f p = f a + f (p \ a) :=
      (congrArg f (sup_sdiff_cancel_right ha).symm).trans (hadd disjoint_sdiff_self_right)
    change t * (ν.mass a).toReal ≤ (μ.mass a).toReal
    linarith [hp (p \ a), show f a = _ from rfl]
  · intro a ha
    have hd : Disjoint p a := disjoint_compl_right.mono_right ha
    have hh := hp (p ⊔ a)
    rw [hadd hd] at hh
    change (μ.mass a).toReal ≤ t * (ν.mass a).toReal
    linarith [show f a = _ from rfl]

end
end NakanoLattices
