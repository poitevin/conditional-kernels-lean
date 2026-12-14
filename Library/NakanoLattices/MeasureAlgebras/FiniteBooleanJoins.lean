import NakanoLattices.MeasureAlgebras.BooleanScalarIntegral
import Mathlib.Topology.Order.IsLUB

/-! Completing the order of a finite Boolean measure algebra using countable joins. -/

namespace NakanoLattices

open Filter Set
open scoped ENNReal Topology

noncomputable section

set_option autoImplicit false

variable {C : Type*} [BooleanAlgebra C]
  (cSup : (ℕ → C) → C) (hcSup : ∀ a, IsLUB (range a) (cSup a))
  (m : BooleanSigmaMeasureData C cSup) (hfin : m.mass ⊤ ≠ ∞)

include m hcSup hfin in
/-- Every family has the same supremum as an increasing sequence of finite
joins of its members. The construction uses only the finite mass and the
original countable joins. -/
theorem finiteBoolean_exists_increasing_isLUB (S : Set C) :
    ∃ (F : ℕ → Finset S), Monotone F ∧
      IsLUB S (cSup (fun n => (F n).sup Subtype.val)) := by
  classical
  let v (F : Finset S) : C := F.sup Subtype.val
  let T := range fun F => m.mass (v F)
  let r := sSup T
  have ht : T.Nonempty := range_nonempty _
  obtain ⟨x, _, hlim, hx⟩ := exists_seq_tendsto_sSup ht (OrderTop.bddAbove T)
  choose G hG using hx
  let F := partialSups G
  have hF : Monotone F := (partialSups G).monotone
  let a (n : ℕ) := v (F n)
  let b := cSup a
  have ha : Monotone a := fun _ _ h => Finset.sup_mono (hF h)
  have hbound (n : ℕ) : x n ≤ m.mass b := by
    rw [← hG n]
    exact booleanMeasureMass_mono cSup hcSup m
      ((Finset.sup_mono (le_partialSups G n)).trans ((hcSup a).1 (mem_range_self n)))
  have hrb : r ≤ m.mass b :=
    le_of_tendsto_of_tendsto hlim tendsto_const_nhds (Eventually.of_forall hbound)
  refine ⟨F, hF, ?_, ?_⟩
  · intro e he
    let u (n : ℕ) := e ⊔ a n
    have hu : Monotone u := fun _ _ hij => sup_le_sup_left (ha hij) _
    have heq : cSup u = e ⊔ b := by
      apply le_antisymm
      · apply (hcSup u).2
        rintro _ ⟨n, rfl⟩
        exact sup_le_sup_left ((hcSup a).1 (mem_range_self n)) _
      · apply sup_le
        · exact le_sup_left.trans ((hcSup u).1 (mem_range_self 0))
        · apply (hcSup a).2
          rintro _ ⟨n, rfl⟩
          exact le_sup_right.trans ((hcSup u).1 (mem_range_self n))
    have hle : m.mass (e ⊔ b) ≤ r := by
      rw [← heq, booleanMeasureMass_monotone_iSup cSup hcSup m u hu]
      apply iSup_le
      intro n
      apply le_sSup
      refine ⟨insert ⟨e, he⟩ (F n), ?_⟩
      change m.mass ((insert ⟨e, he⟩ (F n)).sup Subtype.val) =
        m.mass (e ⊔ (F n).sup Subtype.val)
      rw [Finset.sup_insert]
    have he' : m.mass b + m.mass (e \ b) = m.mass (e ⊔ b) := by
      rw [← booleanMeasureMass_sup_of_disjoint cSup hcSup m disjoint_sdiff_self_right,
        sup_sdiff_self_right, sup_comm]
    have heqmass : m.mass b + m.mass (e \ b) = m.mass b + 0 := by
      rw [add_zero]
      exact le_antisymm (he'.le.trans (hle.trans hrb)) le_self_add
    have hfinb := ne_top_of_le_ne_top hfin (booleanMeasureMass_mono cSup hcSup m (show b ≤ ⊤ from le_top))
    exact sdiff_eq_bot_iff.mp ((m.mass_eq_zero_iff _).mp ((ENNReal.add_right_inj hfinb).mp heqmass))
  · intro e he
    apply (hcSup a).2
    rintro _ ⟨n, rfl⟩
    exact Finset.sup_le fun x _ => he x.property

/-- Equip the same Boolean algebra with arbitrary joins and meets. -/
@[implicit_reducible] def finiteBooleanComplete : CompleteBooleanAlgebra C := by
  let h (S : Set C) : ∃ b, IsLUB S b := by
    obtain ⟨F, _, hF⟩ := finiteBoolean_exists_increasing_isLUB cSup hcSup m hfin S
    exact ⟨_, hF⟩
  letI : SupSet C := ⟨fun S => (h S).choose⟩
  let q := completeLatticeOfSup C (fun S => (h S).choose_spec)
  exact {
    (inferInstance : BooleanAlgebra C) with
    sSup := q.sSup
    sInf := q.sInf
    isLUB_sSup := q.isLUB_sSup
    isGLB_sInf := q.isGLB_sInf }

include m hcSup hfin in
/-- Preservation of countable joins by a Boolean homomorphism with finite
source mass implies preservation of arbitrary joins. -/
theorem finiteBoolean_leftOrdContinuous {D : Type*} [BooleanAlgebra D]
    (dSup : (ℕ → D) → D) (hdSup : ∀ a, IsLUB (range a) (dSup a))
    (j : BoundedLatticeHom C D) (hmap : ∀ a, j (cSup a) = dSup (fun n => j (a n))) :
    LeftOrdContinuous j := by
  intro S b hb
  constructor
  · rintro _ ⟨a, ha, rfl⟩
    exact OrderHomClass.monotone j (hb.1 ha)
  · intro z hz
    obtain ⟨F, _, hF⟩ := finiteBoolean_exists_increasing_isLUB cSup hcSup m hfin S
    rw [hb.unique hF, hmap]
    apply (hdSup _).2
    rintro _ ⟨n, rfl⟩
    change j ((F n).sup Subtype.val) ≤ z
    rw [map_finset_sup j (F n) Subtype.val]
    exact Finset.sup_le fun x _ => hz ⟨x.1, x.2, rfl⟩

end
end NakanoLattices
