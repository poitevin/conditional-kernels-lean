import ConditionalKernelsNondividing.BooleanStoneMeasure
import ConditionalKernelsNondividing.FiniteMeasureAlgebra

/-! An ACTUAL ONTO event representation of every strictly positive
sigma Boolean measure algebra in the EXISTING project MeasureAlgebra.
The measure, points and isomorphism are all constructed internally. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Set
open scoped ENNReal symmDiff

noncomputable section

variable {C : Type*} [BooleanAlgebra C]
  (cSup : (ℕ → C) → C) (hcSup : ∀ c, IsLUB (range c) (cSup c))
  (m : BooleanSigmaMeasureData C cSup)

local notation "μ" => booleanStoneMeasure cSup hcSup m

/-- In the CONSTRUCTED measure, a.e. event equality is exactly equality
outside a meagre set, for ALL generated measurable events. -/
theorem booleanStone_ofSet_eq_iff (S T : Set (BooleanStonePoint C))
    (hS : MeasurableSet S) (hT : MeasurableSet T) :
    MeasureAlgebra.ofSet μ S hS = MeasureAlgebra.ofSet μ T hT ↔ ResidualEventEq S T := by
  rw [MeasureAlgebra.ofSet_eq_iff, ← measure_symmDiff_eq_zero_iff,
    booleanStoneMeasure_eq_zero_iff cSup hcSup m (S ∆ T) (hS.symmDiff hT)]
  exact (residualEventEq_iff_isMeagre_symmDiff S T).symm

/-- The actual event class of the ORIGINAL Boolean clopen. -/
def booleanStoneEventClass (a : C) : MeasureAlgebra μ :=
  MeasureAlgebra.ofSet μ (booleanStoneEvent a) (measurableSet_booleanStoneEvent a)

theorem booleanStoneEventClass_injective : Function.Injective (booleanStoneEventClass cSup hcSup m) := by
  intro a b h
  have hr := (booleanStone_ofSet_eq_iff cSup hcSup m _ _
    (measurableSet_booleanStoneEvent a) (measurableSet_booleanStoneEvent b)).mp h
  exact booleanStoneHom_injective (hr.clopen_eq
    (booleanStoneEvent_isClopen a) (booleanStoneEvent_isClopen b))

/-- EVERY native event class comes from an original Boolean element.
The clopen representative is constructed from its measurable representative. -/
theorem booleanStoneEventClass_surjective : Function.Surjective (booleanStoneEventClass cSup hcSup m) := by
  intro e
  let S := MeasureAlgebra.representative μ e
  refine ⟨booleanStoneSigmaValue cSup hcSup S.1 S.2, ?_⟩
  have he : booleanStoneEventClass cSup hcSup m (booleanStoneSigmaValue cSup hcSup S.1 S.2) =
      MeasureAlgebra.ofSet μ S.1 S.2 :=
    (booleanStone_ofSet_eq_iff cSup hcSup m _ _
      (measurableSet_booleanStoneEvent _) S.2).mpr
        (booleanStoneSigmaValue_residualEq cSup hcSup S.1 S.2).symm
  exact he.trans (MeasureAlgebra.ofSet_representative μ e)

/-- The native event order agrees EXACTLY with the original Boolean
order. No finite-measure lattice instance on the native target is needed. -/
theorem booleanStoneEventClass_le_iff (a b : C) :
    booleanStoneEventClass cSup hcSup m a ≤ booleanStoneEventClass cSup hcSup m b ↔ a ≤ b := by
  constructor
  · intro h
    have hAE := (MeasureAlgebra.ofSet_le_iff μ
      (measurableSet_booleanStoneEvent a) (measurableSet_booleanStoneEvent b)).mp h
    have he : booleanStoneEventClass cSup hcSup m (a ⊔ b) = booleanStoneEventClass cSup hcSup m b := by
      apply (MeasureAlgebra.ofSet_eq_iff μ
        (measurableSet_booleanStoneEvent _) (measurableSet_booleanStoneEvent _)).mpr
      have hU : booleanStoneEvent (a ⊔ b) = booleanStoneEvent a ∪ booleanStoneEvent b :=
        map_sup (booleanStoneHom (C := C)) a b
      rw [hU]
      filter_upwards [hAE] with χ hχ
      apply propext
      change (χ ∈ booleanStoneEvent a ∪ booleanStoneEvent b) ↔ χ ∈ booleanStoneEvent b
      exact ⟨fun h => h.elim hχ id, Or.inr⟩
    exact sup_eq_right.mp (booleanStoneEventClass_injective cSup hcSup m he)
  · intro h
    apply (MeasureAlgebra.ofSet_le_iff μ
      (measurableSet_booleanStoneEvent _) (measurableSet_booleanStoneEvent _)).mpr
    exact Eventually.of_forall (booleanStoneEvent_subset_iff.mpr h)

/-- The ACTUAL ONTO event OrderIso, constructed WITHOUT any supplied
measure-space representation, finite/localizable or atomless hypothesis. -/
def booleanStoneEventOrderIso : C ≃o MeasureAlgebra μ where
  toEquiv := Equiv.ofBijective (booleanStoneEventClass cSup hcSup m)
    ⟨booleanStoneEventClass_injective cSup hcSup m, booleanStoneEventClass_surjective cSup hcSup m⟩
  map_rel_iff' := booleanStoneEventClass_le_iff cSup hcSup m _ _

theorem booleanStoneEventOrderIso_bot :
    booleanStoneEventOrderIso cSup hcSup m ⊥ = MeasureAlgebra.ofSet μ ∅ MeasurableSet.empty := by
  apply (MeasureAlgebra.ofSet_eq_iff μ (measurableSet_booleanStoneEvent _) MeasurableSet.empty).mpr
  have hb : booleanStoneEvent (⊥ : C) = ∅ := (booleanStoneHom (C := C)).map_bot'
  exact Eventually.of_forall fun χ => congrArg (fun S : Set (BooleanStonePoint C) => S χ) hb

theorem booleanStoneEventOrderIso_top :
    booleanStoneEventOrderIso cSup hcSup m ⊤ = MeasureAlgebra.ofSet μ univ MeasurableSet.univ := by
  apply (MeasureAlgebra.ofSet_eq_iff μ (measurableSet_booleanStoneEvent _) MeasurableSet.univ).mpr
  have ht : booleanStoneEvent (⊤ : C) = univ := (booleanStoneHom (C := C)).map_top'
  exact Eventually.of_forall fun χ => congrArg (fun S : Set (BooleanStonePoint C) => S χ) ht

theorem booleanStoneEventOrderIso_mass (a : C) :
    MeasureAlgebra.mass μ (booleanStoneEventOrderIso cSup hcSup m a) = m.mass a := by
  change MeasureAlgebra.mass μ (MeasureAlgebra.ofSet μ (booleanStoneEvent a)
    (measurableSet_booleanStoneEvent a)) = m.mass a
  rw [MeasureAlgebra.mass_ofSet, booleanStoneMeasure_event]

/-- Countable joins are preserved as ACTUAL least upper bounds in
the native event order, without assuming that order arbitrarily complete. -/
theorem booleanStoneEventOrderIso_countableLUB (a : ℕ → C) :
    IsLUB (range (fun i => booleanStoneEventOrderIso cSup hcSup m (a i)))
      (booleanStoneEventOrderIso cSup hcSup m (cSup a)) := by
  simpa only [← range_comp, Function.comp_def] using
    (booleanStoneEventOrderIso cSup hcSup m).isLUB_image'.mpr (hcSup a)

end
end ConditionalKernelsNondividing
