import ConditionalKernelsNondividing.BooleanStoneSigmaRepresentation
import ConditionalKernelsNondividing.BorelEventUniqueness

/-! The CONSTRUCTED quotient map from sigma(original clopens) to C.
All Boolean/sigma identities and its exact meagre kernel are proved.
No measure or event-representation map is assumed. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Set
open scoped symmDiff

noncomputable section

variable {C : Type*} [BooleanAlgebra C]
  (cSup : (ℕ → C) → C) (hcSup : ∀ c, IsLUB (range c) (cSup c))

/-- Choose the UNIQUE original Boolean value of a generated measurable
event modulo meagre sets. Existence has been proved by sigma induction. -/
def booleanStoneSigmaValue (S : Set (BooleanStonePoint C)) (hS : MeasurableSet S) : C :=
  (booleanStone_exists_clopen_mod_meagre cSup hcSup hS).choose

theorem booleanStoneSigmaValue_residualEq
    (S : Set (BooleanStonePoint C)) (hS : MeasurableSet S) :
    ResidualEventEq S (booleanStoneEvent (booleanStoneSigmaValue cSup hcSup S hS)) :=
  (booleanStone_exists_clopen_mod_meagre cSup hcSup hS).choose_spec

theorem booleanStoneSigmaValue_eq_of_residualEq
    (S : Set (BooleanStonePoint C)) (hS : MeasurableSet S) (a : C)
    (ha : ResidualEventEq S (booleanStoneEvent a)) : booleanStoneSigmaValue cSup hcSup S hS = a :=
  booleanStone_clopen_mod_meagre_unique (booleanStoneSigmaValue_residualEq cSup hcSup S hS) ha

theorem booleanStoneSigmaValue_event (a : C) :
    booleanStoneSigmaValue cSup hcSup (booleanStoneEvent a) (measurableSet_booleanStoneEvent a) = a :=
  booleanStoneSigmaValue_eq_of_residualEq cSup hcSup _ _ a (residualEventEq_refl _)

theorem booleanStoneSigmaValue_empty :
    booleanStoneSigmaValue cSup hcSup ∅ MeasurableSet.empty = ⊥ := by
  apply booleanStoneSigmaValue_eq_of_residualEq cSup hcSup
  have hb : booleanStoneEvent (⊥ : C) = ∅ := (booleanStoneHom (C := C)).map_bot'
  rw [hb]
  exact residualEventEq_refl _

theorem booleanStoneSigmaValue_compl (S : Set (BooleanStonePoint C)) (hS : MeasurableSet S) :
    booleanStoneSigmaValue cSup hcSup Sᶜ hS.compl = (booleanStoneSigmaValue cSup hcSup S hS)ᶜ := by
  apply booleanStoneSigmaValue_eq_of_residualEq cSup hcSup
  rw [booleanStoneEvent_compl]
  exact (booleanStoneSigmaValue_residualEq cSup hcSup S hS).compl

theorem booleanStoneSigmaValue_iUnion (S : ℕ → Set (BooleanStonePoint C))
    (hS : ∀ i, MeasurableSet (S i)) :
    booleanStoneSigmaValue cSup hcSup (⋃ i, S i) (MeasurableSet.iUnion hS) =
      cSup (fun i => booleanStoneSigmaValue cSup hcSup (S i) (hS i)) := by
  apply booleanStoneSigmaValue_eq_of_residualEq cSup hcSup
  exact (ResidualEventEq.iUnion (fun i => booleanStoneSigmaValue_residualEq cSup hcSup (S i) (hS i))).trans
    (booleanStone_iUnion_residualEq_of_isLUB _ _ (hcSup _))

theorem booleanStoneSigmaValue_inter (S T : Set (BooleanStonePoint C))
    (hS : MeasurableSet S) (hT : MeasurableSet T) :
    booleanStoneSigmaValue cSup hcSup (S ∩ T) (hS.inter hT) =
      booleanStoneSigmaValue cSup hcSup S hS ⊓ booleanStoneSigmaValue cSup hcSup T hT := by
  apply booleanStoneSigmaValue_eq_of_residualEq cSup hcSup
  have he : booleanStoneEvent (booleanStoneSigmaValue cSup hcSup S hS ⊓ booleanStoneSigmaValue cSup hcSup T hT) =
      booleanStoneEvent (booleanStoneSigmaValue cSup hcSup S hS) ∩
        booleanStoneEvent (booleanStoneSigmaValue cSup hcSup T hT) :=
    map_inf (booleanStoneHom (C := C)) _ _
  rw [he]
  exact (booleanStoneSigmaValue_residualEq cSup hcSup S hS).inter
    (booleanStoneSigmaValue_residualEq cSup hcSup T hT)

/-- Equality in the original Boolean algebra is EXACTLY equality of
generated events outside a meagre set. -/
theorem booleanStoneSigmaValue_eq_iff (S T : Set (BooleanStonePoint C))
    (hS : MeasurableSet S) (hT : MeasurableSet T) :
    booleanStoneSigmaValue cSup hcSup S hS = booleanStoneSigmaValue cSup hcSup T hT ↔
      ResidualEventEq S T := by
  constructor
  · intro h
    have hs := booleanStoneSigmaValue_residualEq cSup hcSup S hS
    rw [h] at hs
    exact hs.trans (booleanStoneSigmaValue_residualEq cSup hcSup T hT).symm
  · intro h
    exact booleanStoneSigmaValue_eq_of_residualEq cSup hcSup S hS _
      (h.trans (booleanStoneSigmaValue_residualEq cSup hcSup T hT))

/-- The kernel of the constructed sigma quotient is PRECISELY the
meagre generated measurable events, before any measure is transported. -/
theorem booleanStoneSigmaValue_eq_bot_iff (S : Set (BooleanStonePoint C)) (hS : MeasurableSet S) :
    booleanStoneSigmaValue cSup hcSup S hS = ⊥ ↔ IsMeagre S := by
  rw [← booleanStoneSigmaValue_empty cSup hcSup, booleanStoneSigmaValue_eq_iff]
  have he : S ∆ (∅ : Set (BooleanStonePoint C)) = S := by
    ext x
    simp only [mem_symmDiff, mem_empty_iff_false]
    tauto
  simpa only [he] using residualEventEq_iff_isMeagre_symmDiff S ∅

/-- An ACTUAL ONTO sigma-Boolean evaluation on sigma(original clopens).
The map and its sigma laws are constructed, not supplied as adequacy data. -/
def booleanStoneSigmaEvaluation : SigmaBooleanEvaluation (BooleanStonePoint C) C cSup where
  value := booleanStoneSigmaValue cSup hcSup
  map_empty := booleanStoneSigmaValue_empty cSup hcSup
  map_compl := booleanStoneSigmaValue_compl cSup hcSup
  map_iUnion := booleanStoneSigmaValue_iUnion cSup hcSup

end
end ConditionalKernelsNondividing
