import ConditionalKernelsNondividing.CountableQuotientHomogeneity
import ConditionalKernelsNondividing.IndexedQuotientTypes
import ContinuousLogic.Types.CompactTypeRealizations

/-! Real definable and algebraic closure are preserved by countable quotient expansion. -/

namespace ContinuousLogic.CountableDefinableMetricQuotientFamily

noncomputable section

universe u v w a x

variable {L : Signature.{u, v, w}} {ι : Type a} {U : Structure.{u, v, w, x} L}
    (F : Schema L ι) (δ : Distances F U.toPrestructure) (h : Approximates F δ)
    (hδ : IsPseudometric F δ)

local notation "V" => expandStructure F U δ h
local notation "Areal(" A ")" => realBase F δ h A

/-- A real base acquires no additional names when considered in the expansion,
apart from the necessary universe lift. Imaginary fibers remain empty. -/
def realBaseNamesEquiv (A : ∀ s, Set (U.Carrier s)) :
    (Σ s, LiftedSubsetNames V Areal(A) s) ≃ ULift.{a} (Σ s, LiftedSubsetNames U A s) where
  toFun p := match p with
    | ⟨.inl r, p⟩ => ULift.up ⟨r, ULift.up ⟨p.down.1, p.down.2⟩⟩
    | ⟨.inr _, p⟩ => False.elim p.down.2
  invFun p := ⟨.inl p.down.1, ULift.up ⟨p.down.2.down.1, p.down.2.down.2⟩⟩
  left_inv := by
    rintro ⟨s, p⟩
    cases s with
    | inl r => rfl
    | inr i => exact False.elim p.down.2
  right_inv := by
    rintro ⟨⟨r, p⟩⟩
    rfl

theorem mk_realBaseNames (A : ∀ s, Set (U.Carrier s)) :
    Cardinal.mk (Σ s, LiftedSubsetNames V Areal(A) s) =
      Cardinal.lift.{a} (Cardinal.mk (Σ s, LiftedSubsetNames U A s)) := by
  simpa only [Cardinal.mk_uLift] using Cardinal.mk_congr (realBaseNamesEquiv F δ h A)

theorem mapAutomorphism_fixes_realBase
    (σ : Isomorphism U.toPrestructure U.toPrestructure)
    {A : ∀ s, Set (U.Carrier s)} (hσ : σ.Fixes A) :
    (mapAutomorphism F δ h hδ σ).Fixes Areal(A) := by
  intro s p hp
  cases s with
  | inl r => exact ((mapAutomorphism_isCodeLift F δ h hδ σ).1 r p).trans (hσ r p hp)
  | inr i => exact False.elim hp

include hδ in
/-- Real points have exactly the same automorphism orbit over the real base on
either side of the expansion, including all automorphisms of the imaginary model. -/
theorem automorphismOrbit_realBase
    (A : ∀ s, Set (U.Carrier s)) (s : L.SortType) (point : U.Carrier s) :
    automorphismOrbit V Areal(A) (.inl s) point = automorphismOrbit U A s point := by
  ext image
  constructor
  · rintro ⟨τ, hτ, hmove⟩
    exact ⟨restrictAutomorphism F δ h τ, restrictAutomorphism_fixes F δ h τ hτ, hmove⟩
  · rintro ⟨σ, hσ, hmove⟩
    exact ⟨mapAutomorphism F δ h hδ σ, mapAutomorphism_fixes_realBase F δ h hδ σ hσ,
      ((mapAutomorphism_isCodeLift F δ h hδ σ).1 s point).trans hmove⟩

include hδ in
theorem automorphismFixedPoints_realBase
    (A : ∀ s, Set (U.Carrier s)) (s : L.SortType) :
    automorphismFixedPoints V Areal(A) (.inl s) = automorphismFixedPoints U A s := by
  ext point
  constructor
  · intro hfix σ hσ
    have hpoint := hfix (mapAutomorphism F δ h hδ σ) (mapAutomorphism_fixes_realBase F δ h hδ σ hσ)
    exact ((mapAutomorphism_isCodeLift F δ h hδ σ).1 s point).symm.trans hpoint
  · intro hfix τ hτ
    exact hfix (restrictAutomorphism F δ h τ) (restrictAutomorphism_fixes F δ h τ hτ)

variable {κ : Cardinal.{max u v w x}} (hsat : IsSaturated U.toPrestructure κ)
    (hhom : IsStronglyHomogeneous U κ) (hκ : Cardinal.aleph0 < κ)
    (A : ∀ s, Set (U.Carrier s))
    (hA : Cardinal.mk (Σ s, LiftedSubsetNames U A s) < κ)

include hA in
private theorem realBaseNames_small :
    Cardinal.mk (Σ s, LiftedSubsetNames V Areal(A) s) < Cardinal.lift.{a} κ := by
  rw [mk_realBaseNames]
  exact Cardinal.lift_lt.2 hA

include hδ hsat hhom hκ hA in
/-- Completed countable quotient expansion preserves the real definable closure
of a small real base. All expanded model properties are derived from the source. -/
theorem definableClosure_realBase (s : L.SortType) :
    definableClosure V Areal(A) (.inl s) = definableClosure U A s := by
  have hκI : Cardinal.aleph0 < Cardinal.lift.{a} κ := by
    simpa only [Cardinal.lift_aleph0] using (Cardinal.lift_lt.2 hκ :
      Cardinal.lift.{a} (Cardinal.aleph0 : Cardinal.{max u v w x}) < Cardinal.lift.{a} κ)
  rw [definableClosure_eq_automorphismFixedPoints
      (isSaturated_expand F hsat hκ δ h hδ)
      (isStronglyHomogeneous_expand F hsat hhom hκ δ h hδ)
      hκI.le Areal(A) (.inl s) (realBaseNames_small F δ h A hA),
    definableClosure_eq_automorphismFixedPoints hsat hhom hκ.le A s hA]
  exact automorphismFixedPoints_realBase F δ h hδ A s

include hδ hsat hhom hκ hA in
/-- Completed countable quotient expansion preserves the real algebraic closure
of a small real base, by the compact-orbit characterization of algebraicity. -/
theorem algebraicClosure_realBase (s : L.SortType) :
    algebraicClosure V Areal(A) (.inl s) = algebraicClosure U A s := by
  have hone : Cardinal.aleph 1 ≤ κ := Cardinal.aleph0_lt_iff_aleph_one_le.mp hκ
  have honeI : Cardinal.aleph 1 ≤ Cardinal.lift.{a} κ := Cardinal.aleph_one_le_lift.mpr hone
  ext point
  have hleft := mem_algebraicClosure_iff_isCompact_automorphismOrbit
      (isSaturated_expand F hsat hκ δ h hδ)
      (isStronglyHomogeneous_expand F hsat hhom hκ δ h hδ)
      honeI Areal(A) (sort := .inl s) (point := point) (realBaseNames_small F δ h A hA)
  have hright := mem_algebraicClosure_iff_isCompact_automorphismOrbit
    hsat hhom hone A (sort := s) (point := point) hA
  rw [automorphismOrbit_realBase F δ h hδ A s point] at hleft
  exact hleft.trans hright.symm

end

end ContinuousLogic.CountableDefinableMetricQuotientFamily
