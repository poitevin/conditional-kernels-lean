import ConditionalKernelsNondividing.BooleanScalarLift
import Mathlib.Order.Bounds.OrderIso

/-! Composition and automorphisms of the CONSTRUCTED scalar lifts.
All measures and scalar cardinalities remain arbitrary. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Set

noncomputable section

variable {Ω Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace Z]
  {μ : Measure Ω} {ν : Measure Y} {ρ : Measure Z}

namespace SigmaEventMorphism

/-- Compose actual sigma maps on quotient event classes. -/
def comp (k : SigmaEventMorphism ν ρ) (j : SigmaEventMorphism μ ν) :
    SigmaEventMorphism μ ρ where
  toFun := k ∘ j
  map_empty := (congrArg k j.map_empty).trans k.map_empty
  map_compl s hs t ht h := by
    let u := MeasureAlgebra.representative ν (j (MeasureAlgebra.ofSet μ s hs))
    have hu : j (MeasureAlgebra.ofSet μ s hs) = MeasureAlgebra.ofSet ν u.1 u.2 :=
      (MeasureAlgebra.ofSet_representative ν _).symm
    exact (congrArg k (j.map_compl s hs u.1 u.2 hu)).trans
      (k.map_compl u.1 u.2 t ht ((congrArg k hu).symm.trans h))
  map_iUnion s hs t ht h := by
    let u (i : ℕ) := MeasureAlgebra.representative ν
      (j (MeasureAlgebra.ofSet μ (s i) (hs i)))
    have hu (i : ℕ) : j (MeasureAlgebra.ofSet μ (s i) (hs i)) =
        MeasureAlgebra.ofSet ν (u i).1 (u i).2 :=
      (MeasureAlgebra.ofSet_representative ν _).symm
    exact (congrArg k (j.map_iUnion s hs (fun i => (u i).1) (fun i => (u i).2) hu)).trans
      (k.map_iUnion (fun i => (u i).1) (fun i => (u i).2) t ht
        (fun i => (congrArg k (hu i)).symm.trans (h i)))

/-- The scalar construction respects composition EXACTLY. -/
theorem scalarLift_comp (k : SigmaEventMorphism ν ρ) (j : SigmaEventMorphism μ ν)
    (F : Ω →ₘ[μ] ℝ) : (k.comp j).scalarLift F = k.scalarLift (j.scalarLift F) := by
  have hmap : (k.comp j).TransportsRatUpperCuts (k.scalarLift ∘ j.scalarLift) := by
    intro G r
    exact (congrArg k (j.scalarLift_transportsRatUpperCuts G r)).trans
      (k.scalarLift_transportsRatUpperCuts (j.scalarLift G) r)
  exact (congrFun ((k.comp j).scalarLift_unique _ hmap) F).symm

/-- A Boolean identity induces the actual scalar identity. -/
theorem scalarLift_eq_self (j : SigmaEventMorphism μ μ) (hj : ∀ e, j e = e)
    (F : Ω →ₘ[μ] ℝ) : j.scalarLift F = F := by
  apply scalar_eq_of_rat_upper_events_eq
  intro r
  exact (j.scalarLift_transportsRatUpperCuts F r).symm.trans (hj _)

/-- A left inverse Boolean map gives a left inverse of the constructed
scalar maps, rather than an independently supplied scalar inverse. -/
theorem scalarLift_leftInverse (j : SigmaEventMorphism μ ν) (k : SigmaEventMorphism ν μ)
    (hleft : Function.LeftInverse k j) :
    Function.LeftInverse k.scalarLift j.scalarLift := by
  intro F
  apply scalar_eq_of_rat_upper_events_eq
  intro r
  exact (k.scalarLift_transportsRatUpperCuts (j.scalarLift F) r).symm.trans
    ((congrArg k (j.scalarLift_transportsRatUpperCuts F r).symm).trans (hleft _))

theorem scalarLift_monotone (j : SigmaEventMorphism μ ν) : Monotone j.scalarLift := by
  intro F G hFG
  have hsup : F ⊔ G = G := sup_eq_right.mpr hFG
  have hmap := j.scalarMap_comp₂ j.scalarLift j.scalarLift_transportsRatUpperCuts
    (· ⊔ ·) continuous_sup F G
  exact sup_eq_right.mp (hmap.symm.trans (congrArg j.scalarLift hsup))

/-- An actual Boolean isomorphism induces an actual scalar OrderIso.
The maps on BOTH sides are constructed from the original Boolean maps. -/
def scalarOrderIso (j : SigmaEventMorphism μ ν) (k : SigmaEventMorphism ν μ)
    (hleft : Function.LeftInverse k j) (hright : Function.RightInverse k j) :
    (Ω →ₘ[μ] ℝ) ≃o (Y →ₘ[ν] ℝ) where
  toEquiv :=
    { toFun := j.scalarLift
      invFun := k.scalarLift
      left_inv := j.scalarLift_leftInverse k hleft
      right_inv := k.scalarLift_leftInverse j hright }
  map_rel_iff' {F G} := by
    change j.scalarLift F ≤ j.scalarLift G ↔ F ≤ G
    constructor
    · intro h
      have hback := k.scalarLift_monotone h
      rwa [j.scalarLift_leftInverse k hleft F, j.scalarLift_leftInverse k hleft G] at hback
    · intro h
      exact j.scalarLift_monotone h

/-- Order continuity: EVERY existing supremum of ANY scalar family is
preserved. No completeness of the ambient scalar lattice is assumed. -/
theorem scalarOrderIso_preserves_isLUB
    (j : SigmaEventMorphism μ ν) (k : SigmaEventMorphism ν μ)
    (hleft : Function.LeftInverse k j) (hright : Function.RightInverse k j)
    {D : Set (Ω →ₘ[μ] ℝ)} {F : Ω →ₘ[μ] ℝ} (hD : IsLUB D F) :
    IsLUB (j.scalarLift '' D) (j.scalarLift F) :=
  (j.scalarOrderIso k hleft hright).isLUB_image'.mpr hD

/-- Every existing infimum is preserved as well, without a family-size
or ambient scalar-completeness assumption. -/
theorem scalarOrderIso_preserves_isGLB
    (j : SigmaEventMorphism μ ν) (k : SigmaEventMorphism ν μ)
    (hleft : Function.LeftInverse k j) (hright : Function.RightInverse k j)
    {D : Set (Ω →ₘ[μ] ℝ)} {F : Ω →ₘ[μ] ℝ} (hD : IsGLB D F) :
    IsGLB (j.scalarLift '' D) (j.scalarLift F) :=
  (j.scalarOrderIso k hleft hright).isGLB_image'.mpr hD

end SigmaEventMorphism

end
end ConditionalKernelsNondividing
