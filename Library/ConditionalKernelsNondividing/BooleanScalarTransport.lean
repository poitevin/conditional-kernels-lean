import ConditionalKernelsNondividing.AnchoredScalarCalculus
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! Boolean transport of finite Borel calculus in represented measure
algebras. No finiteness, standard-Borel source or injectivity is assumed.
The scalar map is characterized only on unary rational upper cuts. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Set

noncomputable section

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  {μ : Measure Ω} {ν : Measure Y}

/-- Finite Borel evaluation agrees with EVERY choice of measurable
representatives, rather than only the representatives selected by AEEqFun. -/
theorem scalarBorelApply_mk {n : ℕ} (F : Fin n → Ω → ℝ)
    (hF : ∀ i, Measurable (F i)) (H : (Fin n → ℝ) → ℝ) (hH : Measurable H) :
    scalarBorelApply (scalarMeasure := μ)
      (fun i => AEEqFun.mk (F i) (hF i).aestronglyMeasurable) H hH =
      AEEqFun.mk (fun ω => H (fun i => F i ω))
        (hH.comp (measurable_pi_iff.mpr hF)).aestronglyMeasurable := by
  apply AEEqFun.ext
  have hleft : (scalarBorelApply (scalarMeasure := μ)
      (fun i => AEEqFun.mk (F i) (hF i).aestronglyMeasurable) H hH : Ω → ℝ)
      =ᵐ[μ] fun ω => H (fun i => (AEEqFun.mk (F i)
        (hF i).aestronglyMeasurable : Ω →ₘ[μ] ℝ) ω) :=
    AEEqFun.coeFn_mk _ _
  have hright : ((AEEqFun.mk (fun ω => H (fun i => F i ω))
      (hH.comp (measurable_pi_iff.mpr hF)).aestronglyMeasurable : Ω →ₘ[μ] ℝ) : Ω → ℝ)
      =ᵐ[μ] fun ω => H (fun i => F i ω) :=
    AEEqFun.coeFn_mk _ _
  filter_upwards [hleft, hright,
    ae_all_iff.mpr (fun i => AEEqFun.coeFn_mk (F i) (hF i).aestronglyMeasurable)]
    with ω hleft hright htuple
  rw [hleft, hright]
  exact congrArg H (funext htuple)

/-- Finite Borel calculus composes on actual scalar classes, without
boundedness, integrability or a finite measure assumption. -/
theorem scalarBorelApply_comp {n m : ℕ} (F : Fin n → Ω →ₘ[μ] ℝ)
    (H : Fin m → (Fin n → ℝ) → ℝ) (hH : ∀ i, Measurable (H i))
    (G : (Fin m → ℝ) → ℝ) (hG : Measurable G) :
    scalarBorelApply (fun i => scalarBorelApply F (H i) (hH i)) G hG =
      scalarBorelApply F (fun z => G (fun i => H i z))
        (hG.comp (measurable_pi_iff.mpr hH)) := by
  apply AEEqFun.ext
  have hleft : (scalarBorelApply (fun i => scalarBorelApply F (H i) (hH i)) G hG : Ω → ℝ)
      =ᵐ[μ] fun ω => G (fun i => scalarBorelApply F (H i) (hH i) ω) :=
    AEEqFun.coeFn_mk _ _
  have hright : (scalarBorelApply F (fun z => G (fun i => H i z))
      (hG.comp (measurable_pi_iff.mpr hH)) : Ω → ℝ)
      =ᵐ[μ] fun ω => G (fun i => H i (fun k => F k ω)) :=
    AEEqFun.coeFn_mk _ _
  filter_upwards [hleft, hright,
    ae_all_iff.mpr (fun i => (AEEqFun.coeFn_mk
      (fun ω => H i (fun k => F k ω))
      ((hH i).comp (measurable_pi_iff.mpr fun k => (F k).measurable)).aestronglyMeasurable))]
    with ω hleft hright htuple
  rw [hleft, hright]
  exact congrArg G (funext htuple)

/-- A sigma-complete Boolean map on actual event classes, expressed on
representatives so that arbitrary measures need no complete-lattice instance.
The relational equations are precisely preservation of complements and
countable unions; representatives are not part of the map's input. -/
structure SigmaEventMorphism (μ : Measure Ω) (ν : Measure Y) where
  toFun : MeasureAlgebra μ → MeasureAlgebra ν
  map_empty : toFun (MeasureAlgebra.ofSet μ ∅ MeasurableSet.empty) =
    MeasureAlgebra.ofSet ν ∅ MeasurableSet.empty
  map_compl : ∀ (s : Set Ω) (hs : MeasurableSet s) (t : Set Y) (ht : MeasurableSet t),
    toFun (MeasureAlgebra.ofSet μ s hs) = MeasureAlgebra.ofSet ν t ht →
      toFun (MeasureAlgebra.ofSet μ sᶜ hs.compl) = MeasureAlgebra.ofSet ν tᶜ ht.compl
  map_iUnion : ∀ (s : ℕ → Set Ω) (hs : ∀ i, MeasurableSet (s i))
      (t : ℕ → Set Y) (ht : ∀ i, MeasurableSet (t i)),
    (∀ i, toFun (MeasureAlgebra.ofSet μ (s i) (hs i)) =
      MeasureAlgebra.ofSet ν (t i) (ht i)) →
    toFun (MeasureAlgebra.ofSet μ (⋃ i, s i) (MeasurableSet.iUnion hs)) =
      MeasureAlgebra.ofSet ν (⋃ i, t i) (MeasurableSet.iUnion ht)

namespace SigmaEventMorphism

instance : CoeFun (SigmaEventMorphism μ ν) (fun _ => MeasureAlgebra μ → MeasureAlgebra ν) :=
  ⟨toFun⟩

/-- Agreement on measurable generators extends to every event in the
generated sigma-algebra, with arbitrary source measure spaces. -/
theorem preimage_eq_of_generators (j : SigmaEventMorphism μ ν)
    {Z : Type*} [mZ : MeasurableSpace Z]
    (F : Ω → Z) (hF : Measurable F) (G : Y → Z) (hG : Measurable G)
    (C : Set (Set Z)) (hgen : mZ = MeasurableSpace.generateFrom C)
    (hC : ∀ s ∈ C, ∀ hs : MeasurableSet s,
      j (MeasureAlgebra.ofSet μ (F ⁻¹' s) (hF hs)) =
        MeasureAlgebra.ofSet ν (G ⁻¹' s) (hG hs))
    {s : Set Z} (hs : MeasurableSet s) :
    j (MeasureAlgebra.ofSet μ (F ⁻¹' s) (hF hs)) =
      MeasureAlgebra.ofSet ν (G ⁻¹' s) (hG hs) := by
  have build : ∀ s, MeasurableSet[MeasurableSpace.generateFrom C] s →
      ∃ hs : MeasurableSet s,
        j (MeasureAlgebra.ofSet μ (F ⁻¹' s) (hF hs)) =
          MeasureAlgebra.ofSet ν (G ⁻¹' s) (hG hs) := by
    intro s hsgen
    induction hsgen with
    | basic t ht =>
      have hmeas : MeasurableSet[MeasurableSpace.generateFrom C] t :=
        MeasurableSpace.measurableSet_generateFrom ht
      have hmeas' : MeasurableSet t := hgen ▸ hmeas
      exact ⟨hmeas', hC t ht hmeas'⟩
    | empty => exact ⟨MeasurableSet.empty, j.map_empty⟩
    | compl t ht ih =>
      obtain ⟨ht', htransport⟩ := ih
      exact ⟨ht'.compl, j.map_compl _ (hF ht') _ (hG ht') htransport⟩
    | iUnion t ht ih =>
      choose ht' htransport using ih
      refine ⟨MeasurableSet.iUnion ht', ?_⟩
      simpa only [preimage_iUnion] using
        j.map_iUnion (fun i => F ⁻¹' t i) (fun i => hF (ht' i))
          (fun i => G ⁻¹' t i) (fun i => hG (ht' i)) htransport
  exact (build s (hgen ▸ hs)).choose_spec

/-- Rational upper-cut transport for a single real scalar implies
transport of EVERY one-variable Borel event. -/
theorem real_preimage_eq_of_rat_upper (j : SigmaEventMorphism μ ν)
    (F : Ω → ℝ) (hF : Measurable F) (G : Y → ℝ) (hG : Measurable G)
    (hcut : ∀ r : ℚ,
      j (MeasureAlgebra.ofSet μ (F ⁻¹' Ioi (r : ℝ)) (hF measurableSet_Ioi)) =
        MeasureAlgebra.ofSet ν (G ⁻¹' Ioi (r : ℝ)) (hG measurableSet_Ioi))
    {s : Set ℝ} (hs : MeasurableSet s) :
    j (MeasureAlgebra.ofSet μ (F ⁻¹' s) (hF hs)) =
      MeasureAlgebra.ofSet ν (G ⁻¹' s) (hG hs) := by
  apply j.preimage_eq_of_generators F hF G hG (⋃ r : ℚ, {Ioi (r : ℝ)})
    Real.borel_eq_generateFrom_Ioi_rat
  · intro t ht hmeas
    obtain ⟨r, hr⟩ := mem_iUnion.mp ht
    have heq : t = Ioi (r : ℝ) := mem_singleton_iff.mp hr
    subst t
    exact hcut r
  · exact hs

/-- A scalar map is induced by the Boolean map when it transports unary
rational upper cuts. No joint-event or Borel-composition conclusion is
built into this input property. -/
def TransportsRatUpperCuts (j : SigmaEventMorphism μ ν)
    (S : (Ω →ₘ[μ] ℝ) → (Y →ₘ[ν] ℝ)) : Prop :=
  ∀ (F : Ω →ₘ[μ] ℝ) (r : ℚ),
    j (MeasureAlgebra.ofSet μ ((F : Ω → ℝ) ⁻¹' Ioi (r : ℝ))
      (F.measurable measurableSet_Ioi)) =
    MeasureAlgebra.ofSet ν ((S F : Y → ℝ) ⁻¹' Ioi (r : ℝ))
      ((S F).measurable measurableSet_Ioi)

/-- The SAME induced scalar map transports every finite joint Borel
event, including the empty tuple. The source measure is arbitrary. -/
theorem scalarTuple_preimage_eq (j : SigmaEventMorphism μ ν)
    (S : (Ω →ₘ[μ] ℝ) → (Y →ₘ[ν] ℝ)) (hS : j.TransportsRatUpperCuts S)
    {n : ℕ} (F : Fin n → Ω →ₘ[μ] ℝ)
    {s : Set (Fin n → ℝ)} (hs : MeasurableSet s) :
    j (MeasureAlgebra.ofSet μ ((fun ω i => F i ω) ⁻¹' s)
      ((measurable_pi_iff.mpr fun i => (F i).measurable) hs)) =
      MeasureAlgebra.ofSet ν ((fun y i => S (F i) y) ⁻¹' s)
        ((measurable_pi_iff.mpr fun i => (S (F i)).measurable) hs) := by
  apply j.preimage_eq_of_generators _ (measurable_pi_iff.mpr fun i => (F i).measurable)
    _ (measurable_pi_iff.mpr fun i => (S (F i)).measurable)
    {B | ∃ (i : Fin n) (A : Set ℝ), MeasurableSet A ∧ Function.eval i ⁻¹' A = B}
    MeasurableSpace.pi_eq_generateFrom_projections
  · intro t ht hmeas
    obtain ⟨i, A, hA, rfl⟩ := ht
    exact j.real_preimage_eq_of_rat_upper (F i) (F i).measurable
      (S (F i)) (S (F i)).measurable (hS (F i)) hA
  · exact hs

end SigmaEventMorphism

/-- Real scalar classes are determined by their countable rational upper
events, on arbitrary measures, without integrability or boundedness. -/
theorem scalar_eq_of_rat_upper_events_eq (F G : Ω →ₘ[μ] ℝ)
    (hcut : ∀ r : ℚ,
      MeasureAlgebra.ofSet μ ((F : Ω → ℝ) ⁻¹' Ioi (r : ℝ))
        (F.measurable measurableSet_Ioi) =
      MeasureAlgebra.ofSet μ ((G : Ω → ℝ) ⁻¹' Ioi (r : ℝ))
        (G.measurable measurableSet_Ioi)) : F = G := by
  apply AEEqFun.ext
  have hcuts : ∀ r : ℚ, ∀ᵐ ω ∂μ, ((r : ℝ) < F ω ↔ (r : ℝ) < G ω) := by
    intro r
    exact ((MeasureAlgebra.ofSet_eq_iff μ _ _).mp (hcut r)).mono
      fun _ h => Iff.of_eq h
  filter_upwards [ae_all_iff.mpr hcuts] with ω hω
  apply le_antisymm
  · by_contra h
    obtain ⟨r, hGr, hrF⟩ := exists_rat_btwn (lt_of_not_ge h)
    exact (not_lt_of_gt hGr) ((hω r).mp hrF)
  · by_contra h
    obtain ⟨r, hFr, hrG⟩ := exists_rat_btwn (lt_of_not_ge h)
    exact (not_lt_of_gt hFr) ((hω r).mpr hrG)

/-- Every finite-variable Borel operation commutes with an induced
scalar map, derived solely from unary rational-cut transport. -/
theorem SigmaEventMorphism.scalarMap_borel
    (j : SigmaEventMorphism μ ν)
    (S : (Ω →ₘ[μ] ℝ) → (Y →ₘ[ν] ℝ)) (hS : j.TransportsRatUpperCuts S)
    {n : ℕ} (F : Fin n → Ω →ₘ[μ] ℝ)
    (H : (Fin n → ℝ) → ℝ) (hH : Measurable H) :
    S (scalarBorelApply F H hH) = scalarBorelApply (fun i => S (F i)) H hH := by
  apply scalar_eq_of_rat_upper_events_eq
  intro r
  have hsource : MeasureAlgebra.ofSet μ
      ((scalarBorelApply F H hH : Ω → ℝ) ⁻¹' Ioi (r : ℝ))
      ((scalarBorelApply F H hH).measurable measurableSet_Ioi) =
      MeasureAlgebra.ofSet μ ((fun ω i => F i ω) ⁻¹' (H ⁻¹' Ioi (r : ℝ)))
        ((measurable_pi_iff.mpr fun i => (F i).measurable) (hH measurableSet_Ioi)) := by
    apply (MeasureAlgebra.ofSet_eq_iff μ _ _).mpr
    exact (AEEqFun.coeFn_mk _ _).mono
      fun _ h => congrArg (fun x : ℝ => x ∈ Ioi (r : ℝ)) h
  have htarget : MeasureAlgebra.ofSet ν
      ((scalarBorelApply (fun i => S (F i)) H hH : Y → ℝ) ⁻¹' Ioi (r : ℝ))
      ((scalarBorelApply (fun i => S (F i)) H hH).measurable measurableSet_Ioi) =
      MeasureAlgebra.ofSet ν ((fun y i => S (F i) y) ⁻¹' (H ⁻¹' Ioi (r : ℝ)))
        ((measurable_pi_iff.mpr fun i => (S (F i)).measurable) (hH measurableSet_Ioi)) := by
    apply (MeasureAlgebra.ofSet_eq_iff ν _ _).mpr
    exact (AEEqFun.coeFn_mk _ _).mono
      fun _ h => congrArg (fun x : ℝ => x ∈ Ioi (r : ℝ)) h
  exact (hS (scalarBorelApply F H hH) r).symm.trans
    ((congrArg j hsource).trans
      ((j.scalarTuple_preimage_eq S hS F (hH measurableSet_Ioi)).trans htarget.symm))

/-- The empty-tuple case forces preservation of every real constant,
including zero and one, even when either measure is zero. -/
theorem SigmaEventMorphism.scalarMap_const
    (j : SigmaEventMorphism μ ν)
    (S : (Ω →ₘ[μ] ℝ) → (Y →ₘ[ν] ℝ)) (hS : j.TransportsRatUpperCuts S) (c : ℝ) :
    S (AEEqFun.const Ω c) = AEEqFun.const Y c := by
  exact j.scalarMap_borel S hS (fun i : Fin 0 => Fin.elim0 i)
    (fun _ => c) measurable_const

private theorem continuous_binaryScalarGate
    (g : ℝ → ℝ → ℝ) (hg : Continuous (Function.uncurry g)) :
    Continuous (fun z : Fin 2 → ℝ => g (z 0) (z 1)) := by
  change Continuous (Function.uncurry g ∘ (fun z : Fin 2 → ℝ => (z 0, z 1)))
  exact hg.comp ((continuous_apply (0 : Fin 2)).prodMk (continuous_apply (1 : Fin 2)))

private theorem scalarBorelApply_pair_eq_comp₂
    (g : ℝ → ℝ → ℝ) (hg : Continuous (Function.uncurry g)) (F G : Ω →ₘ[μ] ℝ) :
    scalarBorelApply ![F, G] (fun z => g (z 0) (z 1))
      (continuous_binaryScalarGate g hg).measurable =
      AEEqFun.comp₂ g hg F G := by
  apply AEEqFun.ext
  exact (AEEqFun.coeFn_mk _ _).trans (AEEqFun.coeFn_comp₂ g hg F G).symm

/-- In particular the induced map preserves every continuous binary
scalar operation, with the actual AEEqFun operation on both sides. -/
theorem SigmaEventMorphism.scalarMap_comp₂
    (j : SigmaEventMorphism μ ν)
    (S : (Ω →ₘ[μ] ℝ) → (Y →ₘ[ν] ℝ)) (hS : j.TransportsRatUpperCuts S)
    (g : ℝ → ℝ → ℝ) (hg : Continuous (Function.uncurry g)) (F G : Ω →ₘ[μ] ℝ) :
    S (AEEqFun.comp₂ g hg F G) = AEEqFun.comp₂ g hg (S F) (S G) := by
  have h := j.scalarMap_borel S hS ![F, G] (fun z => g (z 0) (z 1))
    (continuous_binaryScalarGate g hg).measurable
  have hpair : (fun i => S (![F, G] i)) = ![S F, S G] := by
    funext i
    fin_cases i <;> rfl
  rw [hpair] at h
  exact (congrArg S (scalarBorelApply_pair_eq_comp₂ g hg F G)).symm.trans
    (h.trans (scalarBorelApply_pair_eq_comp₂ g hg (S F) (S G)))

/-- Multiplication is a conclusion of unary cut transport. -/
theorem SigmaEventMorphism.scalarMap_mul
    (j : SigmaEventMorphism μ ν)
    (S : (Ω →ₘ[μ] ℝ) → (Y →ₘ[ν] ℝ)) (hS : j.TransportsRatUpperCuts S)
    (F G : Ω →ₘ[μ] ℝ) : S (F * G) = S F * S G :=
  j.scalarMap_comp₂ S hS (· * ·) continuous_mul F G

/-- Addition is a conclusion of unary cut transport. -/
theorem SigmaEventMorphism.scalarMap_add
    (j : SigmaEventMorphism μ ν)
    (S : (Ω →ₘ[μ] ℝ) → (Y →ₘ[ν] ℝ)) (hS : j.TransportsRatUpperCuts S)
    (F G : Ω →ₘ[μ] ℝ) : S (F + G) = S F + S G :=
  j.scalarMap_comp₂ S hS (· + ·) continuous_add F G

/-- The SAME original scalar map is also a bundled lattice homomorphism. -/
def SigmaEventMorphism.scalarLatticeHom
    (j : SigmaEventMorphism μ ν)
    (S : (Ω →ₘ[μ] ℝ) → (Y →ₘ[ν] ℝ)) (hS : j.TransportsRatUpperCuts S) :
    LatticeHom (Ω →ₘ[μ] ℝ) (Y →ₘ[ν] ℝ) where
  toFun := S
  map_sup' F G := j.scalarMap_comp₂ S hS (· ⊔ ·) continuous_sup F G
  map_inf' F G := j.scalarMap_comp₂ S hS (· ⊓ ·) continuous_inf F G

end
end ConditionalKernelsNondividing
