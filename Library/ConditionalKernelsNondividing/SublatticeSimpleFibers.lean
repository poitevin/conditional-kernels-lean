import ConditionalKernelsNondividing.SublatticeAnchorEvents
import ConditionalKernelsNondividing.SimpleFiberPartitions

/-! Signed simple ratio approximations have all their anchor fiber pieces
inside the original closed sublattice. Measurability is transported from
the anchor-component sigma-algebra, independently of exponent cuts. -/

namespace ConditionalKernelsNondividing

open GurarijBanachLattice MeasureTheory Nakano.Analysis Set
open scoped BigOperators

noncomputable section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}

/-- The canonical signed simple approximation is measurable over every
smaller sigma-algebra over which its input is measurable. -/
theorem measurable_signedSimpleApprox_of_le {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) (f : Ω → ℝ) (hf : Measurable[m] f) (n : ℕ) :
    Measurable[m] (@signedSimpleApprox Ω mΩ f n : Ω → ℝ) := by
  have hid : @Measurable Ω Ω mΩ m id := fun s hs => hm s hs
  have hpos (g : Ω → ℝ) (hg : Measurable[m] g) (ω : Ω) :
      @positiveSimpleApprox Ω mΩ g n ω = @positiveSimpleApprox Ω m g n ω := by
    exact congrArg ENNReal.toReal
      (congrFun (@SimpleFunc.eapprox_comp Ω Ω mΩ m
        (fun ω => ENNReal.ofReal (g ω)) id n hg.ennreal_ofReal hid) ω)
  have heq : (@signedSimpleApprox Ω mΩ f n : Ω → ℝ) =
      (@signedSimpleApprox Ω m f n : Ω → ℝ) := by
    funext ω
    change @positiveSimpleApprox Ω mΩ f n ω - @positiveSimpleApprox Ω mΩ (-f) n ω = _
    rw [hpos f hf ω, hpos (-f) hf.neg ω]
    rfl
  rw [heq]
  exact (@signedSimpleApprox Ω m f n).measurable

local instance simpleFibersNakanoRealBanachLattice : RealBanachLattice (p.Space μ) where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

variable (S : ClosedBanachSublattice (p.Space μ))

/-- Every fiber of a simple function measurable over the anchor events
cuts out a member of the original closed sublattice. -/
theorem simpleFiberPart_mem_closedBanachSublattice
    {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]
    {a : p.Space μ} (ha : 0 ≤ a) (haS : a ∈ S) (s : SimpleFunc Ω β)
    (hs : Measurable[sublatticeAnchorEvents S a ha haS] (s : Ω → β))
    (i : ↥s.range) : simpleFiberPart a s i ∈ S := by
  obtain ⟨_, hmem⟩ := hs (measurableSet_singleton i.1)
  exact hmem

theorem simpleFiberPartFin_mem_closedBanachSublattice
    {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]
    {a : p.Space μ} (ha : 0 ≤ a) (haS : a ∈ S) (s : SimpleFunc Ω β)
    (hs : Measurable[sublatticeAnchorEvents S a ha haS] (s : Ω → β))
    (i : Fin (Fintype.card ↥s.range)) : simpleFiberPartFin a s i ∈ S :=
  simpleFiberPart_mem_closedBanachSublattice S ha haS s hs _

/-- In particular every canonical signed simple ratio fiber stays in the
closed sublattice; the numerator may overlap the anchor and have either sign. -/
theorem signedRatioApprox_fiber_mem_closedBanachSublattice
    {a b : p.Space μ} (ha : 0 ≤ a) (haS : a ∈ S) (hbS : b ∈ S) (n : ℕ)
    (i : Fin (Fintype.card ↥(signedSimpleApprox (fun ω => b.1 ω / a.1 ω) n).range)) :
    simpleFiberPartFin a (signedSimpleApprox (fun ω => b.1 ω / a.1 ω) n) i ∈ S := by
  apply simpleFiberPartFin_mem_closedBanachSublattice S ha haS
  exact measurable_signedSimpleApprox_of_le (sublatticeAnchorEvents_le_ambient S a ha haS)
    _ (measurable_ratio_sublatticeAnchorEvents S ha haS hbS) n

end
end ConditionalKernelsNondividing
