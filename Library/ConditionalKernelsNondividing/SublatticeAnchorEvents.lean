import ConditionalKernelsNondividing.AnchoredRatioCuts
import GurarijBanachLattice.Foundations.ClosedBanachSublattice

/-! Anchor components in a closed Nakano sublattice form a sigma-algebra.
Strict ratio cuts belong to it by the proved norm convergence of clipped
lattice gates. No quantifier elimination or exponent measurability is used. -/

namespace ConditionalKernelsNondividing

open Filter GurarijBanachLattice MeasureTheory Nakano.Analysis Set
open scoped Topology

noncomputable section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}

local instance anchorEventsNakanoRealBanachLattice : RealBanachLattice (p.Space μ) where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

variable (S : ClosedBanachSublattice (p.Space μ))

/-- Strict ratio cuts of two members remain in a closed sublattice. -/
theorem anchorRatioCut_mem_closedBanachSublattice
    {a b : p.Space μ} (ha : 0 ≤ a) (haS : a ∈ S) (hbS : b ∈ S) (c : ℝ) :
    anchorRatioCut a b c ∈ S := by
  apply S.toClosedSubmodule.isClosed.mem_of_tendsto (tendsto_anchorRatioCut a b c ha)
  apply Eventually.of_forall
  intro n
  have hv : b - c • a ∈ S :=
    S.toClosedSubmodule.sub_mem hbS (S.toClosedSubmodule.smul_mem c haS)
  have hp : (b - c • a) ⊔ 0 ∈ S :=
    ((⟨b - c • a, hv⟩ : S.Space) ⊔ (0 : S.Space)).property
  exact ((⟨a, haS⟩ : S.Space) ⊓
    ⟨(n : ℝ) • ((b - c • a) ⊔ 0), S.toClosedSubmodule.smul_mem _ hp⟩).property

private theorem anchorPart_empty (a : p.Space μ) :
    Exponent.Space.indicatorPart p a ∅ MeasurableSet.empty = 0 := by
  apply Subtype.ext
  apply AEEqFun.ext
  exact (aeIndicator_coeFn ∅ MeasurableSet.empty a.1).trans
    (by simpa only [indicator_empty] using
      (AEEqFun.coeFn_zero (α := Ω) (β := ℝ) (μ := μ)).symm)

/-- Unions of anchor components are lattice suprema for positive anchors. -/
theorem indicatorPart_union_eq_sup (a : p.Space μ) (ha : 0 ≤ a)
    {s t : Set Ω} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    Exponent.Space.indicatorPart p a (s ∪ t) (hs.union ht) =
      Exponent.Space.indicatorPart p a s hs ⊔ Exponent.Space.indicatorPart p a t ht := by
  apply Subtype.ext
  apply AEEqFun.ext
  filter_upwards [ae_nonneg_of_nakano_nonneg ha,
    aeIndicator_coeFn (s ∪ t) (hs.union ht) a.1,
    aeIndicator_coeFn s hs a.1, aeIndicator_coeFn t ht a.1,
    AEEqFun.coeFn_sup (aeIndicator s hs a.1) (aeIndicator t ht a.1)]
    with ω haω hu hsω htω hsup
  change (aeIndicator (s ∪ t) (hs.union ht) a.1) ω =
    (aeIndicator s hs a.1 ⊔ aeIndicator t ht a.1) ω
  rw [hu, hsup, hsω, htω]
  by_cases h₁ : ω ∈ s <;> by_cases h₂ : ω ∈ t <;>
    simp [h₁, h₂, max_eq_left haω, max_eq_right haω]

theorem indicatorPart_union_mem_closedBanachSublattice
    {a : p.Space μ} (ha : 0 ≤ a) {s t : Set Ω}
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hsm : Exponent.Space.indicatorPart p a s hs ∈ S)
    (htm : Exponent.Space.indicatorPart p a t ht ∈ S) :
    Exponent.Space.indicatorPart p a (s ∪ t) (hs.union ht) ∈ S := by
  rw [indicatorPart_union_eq_sup a ha hs ht]
  exact ((⟨_, hsm⟩ : S.Space) ⊔ (⟨_, htm⟩ : S.Space)).property

/-- Every countable union of available anchor components is available. -/
theorem indicatorPart_iUnion_mem_closedBanachSublattice
    {a : p.Space μ} (ha : 0 ≤ a) {s : ℕ → Set Ω}
    (hs : ∀ n, MeasurableSet (s n))
    (hmem : ∀ n, Exponent.Space.indicatorPart p a (s n) (hs n) ∈ S) :
    Exponent.Space.indicatorPart p a (⋃ n, s n) (MeasurableSet.iUnion hs) ∈ S := by
  apply S.toClosedSubmodule.isClosed.mem_of_tendsto (tendsto_indicatorPart_prefixUnion a hs)
  apply Eventually.of_forall
  intro n
  induction n with
  | zero =>
      simpa only [not_lt_zero', iUnion_of_empty, iUnion_empty, anchorPart_empty] using
        S.toClosedSubmodule.zero_mem
  | succ n ih =>
      have heq : (⋃ k < n + 1, s k) = (⋃ k < n, s k) ∪ s n := by
        ext ω
        simp only [mem_iUnion, mem_union]
        constructor
        · rintro ⟨k, hk, hω⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
          · exact Or.inl ⟨k, hk, hω⟩
          · exact Or.inr hω
        · rintro (⟨k, hk, hω⟩ | hω)
          · exact ⟨k, Nat.lt_succ_of_lt hk, hω⟩
          · exact ⟨n, Nat.lt_succ_self n, hω⟩
      simpa only [heq] using indicatorPart_union_mem_closedBanachSublattice S ha
        (MeasurableSet.biUnion (Set.to_countable _) fun k _ => hs k) (hs n) ih (hmem n)

/-- The ambient measurable events whose anchor parts lie in the sublattice. -/
@[implicit_reducible] def sublatticeAnchorEvents
    (a : p.Space μ) (ha : 0 ≤ a) (haS : a ∈ S) : MeasurableSpace Ω where
  MeasurableSet' s := ∃ hs : MeasurableSet s, Exponent.Space.indicatorPart p a s hs ∈ S
  measurableSet_empty := ⟨MeasurableSet.empty, by
    rw [anchorPart_empty]; exact S.toClosedSubmodule.zero_mem⟩
  measurableSet_compl s := by
    rintro ⟨hs, hmem⟩
    refine ⟨hs.compl, ?_⟩
    have heq := Exponent.Space.indicatorPart_add_compl p a s hs
    rw [eq_sub_of_add_eq' heq]
    exact S.toClosedSubmodule.sub_mem haS hmem
  measurableSet_iUnion s hs := by
    choose ht hmem using hs
    exact ⟨MeasurableSet.iUnion ht,
      indicatorPart_iUnion_mem_closedBanachSublattice S ha ht hmem⟩

theorem sublatticeAnchorEvents_le_ambient (a : p.Space μ) (ha : 0 ≤ a) (haS : a ∈ S) :
    sublatticeAnchorEvents S a ha haS ≤ mΩ := fun _ h => h.1

/-- Each sublattice vector has a ratio measurable over its anchor-component
sigma-algebra. There is no exponent coordinate in this assertion. -/
theorem measurable_ratio_sublatticeAnchorEvents
    {a b : p.Space μ} (ha : 0 ≤ a) (haS : a ∈ S) (hbS : b ∈ S) :
    Measurable[sublatticeAnchorEvents S a ha haS] (fun ω => b.1 ω / a.1 ω) := by
  have hcuts (c : ℝ) : MeasurableSet[sublatticeAnchorEvents S a ha haS]
      {ω | c < b.1 ω / a.1 ω} :=
    ⟨measurableSet_lt measurable_const (b.1.measurable.div a.1.measurable),
      anchorRatioCut_mem_closedBanachSublattice S ha haS hbS c⟩
  letI : MeasurableSpace Ω := sublatticeAnchorEvents S a ha haS
  exact measurable_of_Ioi hcuts

end
end ConditionalKernelsNondividing
