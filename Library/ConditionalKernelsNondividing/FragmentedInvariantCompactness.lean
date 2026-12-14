import ConditionalKernelsNondividing.CompactIndiscernibleBlocks
import Mathlib.Dynamics.Minimal
import Mathlib.Order.Zorn

/-! Compact invariant subsets and small open patches.

The topology on the source and the metric measured by the output map may
differ. This distinction is needed for local type spaces: logical compactness
alone does not give compactness for the uniform metric on formula sections.
-/

namespace ContinuousLogic

open Set
open scoped Pointwise

noncomputable section

universe u v w

/-- Every nonempty closed invariant subset of a compact action contains a
minimal such subset. Only compactness is needed for intersections of chains. -/
theorem exists_minimal_invariant_closed_subset
    {G : Type u} [Monoid G] {X : Type v} [TopologicalSpace X] [CompactSpace X]
    [MulAction G X] (C : Set X) (hclosed : IsClosed C) (hne : C.Nonempty)
    (hinv : ∀ (g : G) (x : X), x ∈ C → g • x ∈ C) :
    ∃ K : Set X, K ⊆ C ∧ IsClosed K ∧ K.Nonempty ∧
      (∀ (g : G) (x : X), x ∈ K → g • x ∈ K) ∧
      ∀ H : Set X, H ⊆ K → IsClosed H → H.Nonempty →
        (∀ (g : G) (x : X), x ∈ H → g • x ∈ H) → H = K := by
  classical
  let family : Set (Set X) := {K | K ⊆ C ∧ IsClosed K ∧ K.Nonempty ∧
    ∀ (g : G) (x : X), x ∈ K → g • x ∈ K}
  have hchain : ∀ chain ⊆ family, IsChain (· ⊆ ·) chain → chain.Nonempty →
      ∃ lower ∈ family, ∀ K ∈ chain, lower ⊆ K := by
    intro chain hfamily hlinear hnonempty
    obtain ⟨K₀, hK₀⟩ := hnonempty
    letI : Nonempty chain := ⟨⟨K₀, hK₀⟩⟩
    have hdir : DirectedOn (· ⊇ ·) chain := by
      intro A hA B hB
      rcases hlinear.total hA hB with hAB | hBA
      · exact ⟨A, hA, Set.Subset.rfl, hAB⟩
      · exact ⟨B, hB, hBA, Set.Subset.rfl⟩
    have hintersection : (⋂₀ chain).Nonempty :=
      IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed hdir
        (fun K hK => (hfamily hK).2.2.1)
        (fun K hK => (hfamily hK).2.1.isCompact)
        (fun K hK => (hfamily hK).2.1)
    refine ⟨⋂₀ chain, ⟨(sInter_subset_of_mem hK₀).trans (hfamily hK₀).1,
      isClosed_sInter (fun K hK => (hfamily hK).2.1), hintersection, ?_⟩,
      fun K hK => sInter_subset_of_mem hK⟩
    intro g x hx
    exact mem_sInter.mpr fun K hK => (hfamily hK).2.2.2 g x (mem_sInter.mp hx K hK)
  obtain ⟨K, hKC, hK⟩ := zorn_superset_nonempty family hchain C
    ⟨Set.Subset.rfl, hclosed, hne, hinv⟩
  refine ⟨K, hKC, hK.prop.2.1, hK.prop.2.2.1, hK.prop.2.2.2, ?_⟩
  intro H hHK hHclosed hHne hHinv
  exact hK.eq_of_le ⟨hHK.trans hKC, hHclosed, hHne, hHinv⟩ hHK

/-- In a compact minimal group action, arbitrarily small nonempty open
patches for an invariant output distance force the entire output family to
be totally bounded. Continuity of the output map is not required. -/
theorem totallyBounded_range_of_minimal_action_small_open
    {G : Type u} [Group G] {X : Type v} [TopologicalSpace X] [CompactSpace X]
    [MulAction G X] [ContinuousConstSMul G X] [MulAction.IsMinimal G X]
    {Y : Type w} [PseudoMetricSpace Y] (f : X → Y)
    (hdist : ∀ (g : G) (x y : X), dist (f (g • x)) (f (g • y)) = dist (f x) (f y))
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ U : Set X,
      IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, ∀ y ∈ U, dist (f x) (f y) < ε) :
    TotallyBounded (range f) := by
  classical
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨U, hUopen, ⟨center, hcenter⟩, hUdiam⟩ := hsmall ε hε
  obtain ⟨translates, hcover⟩ := (isCompact_univ : IsCompact (univ : Set X)).exists_finite_cover_smul
    G hUopen ⟨center, hcenter⟩
  refine ⟨(fun g => f (g • center)) '' (translates : Set G),
    translates.finite_toSet.image _, ?_⟩
  rintro _ ⟨x, rfl⟩
  obtain ⟨g, hg, hx⟩ := mem_iUnion₂.mp (hcover (mem_univ x))
  obtain ⟨y, hy, rfl⟩ := hx
  apply mem_iUnion₂.mpr
  refine ⟨f (g • center), ⟨g, hg, rfl⟩, ?_⟩
  change dist (f (g • y)) (f (g • center)) < ε
  rw [hdist]
  exact hUdiam y hy center hcenter

/-- Any prescribed minimal closed invariant set has precompact output
whenever its relative open patches can have arbitrarily small output diameter.
The minimal set is chosen independently of the output map. -/
theorem totallyBounded_image_of_minimal_invariant_closed_small_open
    {G : Type u} [Group G] {X : Type v} [TopologicalSpace X] [CompactSpace X]
    [MulAction G X] [ContinuousConstSMul G X]
    {Y : Type w} [PseudoMetricSpace Y] (f : X → Y)
    (hdist : ∀ (g : G) (x y : X), dist (f (g • x)) (f (g • y)) = dist (f x) (f y))
    (K : Set X) (hKclosed : IsClosed K)
    (hKinv : ∀ (g : G) (x : X), x ∈ K → g • x ∈ K)
    (hminimal : ∀ H : Set X, H ⊆ K → IsClosed H → H.Nonempty →
      (∀ (g : G) (x : X), x ∈ H → g • x ∈ H) → H = K)
    (hsmall : ∀ ε : ℝ, 0 < ε →
      ∃ U : Set X, IsOpen U ∧ (K ∩ U).Nonempty ∧
        ∀ x ∈ K ∩ U, ∀ y ∈ K ∩ U, dist (f x) (f y) < ε) :
    TotallyBounded (f '' K) := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hKclosed.isCompact
  letI : MulAction G K := {
    smul := fun g x => ⟨g • x.val, hKinv g x.val x.property⟩
    one_smul := by intro x; apply Subtype.ext; exact one_smul G x.val
    mul_smul := by intro g h x; apply Subtype.ext; exact mul_smul g h x.val }
  letI : ContinuousConstSMul G K :=
    ⟨fun g => ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩
  letI : MulAction.IsMinimal G K := by
    apply (isMinimal_iff_isClosed_smul_invariant G).mpr
    intro H hHclosed hHinv
    by_cases hHne : H.Nonempty
    · right
      have hwhole : Subtype.val '' H = K := by
        apply hminimal (Subtype.val '' H)
        · rintro _ ⟨x, _, rfl⟩
          exact x.property
        · exact hKclosed.isClosedMap_subtype_val H hHclosed
        · exact hHne.image _
        · rintro g _ ⟨x, hx, rfl⟩
          exact ⟨g • x, hHinv g ⟨x, hx, rfl⟩, rfl⟩
      apply eq_univ_of_forall
      intro x
      have hx : x.val ∈ Subtype.val '' H := by rw [hwhole]; exact x.property
      obtain ⟨y, hy, heq⟩ := hx
      exact (Subtype.ext heq) ▸ hy
    · exact Or.inl (not_nonempty_iff_eq_empty.mp hHne)
  have htotal := totallyBounded_range_of_minimal_action_small_open (G := G) (fun x : K => f x.val)
    (fun g x y => hdist g x.val y.val) (by
      intro ε hε
      obtain ⟨U, hUopen, ⟨x, hxK, hxU⟩, hUdiam⟩ := hsmall ε hε
      refine ⟨Subtype.val ⁻¹' U, hUopen.preimage continuous_subtype_val, ⟨⟨x, hxK⟩, hxU⟩, ?_⟩
      intro x hx y hy
      exact hUdiam x.val ⟨x.property, hx⟩ y.val ⟨y.property, hy⟩)
  have hrange : range (fun x : K => f x.val) = f '' K := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  rw [hrange] at htotal
  exact htotal

/-- Fragmentability for an invariant output distance yields a nonempty
closed invariant subset with precompact output. This uses minimal invariant
subsets and does not require constructing transfinite derivative ranks. -/
theorem exists_invariant_closed_totallyBounded_image_of_fragmented
    {G : Type u} [Group G] {X : Type v} [TopologicalSpace X] [CompactSpace X]
    [MulAction G X] [ContinuousConstSMul G X]
    {Y : Type w} [PseudoMetricSpace Y] (f : X → Y)
    (hdist : ∀ (g : G) (x y : X), dist (f (g • x)) (f (g • y)) = dist (f x) (f y))
    (hfragment : ∀ K : Set X, IsClosed K → K.Nonempty → ∀ ε : ℝ, 0 < ε →
      ∃ U : Set X, IsOpen U ∧ (K ∩ U).Nonempty ∧
        ∀ x ∈ K ∩ U, ∀ y ∈ K ∩ U, dist (f x) (f y) < ε)
    (C : Set X) (hCclosed : IsClosed C) (hCne : C.Nonempty)
    (hCinv : ∀ (g : G) (x : X), x ∈ C → g • x ∈ C) :
    ∃ K : Set X, K ⊆ C ∧ IsClosed K ∧ K.Nonempty ∧
      (∀ (g : G) (x : X), x ∈ K → g • x ∈ K) ∧ TotallyBounded (f '' K) := by
  obtain ⟨K, hKC, hKclosed, hKne, hKinv, hminimal⟩ :=
    exists_minimal_invariant_closed_subset C hCclosed hCne hCinv
  exact ⟨K, hKC, hKclosed, hKne, hKinv,
    totallyBounded_image_of_minimal_invariant_closed_small_open f hdist
      K hKclosed hKinv hminimal (hfragment K hKclosed hKne)⟩

end

end ContinuousLogic
