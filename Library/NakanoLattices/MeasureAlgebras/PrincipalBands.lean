import Axioms2.PrincipalBandAssembly
import ConditionalKernelsNondividing.NativeOrderCompleteness
import Nakano.Analysis.FiniteDisjointSpan
import Mathlib.Topology.Order.Compact

/-! Assembly from the given finite-measure representations of principal bands. -/

namespace NakanoLattices

open Axioms2 ConditionalKernelsNondividing Filter GurarijBanachLattice MeasureTheory Nakano.Analysis Set
open scoped ENNReal Topology

noncomputable section

universe u v

section LocalBands

variable (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [RealBanachLattice E]

/-- A supplied representation on the actual principal band with its inherited norm and order. -/
structure FinitePrincipalBandRepresentation (θ : E → ℝ) (K : Set ℝ) (a : E) where
  band : ClosedBanachSublattice E
  band_eq : (band : Set E) = principalBand a
  points : Type v
  measurable : MeasurableSpace points
  measure : @Measure points measurable
  finite : IsFiniteMeasure measure
  exponent : @Exponent points measurable
  exponent_mem : ∀ x, exponent x ∈ K
  map : letI := measurable; LatticeLinearIsometry band.Space (exponent.Space measure)
  surjective : Function.Surjective map
  modular_eq : ∀ x, exponent.modular measure (map x).1 = ENNReal.ofReal (θ x.1)

variable {E} (θ : E → ℝ) (K : Set ℝ)

namespace FinitePrincipalBandRepresentation

abbrev At (a : E) := FinitePrincipalBandRepresentation.{u, v} E θ K a

variable {θ K} {a : E} (R : At.{u, v} θ K a)

private abbrev lift (x : E) (hx : x ∈ principalBand a) : R.band.Space :=
  ⟨x, show x ∈ (R.band : Set E) by rwa [R.band_eq]⟩

private theorem realModular_eq (hnonneg : ∀ x, 0 ≤ θ x) (x : R.band.Space) :
    letI := R.measurable
    R.exponent.realModular R.measure (R.map x) = θ x.1 := by
  letI := R.measurable
  change (R.exponent.modular R.measure (R.map x).1).toReal = _
  rw [R.modular_eq, ENNReal.toReal_ofReal (hnonneg _)]

end FinitePrincipalBandRepresentation

open FinitePrincipalBandRepresentation

variable (represent : ∀ a : E, 0 ≤ a → a ≠ 0 → At.{u, v} θ K a)

include represent in
/-- The order-continuity criterion follows by taking a single band containing an order-bounded sequence. -/
theorem disjointSequencesAreNormNull_of_principalBandRepresentations :
    DisjointSequencesAreNormNull E := by
  intro x a hx ha hpair
  by_cases hzero : a = 0
  · have h : ∀ j, x j = 0 := fun j => le_antisymm (hzero ▸ ha j) (hx j)
    simpa only [h, norm_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have ha0 := (hx 0).trans (ha 0)
  let R := represent a ha0 hzero
  letI := R.measurable
  letI := R.band.spaceRealBanachLattice
  let y (j : ℕ) := R.lift (x j) (principalBand_solid
    (by simpa only [abs_of_nonneg (hx j), abs_of_nonneg ha0] using ha j)
    (generator_mem_principalBand a))
  let b := R.lift a (generator_mem_principalBand a)
  have hy0 (j : ℕ) : 0 ≤ R.map (y j) := by
    rw [← R.map.map_zero]
    exact R.map.toLatticeLinearMap.monotone (show 0 ≤ y j from hx j)
  have hyb (j : ℕ) : R.map (y j) ≤ R.map b :=
    R.map.toLatticeLinearMap.monotone (show y j ≤ b from ha j)
  have hd : Pairwise fun i j => R.map (y i) ⊓ R.map (y j) = 0 := by
    intro i j hij
    rw [← R.map.map_inf, show y i ⊓ y j = 0 from Subtype.ext (hpair hij), R.map.map_zero]
  have h := native_disjointSequences_normNull R.exponent R.measure _ (R.map b) hy0 hyb hd
  exact h.congr (fun j => R.map.toLinearIsometry.norm_map (y j))

variable (hzero : θ 0 = 0) (hnonneg : ∀ x, 0 ≤ θ x)

private theorem latticeAbs_ne_zero {x : E} (hx : x ≠ 0) : |x| ≠ 0 := by
  intro habs
  apply hx (norm_eq_zero.mp ?_)
  rw [← norm_abs_eq_norm, habs, norm_zero]

include represent hzero in
private theorem unitBall_of_principalBands (x : E) : ‖x‖ ≤ 1 ↔ θ x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx, hzero]
  let R := represent |x| (abs_nonneg _) (latticeAbs_ne_zero hx)
  letI := R.measurable
  letI := R.band.spaceRealBanachLattice
  let y := R.lift x (by rw [principalBand_abs]; exact generator_mem_principalBand x)
  rw [← show ‖y‖ = ‖x‖ from rfl, ← R.map.toLinearIsometry.norm_map y,
    Exponent.Space.norm_eq_luxemburgGauge, R.exponent.luxemburgGauge_le_one_iff_modular_le_one,
    R.modular_eq, ENNReal.ofReal_le_one]

include represent hzero hnonneg in
private theorem disjointAdd_of_principalBands {x y : E} (hxy : LatticeDisjoint x y) :
    θ (x + y) = θ x + θ y := by
  by_cases hx : x = 0
  · simp [hx, hzero]
  let a := |x| + |y|
  have ha0 : 0 ≤ a := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have ha : a ≠ 0 := ((lt_of_le_of_ne (abs_nonneg x) (latticeAbs_ne_zero hx).symm).trans_le
    (le_add_of_nonneg_right (abs_nonneg y))).ne'
  let R := represent a ha0 ha
  letI := R.measurable
  letI := R.band.spaceRealBanachLattice
  let x' := R.lift x (principalBand_solid
    (by rw [abs_of_nonneg ha0]; exact le_add_of_nonneg_right (abs_nonneg _))
    (generator_mem_principalBand a))
  let y' := R.lift y (principalBand_solid
    (by rw [abs_of_nonneg ha0]; exact le_add_of_nonneg_left (abs_nonneg _))
    (generator_mem_principalBand a))
  have hd : LatticeDisjoint (R.map x') (R.map y') := by
    unfold LatticeDisjoint at hxy ⊢
    rw [← R.map.map_latticeAbs, ← R.map.map_latticeAbs, ← R.map.map_inf,
      show |x'| ⊓ |y'| = 0 from Subtype.ext hxy, R.map.map_zero]
  have h := Nakano.Analysis.modular_add_of_disjoint R.exponent R.measure (R.map x').1 (R.map y').1
    (congrArg Subtype.val hd)
  change R.exponent.modular R.measure (R.map x' + R.map y').1 = _ at h
  rw [← R.map.map_add, R.modular_eq, R.modular_eq, R.modular_eq,
    ← ENNReal.ofReal_add (hnonneg x) (hnonneg y)] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (hnonneg (x + y)) (add_nonneg (hnonneg x) (hnonneg y))).mp h

/-- The existing order-completeness criterion applies without a global model presentation. -/
@[implicit_reducible] def principalBandConditionalComplete : ConditionallyCompleteLattice E :=
  conditionallyCompleteLatticeOfDisjointSequences
    (disjointSequencesAreNormNull_of_principalBandRepresentations θ K represent)

end LocalBands

section Assembly

open FinitePrincipalBandRepresentation

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [ConditionallyCompleteLattice E]
  [RealBanachLattice E] (θ : E → ℝ) (K : Set ℝ)
  (represent : ∀ a : E, 0 ≤ a → a ≠ 0 → At.{u, v} θ K a)
  (hzero : θ 0 = 0) (hnonneg : ∀ x, 0 ≤ θ x) (C : PrincipalBandCover E)

private theorem projection_latticeAbs (i : C.Index) (x : E) :
    C.projection i |x| = |C.projection i x| :=
  (carrierCandidateLatticeLinearMap (C.generator i) (C.nonneg i)).map_latticeAbs x

private theorem projection_mem_band (i : C.Index) (x : E) :
    C.projection i x ∈ principalBand |x| := by
  apply principalBand_solid _ (generator_mem_principalBand |x|)
  rw [abs_abs, ← projection_latticeAbs C i x, ← sub_nonneg]
  exact principalBandProjection_complement_nonneg (C.nonneg i) (abs_nonneg x)

include represent hzero hnonneg in
private theorem principalBand_modular_tsum (x : E) :
    (∑' i, ENNReal.ofReal (θ (C.projection i x))) = ENNReal.ofReal (θ x) := by
  apply C.modular_tsum_of_tendsto θ hzero hnonneg
    (fun hd => disjointAdd_of_principalBands θ K represent hzero hnonneg hd)
  by_cases hx : x = 0
  · simp [hx, hzero]
  let R := represent |x| (abs_nonneg _) (latticeAbs_ne_zero hx)
  letI := R.measurable
  letI := R.band.spaceRealBanachLattice
  let x' := R.lift x (principalBand_abs x ▸ generator_mem_principalBand x)
  let y (s : Finset C.Index) : R.band.Space :=
    ∑ i ∈ s, R.lift (C.projection i x) (projection_mem_band C i x)
  have hy (s : Finset C.Index) : (y s).1 = ∑ i ∈ s, C.projection i x := by
    exact map_sum R.band.toClosedSubmodule.toSubmodule.subtype _ _
  have hsum : Tendsto y atTop (𝓝 x') := by
    apply tendsto_subtype_rng.2
    change Tendsto (fun s => (y s).1) atTop (𝓝 x)
    simpa only [hy] using C.tendsto_sum
      (disjointSequencesAreNormNull_of_principalBandRepresentations θ K represent) x
  have hcont := (native_continuous_realModular R.exponent R.measure).comp
    R.map.toLinearIsometry.continuous
  have h := hcont.continuousAt.tendsto.comp hsum
  rw [show (R.exponent.realModular R.measure ∘ R.map.toLinearIsometry) x' = θ x from
    R.realModular_eq hnonneg x'] at h
  refine h.congr' (Eventually.of_forall fun s => ?_)
  change R.exponent.realModular R.measure (R.map (y s)) = θ (∑ i ∈ s, C.projection i x)
  rw [R.realModular_eq hnonneg, hy]

local notation "R" => (fun i => represent (C.generator i) (C.nonneg i) (C.ne_zero i))
local notation "Ω" => (fun i => FinitePrincipalBandRepresentation.points (R i))
local instance (i : C.Index) : MeasurableSpace (Ω i) := (R i).measurable
local notation "μ" => (fun i => FinitePrincipalBandRepresentation.measure (R i))
local notation "q" => (fun i => FinitePrincipalBandRepresentation.exponent (R i))

/-- The literal projected coordinate in the supplied representation of a member of the cover. -/
def principalBandCoordinate (i : C.Index) : E →ₗ[ℝ] (Ω i →ₘ[μ i] ℝ) :=
  (((q i).finiteModularSubmodule (μ i)).subtype.comp (R i).map.toLinearIsometry.toLinearMap).comp
    ((C.projection i).toLinearMap.codRestrict (R i).band.toClosedSubmodule.toSubmodule
      fun x => ((R i).lift (C.projection i x) (C.projection_mem i x)).2)

private theorem principalBandCoordinate_abs (i : C.Index) (x : E) :
    principalBandCoordinate θ K represent C i |x| = |principalBandCoordinate θ K represent C i x| := by
  have h :
    (R i).lift (C.projection i |x|) (C.projection_mem i |x|) =
      |(R i).lift (C.projection i x) (C.projection_mem i x)| :=
    Subtype.ext (projection_latticeAbs C i x)
  change ((R i).map ((R i).lift (C.projection i |x|) (C.projection_mem i |x|))).1 = _
  rw [h, (R i).map.map_latticeAbs]
  rfl

private theorem principalBandCoordinate_modular (i : C.Index) (x : E) :
    (q i).modular (μ i) (principalBandCoordinate θ K represent C i x) =
      ENNReal.ofReal (θ (C.projection i x)) :=
  (R i).modular_eq ((R i).lift (C.projection i x) (C.projection_mem i x))

open scoped Classical in
private theorem principalBandCoordinate_finite {p : Exponent (Σ i, Ω i)}
    (hp : ∀ i ω, p ⟨i, ω⟩ = q i ω) (g : p.Space (SigmaMeasure.measure μ))
    (s : Finset C.Index) :
    ∃ x, ∀ i, principalBandCoordinate θ K represent C i x =
      if i ∈ s then SigmaMeasure.fiber μ i g.1 else 0 := by
  classical
  let gi (i : C.Index) : (q i).Space (μ i) :=
    ⟨SigmaMeasure.fiber μ i g.1, SigmaMeasure.fiber_memFinite μ p hp g i⟩
  choose f hf using fun i => (R i).surjective (gi i)
  have hmem (i : C.Index) : (f i).1 ∈ principalBand (C.generator i) := by
    have hi : (f i).1 ∈ ((R i).band : Set E) := (f i).2
    rwa [(R i).band_eq] at hi
  refine ⟨∑ i ∈ s, (f i).1, fun i => ?_⟩
  let P := C.projection i
  have hproj := C.projection_sum s (fun j => (f j).1) hmem i
  change ((R i).map ((R i).lift (P (∑ j ∈ s, (f j).1)) (C.projection_mem i _))).1 = _
  by_cases hi : i ∈ s
  · rw [if_pos hi] at hproj ⊢
    rw [show (R i).lift (P (∑ j ∈ s, (f j).1)) (C.projection_mem i _) = f i from
      Subtype.ext hproj, hf]
  · rw [if_neg hi] at hproj ⊢
    rw [show (R i).lift (P (∑ j ∈ s, (f j).1)) (C.projection_mem i _) = 0 from
      Subtype.ext hproj, (R i).map.map_zero]
    rfl

include hzero hnonneg in
/-- Gluing the supplied finite representations along the actual principal-band projections. -/
theorem exists_principalBandSum
    (hK : IsCompact K) (hKne : K.Nonempty) (hKone : K ⊆ Ici 1) :
    ∃ (p : Exponent (Σ i, Ω i))
      (T : LatticeLinearIsometry E (p.Space (SigmaMeasure.measure μ))),
      Function.Surjective T ∧ (∀ x, p x ∈ K) ∧
      (∀ i ω, p ⟨i, ω⟩ = q i ω) ∧
      (∀ x i, SigmaMeasure.fiber μ i (T x).1 = principalBandCoordinate θ K represent C i x) ∧
      ∀ x, p.modular (SigmaMeasure.measure μ) (T x).1 = ENNReal.ofReal (θ x) := by
  obtain ⟨r, hr⟩ := hK.exists_isLeast hKne
  obtain ⟨s, hs⟩ := hK.exists_isGreatest hKne
  let p : Exponent (Σ i, Ω i) :=
    { lower := r
      upper := s
      one_le_lower := hKone hr.1
      lower_le_upper := hs.2 hr.1
      toFun := fun x => q x.1 x.2
      measurable_toFun := SigmaMeasure.measurable_iff.mpr fun i => (q i).measurable_toFun
      lower_le := fun x => hr.2 ((R x.1).exponent_mem x.2)
      le_upper := fun x => hs.2 ((R x.1).exponent_mem x.2) }
  have hp (i : C.Index) (ω : Ω i) : p ⟨i, ω⟩ = q i ω := rfl
  let coordinate := principalBandCoordinate θ K represent C
  have hm (x : E) : p.modular (SigmaMeasure.measure μ)
      (SigmaMeasure.glue μ (fun i => coordinate i x)) = ENNReal.ofReal (θ x) := by
    rw [SigmaMeasure.modular_glue μ hp]
    simp_rw [coordinate, principalBandCoordinate_modular]
    exact principalBand_modular_tsum θ K represent hzero hnonneg C x
  let J := SigmaMeasure.gluedIsometry μ p coordinate θ hm
    (unitBall_of_principalBands θ K represent hzero) (principalBandCoordinate_abs θ K represent C)
  have hf (x : E) (i : C.Index) : SigmaMeasure.fiber μ i (J x).1 = coordinate i x := by
    change SigmaMeasure.fiber μ i (SigmaMeasure.glue μ (fun j => coordinate j x)) = _
    exact SigmaMeasure.fiber_glue μ _ i
  refine ⟨p, J, ?_, fun x => (R x.1).exponent_mem x.2, hp, hf, hm⟩
  apply SigmaMeasure.surjective_of_finite_support μ p hp J.toLinearIsometry
  intro g s
  obtain ⟨x, hx⟩ := principalBandCoordinate_finite θ K represent C hp g s
  exact ⟨x, fun i => (hf x i).trans (hx i)⟩

end Assembly

open FinitePrincipalBandRepresentation

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [RealBanachLattice E] (θ : E → ℝ) (K : Set ℝ)
  (represent : ∀ a : E, 0 ≤ a → a ≠ 0 → At.{u, v} θ K a)
  (hzero : θ 0 = 0) (hnonneg : ∀ x, 0 ≤ θ x)

include hzero hnonneg in
/-- Principal-band assembly with the conditional completeness derived from the local hypotheses. -/
theorem exists_principalBandRepresentation (C : PrincipalBandCover E)
    (hK : IsCompact K) (hKne : K.Nonempty) (hKone : K ⊆ Ici 1) :
    letI := principalBandConditionalComplete θ K represent
    let R (i : C.Index) := represent (C.generator i) (C.nonneg i) (C.ne_zero i)
    letI (i : C.Index) : MeasurableSpace (R i).points := (R i).measurable
    let μ := fun i => (R i).measure
    ∃ (p : Exponent (Σ i, (R i).points))
      (T : LatticeLinearIsometry E (p.Space (SigmaMeasure.measure μ))),
      Nonempty (StrictLocalization.{u, max u v} (SigmaMeasure.measure μ)) ∧
      Function.Surjective T ∧ (∀ x, p x ∈ K) ∧
      (∀ i ω, p ⟨i, ω⟩ = (R i).exponent ω) ∧
      (∀ x i, SigmaMeasure.fiber μ i (T x).1 = principalBandCoordinate θ K represent C i x) ∧
      ∀ x, p.modular (SigmaMeasure.measure μ) (T x).1 = ENNReal.ofReal (θ x) := by
  letI := principalBandConditionalComplete θ K represent
  let R (i : C.Index) := represent (C.generator i) (C.nonneg i) (C.ne_zero i)
  letI (i : C.Index) : MeasurableSpace (R i).points := (R i).measurable
  letI (i : C.Index) := (R i).finite
  obtain ⟨p, T, hT⟩ := exists_principalBandSum θ K represent hzero hnonneg C hK hKne hKone
  exact ⟨p, T, ⟨SigmaMeasure.strictLocalization (fun i => (R i).measure)⟩, hT⟩

end

end NakanoLattices
