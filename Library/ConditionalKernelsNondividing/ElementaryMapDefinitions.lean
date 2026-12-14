import ContinuousLogic.Types.AlgebraicElementaryMap
import ConditionalKernelsNondividing.ProjectiveDefinability

/-! Definable parameters under partial elementary maps.

The common universal domain from the continuous-logic library transports
definitions over subfamilies of the map's domain. Completeness of the target
alone also lets the map extend to definable closures. No saturation,
homogeneity, stability or cardinal hypotheses are imposed on the structures.
-/

namespace ContinuousLogic.ElementaryMap

open Set

noncomputable section

universe u v w x y z

variable {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
    {N : Structure.{u, v, w, y} L}
    {A : ∀ s, Set (M.Carrier s)} {B : ∀ s, Set (N.Carrier s)}

/-- A same-type correspondence of named families induces an elementary map
of their actual ranges. Repeated names require no injectivity assumption. -/
def ofParameterSameType {Names : L.SortType → Type z}
    (source : ∀ s, Names s → M.Carrier s) (target : ∀ s, Names s → N.Carrier s)
    (hsame : ParameterInterpretationsHaveSameType M.toPrestructure N.toPrestructure source target) :
    ElementaryMap M N (fun s => range (source s)) (fun s => range (target s)) where
  toFun s point := ⟨target s (Classical.choose point.2), mem_range_self _⟩
  sameType := by
    intro n Γ φ names
    have hsource : (fun j => source (Γ j) (Classical.choose (names j).2)) = (fun j => (names j).1) := by
      funext j
      exact Classical.choose_spec (names j).2
    exact (congrArg (φ.realize M.toPrestructure) hsource).symm.trans
      (hsame φ (fun j => Classical.choose (names j).2))

@[simp]
theorem ofParameterSameType_apply_source {Names : L.SortType → Type z}
    (source : ∀ s, Names s → M.Carrier s) (target : ∀ s, Names s → N.Carrier s)
    (hsame : ParameterInterpretationsHaveSameType M.toPrestructure N.toPrestructure source target)
    (s : L.SortType) (name : Names s) :
    (ofParameterSameType source target hsame s ⟨source s name, mem_range_self name⟩).1 = target s name := by
  let chosen : Names s := Classical.choose (show source s name ∈ range (source s) from mem_range_self name)
  have hchosen : source s chosen = source s name :=
    Classical.choose_spec (show source s name ∈ range (source s) from mem_range_self name)
  let Γ : Context L 2 := fun _ => s
  let φ : Formula L Γ := .distance (.variable (.ofIndex 0)) (.variable (.ofIndex 1))
  have hv := hsame φ (Fin.cases chosen (fun _ => name))
  change normalizedDistance M.toPrestructure s (source s chosen) (source s name) =
    normalizedDistance N.toPrestructure s (target s chosen) (target s name) at hv
  have hdist := (normalizedDistance_eq_iff_nndist_eq M.toPrestructure N.toPrestructure s
    (source s chosen) (source s name) (target s chosen) (target s name)).mp hv
  change target s chosen = target s name
  apply N.eq_of_nndist_eq_zero
  rw [← hdist, hchosen, nndist_self]

/-- The induced map covers the entire interpreted target range. -/
theorem ofParameterSameType_isSurjective {Names : L.SortType → Type z}
    (source : ∀ s, Names s → M.Carrier s) (target : ∀ s, Names s → N.Carrier s)
    (hsame : ParameterInterpretationsHaveSameType M.toPrestructure N.toPrestructure source target) :
    (ofParameterSameType source target hsame).IsSurjective := by
  intro s
  rintro ⟨_, ⟨name, rfl⟩⟩
  exact ⟨⟨source s name, mem_range_self name⟩,
    Subtype.ext (ofParameterSameType_apply_source source target hsame s name)⟩

/-- The image of a subfamily of the elementary map's domain. -/
def imageSubset (map : ElementaryMap M N A B) (C : ∀ s, Set (M.Carrier s))
    (hCA : ∀ s, C s ⊆ A s) (s : L.SortType) : Set (N.Carrier s) :=
  range (fun name : C s => (map s ⟨name.1, hCA s name.2⟩).1)

/-- Images of interpreted subfamilies are their corresponding target
ranges, even when the name map has repetitions. -/
theorem ofParameterSameType_imageSubset
    {Names : L.SortType → Type z} {Small : L.SortType → Type*}
    (source : ∀ s, Names s → M.Carrier s) (target : ∀ s, Names s → N.Carrier s)
    (hsame : ParameterInterpretationsHaveSameType M.toPrestructure N.toPrestructure source target)
    (inc : ∀ s, Small s → Names s) :
    (ofParameterSameType source target hsame).imageSubset
      (fun s => range (fun name : Small s => source s (inc s name)))
      (fun s point hp => by obtain ⟨name, rfl⟩ := hp; exact mem_range_self _) =
      fun s => range (fun name : Small s => target s (inc s name)) := by
  funext s
  ext point
  constructor
  · rintro ⟨⟨sourcePoint, ⟨name, rfl⟩⟩, hpoint⟩
    exact ⟨name, (ofParameterSameType_apply_source source target hsame s (inc s name)).symm.trans hpoint⟩
  · rintro ⟨name, rfl⟩
    refine ⟨⟨source s (inc s name), mem_range_self name⟩, ?_⟩
    exact ofParameterSameType_apply_source source target hsame s (inc s name)

/-- A domain point definable over a subfamily maps to a point definable
over that subfamily's image. Neither ambient structure needs to be complete. -/
theorem map_mem_definableClosure (map : ElementaryMap M N A B)
    (C : ∀ s, Set (M.Carrier s)) (hCA : ∀ s, C s ⊆ A s)
    (s : L.SortType) (point : A s) (hp : point.1 ∈ definableClosure M C s) :
    (map s point).1 ∈ definableClosure N (map.imageSubset C hCA) s := by
  obtain ⟨P, sourceEmbedding, targetEmbedding, automorphism, _, hmap⟩ :=
    map.exists_commonUniversalDomain_automorphism
  let f := ElementaryEmbedding.ofIsomorphism automorphism
  have hbaseImage : ∀ r,
      f.parameterImage (sourceEmbedding.parameterImage C) r ⊆
        targetEmbedding.parameterImage (map.imageSubset C hCA) r := by
    intro r image himage
    obtain ⟨sourceImage, ⟨source, hs, rfl⟩, rfl⟩ := himage
    refine ⟨(map r ⟨source, hCA r hs⟩).1, ⟨⟨source, hs⟩, rfl⟩, ?_⟩
    exact (hmap r ⟨source, hCA r hs⟩).symm
  apply targetEmbedding.mem_definableClosure_of_map_mem (map.imageSubset C hCA) s (map s point).1
  rw [← hmap s point]
  apply definableClosure_mono P hbaseImage s
  apply f.map_mem_definableClosure (sourceEmbedding.parameterImage C) s
  exact sourceEmbedding.map_mem_definableClosure C s point.1 hp

/-- Definability of one named coordinate over an interpreted subfamily
passes through any same-type correspondence, without completeness or size
conditions on either named family. -/
theorem ofParameterSameType_mem_definableClosure_subfamily
    {Names : L.SortType → Type z} {Small : L.SortType → Type*}
    (source : ∀ s, Names s → M.Carrier s) (target : ∀ s, Names s → N.Carrier s)
    (hsame : ParameterInterpretationsHaveSameType M.toPrestructure N.toPrestructure source target)
    (inc : ∀ s, Small s → Names s) (s : L.SortType) (name : Names s)
    (hp : source s name ∈ definableClosure M
      (fun r => range (fun value : Small r => source r (inc r value))) s) :
    target s name ∈ definableClosure N
      (fun r => range (fun value : Small r => target r (inc r value))) s := by
  have hCA (r : L.SortType) : range (fun value : Small r => source r (inc r value)) ⊆ range (source r) := by
    rintro _ ⟨value, rfl⟩
    exact mem_range_self _
  have hmem := (ofParameterSameType source target hsame).map_mem_definableClosure
    (fun r => range (fun value : Small r => source r (inc r value))) hCA s
    ⟨source s name, mem_range_self name⟩ hp
  rw [ofParameterSameType_apply_source, ofParameterSameType_imageSubset] at hmem
  exact hmem

/-- A same-type correspondence that fixes an interpreted support also fixes
every named coordinate definable over that support. No homogeneity or
smallness of the named family is needed. -/
theorem ofParameterSameType_eq_of_fixed_subfamily
    {Names : L.SortType → Type z} {Small : L.SortType → Type*}
    (source target : ∀ s, Names s → M.Carrier s)
    (hsame : ParameterInterpretationsHaveSameType M.toPrestructure M.toPrestructure source target)
    (inc : ∀ s, Small s → Names s) (hfix : ∀ s value, source s (inc s value) = target s (inc s value))
    (s : L.SortType) (name : Names s)
    (hp : source s name ∈ definableClosure M
      (fun r => range (fun value : Small r => source r (inc r value))) s) :
    source s name = target s name := by
  let map := ofParameterSameType source target hsame
  obtain ⟨P, sourceEmbedding, targetEmbedding, automorphism, _, hmap⟩ :=
    map.exists_commonUniversalDomain_automorphism
  let moved := (ElementaryEmbedding.ofIsomorphism automorphism).comp sourceEmbedding
  have hagree : ∀ r (point : M.Carrier r),
      point ∈ range (fun value : Small r => source r (inc r value)) → moved r point = targetEmbedding r point := by
    rintro r point ⟨value, rfl⟩
    have hv := hmap r ⟨source r (inc r value), mem_range_self _⟩
    simp only [map, ofParameterSameType_apply_source] at hv
    exact hv.trans (congrArg (targetEmbedding r) (hfix r value).symm)
  have hpoint := ConditionalKernelsNondividing.elementaryEmbeddings_eq_of_mem_definableClosure
    moved targetEmbedding hagree hp
  have himage := hmap s ⟨source s name, mem_range_self name⟩
  simp only [map, ofParameterSameType_apply_source] at himage
  apply targetEmbedding.toEmbedding.injective s
  exact hpoint.symm.trans himage

/-- A partial elementary map extends to definable closures as soon as its
target is complete. The source need not be complete, saturated or homogeneous. -/
theorem exists_definableClosure_extension (map : ElementaryMap M N A B)
    [∀ s, CompleteSpace (N.Carrier s)] :
    ∃ extension : ElementaryMap M N (definableClosure M A) (definableClosure N B),
      ∀ s (name : A s),
        extension s ⟨name.1, subset_definableClosure M A s name.2⟩ =
          ⟨(map s name).1, subset_definableClosure N B s (map s name).2⟩ := by
  obtain ⟨P, sourceEmbedding, targetEmbedding, automorphism, _, hmap⟩ :=
    map.exists_commonUniversalDomain_automorphism
  let f := ElementaryEmbedding.ofIsomorphism automorphism
  have hbaseImage : ∀ s, f.parameterImage (sourceEmbedding.parameterImage A) s ⊆
      targetEmbedding.parameterImage B s := by
    intro s image himage
    obtain ⟨sourceImage, ⟨source, hs, rfl⟩, rfl⟩ := himage
    refine ⟨(map s ⟨source, hs⟩).1, (map s ⟨source, hs⟩).2, ?_⟩
    exact (hmap s ⟨source, hs⟩).symm
  have htargetMem (s : L.SortType) (point : definableClosure M A s) :
      automorphism s (sourceEmbedding s point.1) ∈
        targetEmbedding.parameterImage (definableClosure N B) s := by
    rw [targetEmbedding.parameterImage_definableClosure B s]
    apply definableClosure_mono P hbaseImage s
    apply f.map_mem_definableClosure (sourceEmbedding.parameterImage A) s
    exact sourceEmbedding.map_mem_definableClosure A s point.1 point.2
  let target : ∀ s, definableClosure M A s → definableClosure N B s :=
    fun s point => targetEmbedding.parameterImagePreimage (definableClosure N B) s
      ⟨automorphism s (sourceEmbedding s point.1), htargetMem s point⟩
  have htargetMap (s : L.SortType) (point : definableClosure M A s) :
      targetEmbedding s (target s point).1 = automorphism s (sourceEmbedding s point.1) :=
    targetEmbedding.map_parameterImagePreimage (definableClosure N B) s
      ⟨automorphism s (sourceEmbedding s point.1), htargetMem s point⟩
  let extension : ElementaryMap M N (definableClosure M A) (definableClosure N B) := {
    toFun := target
    sameType := by
      intro n Γ φ names
      calc
        φ.realize M.toPrestructure (fun j => (names j).1) =
            φ.realize P.toPrestructure (fun j => sourceEmbedding (Γ j) (names j).1) :=
          sourceEmbedding.map_formula φ _
        _ = φ.realize P.toPrestructure (fun j => automorphism (Γ j) (sourceEmbedding (Γ j) (names j).1)) :=
          f.map_formula φ _
        _ = φ.realize P.toPrestructure (fun j => targetEmbedding (Γ j) (target (Γ j) (names j)).1) := by
          congr 1
          funext j
          exact (htargetMap (Γ j) (names j)).symm
        _ = φ.realize N.toPrestructure (fun j => (target (Γ j) (names j)).1) :=
          (targetEmbedding.map_formula φ _).symm
  }
  refine ⟨extension, ?_⟩
  intro s name
  apply Subtype.ext
  apply targetEmbedding.toEmbedding.injective s
  rw [htargetMap]
  exact hmap s name

end

end ContinuousLogic.ElementaryMap
