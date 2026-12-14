import ContinuousLogic.Elementary.StrongHomogeneity
import ContinuousLogic.Elementary.RegularEnlargement
import ContinuousLogic.Elementary.UnionBackAndForth

/-!
# Saturated-successor chains for BBHU Proposition 7.12

The existing categorical transfinite iterator is applied with a successor
operation that chooses a saturated elementary extension at a cardinal strictly
above the preceding total carrier.  Its regular union reuses the enlargement-
chain proof of saturation.  Small same-type parameter maps in the union are
captured at one stage and extended to an elementary embedding of that whole
stage into a later saturated stage.

The final theorem supplies the coherent recursion primitive needed by BBHU
Proposition 7.12's transfinite back-and-forth: two elementary copies of one
stage can be moved to a common stage, after which the first copy extends to an
elementary embedding into a later saturated stage that agrees with the second.
-/

namespace ContinuousLogic

noncomputable section

open Cardinal CategoryTheory
open CategoryTheory.SmallObject

universe u v w x

namespace IsSaturated

/-- Saturation is transported through a structure isomorphism. -/
theorem of_isomorphism
    {L : Signature.{u, v, w}}
    {M N : Structure.{u, v, w, x} L}
    {kappa : Cardinal.{max u v w x}}
    (hM : IsSaturated M.toPrestructure kappa)
    (e : Isomorphism M.toPrestructure N.toPrestructure) :
    IsSaturated N.toPrestructure kappa := by
  intro Parameters parameter hcard arity domain partialType hfinite
  let backward : ElementaryEmbedding N.toPrestructure M.toPrestructure :=
    ElementaryEmbedding.ofIsomorphism e.symm
  let forward : ElementaryEmbedding M.toPrestructure N.toPrestructure :=
    ElementaryEmbedding.ofIsomorphism e
  have hfiniteM := hfinite.map backward
  obtain ⟨tuple, htuple⟩ :=
    hM Parameters (fun sort name ↦ backward sort (parameter sort name))
      hcard arity domain partialType hfiniteM
  have hmapped := htuple.map forward
  have hparameter :
      (fun sort name ↦ forward sort (backward sort (parameter sort name))) =
        parameter := by
    funext sort name
    exact (e.toEquiv sort).apply_symm_apply (parameter sort name)
  rw [hparameter] at hmapped
  exact ⟨fun i ↦ forward (domain i) (tuple i), hmapped⟩

end IsSaturated

namespace ElementaryStructure

/-- A categorical isomorphism in the elementary-embedding category is an
ordinary structure isomorphism. -/
def isomorphismOfIso
    {L : Signature.{u, v, w}}
    {M N : ElementaryStructure.{u, v, w, x} L}
    (e : M ≅ N) : Isomorphism M.toPrestructure N.toPrestructure where
  toEmbedding := e.hom.toEmbedding
  bijective := by
    intro sort
    constructor
    · exact e.hom.toEmbedding.injective sort
    · intro value
      refine ⟨e.inv.toEmbedding.toFun sort value, ?_⟩
      have h := congrArg
        (fun f : N ⟶ N ↦ f.toEmbedding.toFun sort value) e.inv_hom_id
      exact h

end ElementaryStructure

/-- A canonical infinite cardinal strictly above the total lifted carrier of
a structure. -/
def saturationCardinalAbove
    {L : Signature.{u, v, w}}
    (M : Structure.{u, v, w, x} L) : Cardinal.{max u v w x} :=
  Order.succ (max ℵ₀
    #(Σ sort,
      ElementaryEmbedding.LiftedSourceNames.{u, v, w, x, x}
        M.toPrestructure sort))

theorem aleph0_le_saturationCardinalAbove
    {L : Signature.{u, v, w}}
    (M : Structure.{u, v, w, x} L) :
    ℵ₀ ≤ saturationCardinalAbove M :=
  (le_max_left _ _).trans (Order.le_succ _)

theorem source_lt_saturationCardinalAbove
    {L : Signature.{u, v, w}}
    (M : Structure.{u, v, w, x} L) :
    #(Σ sort,
      ElementaryEmbedding.LiftedSourceNames.{u, v, w, x, x}
        M.toPrestructure sort) < saturationCardinalAbove M :=
  (le_max_right _ _).trans_lt (Order.lt_succ _)

/-- The already proved saturated-extension construction, requested at the
canonical cardinal above the source carrier. -/
noncomputable def saturatedSuccessor
    {L : Signature.{u, v, w}}
    (M : Structure.{u, v, w, x} L) :
    SaturatedElementaryExtension M (saturationCardinalAbove M) :=
  saturatedElementaryExtension M (saturationCardinalAbove M)
    (aleph0_le_saturationCardinalAbove M)

/-- The target is saturated at some cardinal strictly above the source's
total lifted carrier. -/
def IsSaturatedAbove
    {L : Signature.{u, v, w}}
    (M N : Structure.{u, v, w, x} L) : Prop :=
  ∃ kappa : Cardinal.{max u v w x},
    #(Σ sort,
      ElementaryEmbedding.LiftedSourceNames.{u, v, w, x, x}
        M.toPrestructure sort) < kappa ∧
      IsSaturated N.toPrestructure kappa

namespace HomogeneousChainConstruction

variable {L : Signature.{u, v, w}}

/-- Successor operation given by a saturated elementary extension at a
cardinal strictly above the source carrier. -/
def succStruct
    (initial : Structure.{u, v, w, max u v w x} L) :
    SuccStruct (ElementaryStructure.{u, v, w, max u v w x} L) where
  X₀ := initial
  succ M := (saturatedSuccessor M).target
  toSucc M := (saturatedSuccessor M).embedding

noncomputable def iterationFunctor
    (J : Type (max u v w x)) [LinearOrder J] [OrderBot J] [SuccOrder J]
    [WellFoundedLT J]
    (initial : Structure.{u, v, w, max u v w x} L) :
    Functor J (ElementaryStructure.{u, v, w, max u v w x} L) := by
  letI := ElementaryStructure.hasIterationOfShape.{u, v, w,
    max u v w x, max u v w x} (L := L) J
  exact (succStruct initial).iterationFunctor J

/-- Every immediate successor is saturated above its predecessor. -/
theorem iterationFunctor_obj_succ_isSaturatedAbove
    {J : Type (max u v w x)} [LinearOrder J] [OrderBot J] [SuccOrder J]
    [WellFoundedLT J]
    (initial : Structure.{u, v, w, max u v w x} L)
    (j : J) (hj : ¬ IsMax j) :
    IsSaturatedAbove ((iterationFunctor J initial).obj j)
      ((iterationFunctor J initial).obj (Order.succ j)) := by
  letI := ElementaryStructure.hasIterationOfShape.{u, v, w,
    max u v w x, max u v w x} (L := L) J
  change IsSaturatedAbove
    (((succStruct initial).iterationFunctor J).obj j)
    (((succStruct initial).iterationFunctor J).obj (Order.succ j))
  let extension := saturatedSuccessor
    (((succStruct initial).iterationFunctor J).obj j)
  let comparison := (succStruct initial).iterationFunctorObjSuccIso j hj
  refine ⟨saturationCardinalAbove
      (((succStruct initial).iterationFunctor J).obj j),
    source_lt_saturationCardinalAbove _, ?_⟩
  exact extension.isSaturated.of_isomorphism
    (ElementaryStructure.isomorphismOfIso comparison.symm)

end HomogeneousChainConstruction

/-- A regular elementary chain in which each stage has a later target
saturated above that stage's entire carrier. -/
structure RegularSaturatedChain (L : Signature.{u, v, w})
    (cardinal : Cardinal.{max u v w x}) where
  regular : cardinal.IsRegular
  system : ElementaryDirectedSystem.{u, v, w, max u v w x,
    max u v w x} L cardinal.ord.ToType
  laterSaturated : ∀ i, ∃ j, i ≤ j ∧
    IsSaturatedAbove (system.model i) (system.model j)

namespace RegularSaturatedChain

variable {L : Signature.{u, v, w}} {cardinal : Cardinal.{max u v w x}}
  (C : RegularSaturatedChain.{u, v, w, x} L cardinal)

/-- A saturated-above successor is in particular an enlargement, so every
regular saturated chain is a regular enlargement chain. -/
def toRegularEnlargementChain : RegularEnlargementChain L cardinal where
  regular := C.regular
  system := C.system
  laterEnlargement := by
    intro i
    obtain ⟨j, hij, kappa, hsource, hsaturated⟩ := C.laterSaturated i
    exact ⟨j, hij,
      (C.system.map hij).isEnlargement_of_isSaturated
        kappa hsaturated hsource⟩

@[reducible] def indexNonempty : Nonempty cardinal.ord.ToType :=
  Ordinal.nonempty_toType_iff.mpr C.regular.ord_pos.ne'

/-- The raw elementary union of the chain. -/
def unionStructure : Structure.{u, v, w, max u v w x} L :=
  C.toRegularEnlargementChain.unionStructure

/-- The union is saturated at the regular chain cardinal. -/
theorem unionStructure_isSaturated :
    IsSaturated C.unionStructure.toPrestructure cardinal :=
  C.toRegularEnlargementChain.unionStructure_isSaturated

/-- Two small parameter interpretations in the union are represented
simultaneously in one stage. -/
theorem exists_stage_parameter_pair
    [Nonempty cardinal.ord.ToType]
    {Parameters : L.SortType → Type (max u v w x)}
    (source target :
      ∀ sort, Parameters sort → C.unionStructure.Carrier sort)
    (hcard : #(Σ sort, Parameters sort) < cardinal) :
    ∃ (stage : cardinal.ord.ToType)
      (stageSource stageTarget :
        ∀ sort, Parameters sort → (C.system.model stage).Carrier sort),
      (∀ sort name,
        C.system.stageEmbeddingToUnion stage sort (stageSource sort name) =
          source sort name) ∧
      ∀ sort name,
        C.system.stageEmbeddingToUnion stage sort (stageTarget sort name) =
          target sort name := by
  obtain ⟨sourceStage, sourceAtStage, hsource⟩ :=
    C.toRegularEnlargementChain.exists_stage_parameters source hcard
  obtain ⟨targetStage, targetAtStage, htarget⟩ :=
    C.toRegularEnlargementChain.exists_stage_parameters target hcard
  obtain ⟨stage, hsourceStage, htargetStage⟩ :=
    exists_ge_ge sourceStage targetStage
  let stageSource : ∀ sort, Parameters sort →
      (C.system.model stage).Carrier sort :=
    fun sort name ↦ C.system.map hsourceStage sort (sourceAtStage sort name)
  let stageTarget : ∀ sort, Parameters sort →
      (C.system.model stage).Carrier sort :=
    fun sort name ↦ C.system.map htargetStage sort (targetAtStage sort name)
  refine ⟨stage, stageSource, stageTarget, ?_, ?_⟩
  · intro sort name
    exact (C.system.stageEmbeddingToUnion_map hsourceStage sort
      (sourceAtStage sort name)).trans (hsource sort name)
  · intro sort name
    exact (C.system.stageEmbeddingToUnion_map htargetStage sort
      (targetAtStage sort name)).trans (htarget sort name)

/-- Same type in the union reflects to simultaneous representatives in one
elementary stage. -/
theorem parameterSameType_at_stage
    [Nonempty cardinal.ord.ToType]
    {Parameters : L.SortType → Type (max u v w x)}
    (source target :
      ∀ sort, Parameters sort → C.unionStructure.Carrier sort)
    {stage : cardinal.ord.ToType}
    (stageSource stageTarget :
      ∀ sort, Parameters sort → (C.system.model stage).Carrier sort)
    (hsource : ∀ sort name,
      C.system.stageEmbeddingToUnion stage sort (stageSource sort name) =
        source sort name)
    (htarget : ∀ sort name,
      C.system.stageEmbeddingToUnion stage sort (stageTarget sort name) =
        target sort name)
    (hsame : ParameterInterpretationsHaveSameType
      C.unionStructure.toPrestructure C.unionStructure.toPrestructure
      source target) :
    ParameterInterpretationsHaveSameType
      (C.system.model stage).toPrestructure
      (C.system.model stage).toPrestructure stageSource stageTarget := by
  intro arity domain formula names
  let sourceAssignment : (C.system.model stage).Assignment domain :=
    fun i ↦ stageSource (domain i) (names i)
  let targetAssignment : (C.system.model stage).Assignment domain :=
    fun i ↦ stageTarget (domain i) (names i)
  have hsourceAssignment :
      (C.system.stageElementaryEmbeddingToUnion stage).toEmbedding.mapAssignment
          sourceAssignment =
        (fun i ↦ source (domain i) (names i)) := by
    funext i
    exact hsource (domain i) (names i)
  have htargetAssignment :
      (C.system.stageElementaryEmbeddingToUnion stage).toEmbedding.mapAssignment
          targetAssignment =
        (fun i ↦ target (domain i) (names i)) := by
    funext i
    exact htarget (domain i) (names i)
  calc
    formula.realize (C.system.model stage).toPrestructure sourceAssignment =
        formula.realize C.unionStructure.toPrestructure
          ((C.system.stageElementaryEmbeddingToUnion stage).toEmbedding
            |>.mapAssignment sourceAssignment) :=
      C.system.stageElementaryEmbeddingToUnion stage
        |>.map_formula formula sourceAssignment
    _ = formula.realize C.unionStructure.toPrestructure
          (fun i ↦ source (domain i) (names i)) := by rw [hsourceAssignment]
    _ = formula.realize C.unionStructure.toPrestructure
          (fun i ↦ target (domain i) (names i)) := hsame formula names
    _ = formula.realize C.unionStructure.toPrestructure
          ((C.system.stageElementaryEmbeddingToUnion stage).toEmbedding
            |>.mapAssignment targetAssignment) := by rw [htargetAssignment]
    _ = formula.realize (C.system.model stage).toPrestructure targetAssignment :=
      (C.system.stageElementaryEmbeddingToUnion stage
        |>.map_formula formula targetAssignment).symm

/-- The exact relative successor step used in BBHU 7.12: a same-type small
pair from the union is captured in one stage, and an elementary embedding of
that whole stage into a later saturated stage maps the first interpretation
to the transported second one. -/
theorem exists_later_embedding_mapping
    [Nonempty cardinal.ord.ToType]
    {Parameters : L.SortType → Type (max u v w x)}
    (source target :
      ∀ sort, Parameters sort → C.unionStructure.Carrier sort)
    (hcard : #(Σ sort, Parameters sort) < cardinal)
    (hsame : ParameterInterpretationsHaveSameType
      C.unionStructure.toPrestructure C.unionStructure.toPrestructure
      source target) :
    ∃ (stage later : cardinal.ord.ToType) (hlater : stage ≤ later)
      (stageSource stageTarget :
        ∀ sort, Parameters sort → (C.system.model stage).Carrier sort)
      (embedding : ElementaryEmbedding
        (C.system.model stage).toPrestructure
        (C.system.model later).toPrestructure),
      (∀ sort name,
        C.system.stageEmbeddingToUnion stage sort (stageSource sort name) =
          source sort name) ∧
      (∀ sort name,
        C.system.stageEmbeddingToUnion stage sort (stageTarget sort name) =
          target sort name) ∧
      ∀ sort name,
        embedding sort (stageSource sort name) =
          C.system.map hlater sort (stageTarget sort name) := by
  obtain ⟨stage, stageSource, stageTarget, hsource, htarget⟩ :=
    C.exists_stage_parameter_pair source target hcard
  have hstageSame : ParameterInterpretationsHaveSameType
      (C.system.model stage).toPrestructure
      (C.system.model stage).toPrestructure stageSource stageTarget := by
    exact C.parameterSameType_at_stage source target
      stageSource stageTarget hsource htarget hsame
  obtain ⟨later, hlater, kappa, hstageCard, hlaterSaturated⟩ :=
    C.laterSaturated stage
  let laterTarget : ∀ sort, Parameters sort →
      (C.system.model later).Carrier sort :=
    fun sort name ↦ C.system.map hlater sort (stageTarget sort name)
  have hlaterSame : ParameterInterpretationsHaveSameType
      (C.system.model stage).toPrestructure
      (C.system.model later).toPrestructure stageSource laterTarget := by
    intro arity domain formula names
    exact (hstageSame formula names).trans
      (C.system.map hlater |>.map_formula formula
        (fun i ↦ stageTarget (domain i) (names i)))
  obtain ⟨embedding, hembedding⟩ :=
    CarrierSubsetPartialMap.exists_elementaryEmbedding_of_parameterSameType
      hlaterSaturated hstageCard stageSource laterTarget hlaterSame
  exact ⟨stage, later, hlater, stageSource, stageTarget, embedding,
    hsource, htarget, hembedding⟩

/-- Coherent extension primitive for the transfinite back-and-forth.  Given
two elementary copies of one stage, move both codomains and a prescribed lower
bound to a common stage, then embed that whole common stage into a later
saturated stage so that the first copy is sent to the second. -/
theorem exists_later_embedding_extending_pair_above
    [Nonempty cardinal.ord.ToType]
    {base left right : cardinal.ord.ToType}
    (bound : cardinal.ord.ToType)
    (leftEmbedding : ElementaryEmbedding
      (C.system.model base).toPrestructure
      (C.system.model left).toPrestructure)
    (rightEmbedding : ElementaryEmbedding
      (C.system.model base).toPrestructure
      (C.system.model right).toPrestructure) :
    ∃ (common later : cardinal.ord.ToType)
      (hleft : left ≤ common) (hright : right ≤ common)
      (_hbound : bound ≤ common)
      (hlater : common ≤ later)
      (extension : ElementaryEmbedding
        (C.system.model common).toPrestructure
        (C.system.model later).toPrestructure),
      ∀ sort value,
        extension sort
            (C.system.map hleft sort (leftEmbedding sort value)) =
          C.system.map (hright.trans hlater) sort
            (rightEmbedding sort value) := by
  obtain ⟨pairCommon, hleftToPair, hrightToPair⟩ := exists_ge_ge left right
  obtain ⟨common, hpair, hbound⟩ := exists_ge_ge pairCommon bound
  have hleft : left ≤ common := hleftToPair.trans hpair
  have hright : right ≤ common := hrightToPair.trans hpair
  obtain ⟨later, hlater, kappa, hcommonCard, hlaterSaturated⟩ :=
    C.laterSaturated common
  let Names := ElementaryEmbedding.LiftedSourceNames.{u, v, w,
    max u v w x, max u v w x}
      (C.system.model base).toPrestructure
  let source : ∀ sort, Names sort →
      (C.system.model common).Carrier sort :=
    fun sort name ↦ C.system.map hleft sort
      (leftEmbedding sort name.down)
  let target : ∀ sort, Names sort →
      (C.system.model later).Carrier sort :=
    fun sort name ↦ C.system.map (hright.trans hlater) sort
      (rightEmbedding sort name.down)
  let leftTotal : ElementaryEmbedding
      (C.system.model base).toPrestructure
      (C.system.model common).toPrestructure :=
    (C.system.map hleft).comp leftEmbedding
  let rightTotal : ElementaryEmbedding
      (C.system.model base).toPrestructure
      (C.system.model later).toPrestructure :=
    (C.system.map (hright.trans hlater)).comp rightEmbedding
  have hsame : ParameterInterpretationsHaveSameType
      (C.system.model common).toPrestructure
      (C.system.model later).toPrestructure source target := by
    intro arity domain formula names
    let baseAssignment : (C.system.model base).Assignment domain :=
      fun i ↦ (names i).down
    exact (leftTotal.map_formula formula baseAssignment).symm.trans
      (rightTotal.map_formula formula baseAssignment)
  obtain ⟨extension, hextension⟩ :=
    CarrierSubsetPartialMap.exists_elementaryEmbedding_of_parameterSameType
      hlaterSaturated hcommonCard source target hsame
  refine ⟨common, later, hleft, hright, hbound, hlater, extension, ?_⟩
  intro sort value
  exact hextension sort (ULift.up value)

/-- Coherent pair extension with no prescribed lower stage. -/
theorem exists_later_embedding_extending_pair
    [Nonempty cardinal.ord.ToType]
    {base left right : cardinal.ord.ToType}
    (leftEmbedding : ElementaryEmbedding
      (C.system.model base).toPrestructure
      (C.system.model left).toPrestructure)
    (rightEmbedding : ElementaryEmbedding
      (C.system.model base).toPrestructure
      (C.system.model right).toPrestructure) :
    ∃ (common later : cardinal.ord.ToType)
      (hleft : left ≤ common) (hright : right ≤ common)
      (hlater : common ≤ later)
      (extension : ElementaryEmbedding
        (C.system.model common).toPrestructure
        (C.system.model later).toPrestructure),
      ∀ sort value,
        extension sort
            (C.system.map hleft sort (leftEmbedding sort value)) =
          C.system.map (hright.trans hlater) sort
            (rightEmbedding sort value) := by
  obtain ⟨common, later, hleft, hright, _hbound, hlater,
      extension, hextension⟩ :=
    C.exists_later_embedding_extending_pair_above left
      leftEmbedding rightEmbedding
  exact ⟨common, later, hleft, hright, hlater, extension, hextension⟩

/-- One complete successor of the BBHU back-and-forth.  Starting from a
forward elementary embedding between two stages, first extend in the backward
direction and then in the forward direction.  The two new embeddings satisfy
the exact triangle identities with the chain transition maps. -/
theorem exists_zigzag_successor
    [Nonempty cardinal.ord.ToType]
    {left right : cardinal.ord.ToType}
    (forward : ElementaryEmbedding
      (C.system.model left).toPrestructure
      (C.system.model right).toPrestructure) :
    ∃ (nextLeft nextRight : cardinal.ord.ToType)
      (hleft : left ≤ nextLeft) (hright : right ≤ nextRight)
      (backward : ElementaryEmbedding
        (C.system.model right).toPrestructure
        (C.system.model nextLeft).toPrestructure)
      (nextForward : ElementaryEmbedding
        (C.system.model nextLeft).toPrestructure
        (C.system.model nextRight).toPrestructure),
      backward.comp forward = C.system.map hleft ∧
      nextForward.comp backward = C.system.map hright := by
  let leftIdentity := ElementaryEmbedding.id
    (C.system.model left).toPrestructure
  obtain ⟨common, nextLeft, hforward, hidentity, hcommon,
      backwardExtension, hbackwardExtension⟩ :=
    C.exists_later_embedding_extending_pair forward leftIdentity
  let backward : ElementaryEmbedding
      (C.system.model right).toPrestructure
      (C.system.model nextLeft).toPrestructure :=
    backwardExtension.comp (C.system.map hforward)
  have hbackward : backward.comp forward =
      C.system.map (hidentity.trans hcommon) := by
    apply ElementaryEmbedding.ext
    intro sort value
    exact hbackwardExtension sort value
  let rightIdentity := ElementaryEmbedding.id
    (C.system.model right).toPrestructure
  obtain ⟨nextCommon, nextRight, hbackwardToCommon, hrightToCommon,
      hnextCommon, forwardExtension, hforwardExtension⟩ :=
    C.exists_later_embedding_extending_pair backward rightIdentity
  let nextForward : ElementaryEmbedding
      (C.system.model nextLeft).toPrestructure
      (C.system.model nextRight).toPrestructure :=
    forwardExtension.comp (C.system.map hbackwardToCommon)
  have hnextForward : nextForward.comp backward =
      C.system.map (hrightToCommon.trans hnextCommon) := by
    apply ElementaryEmbedding.ext
    intro sort value
    exact hforwardExtension sort value
  exact ⟨nextLeft, nextRight, hidentity.trans hcommon,
    hrightToCommon.trans hnextCommon, backward, nextForward,
    hbackward, hnextForward⟩

/-- A successor back-and-forth step whose two new selected stages also lie
above a prescribed recursion index.  This is the form needed to keep the
eventual stage selections inflationary. -/
theorem exists_zigzag_successor_above
    [Nonempty cardinal.ord.ToType]
    {left right : cardinal.ord.ToType}
    (bound : cardinal.ord.ToType)
    (forward : ElementaryEmbedding
      (C.system.model left).toPrestructure
      (C.system.model right).toPrestructure) :
    ∃ (nextLeft nextRight : cardinal.ord.ToType)
      (hleft : left ≤ nextLeft) (hright : right ≤ nextRight)
      (_hboundLeft : bound ≤ nextLeft) (_hboundRight : bound ≤ nextRight)
      (backward : ElementaryEmbedding
        (C.system.model right).toPrestructure
        (C.system.model nextLeft).toPrestructure)
      (nextForward : ElementaryEmbedding
        (C.system.model nextLeft).toPrestructure
        (C.system.model nextRight).toPrestructure),
      backward.comp forward = C.system.map hleft ∧
      nextForward.comp backward = C.system.map hright := by
  let leftIdentity := ElementaryEmbedding.id
    (C.system.model left).toPrestructure
  obtain ⟨common, nextLeft, hforward, hidentity, hboundCommon, hcommon,
      backwardExtension, hbackwardExtension⟩ :=
    C.exists_later_embedding_extending_pair_above bound forward leftIdentity
  let backward : ElementaryEmbedding
      (C.system.model right).toPrestructure
      (C.system.model nextLeft).toPrestructure :=
    backwardExtension.comp (C.system.map hforward)
  have hbackward : backward.comp forward =
      C.system.map (hidentity.trans hcommon) := by
    apply ElementaryEmbedding.ext
    intro sort value
    exact hbackwardExtension sort value
  let rightIdentity := ElementaryEmbedding.id
    (C.system.model right).toPrestructure
  obtain ⟨nextCommon, nextRight, hbackwardToCommon, hrightToCommon,
      hboundNextCommon, hnextCommon, forwardExtension, hforwardExtension⟩ :=
    C.exists_later_embedding_extending_pair_above bound backward rightIdentity
  let nextForward : ElementaryEmbedding
      (C.system.model nextLeft).toPrestructure
      (C.system.model nextRight).toPrestructure :=
    forwardExtension.comp (C.system.map hbackwardToCommon)
  have hnextForward : nextForward.comp backward =
      C.system.map (hrightToCommon.trans hnextCommon) := by
    apply ElementaryEmbedding.ext
    intro sort value
    exact hforwardExtension sort value
  exact ⟨nextLeft, nextRight, hidentity.trans hcommon,
    hrightToCommon.trans hnextCommon, hboundCommon.trans hcommon,
    hboundNextCommon.trans hnextCommon, backward, nextForward,
    hbackward, hnextForward⟩

end RegularSaturatedChain

/-- A source structure together with its elementary embedding into the union
of a regular saturated-successor chain. -/
structure RegularSaturatedChainExtension
    {L : Signature.{u, v, w}} (M : Structure.{u, v, w, x} L)
    (cardinal : Cardinal.{max u v w x}) where
  chain : RegularSaturatedChain.{u, v, w, x} L cardinal
  embedding : ElementaryEmbedding M.toPrestructure
    chain.unionStructure.toPrestructure

namespace RegularSaturatedChainExtension

variable {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
  {cardinal : Cardinal.{max u v w x}}
  (E : RegularSaturatedChainExtension M cardinal)

theorem isSaturated :
    IsSaturated E.chain.unionStructure.toPrestructure cardinal :=
  E.chain.unionStructure_isSaturated

end RegularSaturatedChainExtension

namespace HomogeneousChainConstruction

variable {L : Signature.{u, v, w}}

/-- The canonical regular chain whose successors are saturated above their
predecessors. -/
noncomputable def regularChain (M : Structure.{u, v, w, x} L)
    (cardinal : Cardinal.{max u v w x})
    (regular : cardinal.IsRegular) : RegularSaturatedChain L cardinal := by
  letI : Nonempty cardinal.ord.ToType :=
    Ordinal.nonempty_toType_iff.mpr regular.ord_pos.ne'
  letI : OrderBot cardinal.ord.ToType :=
    Ordinal.toTypeOrderBot regular.ord_pos.ne'
  letI : NoMaxOrder cardinal.ord.ToType :=
    Cardinal.noMaxOrder regular.aleph0_le
  let initial : Structure.{u, v, w, max u v w x} L :=
    Structure.universeLift.{u, v, w, x, max u v w} M
  let diagram := iterationFunctor cardinal.ord.ToType initial
  let system := ElementaryStructure.directedSystemOfFunctor diagram
  refine
    { regular := regular
      system := system
      laterSaturated := ?_ }
  intro i
  exact ⟨Order.succ i, Order.le_succ i,
    iterationFunctor_obj_succ_isSaturatedAbove initial i (not_isMax i)⟩

/-- The canonical saturated-successor chain is continuous at every nonzero
limit stage in the categorical sense required for the transfinite zigzag. -/
theorem regularChain_system_isWellOrderContinuous
    (M : Structure.{u, v, w, x} L)
    (cardinal : Cardinal.{max u v w x})
    (regular : cardinal.IsRegular) :
    (regularChain M cardinal regular).system.toFunctor.IsWellOrderContinuous := by
  letI : Nonempty cardinal.ord.ToType :=
    Ordinal.nonempty_toType_iff.mpr regular.ord_pos.ne'
  letI : OrderBot cardinal.ord.ToType :=
    Ordinal.toTypeOrderBot regular.ord_pos.ne'
  letI : NoMaxOrder cardinal.ord.ToType :=
    Cardinal.noMaxOrder regular.aleph0_le
  let initial : Structure.{u, v, w, max u v w x} L :=
    Structure.universeLift.{u, v, w, x, max u v w} M
  letI := ElementaryStructure.hasIterationOfShape.{u, v, w,
    max u v w x, max u v w x} (L := L) cardinal.ord.ToType
  change ((succStruct initial).iterationFunctor
    cardinal.ord.ToType).IsWellOrderContinuous
  infer_instance

/-- The canonical source embedding into the union of the regular saturated-
successor chain. -/
noncomputable def regularChainExtension
    (M : Structure.{u, v, w, x} L)
    (cardinal : Cardinal.{max u v w x})
    (regular : cardinal.IsRegular) :
    RegularSaturatedChainExtension M cardinal := by
  letI : Nonempty cardinal.ord.ToType :=
    Ordinal.nonempty_toType_iff.mpr regular.ord_pos.ne'
  letI : OrderBot cardinal.ord.ToType :=
    Ordinal.toTypeOrderBot regular.ord_pos.ne'
  letI : NoMaxOrder cardinal.ord.ToType :=
    Cardinal.noMaxOrder regular.aleph0_le
  let initial : Structure.{u, v, w, max u v w x} L :=
    Structure.universeLift.{u, v, w, x, max u v w} M
  let diagram := iterationFunctor cardinal.ord.ToType initial
  let system := ElementaryStructure.directedSystemOfFunctor diagram
  let chain : RegularSaturatedChain L cardinal :=
    { regular := regular
      system := system
      laterSaturated := fun i ↦
        ⟨Order.succ i, Order.le_succ i,
          iterationFunctor_obj_succ_isSaturatedAbove
            initial i (not_isMax i)⟩ }
  letI := ElementaryStructure.hasIterationOfShape.{u, v, w,
    max u v w x, max u v w x} (L := L) cardinal.ord.ToType
  let initialToBottom : ElementaryEmbedding initial.toPrestructure
      (diagram.obj ⊥).toPrestructure := by
    change ElementaryEmbedding initial.toPrestructure
      (((succStruct initial).iterationFunctor
        cardinal.ord.ToType).obj ⊥).toPrestructure
    exact ((succStruct initial)
      |>.iterationFunctorObjBotIso cardinal.ord.ToType).inv
  exact
    { chain := chain
      embedding :=
        (chain.system.stageElementaryEmbeddingToUnion ⊥).comp
          (initialToBottom.comp
            M.toPrestructure.universeLiftElementaryEmbedding) }

end HomogeneousChainConstruction

end

end ContinuousLogic
