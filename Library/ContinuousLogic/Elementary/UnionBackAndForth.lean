import ContinuousLogic.Elementary.DirectedColimits

/-!
# Coherent back-and-forth on an elementary chain

Coherent forward and backward embeddings along two inflationary monotone stage
selections descend through the elementary-colimit universal property to
elementary self-embeddings of the raw union.  The stagewise triangle identities
make the two union maps inverse, yielding an automorphism.

This module isolates the categorical limit argument in BBHU Proposition 7.12
from the separate transfinite construction of the coherent zigzag.
-/

namespace ContinuousLogic

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w x k

namespace ElementaryDirectedSystem

section Directed

variable {L : Signature.{u, v, w}} {ι : Type k} [Preorder ι]

/-- Regard an elementary directed system as a categorical diagram. -/
def toFunctor
    (C : ElementaryDirectedSystem.{u, v, w, x, k} L ι) :
    Functor ι (ElementaryStructure.{u, v, w, x} L) where
  obj i := C.model i
  map f := C.map (leOfHom f)
  map_id i := by
    apply ElementaryEmbedding.ext
    intro sort value
    exact C.map_self i sort value
  map_comp f g := by
    apply ElementaryEmbedding.ext
    intro sort value
    exact (C.map_map (leOfHom f) (leOfHom g) sort value).symm

@[simp]
theorem toFunctor_obj
    (C : ElementaryDirectedSystem.{u, v, w, x, k} L ι) (i : ι) :
    C.toFunctor.obj i = C.model i := rfl

@[simp]
theorem toFunctor_map
    (C : ElementaryDirectedSystem.{u, v, w, x, k} L ι)
    {i j : ι} (hij : i ≤ j) :
    C.toFunctor.map (homOfLE hij) = C.map hij := rfl

@[simp]
theorem toFunctor_directedSystemOfFunctor
    (F : Functor ι (ElementaryStructure.{u, v, w, x} L)) :
    (ElementaryStructure.directedSystemOfFunctor F).toFunctor = F := rfl

variable [IsDirectedOrder ι] [Nonempty ι]

/-- A compatible family of elementary embeddings out of every stage gives
an elementary embedding out of the raw union. -/
def unionDesc
    (C : ElementaryDirectedSystem.{u, v, w, max x k, k} L ι)
    (N : Structure.{u, v, w, max x k} L)
    (leg : ∀ i, ElementaryEmbedding (C.model i).toPrestructure N.toPrestructure)
    (naturality : ∀ {i j : ι} (hij : i ≤ j),
      (leg j).comp (C.map hij) = leg i) :
    ElementaryEmbedding C.unionSubstructure.toPrestructure N.toPrestructure := by
  let diagram := C.toFunctor
  let cocone : Cocone diagram :=
    { pt := N
      ι :=
        { app := leg
          naturality := by
            intro i j f
            exact naturality (leOfHom f) } }
  exact ElementaryStructure.unionDesc diagram cocone

theorem unionDesc_comp_stage
    (C : ElementaryDirectedSystem.{u, v, w, max x k, k} L ι)
    (N : Structure.{u, v, w, max x k} L)
    (leg : ∀ i, ElementaryEmbedding (C.model i).toPrestructure N.toPrestructure)
    (naturality : ∀ {i j : ι} (hij : i ≤ j),
      (leg j).comp (C.map hij) = leg i)
    (i : ι) :
    (C.unionDesc N leg naturality).comp
        (C.stageElementaryEmbeddingToUnion i) = leg i := by
  let diagram := C.toFunctor
  let cocone : Cocone diagram :=
    { pt := N
      ι :=
        { app := leg
          naturality := by
            intro i j f
            exact naturality (leOfHom f) } }
  change (ElementaryStructure.unionCocone diagram).ι.app i ≫
      ElementaryStructure.unionDesc diagram cocone = cocone.ι.app i
  exact ElementaryStructure.unionCoconeIsColimit diagram |>.fac cocone i

end Directed

section Limit

variable {L : Signature.{u, v, w}} {ι : Type k} [LinearOrder ι]

/-- At a nonzero limit stage of a well-order-continuous elementary system, a
compatible family of elementary embeddings from all earlier stages descends
to an elementary embedding from the limit stage. -/
def limitDesc
    (C : ElementaryDirectedSystem.{u, v, w, max x k, k} L ι)
    [C.toFunctor.IsWellOrderContinuous]
    {j : ι} (hj : Order.IsSuccLimit j)
    (N : Structure.{u, v, w, max x k} L)
    (leg : ∀ i : Set.Iio j, ElementaryEmbedding
      (C.model i).toPrestructure N.toPrestructure)
    (naturality : ∀ {i i' : Set.Iio j} (hii' : i ≤ i'),
      (leg i').comp (C.map hii') = leg i) :
    ElementaryEmbedding (C.model j).toPrestructure N.toPrestructure := by
  let diagram := (Set.principalSegIio j).monotone.functor ⋙ C.toFunctor
  let cocone : Cocone diagram :=
    { pt := N
      ι :=
        { app := leg
          naturality := by
            intro i i' f
            exact naturality (leOfHom f) } }
  exact (C.toFunctor.isColimitOfIsWellOrderContinuous j hj).desc cocone

/-- The limit-stage descent agrees with every earlier compatible leg. -/
theorem limitDesc_comp
    (C : ElementaryDirectedSystem.{u, v, w, max x k, k} L ι)
    [C.toFunctor.IsWellOrderContinuous]
    {j : ι} (hj : Order.IsSuccLimit j)
    (N : Structure.{u, v, w, max x k} L)
    (leg : ∀ i : Set.Iio j, ElementaryEmbedding
      (C.model i).toPrestructure N.toPrestructure)
    (naturality : ∀ {i i' : Set.Iio j} (hii' : i ≤ i'),
      (leg i').comp (C.map hii') = leg i)
    (i : Set.Iio j) :
    (C.limitDesc hj N leg naturality).comp (C.map i.property.le) = leg i := by
  let diagram := (Set.principalSegIio j).monotone.functor ⋙ C.toFunctor
  let cocone : Cocone diagram :=
    { pt := N
      ι :=
        { app := leg
          naturality := by
            intro i i' f
            exact naturality (leOfHom f) } }
  exact (C.toFunctor.isColimitOfIsWellOrderContinuous j hj).fac cocone i

end Limit

section BackAndForthConstruction

variable {L : Signature.{u, v, w}} {ι : Type k}
  [LinearOrder ι] [SuccOrder ι]

/-- Coherent alternating embeddings along two cofinal stage selections. -/
structure BackAndForth
    (C : ElementaryDirectedSystem.{u, v, w, max x k, k} L ι) where
  left : ι → ι
  right : ι → ι
  le_left : ∀ i, i ≤ left i
  le_right : ∀ i, i ≤ right i
  left_monotone : Monotone left
  right_monotone : Monotone right
  forward : ∀ i, ElementaryEmbedding
    (C.model (left i)).toPrestructure (C.model (right i)).toPrestructure
  backward : ∀ i, ElementaryEmbedding
    (C.model (right i)).toPrestructure
      (C.model (left (Order.succ i))).toPrestructure
  forward_naturality : ∀ {i j} (hij : i ≤ j),
    (C.map (right_monotone hij)).comp (forward i) =
      (forward j).comp (C.map (left_monotone hij))
  backward_naturality : ∀ {i j} (hij : i ≤ j),
    (C.map (left_monotone (Order.succ_le_succ hij))).comp (backward i) =
      (backward j).comp (C.map (right_monotone hij))
  forward_backward : ∀ i,
    (backward i).comp (forward i) =
      C.map (left_monotone (Order.le_succ i))
  backward_forward : ∀ i,
    (forward (Order.succ i)).comp (backward i) =
      C.map (right_monotone (Order.le_succ i))

namespace BackAndForth

variable [Nonempty ι]
  {C : ElementaryDirectedSystem.{u, v, w, max x k, k} L ι}
  (B : C.BackAndForth)

/-- The forward maps followed by the chain inclusions form a cocone on the
original system. -/
def forwardLeg (i : ι) : ElementaryEmbedding
    (C.model i).toPrestructure C.unionSubstructure.toPrestructure :=
  (C.stageElementaryEmbeddingToUnion (B.right i)).comp
    ((B.forward i).comp (C.map (B.le_left i)))

theorem forwardLeg_naturality {i j : ι} (hij : i ≤ j) :
    (B.forwardLeg j).comp (C.map hij) = B.forwardLeg i := by
  apply ElementaryEmbedding.ext
  intro sort value
  change C.stageEmbeddingToUnion (B.right j) sort
      (B.forward j sort
        (C.map (B.le_left j) sort (C.map hij sort value))) =
    C.stageEmbeddingToUnion (B.right i) sort
      (B.forward i sort (C.map (B.le_left i) sort value))
  have hleft : C.map (B.le_left j) sort (C.map hij sort value) =
      C.map (B.left_monotone hij) sort
        (C.map (B.le_left i) sort value) := by
    rw [C.map_map hij (B.le_left j),
      C.map_map (B.le_left i) (B.left_monotone hij)]
  rw [hleft]
  have hforward := congrArg
    (fun f : ElementaryEmbedding
        (C.model (B.left i)).toPrestructure
        (C.model (B.right j)).toPrestructure ↦
      f sort (C.map (B.le_left i) sort value))
    (B.forward_naturality hij)
  change C.map (B.right_monotone hij) sort
      (B.forward i sort (C.map (B.le_left i) sort value)) =
    B.forward j sort
      (C.map (B.left_monotone hij) sort
        (C.map (B.le_left i) sort value)) at hforward
  rw [← hforward]
  exact C.stageEmbeddingToUnion_map (B.right_monotone hij) sort
    (B.forward i sort (C.map (B.le_left i) sort value))

/-- The backward maps followed by the chain inclusions form a cocone on the
original system. -/
def backwardLeg (i : ι) : ElementaryEmbedding
    (C.model i).toPrestructure C.unionSubstructure.toPrestructure :=
  (C.stageElementaryEmbeddingToUnion (B.left (Order.succ i))).comp
    ((B.backward i).comp (C.map (B.le_right i)))

theorem backwardLeg_naturality {i j : ι} (hij : i ≤ j) :
    (B.backwardLeg j).comp (C.map hij) = B.backwardLeg i := by
  apply ElementaryEmbedding.ext
  intro sort value
  change C.stageEmbeddingToUnion (B.left (Order.succ j)) sort
      (B.backward j sort
        (C.map (B.le_right j) sort (C.map hij sort value))) =
    C.stageEmbeddingToUnion (B.left (Order.succ i)) sort
      (B.backward i sort (C.map (B.le_right i) sort value))
  have hright : C.map (B.le_right j) sort (C.map hij sort value) =
      C.map (B.right_monotone hij) sort
        (C.map (B.le_right i) sort value) := by
    rw [C.map_map hij (B.le_right j),
      C.map_map (B.le_right i) (B.right_monotone hij)]
  rw [hright]
  have hbackward := congrArg
    (fun f : ElementaryEmbedding
        (C.model (B.right i)).toPrestructure
        (C.model (B.left (Order.succ j))).toPrestructure ↦
      f sort (C.map (B.le_right i) sort value))
    (B.backward_naturality hij)
  change C.map (B.left_monotone (Order.succ_le_succ hij)) sort
      (B.backward i sort (C.map (B.le_right i) sort value)) =
    B.backward j sort
      (C.map (B.right_monotone hij) sort
        (C.map (B.le_right i) sort value)) at hbackward
  rw [← hbackward]
  exact C.stageEmbeddingToUnion_map
    (B.left_monotone (Order.succ_le_succ hij)) sort
    (B.backward i sort (C.map (B.le_right i) sort value))

/-- The elementary self-embedding of the union induced by the coherent
forward half of the zigzag. -/
def forwardUnion : ElementaryEmbedding
    C.unionSubstructure.toPrestructure C.unionSubstructure.toPrestructure :=
  C.unionDesc C.unionSubstructure.toStructure B.forwardLeg
    (fun {_ _} hij ↦ B.forwardLeg_naturality hij)

/-- The elementary self-embedding of the union induced by the coherent
backward half of the zigzag. -/
def backwardUnion : ElementaryEmbedding
    C.unionSubstructure.toPrestructure C.unionSubstructure.toPrestructure :=
  C.unionDesc C.unionSubstructure.toStructure B.backwardLeg
    (fun {_ _} hij ↦ B.backwardLeg_naturality hij)

theorem forwardUnion_comp_stage (i : ι) :
    ElementaryEmbedding.comp (BackAndForth.forwardUnion B)
        (C.stageElementaryEmbeddingToUnion i) =
      B.forwardLeg i :=
  C.unionDesc_comp_stage C.unionSubstructure.toStructure B.forwardLeg
    (fun {_ _} hij ↦ B.forwardLeg_naturality hij) i

theorem backwardUnion_comp_stage (i : ι) :
    ElementaryEmbedding.comp (BackAndForth.backwardUnion B)
        (C.stageElementaryEmbeddingToUnion i) =
      B.backwardLeg i :=
  C.unionDesc_comp_stage C.unionSubstructure.toStructure B.backwardLeg
    (fun {_ _} hij ↦ B.backwardLeg_naturality hij) i

theorem forwardLeg_left (i : ι) :
    B.forwardLeg (B.left i) =
      (C.stageElementaryEmbeddingToUnion (B.right i)).comp (B.forward i) := by
  apply ElementaryEmbedding.ext
  intro sort value
  change C.stageEmbeddingToUnion (B.right (B.left i)) sort
      (B.forward (B.left i) sort
        (C.map (B.le_left (B.left i)) sort value)) =
    C.stageEmbeddingToUnion (B.right i) sort (B.forward i sort value)
  have hleft : C.map (B.le_left (B.left i)) sort value =
      C.map (B.left_monotone (B.le_left i)) sort value := rfl
  rw [hleft]
  have hforward := congrArg
    (fun f : ElementaryEmbedding
        (C.model (B.left i)).toPrestructure
        (C.model (B.right (B.left i))).toPrestructure ↦ f sort value)
    (B.forward_naturality (B.le_left i))
  change C.map (B.right_monotone (B.le_left i)) sort
      (B.forward i sort value) =
    B.forward (B.left i) sort
      (C.map (B.left_monotone (B.le_left i)) sort value) at hforward
  rw [← hforward]
  exact C.stageEmbeddingToUnion_map
    (B.right_monotone (B.le_left i)) sort (B.forward i sort value)

theorem backwardLeg_right (i : ι) :
    B.backwardLeg (B.right i) =
      (C.stageElementaryEmbeddingToUnion (B.left (Order.succ i))).comp
        (B.backward i) := by
  apply ElementaryEmbedding.ext
  intro sort value
  change C.stageEmbeddingToUnion (B.left (Order.succ (B.right i))) sort
      (B.backward (B.right i) sort
        (C.map (B.le_right (B.right i)) sort value)) =
    C.stageEmbeddingToUnion (B.left (Order.succ i)) sort
      (B.backward i sort value)
  have hright : C.map (B.le_right (B.right i)) sort value =
      C.map (B.right_monotone (B.le_right i)) sort value := rfl
  rw [hright]
  have hbackward := congrArg
    (fun f : ElementaryEmbedding
        (C.model (B.right i)).toPrestructure
        (C.model (B.left (Order.succ (B.right i)))).toPrestructure ↦
      f sort value)
    (B.backward_naturality (B.le_right i))
  change C.map
      (B.left_monotone (Order.succ_le_succ (B.le_right i))) sort
        (B.backward i sort value) =
    B.backward (B.right i) sort
      (C.map (B.right_monotone (B.le_right i)) sort value) at hbackward
  rw [← hbackward]
  exact C.stageEmbeddingToUnion_map
    (B.left_monotone (Order.succ_le_succ (B.le_right i))) sort
    (B.backward i sort value)

theorem forwardUnion_apply_stage (i : ι) (sort : L.SortType)
    (value : (C.model i).Carrier sort) :
    BackAndForth.forwardUnion B sort
        (C.stageElementaryEmbeddingToUnion i sort value) =
      B.forwardLeg i sort value := by
  exact congrArg (fun f : ElementaryEmbedding
      (C.model i).toPrestructure C.unionSubstructure.toPrestructure ↦
    f sort value) (B.forwardUnion_comp_stage i)

theorem backwardUnion_apply_stage (i : ι) (sort : L.SortType)
    (value : (C.model i).Carrier sort) :
    BackAndForth.backwardUnion B sort
        (C.stageElementaryEmbeddingToUnion i sort value) =
      B.backwardLeg i sort value := by
  exact congrArg (fun f : ElementaryEmbedding
      (C.model i).toPrestructure C.unionSubstructure.toPrestructure ↦
    f sort value) (B.backwardUnion_comp_stage i)

theorem backwardUnion_forwardUnion_apply_stage (i : ι)
    (sort : L.SortType) (value : (C.model i).Carrier sort) :
    BackAndForth.backwardUnion B sort
        (BackAndForth.forwardUnion B sort
          (C.stageElementaryEmbeddingToUnion i sort value)) =
      C.stageElementaryEmbeddingToUnion i sort value := by
  rw [B.forwardUnion_apply_stage i sort value]
  change BackAndForth.backwardUnion B sort
      (C.stageElementaryEmbeddingToUnion (B.right i) sort
        (B.forward i sort (C.map (B.le_left i) sort value))) = _
  rw [B.backwardUnion_apply_stage (B.right i) sort]
  have hleg := congrArg
    (fun f : ElementaryEmbedding
        (C.model (B.right i)).toPrestructure
        C.unionSubstructure.toPrestructure ↦
      f sort (B.forward i sort (C.map (B.le_left i) sort value)))
    (B.backwardLeg_right i)
  have htriangle := congrArg
    (fun f : ElementaryEmbedding
        (C.model (B.left i)).toPrestructure
        (C.model (B.left (Order.succ i))).toPrestructure ↦
      f sort (C.map (B.le_left i) sort value))
    (B.forward_backward i)
  calc
    B.backwardLeg (B.right i) sort
        (B.forward i sort (C.map (B.le_left i) sort value)) =
      C.stageEmbeddingToUnion (B.left (Order.succ i)) sort
        (B.backward i sort
          (B.forward i sort (C.map (B.le_left i) sort value))) := hleg
    _ = C.stageEmbeddingToUnion (B.left (Order.succ i)) sort
        (C.map (B.left_monotone (Order.le_succ i)) sort
          (C.map (B.le_left i) sort value)) := congrArg
      (C.stageEmbeddingToUnion (B.left (Order.succ i)) sort) htriangle
    _ = C.stageEmbeddingToUnion (B.left i) sort
        (C.map (B.le_left i) sort value) :=
      C.stageEmbeddingToUnion_map
        (B.left_monotone (Order.le_succ i)) sort
        (C.map (B.le_left i) sort value)
    _ = C.stageElementaryEmbeddingToUnion i sort value :=
      C.stageEmbeddingToUnion_map (B.le_left i) sort value

theorem forwardUnion_backwardUnion_apply_stage (i : ι)
    (sort : L.SortType) (value : (C.model i).Carrier sort) :
    BackAndForth.forwardUnion B sort
        (BackAndForth.backwardUnion B sort
          (C.stageElementaryEmbeddingToUnion i sort value)) =
      C.stageElementaryEmbeddingToUnion i sort value := by
  rw [B.backwardUnion_apply_stage i sort value]
  change BackAndForth.forwardUnion B sort
      (C.stageElementaryEmbeddingToUnion (B.left (Order.succ i)) sort
        (B.backward i sort (C.map (B.le_right i) sort value))) = _
  rw [B.forwardUnion_apply_stage (B.left (Order.succ i)) sort]
  have hleg := congrArg
    (fun f : ElementaryEmbedding
        (C.model (B.left (Order.succ i))).toPrestructure
        C.unionSubstructure.toPrestructure ↦
      f sort (B.backward i sort (C.map (B.le_right i) sort value)))
    (B.forwardLeg_left (Order.succ i))
  have htriangle := congrArg
    (fun f : ElementaryEmbedding
        (C.model (B.right i)).toPrestructure
        (C.model (B.right (Order.succ i))).toPrestructure ↦
      f sort (C.map (B.le_right i) sort value))
    (B.backward_forward i)
  calc
    B.forwardLeg (B.left (Order.succ i)) sort
        (B.backward i sort (C.map (B.le_right i) sort value)) =
      C.stageEmbeddingToUnion (B.right (Order.succ i)) sort
        (B.forward (Order.succ i) sort
          (B.backward i sort (C.map (B.le_right i) sort value))) := hleg
    _ = C.stageEmbeddingToUnion (B.right (Order.succ i)) sort
        (C.map (B.right_monotone (Order.le_succ i)) sort
          (C.map (B.le_right i) sort value)) := congrArg
      (C.stageEmbeddingToUnion (B.right (Order.succ i)) sort) htriangle
    _ = C.stageEmbeddingToUnion (B.right i) sort
        (C.map (B.le_right i) sort value) :=
      C.stageEmbeddingToUnion_map
        (B.right_monotone (Order.le_succ i)) sort
        (C.map (B.le_right i) sort value)
    _ = C.stageElementaryEmbeddingToUnion i sort value :=
      C.stageEmbeddingToUnion_map (B.le_right i) sort value

theorem backwardUnion_comp_forwardUnion :
    (BackAndForth.backwardUnion B).comp
        (BackAndForth.forwardUnion B) =
      ElementaryEmbedding.id C.unionSubstructure.toPrestructure := by
  apply ElementaryEmbedding.ext
  intro sort value
  obtain ⟨stage, source, hsource⟩ := value.property
  have hvalue : C.stageElementaryEmbeddingToUnion stage sort source = value := by
    apply Subtype.ext
    exact hsource
  rw [← hvalue]
  exact B.backwardUnion_forwardUnion_apply_stage stage sort source

theorem forwardUnion_comp_backwardUnion :
    (BackAndForth.forwardUnion B).comp
        (BackAndForth.backwardUnion B) =
      ElementaryEmbedding.id C.unionSubstructure.toPrestructure := by
  apply ElementaryEmbedding.ext
  intro sort value
  obtain ⟨stage, source, hsource⟩ := value.property
  have hvalue : C.stageElementaryEmbeddingToUnion stage sort source = value := by
    apply Subtype.ext
    exact hsource
  rw [← hvalue]
  exact B.forwardUnion_backwardUnion_apply_stage stage sort source

/-- A coherent stagewise back-and-forth induces an automorphism of the raw
elementary union. -/
def unionIsomorphism : Isomorphism
    C.unionSubstructure.toPrestructure C.unionSubstructure.toPrestructure where
  toEmbedding := (BackAndForth.forwardUnion B).toEmbedding
  bijective := by
    intro sort
    constructor
    · exact Embedding.injective
        (M := C.unionSubstructure.toStructure)
        (N := C.unionSubstructure.toStructure)
        (BackAndForth.forwardUnion B).toEmbedding sort
    · intro value
      refine ⟨BackAndForth.backwardUnion B sort value, ?_⟩
      have h := congrArg
        (fun f : ElementaryEmbedding
            C.unionSubstructure.toPrestructure
            C.unionSubstructure.toPrestructure ↦ f sort value)
        B.forwardUnion_comp_backwardUnion
      exact h

/-- The induced union automorphism maps a represented stage pair whenever the
forward stage embedding maps the corresponding transported pair. -/
theorem unionIsomorphism_apply_stage_eq
    (i : ι) (sort : L.SortType)
    (source target : (C.model i).Carrier sort)
    (hmap : B.forward i sort (C.map (B.le_left i) sort source) =
      C.map (B.le_right i) sort target) :
    B.unionIsomorphism sort
        (C.stageElementaryEmbeddingToUnion i sort source) =
      C.stageElementaryEmbeddingToUnion i sort target := by
  change BackAndForth.forwardUnion B sort
      (C.stageElementaryEmbeddingToUnion i sort source) = _
  rw [B.forwardUnion_apply_stage i sort source]
  change C.stageEmbeddingToUnion (B.right i) sort
      (B.forward i sort (C.map (B.le_left i) sort source)) = _
  rw [hmap]
  exact C.stageEmbeddingToUnion_map (B.le_right i) sort target

end BackAndForth

end BackAndForthConstruction

end ElementaryDirectedSystem

end

end ContinuousLogic
