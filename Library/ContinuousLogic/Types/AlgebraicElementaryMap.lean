import ContinuousLogic.Types.AlgebraicTransitivity

/-!
# Elementary maps and algebraic closure

This module formalizes BBHU Proposition 10.12, following the universal-domain
proof of Henson--Téllez Proposition 2.7.  An elementary map between arbitrary
many-sorted parameter subsets is placed inside one explicit universal domain,
where strong homogeneity extends it to an automorphism.  Exact BBHU
Proposition 10.5 transport then restricts that automorphism to an elementary
map between algebraic closures.  If the original map is sortwise surjective,
the restricted map is sortwise surjective as well.
-/

namespace ContinuousLogic

noncomputable section

open Set Cardinal

universe u v w x y z

/-- An elementary map between two many-sorted parameter subsets. -/
structure ElementaryMap
    {L : Signature.{u, v, w}}
    (M : Structure.{u, v, w, x} L) (N : Structure.{u, v, w, y} L)
    (A : ∀ sort, Set (M.Carrier sort))
    (B : ∀ sort, Set (N.Carrier sort)) where
  toFun : ∀ sort, A sort → B sort
  sameType : ParameterInterpretationsHaveSameType
    M.toPrestructure N.toPrestructure
    (fun _ name ↦ name.1) (fun sort name ↦ (toFun sort name).1)

namespace ElementaryMap

variable {L : Signature.{u, v, w}}
  {M : Structure.{u, v, w, x} L} {N : Structure.{u, v, w, y} L}
  {A : ∀ sort, Set (M.Carrier sort)}
  {B : ∀ sort, Set (N.Carrier sort)}

instance : CoeFun (ElementaryMap M N A B)
    (fun _ ↦ ∀ sort, A sort → B sort) :=
  ⟨ElementaryMap.toFun⟩

@[ext]
theorem ext {first second : ElementaryMap M N A B}
    (h : ∀ sort name, first sort name = second sort name) :
    first = second := by
  cases first with
  | mk firstFun firstType =>
      cases second with
      | mk secondFun secondType =>
          congr
          funext sort name
          exact h sort name

/-- The identity elementary map on a many-sorted parameter family. -/
def id : ElementaryMap M M A A where
  toFun := fun _ name ↦ name
  sameType := by
    intro arity domain formula names
    rfl

/-- Composition of elementary maps between parameter families. -/
def comp
    {P : Structure.{u, v, w, z} L}
    {C : ∀ sort, Set (P.Carrier sort)}
    (second : ElementaryMap N P B C) (first : ElementaryMap M N A B) :
    ElementaryMap M P A C where
  toFun := fun sort name ↦ second sort (first sort name)
  sameType := by
    intro arity domain formula names
    exact (first.sameType formula names).trans
      (second.sameType formula (fun i ↦ first (domain i) (names i)))

/-- Every elementary map is injective on each sort. -/
theorem injective (map : ElementaryMap M N A B) (sort : L.SortType) :
    Function.Injective (map sort) := by
  intro left right htarget
  apply Subtype.ext
  let domain : Context L 2 := fun _ ↦ sort
  let names : Assignment (fun parameterSort ↦ A parameterSort) domain :=
    fun i ↦ Fin.cases left (fun _ ↦ right) i
  let formula : Formula L domain :=
    .distance (.variable (.ofIndex 0)) (.variable (.ofIndex 1))
  have hvalue := map.sameType formula names
  have hnormalized : normalizedDistance M.toPrestructure sort left.1 right.1 =
      normalizedDistance N.toPrestructure sort
        (map sort left).1 (map sort right).1 := by
    simpa only [formula, names, Formula.realize, Term.realize,
      Context.Variable.lookup, Fin.cases_zero, Fin.cases_succ,
      domain] using hvalue
  have hdistance := (normalizedDistance_eq_iff_nndist_eq
    M.toPrestructure N.toPrestructure sort left.1 right.1
      (map sort left).1 (map sort right).1).mp hnormalized
  apply M.eq_of_nndist_eq_zero
  rw [hdistance, htarget, nndist_self]

/-- Sortwise surjectivity for an elementary map. -/
def IsSurjective (map : ElementaryMap M N A B) : Prop :=
  ∀ sort, Function.Surjective (map sort)

theorem bijective_of_isSurjective (map : ElementaryMap M N A B)
    (hsurjective : map.IsSurjective) (sort : L.SortType) :
    Function.Bijective (map sort) :=
  ⟨map.injective sort, hsurjective sort⟩

/-- An elementary map forces its ambient structures to be elementarily
equivalent, including when the named subsets are empty. -/
theorem elementarilyEquivalent (map : ElementaryMap M N A B) :
    ElementarilyEquivalent M.toPrestructure N.toPrestructure := by
  intro sentence
  let names : Assignment (fun sort ↦ A sort) (Context.empty L) :=
    fun i ↦ Fin.elim0 i
  have hvalue := map.sameType sentence names
  have hsourceAssignment :
      ((fun i ↦ (names i).1) : M.toPrestructure.Assignment
        (Context.empty L)) = (fun i ↦ Fin.elim0 i) :=
    Subsingleton.elim _ _
  have htargetAssignment :
      ((fun i ↦ (map (Context.empty L i) (names i)).1) :
        N.toPrestructure.Assignment (Context.empty L)) =
          (fun i ↦ Fin.elim0 i) :=
    Subsingleton.elim _ _
  rw [hsourceAssignment, htargetAssignment] at hvalue
  exact hvalue

/-- Two structures related by an elementary map embed into one explicit
universal domain in such a way that an automorphism extends the map. -/
theorem exists_commonUniversalDomain_automorphism
    (map : ElementaryMap M N A B) :
    ∃ (P : Structure.{u, v, w, max u v w x y} L)
      (sourceEmbedding : ElementaryEmbedding M.toPrestructure P.toPrestructure)
      (targetEmbedding : ElementaryEmbedding N.toPrestructure P.toPrestructure)
      (automorphism : Isomorphism P.toPrestructure P.toPrestructure),
      (∀ sort, CompleteSpace (P.Carrier sort)) ∧
        ∀ sort (name : A sort),
          automorphism sort (sourceEmbedding sort name.1) =
            targetEmbedding sort (map sort name).1 := by
  let MLift : Structure.{u, v, w, max u v w x y} L :=
    Structure.universeLift.{u, v, w, x, max u v w x y} M
  let NLift : Structure.{u, v, w, max u v w x y} L :=
    Structure.universeLift.{u, v, w, y, max u v w x y} N
  let sourceLift : ElementaryEmbedding M.toPrestructure MLift.toPrestructure :=
    Prestructure.universeLiftElementaryEmbedding M.toPrestructure
  let targetLift : ElementaryEmbedding N.toPrestructure NLift.toPrestructure :=
    Prestructure.universeLiftElementaryEmbedding N.toPrestructure
  let sourceCardinality : Cardinal.{max u v w x y} :=
    #(Σ sort, ElementaryEmbedding.LiftedSourceNames.{u, v, w,
      max u v w x y, max u v w x y} MLift.toPrestructure sort)
  let targetCardinality : Cardinal.{max u v w x y} :=
    #(Σ sort, ElementaryEmbedding.LiftedSourceNames.{u, v, w,
      max u v w x y, max u v w x y} NLift.toPrestructure sort)
  let bound : Cardinal.{max u v w x y} :=
    max ℵ₁ (max sourceCardinality targetCardinality)
  let kappa : Cardinal.{max u v w x y} := Order.succ bound
  have halephOne : ℵ₁ ≤ kappa :=
    (le_max_left ℵ₁ (max sourceCardinality targetCardinality)).trans
      (Order.le_succ bound)
  have hinfinite : ℵ₀ ≤ kappa :=
    Cardinal.aleph0_lt_aleph_one.le.trans halephOne
  have hsourceCardinality : sourceCardinality < kappa :=
    ((le_max_left sourceCardinality targetCardinality).trans
      (le_max_right ℵ₁ (max sourceCardinality targetCardinality))).trans_lt
        (Order.lt_succ bound)
  have htargetCardinality : targetCardinality < kappa :=
    ((le_max_right sourceCardinality targetCardinality).trans
      (le_max_right ℵ₁ (max sourceCardinality targetCardinality))).trans_lt
        (Order.lt_succ bound)
  let theory := Theory.completeTheory MLift.toPrestructure
  let U := HomogeneousChainConstruction.universalDomain MLift theory
    (Theory.models_completeTheory MLift.toPrestructure) kappa hinfinite
  let sourceLiftEmbedding :=
    HomogeneousChainConstruction.universalDomainEmbedding MLift theory
      (Theory.models_completeTheory MLift.toPrestructure) kappa hinfinite
  have hliftsEquivalent : ElementarilyEquivalent
      MLift.toPrestructure NLift.toPrestructure := by
    intro sentence
    calc
      Formula.sentenceValue sentence MLift.toPrestructure =
          Formula.sentenceValue sentence M.toPrestructure :=
        (sourceLift.sentenceValue_eq sentence).symm
      _ = Formula.sentenceValue sentence N.toPrestructure :=
        map.elementarilyEquivalent sentence
      _ = Formula.sentenceValue sentence NLift.toPrestructure :=
        targetLift.sentenceValue_eq sentence
  have htargetEquivalent : ElementarilyEquivalent
      NLift.toPrestructure U.model.toPrestructure := by
    intro sentence
    exact (hliftsEquivalent sentence).symm.trans
      (sourceLiftEmbedding.sentenceValue_eq sentence)
  let targetLiftEmbedding : ElementaryEmbedding
      NLift.toPrestructure U.model.toPrestructure :=
    Classical.choice
      (U.isUniversal NLift htargetEquivalent
        (by simpa only [targetCardinality] using htargetCardinality))
  let sourceEmbedding : ElementaryEmbedding
      M.toPrestructure U.model.toPrestructure :=
    sourceLiftEmbedding.comp sourceLift
  let targetEmbedding : ElementaryEmbedding
      N.toPrestructure U.model.toPrestructure :=
    targetLiftEmbedding.comp targetLift
  let Parameters := fun sort ↦ ULift.{max u v w x y} (A sort)
  let parameterCode :
      (Σ sort, Parameters sort) →
        (Σ sort, ElementaryEmbedding.LiftedSourceNames.{u, v, w,
          max u v w x y, max u v w x y}
            MLift.toPrestructure sort) := fun name ↦
    ⟨name.1, ULift.up (ULift.up name.2.down.1)⟩
  have hparameterCode : Function.Injective parameterCode := by
    rintro ⟨leftSort, leftName⟩ ⟨rightSort, rightName⟩ heq
    have hsort : leftSort = rightSort := congrArg Sigma.fst heq
    subst rightSort
    have hvalue : ULift.up (ULift.up leftName.down.1) =
        ULift.up (ULift.up rightName.down.1) :=
      eq_of_heq (Sigma.ext_iff.mp heq).2
    have hname : leftName = rightName :=
      ULift.down_injective (Subtype.ext
        (ULift.up_injective (ULift.up_injective hvalue)))
    subst rightName
    rfl
  have hparameters : #(Σ sort, Parameters sort) < kappa :=
    (Cardinal.mk_le_of_injective hparameterCode).trans_lt
      (by simpa only [sourceCardinality] using hsourceCardinality)
  let source : ∀ sort, Parameters sort → U.model.Carrier sort :=
    fun sort name ↦ sourceEmbedding sort name.down.1
  let target : ∀ sort, Parameters sort → U.model.Carrier sort :=
    fun sort name ↦ targetEmbedding sort (map sort name.down).1
  have hsame : ParameterInterpretationsHaveSameType
      U.model.toPrestructure U.model.toPrestructure source target := by
    intro arity domain formula names
    calc
      formula.realize U.model.toPrestructure (fun i ↦
          source (domain i) (names i)) =
          formula.realize M.toPrestructure (fun i ↦ (names i).down.1) :=
        (sourceEmbedding.map_formula formula
          (fun i ↦ (names i).down.1)).symm
      _ = formula.realize N.toPrestructure (fun i ↦
          (map (domain i) (names i).down).1) :=
        map.sameType formula (fun i ↦ (names i).down)
      _ = formula.realize U.model.toPrestructure (fun i ↦
          target (domain i) (names i)) :=
        targetEmbedding.map_formula formula
          (fun i ↦ (map (domain i) (names i).down).1)
  obtain ⟨automorphism, hautomorphism⟩ :=
    U.stronglyHomogeneous Parameters hparameters source target hsame
  exact ⟨U.model, sourceEmbedding, targetEmbedding, automorphism,
    fun sort ↦ U.saturated.completeSpace_carrier halephOne sort,
    fun sort name ↦ hautomorphism sort (ULift.up name)⟩

/-- BBHU Proposition 10.12: every elementary map extends to the algebraic
closures of its source and target parameter families. -/
theorem exists_algebraicClosure_extension
    (map : ElementaryMap M N A B)
    [∀ sort, CompleteSpace (M.Carrier sort)]
    [∀ sort, CompleteSpace (N.Carrier sort)] :
    ∃ extension : ElementaryMap M N (algebraicClosure M A)
        (algebraicClosure N B),
      (∀ sort (name : A sort),
          extension sort
              ⟨name.1, subset_algebraicClosure M A sort name.2⟩ =
            ⟨(map sort name).1,
              subset_algebraicClosure N B sort (map sort name).2⟩) ∧
        (map.IsSurjective → extension.IsSurjective) := by
  obtain ⟨P, sourceEmbedding, targetEmbedding, automorphism,
      hcomplete, hautomorphism⟩ :=
    map.exists_commonUniversalDomain_automorphism
  letI : ∀ sort, CompleteSpace (P.Carrier sort) := hcomplete
  let automorphismEmbedding : ElementaryEmbedding
      P.toPrestructure P.toPrestructure :=
    ElementaryEmbedding.ofIsomorphism automorphism
  have hbaseImage : ∀ sort,
      automorphismEmbedding.parameterImage
          (sourceEmbedding.parameterImage A) sort ⊆
        targetEmbedding.parameterImage B sort := by
    intro sort image himage
    obtain ⟨sourceImage, ⟨source, hsource, rfl⟩, rfl⟩ := himage
    let name : A sort := ⟨source, hsource⟩
    refine ⟨(map sort name).1, (map sort name).2, ?_⟩
    exact (hautomorphism sort name).symm
  have htargetMem : ∀ sort
      (point : algebraicClosure M A sort),
      automorphism sort (sourceEmbedding sort point.1) ∈
        targetEmbedding.parameterImage (algebraicClosure N B) sort := by
    intro sort point
    change automorphism sort (sourceEmbedding sort point.1) ∈
      targetEmbedding sort '' algebraicClosure N B sort
    rw [targetEmbedding.parameterImage_algebraicClosure B sort]
    apply algebraicClosure_mono P hbaseImage sort
    apply automorphismEmbedding.map_mem_algebraicClosure
      (sourceEmbedding.parameterImage A) sort
    exact sourceEmbedding.map_mem_algebraicClosure A sort point.1 point.2
  let target : ∀ sort, algebraicClosure M A sort →
      algebraicClosure N B sort := fun sort point ↦
    targetEmbedding.parameterImagePreimage (algebraicClosure N B) sort
      ⟨automorphism sort (sourceEmbedding sort point.1),
        htargetMem sort point⟩
  have htargetMap : ∀ sort (point : algebraicClosure M A sort),
      targetEmbedding sort (target sort point).1 =
        automorphism sort (sourceEmbedding sort point.1) := by
    intro sort point
    exact targetEmbedding.map_parameterImagePreimage
      (algebraicClosure N B) sort
        ⟨automorphism sort (sourceEmbedding sort point.1),
          htargetMem sort point⟩
  let extension : ElementaryMap M N (algebraicClosure M A)
      (algebraicClosure N B) := {
    toFun := target
    sameType := by
      intro arity domain formula names
      calc
        formula.realize M.toPrestructure (fun i ↦ (names i).1) =
            formula.realize P.toPrestructure (fun i ↦
              sourceEmbedding (domain i) (names i).1) :=
          sourceEmbedding.map_formula formula (fun i ↦ (names i).1)
        _ = formula.realize P.toPrestructure (fun i ↦
              automorphism (domain i)
                (sourceEmbedding (domain i) (names i).1)) :=
          automorphismEmbedding.map_formula formula (fun i ↦
            sourceEmbedding (domain i) (names i).1)
        _ = formula.realize P.toPrestructure (fun i ↦
              targetEmbedding (domain i)
                (target (domain i) (names i)).1) := by
          congr 1
          funext i
          exact (htargetMap (domain i) (names i)).symm
        _ = formula.realize N.toPrestructure (fun i ↦
              (target (domain i) (names i)).1) :=
          (targetEmbedding.map_formula formula
            (fun i ↦ (target (domain i) (names i)).1)).symm
  }
  refine ⟨extension, ?_, ?_⟩
  · intro sort name
    apply Subtype.ext
    apply targetEmbedding.toEmbedding.injective sort
    rw [htargetMap]
    exact hautomorphism sort name
  · intro hsurjective sort point
    let inverseEmbedding : ElementaryEmbedding
        P.toPrestructure P.toPrestructure :=
      ElementaryEmbedding.ofIsomorphism automorphism.symm
    have hinverseBaseImage : ∀ parameterSort,
        inverseEmbedding.parameterImage
            (targetEmbedding.parameterImage B) parameterSort ⊆
          sourceEmbedding.parameterImage A parameterSort := by
      intro parameterSort image himage
      obtain ⟨targetImage, ⟨targetPoint, htargetPoint, rfl⟩, rfl⟩ := himage
      let targetName : B parameterSort := ⟨targetPoint, htargetPoint⟩
      obtain ⟨sourceName, hsourceName⟩ :=
        hsurjective parameterSort targetName
      refine ⟨sourceName.1, sourceName.2, ?_⟩
      have hmap := hautomorphism parameterSort sourceName
      rw [hsourceName] at hmap
      change sourceEmbedding parameterSort sourceName.1 =
        (automorphism.toEquiv parameterSort).symm
          (targetEmbedding parameterSort targetName.1)
      rw [← hmap]
      exact (automorphism.toEquiv parameterSort).symm_apply_apply _ |>.symm
    have htargetAlgebraic : targetEmbedding sort point.1 ∈
        algebraicClosure P (targetEmbedding.parameterImage B) sort :=
      targetEmbedding.map_mem_algebraicClosure B sort point.1 point.2
    have hinverseAlgebraic :
        automorphism.symm sort (targetEmbedding sort point.1) ∈
          algebraicClosure P
            (inverseEmbedding.parameterImage
              (targetEmbedding.parameterImage B)) sort :=
      inverseEmbedding.map_mem_algebraicClosure
        (targetEmbedding.parameterImage B) sort
          (targetEmbedding sort point.1) htargetAlgebraic
    have hsourceAlgebraic :
        automorphism.symm sort (targetEmbedding sort point.1) ∈
          algebraicClosure P (sourceEmbedding.parameterImage A) sort :=
      algebraicClosure_mono P hinverseBaseImage sort hinverseAlgebraic
    have hsourceRange :
        automorphism.symm sort (targetEmbedding sort point.1) ∈
          sourceEmbedding.parameterImage (algebraicClosure M A) sort := by
      change automorphism.symm sort (targetEmbedding sort point.1) ∈
        sourceEmbedding sort '' algebraicClosure M A sort
      rw [sourceEmbedding.parameterImage_algebraicClosure A sort]
      exact hsourceAlgebraic
    let sourcePoint : algebraicClosure M A sort :=
      sourceEmbedding.parameterImagePreimage (algebraicClosure M A) sort
        ⟨automorphism.symm sort (targetEmbedding sort point.1),
          hsourceRange⟩
    have hsourceMap : sourceEmbedding sort sourcePoint.1 =
        automorphism.symm sort (targetEmbedding sort point.1) :=
      sourceEmbedding.map_parameterImagePreimage
        (algebraicClosure M A) sort
          ⟨automorphism.symm sort (targetEmbedding sort point.1),
            hsourceRange⟩
    refine ⟨sourcePoint, ?_⟩
    apply Subtype.ext
    apply targetEmbedding.toEmbedding.injective sort
    rw [htargetMap, hsourceMap]
    exact (automorphism.toEquiv sort).apply_symm_apply _

/-- The surjective endpoint of BBHU Proposition 10.12. -/
theorem exists_surjective_algebraicClosure_extension
    (map : ElementaryMap M N A B)
    [∀ sort, CompleteSpace (M.Carrier sort)]
    [∀ sort, CompleteSpace (N.Carrier sort)]
    (hsurjective : map.IsSurjective) :
    ∃ extension : ElementaryMap M N (algebraicClosure M A)
        (algebraicClosure N B),
      (∀ sort (name : A sort),
          extension sort
              ⟨name.1, subset_algebraicClosure M A sort name.2⟩ =
            ⟨(map sort name).1,
              subset_algebraicClosure N B sort (map sort name).2⟩) ∧
        extension.IsSurjective := by
  obtain ⟨extension, hextends, hextensionSurjective⟩ :=
    map.exists_algebraicClosure_extension
  exact ⟨extension, hextends, hextensionSurjective hsurjective⟩

end ElementaryMap

end

end ContinuousLogic
