import ContinuousLogic.Types.CompactTypeRealizations
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Cardinal bounds for compact type fibres

This module begins the cardinality side of Henson--Téllez's bounded-closure
argument.  It proves the general topological fact that a compact subset of a
metric space has cardinality at most the continuum, and applies it to the
compact type fibres and automorphism orbits of algebraic points.
-/

namespace ContinuousLogic

noncomputable section

open Set Cardinal

universe u v w x y

/-- A second-countable `T₀` space has cardinality at most the continuum.

The injection records, for each point, the members of a fixed countable basis
that contain it.  The `T₀` axiom says that this membership code separates
points. -/
theorem cardinalMk_le_continuum_of_secondCountable_of_t0
    (X : Type x) [TopologicalSpace X] [SecondCountableTopology X] [T0Space X] :
    #X ≤ 𝔠 := by
  let Basis := TopologicalSpace.countableBasis X
  let code : X → Set Basis := fun point ↦ { basicOpen | point ∈ basicOpen.1 }
  have hcode : Function.Injective code := by
    intro first second hsame
    apply (TopologicalSpace.IsTopologicalBasis.eq_iff
      (TopologicalSpace.isBasis_countableBasis X)).2
    intro basicOpen hbasicOpen
    let member : Basis := ⟨basicOpen, hbasicOpen⟩
    change (member ∈ code first ↔ member ∈ code second)
    rw [hsame]
  calc
    #X ≤ #(Set Basis) := Cardinal.mk_le_of_injective hcode
    _ = 2 ^ #Basis := by simp
    _ ≤ 2 ^ ℵ₀ := Cardinal.power_le_power_left two_ne_zero
      (Cardinal.mk_le_aleph0_iff.mpr inferInstance)
    _ = 𝔠 := Cardinal.two_power_aleph0

/-- A countable dependent product of types of cardinality at most the
continuum again has cardinality at most the continuum. -/
theorem cardinalMk_pi_le_continuum_of_countable
    {I : Type x} [Countable I] (Family : I → Type x)
    (hcard : ∀ index, #(Family index) ≤ 𝔠) :
    #(∀ index, Family index) ≤ 𝔠 := by
  rw [Cardinal.mk_pi]
  calc
    Cardinal.prod (fun index ↦ #(Family index)) ≤
        Cardinal.prod (fun _ : I ↦ 𝔠) :=
      Cardinal.prod_le_prod _ _ hcard
    _ = 𝔠 ^ #I := Cardinal.prod_const' I 𝔠
    _ ≤ 𝔠 ^ ℵ₀ := Cardinal.power_le_power_left
      Cardinal.continuum_ne_zero
      (Cardinal.mk_le_aleph0_iff.mpr inferInstance)
    _ = 𝔠 := Cardinal.continuum_power_aleph0

/-- A dependent sum of at most continuum many types, each of cardinality at
most the continuum, has cardinality at most the continuum. -/
theorem cardinalMk_sigma_le_continuum
    {I : Type x} (Family : I → Type y)
    (hindex : Cardinal.lift.{y} #I ≤ 𝔠)
    (hcard : ∀ index, Cardinal.lift.{x} #(Family index) ≤ 𝔠) :
    #(Σ index, Family index) ≤ 𝔠 := by
  rw [Cardinal.mk_sigma]
  calc
    Cardinal.sum (fun index ↦ #(Family index)) ≤
        Cardinal.lift #I * ⨆ index, Cardinal.lift #(Family index) :=
      Cardinal.sum_le_lift_mk_mul_iSup_lift _
    _ ≤ 𝔠 * 𝔠 := mul_le_mul' hindex (ciSup_le' hcard)
    _ = 𝔠 := Cardinal.continuum_mul_self

/-- A type mapping to at most continuum many indices, with every fibre of
cardinality at most the continuum, has cardinality at most the continuum. -/
theorem cardinalMk_le_continuum_of_fibers
    {Domain : Type y} {Index : Type x} (map : Domain → Index)
    (hindex : Cardinal.lift.{y} #Index ≤ 𝔠)
    (hfiber : ∀ index,
      Cardinal.lift.{x} #{ value // map value = index } ≤ 𝔠) :
    Cardinal.lift.{max x y} #Domain ≤ 𝔠 := by
  calc
    Cardinal.lift.{max x y} #Domain =
        #(Σ index, { value // map value = index }) := by
      simpa using Cardinal.lift_mk_eq'.2
        ⟨(Equiv.sigmaFiberEquiv map).symm⟩
    _ ≤ 𝔠 := cardinalMk_sigma_le_continuum
      (fun index ↦ { value // map value = index }) hindex hfiber

/-- A compact subset of a metric space has cardinality at most the continuum.
This is the topological cardinal bound used in the algebraic-closure orbit
argument of Henson--Téllez. -/
theorem cardinalMk_le_continuum_of_isCompact
    {X : Type x} [PseudoMetricSpace X] [T0Space X]
    {set : Set X} (hcompact : IsCompact set) :
    #set ≤ 𝔠 := by
  letI : SecondCountableTopology set :=
    hcompact.isSeparable.secondCountableTopology
  exact cardinalMk_le_continuum_of_secondCountable_of_t0 set

/-- In a strongly homogeneous structure, the complete one-type fibre of an
algebraic point over a small base has cardinality at most the continuum. -/
theorem cardinalMk_pointTypeRealizations_le_continuum_of_mem_algebraicClosure
    {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
    {kappa : Cardinal.{max u v w x}}
    (hhomogeneous : IsStronglyHomogeneous M kappa)
    (hinfinite : Cardinal.aleph0 ≤ kappa)
    (A : ∀ sort, Set (M.Carrier sort)) {sort : L.SortType}
    {point : M.Carrier sort}
    (hsmall : #(Σ parameterSort,
      LiftedSubsetNames M A parameterSort) < kappa)
    (hpoint : point ∈ algebraicClosure M A sort) :
    #(pointTypeRealizations M A sort point) ≤ 𝔠 := by
  letI : T0Space (M.Carrier sort) :=
    ⟨fun {_ _} h ↦ M.eq_of_nndist_eq_zero <| NNReal.coe_eq_zero.mp <| by
      rw [← dist_nndist]
      exact Metric.inseparable_iff.mp h⟩
  exact cardinalMk_le_continuum_of_isCompact
    (isCompact_pointTypeRealizations_of_mem_algebraicClosure
      hhomogeneous hinfinite A hsmall hpoint)

/-- In a strongly homogeneous structure, the orbit over a small base of an
algebraic point has cardinality at most the continuum. -/
theorem cardinalMk_automorphismOrbit_le_continuum_of_mem_algebraicClosure
    {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
    {kappa : Cardinal.{max u v w x}}
    (hhomogeneous : IsStronglyHomogeneous M kappa)
    (hinfinite : Cardinal.aleph0 ≤ kappa)
    (A : ∀ sort, Set (M.Carrier sort)) {sort : L.SortType}
    {point : M.Carrier sort}
    (hsmall : #(Σ parameterSort,
      LiftedSubsetNames M A parameterSort) < kappa)
    (hpoint : point ∈ algebraicClosure M A sort) :
    #(automorphismOrbit M A sort point) ≤ 𝔠 := by
  letI : T0Space (M.Carrier sort) :=
    ⟨fun {_ _} h ↦ M.eq_of_nndist_eq_zero <| NNReal.coe_eq_zero.mp <| by
      rw [← dist_nndist]
      exact Metric.inseparable_iff.mp h⟩
  exact cardinalMk_le_continuum_of_isCompact
    (isCompact_automorphismOrbit_of_mem_algebraicClosure
      hhomogeneous hinfinite A hsmall hpoint)

/-- The possible sortwise images of a parameter family under automorphisms
fixing a base.  This is the index set used in the Henson--Téllez partition of
a type fibre. -/
def automorphismRestrictions
    {L : Signature.{u, v, w}} (M : Structure.{u, v, w, x} L)
    (base parameters : ∀ sort, Set (M.Carrier sort)) :
    Set (∀ sort, parameters sort → M.Carrier sort) :=
  { image | ∃ automorphism : Isomorphism M.toPrestructure M.toPrestructure,
    automorphism.Fixes base ∧
      ∀ sort name, automorphism sort name.1 = image sort name }

theorem mem_automorphismRestrictions_iff
    {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
    {base parameters : ∀ sort, Set (M.Carrier sort)}
    {image : ∀ sort, parameters sort → M.Carrier sort} :
    image ∈ automorphismRestrictions M base parameters ↔
      ∃ automorphism : Isomorphism M.toPrestructure M.toPrestructure,
        automorphism.Fixes base ∧
          ∀ sort name, automorphism sort name.1 = image sort name :=
  Iff.rfl

/-- If a countable many-sorted parameter family is algebraic over a small
base, then it has at most continuum many images under automorphisms fixing
that base.  Countable support reduces the exponent
`continuum ^ |parameters|` in Henson--Téllez Proposition 2.3 to
`continuum ^ aleph₀ = continuum`. -/
theorem cardinalMk_automorphismRestrictions_le_continuum
    {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
    {kappa : Cardinal.{max u v w x}}
    (hhomogeneous : IsStronglyHomogeneous M kappa)
    (hinfinite : Cardinal.aleph0 ≤ kappa)
    (base parameters : ∀ sort, Set (M.Carrier sort))
    (hbaseSmall : #(Σ parameterSort,
      LiftedSubsetNames M base parameterSort) < kappa)
    (hparametersCountable : Countable (Σ sort, parameters sort))
    (halgebraic : ∀ sort, parameters sort ⊆
      algebraicClosure M base sort) :
    #(automorphismRestrictions M base parameters) ≤ 𝔠 := by
  let Coordinate := Σ sort, parameters sort
  let Orbit (coordinate : Coordinate) :=
    ULift.{max u x} (automorphismOrbit M base coordinate.1 coordinate.2.1)
  let restrictionCode : automorphismRestrictions M base parameters →
      ∀ coordinate : Coordinate, Orbit coordinate :=
    fun restriction coordinate ↦ ULift.up ⟨
      restriction.1 coordinate.1 coordinate.2,
      by
        obtain ⟨automorphism, hfixes, hrestriction⟩ := restriction.2
        exact ⟨automorphism, hfixes,
          hrestriction coordinate.1 coordinate.2⟩⟩
  have hrestrictionCode : Function.Injective restrictionCode := by
    intro first second hsame
    apply Subtype.ext
    funext sort name
    have hcoordinate := congrFun hsame (Sigma.mk sort name)
    exact congrArg (fun value ↦ value.down.1) hcoordinate
  letI : Countable Coordinate := hparametersCountable
  have horbit (coordinate : Coordinate) : #(Orbit coordinate) ≤ 𝔠 := by
    simpa only [Orbit, Cardinal.mk_uLift, Cardinal.lift_le_continuum] using
      cardinalMk_automorphismOrbit_le_continuum_of_mem_algebraicClosure
        hhomogeneous hinfinite base hbaseSmall
          (halgebraic coordinate.1 coordinate.2.2)
  exact (Cardinal.mk_le_of_injective hrestrictionCode).trans
    (cardinalMk_pi_le_continuum_of_countable Orbit horbit)

/-- The Henson--Téllez counting step for a countable algebraic parameter
family.  If `parameters ⊆ acl(base)` and `point ∈ acl(parameters)`, then the
orbit of `point` over `base` has cardinality at most the continuum.

The proof partitions the orbit by the restriction to `parameters` of a
chosen automorphism.  There are at most continuum many restrictions, and
each fibre injects, by conjugation, into the compact orbit over `parameters`.
No type-cardinality dichotomy or saturation hypothesis is used here. -/
theorem cardinalMk_automorphismOrbit_le_continuum_of_countable_algebraic_parameters
    {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
    {kappa : Cardinal.{max u v w x}}
    (hhomogeneous : IsStronglyHomogeneous M kappa)
    (huncountable : Cardinal.aleph0 < kappa)
    (base parameters : ∀ sort, Set (M.Carrier sort))
    (hbaseSmall : #(Σ parameterSort,
      LiftedSubsetNames M base parameterSort) < kappa)
    (hparametersCountable : Countable (Σ sort, parameters sort))
    (halgebraic : ∀ sort, parameters sort ⊆
      algebraicClosure M base sort)
    (sort : L.SortType) (point : M.Carrier sort)
    (hpoint : point ∈ algebraicClosure M parameters sort) :
    #(automorphismOrbit M base sort point) ≤ 𝔠 := by
  let Image := automorphismOrbit M base sort point
  let chosenAutomorphism (image : Image) :
      Isomorphism M.toPrestructure M.toPrestructure :=
    Classical.choose image.2
  have chosenAutomorphism_fixes (image : Image) :
      (chosenAutomorphism image).Fixes base :=
    (Classical.choose_spec image.2).1
  have chosenAutomorphism_maps (image : Image) :
      chosenAutomorphism image sort point = image.1 :=
    (Classical.choose_spec image.2).2
  let restriction (image : Image) :
      automorphismRestrictions M base parameters :=
    ⟨fun parameterSort name ↦
        chosenAutomorphism image parameterSort name.1,
      chosenAutomorphism image,
      chosenAutomorphism_fixes image,
      fun _ _ ↦ rfl⟩
  have hrestrictionCard :
      #(automorphismRestrictions M base parameters) ≤ 𝔠 :=
    cardinalMk_automorphismRestrictions_le_continuum
      hhomogeneous huncountable.le base parameters hbaseSmall
        hparametersCountable halgebraic
  letI : Countable (Σ parameterSort,
      LiftedSubsetNames M parameters parameterSort) :=
    Countable.of_equiv (Σ parameterSort, parameters parameterSort)
      (Equiv.sigmaCongrRight fun _ ↦ Equiv.ulift.symm)
  have hparametersSmall : #(Σ parameterSort,
      LiftedSubsetNames M parameters parameterSort) < kappa :=
    (Cardinal.mk_le_aleph0_iff.mpr inferInstance).trans_lt huncountable
  have hparameterOrbitCard :
      #(automorphismOrbit M parameters sort point) ≤ 𝔠 :=
    cardinalMk_automorphismOrbit_le_continuum_of_mem_algebraicClosure
      hhomogeneous huncountable.le parameters hparametersSmall hpoint
  have hfiber (imageRestriction :
      automorphismRestrictions M base parameters) :
      Cardinal.lift.{max u x}
        #{ image : Image // restriction image = imageRestriction } ≤ 𝔠 := by
    let reference : Isomorphism M.toPrestructure M.toPrestructure :=
      Classical.choose imageRestriction.2
    have reference_fixes : reference.Fixes base :=
      (Classical.choose_spec imageRestriction.2).1
    have reference_restriction : ∀ parameterSort name,
        reference parameterSort name.1 =
          imageRestriction.1 parameterSort name :=
      (Classical.choose_spec imageRestriction.2).2
    let fiberCode :
        { image : Image // restriction image = imageRestriction } →
          automorphismOrbit M parameters sort point :=
      fun image ↦ ⟨reference.symm sort image.1.1, by
        let conjugate := reference.symm.comp (chosenAutomorphism image.1)
        refine ⟨conjugate, ?_, ?_⟩
        · intro parameterSort value hvalue
          let name : parameters parameterSort := ⟨value, hvalue⟩
          have hsame : chosenAutomorphism image.1 parameterSort value =
              reference parameterSort value := by
            calc
              chosenAutomorphism image.1 parameterSort value =
                  (restriction image.1).1 parameterSort name := rfl
              _ = imageRestriction.1 parameterSort name := by
                rw [image.2]
              _ = reference parameterSort value :=
                (reference_restriction parameterSort name).symm
          change reference.symm parameterSort
              (chosenAutomorphism image.1 parameterSort value) = value
          rw [hsame]
          change (reference.toEquiv parameterSort).symm
              (reference.toEquiv parameterSort value) = value
          exact (reference.toEquiv parameterSort).symm_apply_apply value
        · change reference.symm sort
              (chosenAutomorphism image.1 sort point) =
            reference.symm sort image.1.1
          rw [chosenAutomorphism_maps image.1]⟩
    have hfiberCode : Function.Injective fiberCode := by
      intro first second hsame
      apply Subtype.ext
      apply Subtype.ext
      have hvalue := congrArg Subtype.val hsame
      change reference.symm sort first.1.1 =
          reference.symm sort second.1.1 at hvalue
      exact (reference.symm.toEquiv sort).injective hvalue
    apply Cardinal.lift_le_continuum.mpr
    exact (Cardinal.mk_le_of_injective hfiberCode).trans hparameterOrbitCard
  apply Cardinal.lift_le_continuum.mp
  exact cardinalMk_le_continuum_of_fibers restriction
    (by
      rw [Cardinal.lift_id'.{x, u}]
      exact hrestrictionCard) hfiber

/-- The full Henson--Téllez orbit-counting step, with countable support
extracted internally.  An algebraic point over any family contained in
`acl(base)` has at most continuum many images over `base`. -/
theorem cardinalMk_automorphismOrbit_le_continuum_of_algebraic_parameters
    {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
    {kappa : Cardinal.{max u v w x}}
    (hhomogeneous : IsStronglyHomogeneous M kappa)
    (huncountable : Cardinal.aleph0 < kappa)
    (base parameters : ∀ sort, Set (M.Carrier sort))
    (hbaseSmall : #(Σ parameterSort,
      LiftedSubsetNames M base parameterSort) < kappa)
    (halgebraic : ∀ sort, parameters sort ⊆
      algebraicClosure M base sort)
    (sort : L.SortType) (point : M.Carrier sort)
    (hpoint : point ∈ algebraicClosure M parameters sort) :
    #(automorphismOrbit M base sort point) ≤ 𝔠 := by
  obtain ⟨countableParameters, hsubset, hcountable, hpointCountable⟩ :=
    exists_countable_subset_algebraicClosure parameters sort point hpoint
  exact
    cardinalMk_automorphismOrbit_le_continuum_of_countable_algebraic_parameters
      hhomogeneous huncountable base countableParameters hbaseSmall hcountable
        (fun parameterSort value hvalue ↦
          halgebraic parameterSort (hsubset parameterSort hvalue))
        sort point hpointCountable

end

end ContinuousLogic
