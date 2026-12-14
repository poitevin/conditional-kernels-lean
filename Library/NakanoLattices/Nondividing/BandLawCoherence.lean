import NakanoLattices.Nondividing.BandLawExtension
import NakanoLattices.ConditionalLaws.ElementaryLawTransport
import NakanoLattices.Conditioning.ConditionalExpectationRules

/-! Restriction and automorphism transport of the extensions in Proposition 9.4. -/

namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing ContinuousLogic GurarijBanachLattice MeasureTheory
  Nakano.ContinuousLogic Set
open scoped ENNReal NNReal

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

universe u

variable {C : Type u} [CompleteBooleanAlgebra C]
  {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}
  {L : LanguageParameters} (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)

local notation "X" => BooleanNakanoSpace μ p
local notation "M" => originalBallStructure (m := μ) L hp
local notation "P" => (M).toPrestructure
local notation "Θ" => cutModular (m := μ) (p := p)
local notation "bound" => cutModular_toReal_le_modularBound (m := μ) L hp
local notation "diffBound" => abs_cutModular_toReal_sub_le_on_ball (m := μ) L hp
local notation "joins" => fun f : ℕ → _ => ⨆ n, f n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "σ" => fun x : X => booleanScalarSupport joins joinLUB x.scalar
local notation "s[" A "]" => parameterSupport (realBallParameters A)
local notation "Aut" => Isomorphism P P
local notation "param[" A "]" => liftedSubsetParameter M A
local notation "Names[" A "]" => LiftedSubsetNames M A
local notation "TypeEq[" A "](" x "," y ")" => ParameterizedTuplesHaveSameType P P (param[A]) (param[A]) x y
local instance bandLawCoherenceIdeal (e : C) : CompleteBooleanAlgebra (Iic e) :=
  principalIdealCompleteBooleanAlgebra e

variable {n : ℕ} {Γ : Context (nakanoSignature L) n}

theorem realBallParameters_mono {A B : ∀ r, Set (ClosedBall X r)} (h : ∀ r, A r ⊆ B r) :
    realBallParameters A ⊆ realBallParameters B := by
  rintro _ ⟨⟨r, x⟩, rfl⟩
  exact ⟨⟨r, ⟨x.1, h r x.2⟩⟩, rfl⟩

private theorem parameterSupport_mono {A B : Set X} (h : A ⊆ B) :
    parameterSupport A ≤ parameterSupport B := by
  apply iSup_le
  intro x
  exact support_le_parameterSupport (h x.2)

private theorem eventProjection_nested {e f : C} (h : e ≤ f) (x : X) :
    eventProjection e (eventProjection f x) = eventProjection e x := by
  have hz : eventProjection e (eventProjection fᶜ x) = 0 := by
    apply eventProjection_eq_zero_iff.mpr
    dsimp only
    rw [support_eventProjection, ← inf_assoc]
    have hdis : e ⊓ fᶜ = ⊥ :=
      bot_unique ((inf_le_inf_right _ h).trans_eq inf_compl_eq_bot)
    rw [hdis, bot_inf_eq]
  calc
    _ = eventProjection e (eventProjection f x) + eventProjection e (eventProjection fᶜ x) := by
      rw [hz, add_zero]
    _ = _ := by rw [← eventProjection_add, eventProjection_add_compl]

/-- The prescribed test value over the largest algebra is already measurable
over the smallest one. The Boolean tower law gives the same test over the
intermediate algebra. -/
theorem SupportConditionalLawAgreement.restrict_right
    {A B D : Set X} (hAB : A ⊆ B) (hBD : B ⊆ D)
    {a : X} {u w : Fin n → X} (h : SupportConditionalLawAgreement A D a u w) :
    SupportConditionalLawAgreement A B a u w := by
  intro F hF R hR
  let ν := conditionalScaleSupportMeasure a
  let hν := conditionalScaleSupportMeasure_finite a
  let H := supportRatioAlgebra A a
  let G := supportRatioAlgebra B a
  let K := supportRatioAlgebra D a
  let hG := supportRatioAlgebra_countablyClosed B a
  let hK := supportRatioAlgebra_countablyClosed D a
  let z := fun i => supportRatio a (w i)
  let W := intrinsicJointBorelApply joins joinLUB z F hF
  have hW : BooleanScalarBoundedBy R W :=
    coordinate_boundedBy_of_pointwise (intrinsicJointBorel joins joinLUB z) F hF R hR
  let U := supportConditionalLaw A a u F hF R hR
  have hU : BooleanScalarBoundedBy R U ∧ ∀ t, U.cut t ∈ H :=
    booleanConditionalLaw_bounded (fun i => supportRatio a (u i)) ν hν H
      (supportRatioAlgebra_countablyClosed A a) F hF R hR
  have hLarge : booleanConditionalExpectation ν hν K hK W R hW = U := h F hF R hR
  have hTower := booleanConditionalExpectation_tower ν hν K hK G hG
    (supportRatioAlgebra_mono a hBD) W R hW
  have hFix := booleanConditionalExpectation_fix ν hν G hG U R hU.1
    (fun t => supportRatioAlgebra_mono a hAB (hU.2 t))
  change booleanConditionalExpectation ν hν G hG W R hW = U
  exact hTower.symm.trans ((conditionalExpectation_eq_of_input_eq ν hν G hG hLarge _ _).trans hFix)

/-- The band and law requirements for the largest base restrict to an
intermediate base on the original Boolean algebra. -/
theorem IsBandLawExtension.restrict_right {A B D : ∀ r, Set (ClosedBall X r)}
    (hAB : ∀ r, A r ⊆ B r) (hBD : ∀ r, B r ⊆ D r)
    {a : X} {v w : (P).Assignment Γ} (h : IsBandLawExtension hp A D a v w) :
    IsBandLawExtension hp A B a v w := by
  have hAB₀ := realBallParameters_mono hAB
  have hBD₀ := realBallParameters_mono hBD
  refine ⟨h.1, ?_, h.2.2.restrict_right hAB₀ hBD₀⟩
  intro i
  apply Subtype.ext
  change eventProjection (s[B]) (w i).1 = eventProjection (s[A]) (w i).1
  have he : eventProjection (s[D]) (w i).1 = eventProjection (s[A]) (w i).1 :=
    congrArg Subtype.val (h.2.1 i)
  calc
    _ = eventProjection (s[B]) (eventProjection (s[D]) (w i).1) :=
      (eventProjection_nested (parameterSupport_mono hBD₀) _).symm
    _ = eventProjection (s[B]) (eventProjection (s[A]) (w i).1) := congrArg _ he
    _ = _ := (eventProjection_eq_self_iff _ _).mpr
      ((support_eventProjection _ _).trans_le (inf_le_left.trans (parameterSupport_mono hAB₀)))

local notation "image[" f "](" A ")" => (fun r => f r '' A r)
local notation "J[" f "]" => latticeIsometryOfModularBallEmbedding Θ Θ bound bound diffBound diffBound (f).toEmbedding

private theorem image_value (f : Aut) (r : BallRadius) (x : ClosedBall X r) :
    J[f] x.1 = (f r x).1 :=
  latticeIsometryOfModularBallEmbedding_apply_ball Θ Θ bound bound diffBound diffBound f.toEmbedding r x

theorem image_realBallParameters (f : Aut) (A : ∀ r, Set (ClosedBall X r)) :
    J[f] '' realBallParameters A = realBallParameters (image[f](A)) := by
  ext y
  constructor
  · rintro ⟨_, ⟨⟨r, x⟩, rfl⟩, rfl⟩
    exact ⟨⟨r, ⟨f r x.1, mem_image_of_mem (f r) x.2⟩⟩, (image_value hp f r x.1).symm⟩
  · rintro ⟨⟨r, x⟩, rfl⟩
    obtain ⟨y, hy, he⟩ := x.2
    exact ⟨y.1, ⟨⟨r, ⟨y, hy⟩⟩, rfl⟩, (image_value hp f r y).trans (congrArg Subtype.val he)⟩

private theorem parameterizedSameType_image (f : Aut) (A : ∀ r, Set (ClosedBall X r))
    {x y : (P).Assignment Γ} (h : TypeEq[A](x, y)) :
    TypeEq[image[f](A)](f.toEmbedding.mapAssignment x, f.toEmbedding.mapAssignment y) := by
  let pull (r : BallRadius) (z : Names[image[f](A)] r) : Names[A] r :=
    ULift.up ⟨f.symm r z.down.1, by
      obtain ⟨b, hb, he⟩ := z.down.2
      rwa [← he, show f.symm r (f r b) = b from (f.toEquiv r).symm_apply_apply b]⟩
  let pre : ∀ r, Names[image[f](A)] r → (M).Carrier r := fun r z => param[A] r (pull r z)
  have hpre : (fun r z => f r (pre r z)) = param[image[f](A)] := by
    funext r z
    exact (f.toEquiv r).apply_symm_apply z.down.1
  intro φ
  have hx := φ.satisfiedBy_iff_elementaryEmbedding (ElementaryEmbedding.ofIsomorphism f) pre x
  have hy := φ.satisfiedBy_iff_elementaryEmbedding (ElementaryEmbedding.ofIsomorphism f) pre y
  change _ ↔ φ.SatisfiedBy P (fun r z => f r (pre r z)) (f.toEmbedding.mapAssignment x) at hx
  change _ ↔ φ.SatisfiedBy P (fun r z => f r (pre r z)) (f.toEmbedding.mapAssignment y) at hy
  rw [hpre] at hx hy
  have hr := h (φ.reindexParameters pull)
  rw [ParameterizedFormulaCondition.satisfiedBy_reindexParameters,
    ParameterizedFormulaCondition.satisfiedBy_reindexParameters] at hr
  exact hx.symm.trans (hr.trans hy)

/-- Transport the anchor in the generated sublattice along an automorphism. -/
theorem generated_mem_automorphism_image (f : Aut) (A : ∀ r, Set (ClosedBall X r))
    {a : X} (ha : a ∈ ClosedBanachSublattice.generated (realBallParameters A)) :
    J[f] a ∈ ClosedBanachSublattice.generated (realBallParameters (image[f](A))) := by
  let S := ClosedBanachSublattice.generated (realBallParameters (image[f](A)))
  let T : ClosedBanachSublattice X :=
    { toClosedSubmodule := S.toClosedSubmodule.comap
        (J[f]).toLinearIsometry.toContinuousLinearMap
      latticeAbs_mem' := by
        intro x hx
        change J[f] |x| ∈ S
        rw [(J[f]).map_latticeAbs]
        exact S.latticeAbs_mem hx }
  apply ClosedBanachSublattice.generated_minimal T _ ha
  intro x hx
  apply ClosedBanachSublattice.subset_generated
  rw [← image_realBallParameters hp f A]
  exact mem_image_of_mem (J[f]) hx

/-- Transport coverage of the projected tuple along the original lattice
isometry of an automorphism. -/
theorem bandProjection_covered_automorphism_image (f : Aut) (A : ∀ r, Set (ClosedBall X r))
    (a : X) (ha : 0 ≤ a) (v : (P).Assignment Γ)
    (hcover : ∀ i, σ (projectBall (s[A]) (v i)).1 ≤ σ a) :
    ∀ i, σ (projectBall (s[image[f](A)]) (f (Γ i) (v i))).1 ≤ σ (J[f] a) := by
  intro i
  have h := map_principalProjection (J[f]) a (projectBall (s[A]) (v i)).1 ha
  rw [(eventProjection_eq_self_iff _ _).mpr (hcover i)] at h
  rw [image_value hp f, (parameterProjectionBalls_natural hp A f (v i)).1] at h
  exact (eventProjection_eq_self_iff _ _).mp h.symm

set_option maxHeartbeats 1000000 in
/-- The extension conditions commute with every automorphism, including
the transport of the two Boolean conditional laws on the moved anchor. -/
theorem IsBandLawExtension.automorphism_image (f : Aut)
    {A B : ∀ r, Set (ClosedBall X r)} {a : X} (ha : 0 ≤ a)
    {v w : (P).Assignment Γ} (h : IsBandLawExtension hp A B a v w) :
    IsBandLawExtension hp (image[f](A)) (image[f](B)) (J[f] a)
      (f.toEmbedding.mapAssignment v) (f.toEmbedding.mapAssignment w) := by
  have he (S : ∀ r, Set (ClosedBall X r)) (x : (P).Assignment Γ) (i : Fin n) :
      J[f] (projectBall (s[S]) (x i)).1 =
        (projectBall (s[image[f](S)]) (f (Γ i) (x i))).1 :=
    (image_value hp f _ _).trans (congrArg Subtype.val (parameterProjectionBalls_natural hp S f (x i)).1)
  refine ⟨parameterizedSameType_image hp f A h.1, ?_, ?_⟩
  · intro i
    change projectBall (s[image[f](B)]) (f (Γ i) (w i)) =
      projectBall (s[image[f](A)]) (f (Γ i) (w i))
    rw [← (parameterProjectionBalls_natural hp B f (w i)).1,
      ← (parameterProjectionBalls_natural hp A f (w i)).1, h.2.1 i]
  · intro F hF R hR
    have hlaw (S : ∀ r, Set (ClosedBall X r)) (x : (P).Assignment Γ) :
        supportScalarMap (J[f]) a ha
          (modular_latticeIsometryOfModularBallEmbedding Θ Θ bound bound diffBound diffBound
            f.toEmbedding (fun x => x.finite_modular.ne) (fun x => x.finite_modular.ne))
          (supportConditionalLaw (realBallParameters S) a
            (fun i => (projectBall (s[A]) (x i)).1) F hF R hR) =
          supportConditionalLaw (realBallParameters (image[f](S))) (J[f] a)
            (fun i => (projectBall (s[image[f](A)]) (f (Γ i) (x i))).1) F hF R hR := by
      have hh := (elementaryEmbedding_supportConditionalLaw_transport.{0} hp hp
        (ElementaryEmbedding.ofIsomorphism f) (realBallParameters S) a ha).2
        (fun i => (projectBall (s[A]) (x i)).1) F hF R hR
      change _ = supportConditionalLaw (J[f] '' realBallParameters S) (J[f] a)
        (fun i => J[f] (projectBall (s[A]) (x i)).1) F hF R hR at hh
      rwa [image_realBallParameters hp f S, funext (he A x)] at hh
    change supportConditionalLaw (realBallParameters (image[f](B))) (J[f] a)
      (fun i => (projectBall (s[image[f](A)]) (f (Γ i) (w i))).1) F hF R hR =
      supportConditionalLaw (realBallParameters (image[f](A))) (J[f] a)
        (fun i => (projectBall (s[image[f](A)]) (f (Γ i) (v i))).1) F hF R hR
    rw [← hlaw B w, ← hlaw A v, h.2.2 F hF R hR]

/-- Taking the image under an automorphism preserves smallness of the
family of named balls. -/
theorem liftedSubsetNames_automorphism_image_small (f : Aut)
    {κ : Cardinal.{u}} (A : ∀ r, Set (ClosedBall X r))
    (hA : Cardinal.mk (Σ r, Names[A] r) < κ) :
    Cardinal.mk (Σ r, Names[image[f](A)] r) < κ := by
  let map : (Σ r, Names[A] r) → (Σ r, Names[image[f](A)] r) := fun ⟨r, x⟩ =>
    ⟨r, ULift.up ⟨f r x.down.1, mem_image_of_mem (f r) x.down.2⟩⟩
  have hsurj : Function.Surjective map := by
    rintro ⟨r, ⟨⟨b, hb⟩⟩⟩
    obtain ⟨x, hx, rfl⟩ := hb
    exact ⟨⟨r, ULift.up ⟨x, hx⟩⟩, rfl⟩
  exact (Cardinal.mk_le_of_surjective hsurj).trans_lt hA

/-- Proposition 9.4(1). A prescribed extension to the largest base and a
prescribed extension to the intermediate base agree over the latter. -/
theorem bandLawExtension_sameType_restriction
    {K : CompactNakanoRange} (hM : (atomlessCompactRangeTheory L K).Models P)
    {κ : Cardinal.{u}} (hsat : IsSaturated P κ) (hκ : Cardinal.aleph0 < κ)
    (hhom : IsStronglyHomogeneous M κ)
    {A B D : ∀ r, Set (ClosedBall X r)}
    (hA : Cardinal.mk (Σ r, Names[A] r) < κ)
    (hAB : ∀ r, A r ⊆ B r) (hBD : ∀ r, B r ⊆ D r)
    {a : X} (ha : 0 ≤ a) (haA : a ∈ ClosedBanachSublattice.generated (realBallParameters A))
    {v w z : (P).Assignment Γ} (hcover : ∀ i, σ (projectBall (s[A]) (v i)).1 ≤ σ a)
    (hw : IsBandLawExtension hp A D a v w) (hz : IsBandLawExtension hp A B a v z) :
    TypeEq[B](w, z) := by
  have haD : a ∈ realDefinableClosure («Θ» := Θ) (hbound := bound) (hdiff := diffBound) A :=
    generated_realBallParameters_subset_realDefinableClosure hsat hhom hκ.le A hA haA
  exact bandLawExtension_sameType hp hM hsat hκ hhom A B hA a ha haD hcover
    (hw.restrict_right hp hAB hBD) hz

/-- Proposition 9.4(2). The moved realization has the type of the prescribed
extension over the moved base. -/
theorem bandLawExtension_sameType_automorphism_image
    {K : CompactNakanoRange} (hM : (atomlessCompactRangeTheory L K).Models P)
    {κ : Cardinal.{u}} (hsat : IsSaturated P κ) (hκ : Cardinal.aleph0 < κ)
    (hhom : IsStronglyHomogeneous M κ) (f : Aut)
    {A B : ∀ r, Set (ClosedBall X r)} (hA : Cardinal.mk (Σ r, Names[A] r) < κ)
    {a : X} (ha : 0 ≤ a) (haA : a ∈ ClosedBanachSublattice.generated (realBallParameters A))
    {v w z : (P).Assignment Γ} (hcover : ∀ i, σ (projectBall (s[A]) (v i)).1 ≤ σ a)
    (hw : IsBandLawExtension hp A B a v w)
    (hz : IsBandLawExtension hp (image[f](A)) (image[f](B)) (J[f] a)
      (f.toEmbedding.mapAssignment v) z) :
    TypeEq[image[f](B)](f.toEmbedding.mapAssignment w, z) := by
  have hsmall := liftedSubsetNames_automorphism_image_small hp f A hA
  have haD : J[f] a ∈ realDefinableClosure («Θ» := Θ) (hbound := bound) (hdiff := diffBound) (image[f](A)) :=
    generated_realBallParameters_subset_realDefinableClosure hsat hhom hκ.le _ hsmall
      (generated_mem_automorphism_image hp f A haA)
  have ha₁ : 0 ≤ J[f] a := (J[f]).map_zero.symm.le.trans ((J[f]).toLatticeLinearMap.monotone ha)
  exact bandLawExtension_sameType hp hM hsat hκ hhom _ _ hsmall _ ha₁ haD
    (bandProjection_covered_automorphism_image hp f A a ha v hcover)
    (hw.automorphism_image hp f ha) hz

end
end NakanoLattices.BooleanNakanoSpace
