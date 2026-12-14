import ConditionalKernelsNondividing.Nondividing
import ContinuousLogic.Elementary.RegularEnlargement

/-! Transfer of indiscernible tests to a saturated ambient model. -/

namespace ContinuousLogic

open Set

universe u v w x

variable {L : Signature.{u, v, w}} {U V : Structure.{u, v, w, x} L}
  {Base Names : L.SortType → Type (max u v w x)} {n : ℕ} {Γ : Context L n}
  {κ : Cardinal.{max u v w x}}

/-- A same-type parameter correspondence into a saturated model extends
over any additional family whose union with the original names is small. -/
theorem IsSaturated.exists_parameterFamily_sameType_extending
    {Extra : L.SortType → Type (max u v w x)}
    (hsat : IsSaturated U.toPrestructure κ)
    (source : ∀ r, Base r → V.Carrier r) (target : ∀ r, Base r → U.Carrier r)
    (hsame : ParameterInterpretationsHaveSameType V.toPrestructure U.toPrestructure source target)
    (extra : ∀ r, Extra r → V.Carrier r) (hsmall : Cardinal.mk (Σ r, Base r ⊕ Extra r) < κ) :
    ∃ image : ∀ r, Extra r → U.Carrier r,
      ParameterInterpretationsHaveSameType V.toPrestructure U.toPrestructure
        (fun r => Sum.elim (source r) (extra r)) (fun r => Sum.elim (target r) (image r)) := by
  let initial := CarrierSubsetPartialMap.ofParameterSameType source target hsame
  let all (r : L.SortType) := Sum.elim (source r) (extra r)
  let tagged (i : Σ r, Base r ⊕ Extra r) : TotalCarrier V.toPrestructure := ⟨i.1, all i.1 i.2⟩
  let S := range tagged
  have hS : initial.domain ⊆ S := by
    rintro ⟨r, a⟩ ⟨b, hb⟩
    exact ⟨⟨r, .inl b⟩, congrArg (Sigma.mk r) hb⟩
  let lifted (i : Σ r, Base r ⊕ Extra r) : ULift.{max u v w x} S := ULift.up ⟨tagged i, mem_range_self i⟩
  have hlifted : Function.Surjective lifted := by
    rintro ⟨a, i, rfl⟩
    exact ⟨i, rfl⟩
  obtain ⟨final, ⟨hdom, htarget⟩, hfinal⟩ :=
    initial.exists_extension_with_domain hsat S hS
      ((Cardinal.mk_le_of_surjective hlifted).trans_lt hsmall)
  let name (r : L.SortType) (a : Base r ⊕ Extra r) : final.Names r :=
    final.nameOfMem r (all r a) (by rw [hfinal]; exact mem_range_self (f := tagged) ⟨r, a⟩)
  let interpret (r : L.SortType) (a : Base r ⊕ Extra r) := final.target r (name r a)
  have hleft (r : L.SortType) (b : Base r) : interpret r (.inl b) = target r b := by
    let initialName := initial.nameOfMem r (source r b)
      (CarrierSubsetPartialMap.ofParameterSameType_source_mem source target hsame r b)
    exact (htarget r initialName).trans
      (CarrierSubsetPartialMap.ofParameterSameType_target source target hsame r b)
  let image (r : L.SortType) (a : Extra r) := interpret r (.inr a)
  have hinterpret : (fun r => Sum.elim (target r) (image r)) = interpret := by
    funext r a
    cases a with
    | inl b => exact (hleft r b).symm
    | inr b => rfl
  refine ⟨image, ?_⟩
  rw [hinterpret]
  intro k Δ φ names
  exact final.sameType φ (fun i => name (Δ i) (names i))

/-- Copy an indiscernible sequence into a saturated model with a prescribed
base and first enumeration realizing the same joint type. -/
theorem IsIndiscernibleOver.exists_copy_of_first_sameType
    (hsat : IsSaturated U.toPrestructure κ)
    (base : ∀ r, Base r → U.Carrier r) (parameter : ∀ r, Names r → U.Carrier r)
    (sourceBase : ∀ r, Base r → V.Carrier r)
    (copies : ℕ → ∀ r, Names r → V.Carrier r)
    (hfirst : ParameterInterpretationsHaveSameType (Parameters := fun r => Base r ⊕ Names r)
      V.toPrestructure U.toPrestructure
      (fun r => Sum.elim (sourceBase r) (copies 0 r)) (fun r => Sum.elim (base r) (parameter r)))
    (hind : IsIndiscernibleOver sourceBase copies)
    (hsmall : Cardinal.mk (Σ r, (Base r ⊕ Names r) ⊕ (ℕ × Names r)) < κ) :
    ∃ image : ℕ → ∀ r, Names r → U.Carrier r,
      image 0 = parameter ∧ IsIndiscernibleOver base image ∧
      ParameterInterpretationsHaveSameType
        (Parameters := fun r => (Base r ⊕ Names r) ⊕ (ℕ × Names r))
        V.toPrestructure U.toPrestructure
        (fun r => Sum.elim (Sum.elim (sourceBase r) (copies 0 r)) (fun i => copies i.1 r i.2))
        (fun r => Sum.elim (Sum.elim (base r) (parameter r)) (fun i => image i.1 r i.2)) := by
  let fixed (r : L.SortType) := Sum.elim (base r) (parameter r)
  let sourceFixed (r : L.SortType) := Sum.elim (sourceBase r) (copies 0 r)
  obtain ⟨transported, htransported⟩ := hsat.exists_parameterFamily_sameType_extending
    sourceFixed fixed hfirst (fun r (i : ℕ × Names r) => copies i.1 r i.2) hsmall
  let image (i : ℕ) (r : L.SortType) (a : Names r) := transported r (i, a)
  refine ⟨image, ?_, ?_, htransported⟩
  · funext r a
    exact (ParameterInterpretationsHaveSameType.value_eq_iff (M := V) (N := U)
      (Parameters := fun r => (Base r ⊕ Names r) ⊕ (ℕ × Names r))
      (source := fun r => Sum.elim (sourceFixed r) (fun a => copies a.1 r a.2))
      (target := fun r => Sum.elim (fixed r) (transported r)) htransported r
      (.inr (0, a)) (.inl (.inr a))).mp rfl
  · intro k first second hfirstMono hsecondMono m Δ φ names
    let select (indices : Fin k → ℕ) (r : L.SortType) :
        Base r ⊕ (Fin k × Names r) → (Base r ⊕ Names r) ⊕ (ℕ × Names r)
      | .inl a => .inl (.inl a)
      | .inr a => .inr (indices a.1, a.2)
    have hvalue (indices : Fin k → ℕ) :
        φ.realize V.toPrestructure (fun i =>
          Sum.elim (sourceBase (Δ i))
            (fun a => copies (indices a.1) (Δ i) a.2) (names i)) =
        φ.realize U.toPrestructure (fun i =>
          Sum.elim (base (Δ i)) (fun a => image (indices a.1) (Δ i) a.2) (names i)) := by
      have h := htransported φ (fun i => select indices (Δ i) (names i))
      have ho (r : L.SortType) (a : Base r ⊕ (Fin k × Names r)) :
          Sum.elim (sourceFixed r) (fun b => copies b.1 r b.2) (select indices r a) =
            Sum.elim (sourceBase r) (fun b => copies (indices b.1) r b.2) a := by
        cases a <;> rfl
      have hi (r : L.SortType) (a : Base r ⊕ (Fin k × Names r)) :
          Sum.elim (fixed r) (transported r) (select indices r a) =
            Sum.elim (base r) (fun b => image (indices b.1) r b.2) a := by
        cases a <;> rfl
      simpa only [ho, hi] using h
    exact (hvalue first).symm.trans ((hind k first second hfirstMono hsecondMono φ names).trans (hvalue second))

/-- Saturation copies an entire small indiscernible sequence into the
ambient model and fixes its base and its first named tuple. -/
theorem IsIndiscernibleOver.exists_copy_in_saturatedModel
    (e : ElementaryEmbedding U.toPrestructure V.toPrestructure)
    (hsat : IsSaturated U.toPrestructure κ)
    (base : ∀ r, Base r → U.Carrier r) (parameter : ∀ r, Names r → U.Carrier r)
    (copies : ℕ → ∀ r, Names r → V.Carrier r)
    (hfirst : copies 0 = fun r a => e r (parameter r a))
    (hind : IsIndiscernibleOver (fun r a => e r (base r a)) copies)
    (hsmall : Cardinal.mk (Σ r, (Base r ⊕ Names r) ⊕ (ℕ × Names r)) < κ) :
    ∃ image : ℕ → ∀ r, Names r → U.Carrier r,
      image 0 = parameter ∧ IsIndiscernibleOver base image ∧
      ParameterInterpretationsHaveSameType
        (Parameters := fun r => (Base r ⊕ Names r) ⊕ (ℕ × Names r))
        V.toPrestructure U.toPrestructure
        (fun r => Sum.elim (fun a => e r (Sum.elim (base r) (parameter r) a)) (fun i => copies i.1 r i.2))
        (fun r => Sum.elim (Sum.elim (base r) (parameter r)) (fun i => image i.1 r i.2)) := by
  let sourceBase (r : L.SortType) (a : Base r) := e r (base r a)
  let fixed (r : L.SortType) := Sum.elim (base r) (parameter r)
  have hsource : (fun r => Sum.elim (sourceBase r) (copies 0 r)) = fun r a => e r (fixed r a) := by
    funext r a
    cases a with
    | inl a => rfl
    | inr a => exact congrFun (congrFun hfirst r) a
  have he : ParameterInterpretationsHaveSameType V.toPrestructure U.toPrestructure
      (fun r => Sum.elim (sourceBase r) (copies 0 r)) fixed := by
    rw [hsource]
    intro k Δ φ names
    exact (e.map_formula φ (fun i => fixed (Δ i) (names i))).symm
  obtain ⟨image, hzero, hindImage, htransported⟩ :=
    IsIndiscernibleOver.exists_copy_of_first_sameType hsat base parameter sourceBase copies he hind hsmall
  refine ⟨image, hzero, hindImage, ?_⟩
  have hpoint (r : L.SortType) : Sum.elim (sourceBase r) (copies 0 r) = fun a => e r (fixed r a) :=
    congrFun hsource r
  intro k Δ φ names
  simpa only [hpoint] using htransported φ names

namespace CompleteTypeSpace

/-- Countably many copies of a small family still have small total names
at an uncountable saturation cardinal. -/
theorem sequenceNames_small (hcountable : Cardinal.aleph0 < κ)
    (hnames : Cardinal.mk (Σ r, Names r) < κ) :
    Cardinal.mk (Σ r, ℕ × Names r) < κ := by
  let moveIndex : (Σ r, ℕ × Names r) ≃ (Σ r, Names r) × ℕ :=
    (Equiv.sigmaCongrRight (fun r => Equiv.prodComm ℕ (Names r))).trans (Equiv.sigmaProdDistrib Names ℕ).symm
  rw [Cardinal.mk_congr moveIndex, Cardinal.mk_prod, Cardinal.mk_nat]
  simpa only [Cardinal.lift_uzero, Cardinal.lift_aleph0] using
    Cardinal.mul_lt_of_lt hcountable.le hnames hcountable

/-- A countable sequence of copies of a small parameter family remains
small, together with the base and the original family, at an uncountable
saturation cardinal. -/
theorem indiscernibleTestNames_small
    (hcountable : Cardinal.aleph0 < κ)
    (hbase : Cardinal.mk (Σ r, Base r) < κ) (hnames : Cardinal.mk (Σ r, Names r) < κ) :
    Cardinal.mk (Σ r, (Base r ⊕ Names r) ⊕ (ℕ × Names r)) < κ := by
  rw [Cardinal.mk_congr (Equiv.sigmaSumDistrib (fun r => Base r ⊕ Names r) (fun r => ℕ × Names r)),
    Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id,
    Cardinal.mk_congr (Equiv.sigmaSumDistrib Base Names), Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
  exact Cardinal.add_lt_of_lt hcountable.le (Cardinal.add_lt_of_lt hcountable.le hbase hnames)
    (sequenceNames_small hcountable hnames)

/-- Nondividing tested on sequences which may begin in any elementary
extension of the ambient model at the same carrier universe. -/
def DoesNotDivideOverInExtensions (base : ∀ r, Base r → U.Carrier r)
    {parameter : ∀ r, Names r → U.Carrier r}
    (p : CompleteTypeSpace U.toPrestructure parameter Γ) : Prop :=
  ∀ (V : Structure.{u, v, w, x} L) (e : ElementaryEmbedding U.toPrestructure V.toPrestructure)
    (copies : ℕ → ∀ r, Names r → V.Carrier r),
    copies 0 = (fun r a => e r (parameter r a)) →
    IsIndiscernibleOver (fun r a => e r (base r a)) copies →
    ∃ (W : Prestructure.{u, v, w, max u v w x} L)
      (f : ElementaryEmbedding V.toPrestructure W) (a : W.Assignment Γ),
      ∀ i, realizedCompleteTypeProfile W (fun r b => f r (copies i r b)) a = p.1

/-- Consistency of the copies of a profile depends only on the joint
parameter type of the sequence. -/
theorem exists_realizingCopies_of_parameterSameType
    (hinfinite : Cardinal.aleph0 ≤ κ) (hsmall : Cardinal.mk (Σ r, ℕ × Names r) < κ)
    (profile : CompleteTypeProfile L Names Γ)
    (source : ℕ → ∀ r, Names r → U.Carrier r) (target : ℕ → ∀ r, Names r → V.Carrier r)
    (hsame : ParameterInterpretationsHaveSameType (Parameters := fun r => ℕ × Names r)
      U.toPrestructure V.toPrestructure
      (fun r b => source b.1 r b.2) (fun r b => target b.1 r b.2))
    {W : Prestructure.{u, v, w, max u v w x} L}
    (f : ElementaryEmbedding U.toPrestructure W) (a : W.Assignment Γ)
    (ha : ∀ i, realizedCompleteTypeProfile W (fun r b => f r (source i r b)) a = profile) :
    ∃ (N : Prestructure.{u, v, w, max u v w x} L)
      (g : ElementaryEmbedding V.toPrestructure N) (b : N.Assignment Γ),
      ∀ i, realizedCompleteTypeProfile N (fun r c => g r (target i r c)) b = profile := by
  let extension := saturatedElementaryExtension V κ hinfinite
  let sourceNames (r : L.SortType) (b : ℕ × Names r) := f r (source b.1 r b.2)
  let targetNames (r : L.SortType) (b : ℕ × Names r) := extension.embedding r (target b.1 r b.2)
  have hparameters : ParameterInterpretationsHaveSameType W extension.target.toPrestructure
      sourceNames targetNames := by
    intro k Δ φ names
    exact (f.map_formula φ (fun i => source (names i).1 (Δ i) (names i).2)).symm.trans
      ((hsame φ names).trans
        (extension.embedding.map_formula φ (fun i => target (names i).1 (Δ i) (names i).2)))
  obtain ⟨b, hb⟩ := extension.isSaturated.exists_parameterizedTuple_sameType_of_parameterSameType
    sourceNames targetNames hsmall hparameters a
  have hprofile := realizedCompleteTypeProfile_eq_iff.mpr hb
  refine ⟨extension.target.toPrestructure, extension.embedding, b, fun i => ?_⟩
  funext φ
  have hvalue := congrFun hprofile (φ.reindexParameters (fun _ b => (i, b)))
  simp only [realizedCompleteTypeProfile_apply, ParameterizedFormula.value_reindexParameters] at hvalue
  exact hvalue.symm.trans (congrFun (ha i) φ)

/-- With saturation and small sequence names, testing nondividing in the
ambient model is equivalent to allowing sequences in elementary extensions. -/
theorem doesNotDivideOver_iff_inExtensions
    (hsat : IsSaturated U.toPrestructure κ) (hinfinite : Cardinal.aleph0 ≤ κ)
    (hsmall : Cardinal.mk (Σ r, (Base r ⊕ Names r) ⊕ (ℕ × Names r)) < κ)
    (base : ∀ r, Base r → U.Carrier r) {parameter : ∀ r, Names r → U.Carrier r}
    (p : CompleteTypeSpace U.toPrestructure parameter Γ) :
    DoesNotDivideOver base p ↔ DoesNotDivideOverInExtensions base p := by
  constructor
  · intro hinternal V e copies hfirst hind
    obtain ⟨image, hzero, hindImage, htransported⟩ :=
      hind.exists_copy_in_saturatedModel e hsat base parameter copies hfirst hsmall
    obtain ⟨W, f, a, ha⟩ := hinternal image hzero hindImage
    have hseq : Cardinal.mk (Σ r, ℕ × Names r) < κ := by
      rw [Cardinal.mk_congr (Equiv.sigmaSumDistrib (fun r => Base r ⊕ Names r) (fun r => ℕ × Names r)),
        Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id] at hsmall
      exact (self_le_add_left _ _).trans_lt hsmall
    exact exists_realizingCopies_of_parameterSameType hinfinite hseq p.1 image copies
      (fun φ names => (htransported φ (fun i => Sum.inr (names i))).symm) f a ha
  · intro hext copies hfirst hind
    exact hext U (ElementaryEmbedding.id U.toPrestructure) copies hfirst hind

end CompleteTypeSpace

end ContinuousLogic

namespace ConditionalKernelsNondividing

open ContinuousLogic GurarijBanachLattice MeasureTheory Nakano.Analysis Nakano.ContinuousLogic

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}
  {parameters : LanguageParameters} {interval : WeightedDefect.ExponentInterval}
  {n : ℕ} {Γ : Context (nakanoSignature parameters) n}

variable (hp : parameters.Compatible p)

local notation "Model" => standardNakanoStructure parameters p μ hp
local notation "M₀" => Structure.toPrestructure Model
local notation "Assignments" => Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ
local notation "latticeOf(" param ")" => parameterLatticeCarrier (namedVectors param)

/-- A geometric extension passes the nondividing tests in elementary
extensions of the saturated ambient presentation. -/
theorem realizedType_of_isGeometricExtension_doesNotDivideOverInExtensions
    {Names More : BallRadius → Type v}
    (base : ∀ r : BallRadius, Names r → ClosedBall (p.Space μ) r)
    (large : ∀ r : BallRadius, More r → ClosedBall (p.Space μ) r)
    (inc : ∀ r, Names r → More r) (hinc : ∀ r x, base r x = large r (inc r x))
    {κ : Cardinal.{v}} (hsat : IsSaturated M₀ κ) (hhom : IsStronglyHomogeneous Model κ)
    (hcountable : Cardinal.aleph0 < κ)
    (hsmall : Cardinal.mk (Σ r, Names r) < κ) (hlarge : Cardinal.mk (Σ r, More r) < κ)
    (hM : Theory.Models (Axioms2.theory parameters interval) M₀)
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (a : p.Space μ) (ha : 0 ≤ a) (haS : a ∈ latticeOf(base))
    (u : Assignments) (hua : ∀ i, (assignmentParameterBandPart latticeOf(base) u i).1 ∈ principalBand a)
    (hex : ∀ F : Finset (Σ r, (M₀).Carrier r), ∃ w : Assignments,
      IsGeometricExtension hp base (supplementParameter (M := M₀) base F) a u w)
    (w : Assignments) (hw : IsGeometricExtension hp base large a u w) :
    CompleteTypeSpace.DoesNotDivideOverInExtensions (U := Model) base
      (CompleteTypeSpace.realizedType M₀ large w) := by
  apply (CompleteTypeSpace.doesNotDivideOver_iff_inExtensions (U := Model) hsat hcountable.le
    (CompleteTypeSpace.indiscernibleTestNames_small hcountable hsmall hlarge) base
      (CompleteTypeSpace.realizedType M₀ large w)).mp
  exact realizedType_of_isGeometricExtension_doesNotDivideOver hp base large inc hinc
    hhom hcountable.le hsmall hlarge hM hqe a ha haS u hua hex w hw

end ConditionalKernelsNondividing
