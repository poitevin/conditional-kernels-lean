import ConditionalKernelsNondividing.PointWeakRealCodes
import ContinuousLogic.Types.AlgebraicElementaryExtension

/-! Real weak codes descend through elementary embeddings of quotient expansions.

Algebraicity places every target code coordinate in the elementary image.
The real inverse image of the code defines the original point and remains
algebraic over it. Only completeness of the real source and target carriers
is used; no saturation, stability, or cardinal bound is imposed.
-/

namespace ContinuousLogic

open Set

noncomputable section

universe u v w a x y

/-- The image of a sorted singleton is the singleton of the image point. -/
theorem ElementaryEmbedding.parameterImage_pointParameterFamily
    {L : Signature.{u, v, w}} {U : Structure.{u, v, w, x} L} {N : Structure.{u, v, w, y} L}
    (e : ElementaryEmbedding U.toPrestructure N.toPrestructure)
    {s : L.SortType} (point : U.Carrier s) :
    e.parameterImage (pointParameterFamily U point) = pointParameterFamily N (e s point) := by
  funext r
  ext value
  constructor
  · rintro ⟨source, hs, rfl⟩
    change (⟨r, source⟩ : Σ t, U.Carrier t) = ⟨s, point⟩ at hs
    cases hs
    rfl
  · intro hv
    change (⟨r, value⟩ : Σ t, N.Carrier t) = ⟨s, e s point⟩ at hv
    have hr : r = s := congrArg Sigma.fst hv
    subst r
    have he : value = e s point := eq_of_heq (Sigma.mk.inj hv).2
    subst value
    exact ⟨point, rfl, rfl⟩

namespace CountableDefinableMetricQuotientFamily

variable {L : Signature.{u, v, w}} {ι : Type a}
    {U : Structure.{u, v, w, x} L} {N : Structure.{u, v, w, y} L}
    (F : Schema L ι)
    (δU : Distances F U.toPrestructure) (hU : Approximates F δU)
    (δN : Distances F N.toPrestructure) (hN : Approximates F δN)

local notation "Ue" => expandStructure F U δU hU
local notation "Ne" => expandStructure F N δN hN

variable (e : ElementaryEmbedding (expandStructure F U δU hU).toPrestructure
  (expandStructure F N δN hN).toPrestructure)

/-- Pull a real parameter family back along the real sorts of an elementary
embedding of the mixed expansions. -/
def realCodePreimage (T : ∀ r, Set (N.Carrier r)) (r : L.SortType) : Set (U.Carrier r) :=
  e (.inl r) ⁻¹' T r

/-- A countable target real family has countable real inverse image. -/
theorem countable_realCodePreimage (T : ∀ r, Set (N.Carrier r))
    [Countable (Σ r, LiftedSubsetNames N T r)] :
    Countable (Σ r, LiftedSubsetNames U (realCodePreimage F δU hU δN hN e T) r) := by
  let send : (Σ r, LiftedSubsetNames U (realCodePreimage F δU hU δN hN e T) r) →
      Σ r, LiftedSubsetNames N T r :=
    fun ⟨r, name⟩ => ⟨r, ULift.up ⟨e (.inl r) name.down.1, name.down.2⟩⟩
  have hinj : Function.Injective send := by
    rintro ⟨r, first⟩ ⟨s, second⟩ he
    have hrs : r = s := congrArg Sigma.fst he
    subst s
    have hn := eq_of_heq (Sigma.mk.inj he).2
    have hp : e (.inl r) first.down.1 = e (.inl r) second.down.1 :=
      congrArg (fun name => name.down.1) hn
    have hpoints := e.toEmbedding.injective (M := Ue) (N := Ne) (.inl r) hp
    exact congrArg (Sigma.mk r) (ULift.down_injective (Subtype.ext hpoints))
  exact hinj.countable

/-- If all target code coordinates lie in the elementary image, the image of
the pulled-back real base is exactly the original target real base. -/
theorem parameterImage_realBase_realCodePreimage (T : ∀ r, Set (N.Carrier r))
    (hrange : ∀ r, T r ⊆ range (e (.inl r))) :
    e.parameterImage (realBase F δU hU (realCodePreimage F δU hU δN hN e T)) = realBase F δN hN T := by
  funext s
  ext value
  cases s with
  | inl r =>
    constructor
    · rintro ⟨source, hs, rfl⟩
      exact hs
    · intro hv
      obtain ⟨source, he⟩ := hrange r hv
      refine ⟨source, ?_, he⟩
      change e (.inl r) source ∈ T r
      rwa [he]
  | inr i =>
    constructor
    · rintro ⟨source, hs, _⟩
      exact False.elim hs
    · exact False.elim

variable [completeU : ∀ r, CompleteSpace (U.Carrier r)] [completeN : ∀ r, CompleteSpace (N.Carrier r)]

include completeU completeN in
/-- A real weak code of an embedded point descends to a real weak code of
the source point. The code may be arbitrarily large, and only real-sort
completeness is required of the two original structures. -/
theorem isWeakRealCode_realCodePreimage {s : (signature F).SortType} (point : (Ue).Carrier s)
    (T : ∀ r, Set (N.Carrier r)) (hcode : IsWeakRealCode F δN hN (e s point) T) :
    IsWeakRealCode F δU hU point (realCodePreimage F δU hU δN hN e T) := by
  have hrange : ∀ r, T r ⊆ range (e (.inl r)) := by
    intro r value hv
    letI : CompleteSpace ((Ue).Carrier (.inl r)) := completeU r
    letI : CompleteSpace ((Ne).Carrier (.inl r)) := completeN r
    have hmem : value ∈ algebraicClosure Ne (e.parameterImage (pointParameterFamily Ue point)) (.inl r) := by
      rw [e.parameterImage_pointParameterFamily point]
      exact hcode.2 (.inl r) hv
    rw [← e.parameterImage_algebraicClosure (pointParameterFamily Ue point) (.inl r)] at hmem
    obtain ⟨source, _, he⟩ := hmem
    exact ⟨source, he⟩
  constructor
  · apply e.mem_definableClosure_of_map_mem _ s point
    rw [parameterImage_realBase_realCodePreimage F δU hU δN hN e T hrange]
    exact hcode.1
  · intro t value hv
    cases t with
    | inl r =>
      letI : CompleteSpace ((Ue).Carrier (.inl r)) := completeU r
      apply e.mem_algebraicClosure_of_map_mem (pointParameterFamily Ue point) (.inl r) value
      rw [e.parameterImage_pointParameterFamily point]
      exact hcode.2 (.inl r) hv
    | inr i => exact False.elim hv

include completeU completeN in
/-- Countable real weak-code existence descends to a complete elementary
source. The source needs no saturation, homogeneity, or stability hypothesis. -/
theorem exists_countable_weakRealCode_of_elementary {s : (signature F).SortType}
    (point : (Ue).Carrier s)
    (htarget : ∃ T : ∀ r, Set (N.Carrier r),
      Countable (Σ r, LiftedSubsetNames N T r) ∧ IsWeakRealCode F δN hN (e s point) T) :
    ∃ S : ∀ r, Set (U.Carrier r),
      Countable (Σ r, LiftedSubsetNames U S r) ∧ IsWeakRealCode F δU hU point S := by
  obtain ⟨T, hcount, hcode⟩ := htarget
  letI : Countable (Σ r, LiftedSubsetNames N T r) := hcount
  exact ⟨realCodePreimage F δU hU δN hN e T,
    countable_realCodePreimage F δU hU δN hN e T,
    isWeakRealCode_realCodePreimage F δU hU δN hN e point T hcode⟩

end CountableDefinableMetricQuotientFamily

end

end ContinuousLogic
