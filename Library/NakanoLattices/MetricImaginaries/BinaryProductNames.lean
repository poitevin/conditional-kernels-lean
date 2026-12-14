import NakanoLattices.MetricImaginaries.BinaryProductTransport
import NakanoLattices.MetricImaginaries.BinaryProductActions
import NakanoLattices.MetricImaginaries.PairSum

/-! The two unit-ball names and their sum in Proposition 11.9. -/

namespace NakanoLattices.MetricImaginaries.BinaryProduct

open ConditionalKernelsNondividing MeasureTheory Set
open scoped ENNReal

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

open BooleanNakanoSpace GurarijBanachLattice

variable (K : CompactNakanoRange)

attribute [local instance] productComplete productBoolean productLattice

local notation "massData" => coordinateModelMeasureData (μ K)

attribute [local instance] relative productCompleteLattice productInf productMin productSup productMax

open ContinuousLogic Nakano.ContinuousLogic

variable {D : Type} [CompleteBooleanAlgebra D]
    {ν : BooleanSigmaMeasureData D (fun f : ℕ → D => ⨆ n, f n)}
    {d : BooleanNakanoExponent (fun f : ℕ → D => ⨆ n, f n) (fun _ => isLUB_iSup)}
    {L : LanguageParameters} (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    (hp : (2 : ℝ≥0∞) ^ d.upper ≤ L.k₀)
    (e : ElementaryEmbedding (originalBallStructure (m := coordinateModelMeasureData (μ K))
      (p := exponent K) L hK).toPrestructure (originalBallStructure (m := ν) (p := d) L hp).toPrestructure)

local notation "M" => originalBallStructure (m := massData) (p := exponent K) L hK
local notation "N" => originalBallStructure (m := ν) (p := d) L hp
local notation "Θ" => cutModular (m := ν) (p := d)
local notation "bN" => cutModular_toReal_le_modularBound (m := ν) (p := d) L hp
local notation "dN" => abs_cutModular_toReal_sub_le_on_ball (m := ν) (p := d) L hp
open ContinuousLogic.UnorderedPairImaginary MetricImaginaries.Unordered

local notation "ι" => imageIsometry K hK hp e
local notation "r₁" => (1 : BallRadius)
local notation "Aut" => Isomorphism (N).toPrestructure (N).toPrestructure
local notation "T" => fun g : Aut => latticeIsometryOfModularBallEmbedding Θ Θ bN bN dN dN g.toEmbedding

def ball (k i : Bool) : ClosedBall (Space K) 1 := ⟨part K k i, by simpa using ind_norm_le K (bitEvent K k i)⟩

def unitBall : ClosedBall (Space K) 1 := ⟨a K, by simp [unit_norm]⟩

def ordered : (N).Assignment (pairContext r₁) :=
  ![e r₁ (ball K false true), e r₁ (ball K false false)]

local notation "ord" => ordered K hK hp e
local notation "entries₂" => entries N r₁ ord
local notation "anchor" => e r₁ (unitBall K)
local notation "named" => pointParameterFamily N («s» := r₁) anchor

theorem ordered_distinct : ord 0 ≠ ord 1 := by
  intro he
  have he' : u K = v K := congrArg Subtype.val (e.toEmbedding.injective r₁ he)
  have hd : |u K| ⊓ |v K| = 0 := (components K).2.2.1
  rw [he', inf_idem, abs_of_pos (components K).2.1] at hd
  exact (components K).2.1.ne' hd

theorem real_entries : realBallParameters entries₂ = {ι (u K), ι (v K)} := by
  have he (i : Bool) : (e r₁ (ball K false i)).1 = ι (part K false i) :=
    (image_ball K hK hp e r₁ (ball K false i)).symm
  ext x
  constructor
  · rintro ⟨⟨t, ⟨y, i, hi⟩⟩, rfl⟩
    cases hi
    fin_cases i
    · exact Or.inl (he true)
    · exact Or.inr (he false)
  · rintro (rfl | hx)
    · exact ⟨⟨r₁, ⟨ord 0, 0, rfl⟩⟩, he true⟩
    · rw [mem_singleton_iff.mp hx]
      exact ⟨⟨r₁, ⟨ord 1, 1, rfl⟩⟩, he false⟩

theorem real_anchor : realBallParameters named = {ι (a K)} := by
  have he : (anchor).1 = ι (a K) := (image_ball K hK hp e r₁ (unitBall K)).symm
  ext x
  rw [mem_singleton_iff]
  constructor
  · rintro ⟨⟨t, ⟨y, hy⟩⟩, rfl⟩
    change (⟨t, y⟩ : Σ z, (N).Carrier z) = ⟨r₁, anchor⟩ at hy
    cases hy
    exact he
  · rintro rfl
    exact ⟨⟨r₁, ⟨anchor, rfl⟩⟩, he⟩

theorem anchor_small :
    Cardinal.mk (Σ t, LiftedSubsetNames (N) named t) < Cardinal.aleph0 := by
  let f : Unit → (Σ t, LiftedSubsetNames (N) named t) :=
    fun _ => ⟨r₁, ULift.up ⟨anchor, rfl⟩⟩
  have hs : Function.Surjective f := by
    rintro ⟨t, ⟨⟨x, hx⟩⟩⟩
    change (⟨t, x⟩ : Σ z, (N).Carrier z) = ⟨r₁, anchor⟩ at hx
    cases hx
    exact ⟨(), rfl⟩
  exact Cardinal.lt_aleph0_iff_finite.mpr (Finite.of_surjective f hs)

/-- Addition has target B₂. Its value there is the same vector as the
unit named in B₁. -/
theorem total_val : (total N ord).1 = ι (a K) := by
  change (e r₁ (ball K false true)).1 + (e r₁ (ball K false false)).1 = _
  rw [← image_ball, ← image_ball, ← (ι).map_add]
  exact congrArg ι (components K).2.2.2.1

theorem extends_action (b : Bool) (g : Aut)
    (hg : ∀ t x, g t (e t x) = e t (ballMap K hK b t x)) (x : Space K) :
    T g (ι x) = ι (pullback K b x) := by
  obtain ⟨t, ht⟩ := exists_ballRadius_ge ‖x‖
  let y : (M).Carrier t := ⟨x, ht⟩
  change T g (ι y.1) = _
  rw [image_ball, latticeIsometryOfModularBallEmbedding_apply_ball, hg, ← image_ball,
    ballMap_val]

theorem exchange {κ : Cardinal.{0}} (hhom : IsStronglyHomogeneous N κ)
    (hκ : Cardinal.aleph0 < κ) :
    ∃ g : Aut, g.toEmbedding.mapAssignment ord = swap (N).toPrestructure r₁ ord ∧
      ∀ x : Space K, T g (ι x) = ι (pullback K false x) := by
  obtain ⟨g, hg⟩ := extend K hK false hhom hκ e
  refine ⟨g, ?_, extends_action K hK hp e false g hg⟩
  have hx (i : Bool) : g r₁ (e r₁ (ball K false i)) = e r₁ (ball K false (!i)) := by
    rw [hg]
    exact congrArg (e r₁) (Subtype.ext (flip_part K i))
  funext i
  fin_cases i
  · exact hx true
  · exact hx false

end
end NakanoLattices.MetricImaginaries.BinaryProduct
