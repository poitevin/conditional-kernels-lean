import NakanoLattices.MetricImaginaries.PairWeakCode
import NakanoLattices.Reconstruction.CompactClassification
import Axioms2.OrderContinuityModel

/-! Lemma 11.4 in the many-ball language. The sum in B₂ is the value of
the addition symbol. Its invariance only uses commutativity. -/

namespace NakanoLattices.MetricImaginaries.Unordered

open Axioms2 ContinuousLogic ContinuousLogic.UnorderedPairImaginary
open ContinuousLogic.CountableDefinableMetricQuotientFamily
open ContinuousLogic.CountableImaginaryFamily (family distances approximates)
open Nakano.ContinuousLogic Nakano.ContinuousLogic.NakanoTheory

noncomputable section
set_option autoImplicit false
universe v

variable {L : LanguageParameters} {K : CompactNakanoRange}
  {A : Structure.{0,0,0,v} (nakanoSignature L)}

local notation "M" => A.toPrestructure
local notation "V" => expanded A
local notation "r" => (1 : BallRadius)
local notation "T" => A.Assignment (pairContext r)

def sumTerm (L : LanguageParameters) : Term (nakanoSignature L) (pairContext r) (r + r) :=
  NakanoTerm.add (.variable (.ofIndex 0)) (.variable (.ofIndex 1))

def total (A : Structure.{0,0,0,v} (nakanoSignature L)) (p : A.Assignment (pairContext r)) :
    A.Carrier (r + r) := (sumTerm L).realize A.toPrestructure p

private theorem total_reduct (hR : (reconstructionTheory L K.enclosingInterval).Models M)
    (p : T) : total A p = (modelReduct hR).ballAdd r (p 0) (p 1) := by
  change (M).functionInterpretation (.add r) _ = (M).functionInterpretation (.add r) _
  congr 1
  funext i
  fin_cases i <;> rfl

variable (hA : (atomlessCompactRangeTheory L K).Models A.toPrestructure)

include hA in
theorem total_swap (p : T) : total A (swap M r p) = total A p := by
  have hR : (reconstructionTheory L K.enclosingInterval).Models M :=
    fun φ hφ => hA φ (Or.inl (Or.inl (Or.inl hφ)))
  rw [total_reduct hR, total_reduct hR]
  exact (modelReduct hR).ballAdd_comm r (p 1) (p 0)

variable {κ : Cardinal.{v}} (hsat : IsSaturated A.toPrestructure κ)
  (hhom : IsStronglyHomogeneous A κ) (hκ : Cardinal.aleph0 < κ)

include hA hsat hhom hκ

theorem total_definable (p : T) :
    total A p ∈ definableClosure V (parameter A r p) (.inl (r + r)) := by
  rw [definableClosure_eq_automorphismFixedPoints (saturated A hsat hκ)
    (homogeneous A hsat hhom hκ) hκ.le _ _ ((parameter_small A r p).trans hκ)]
  intro g hg
  have he : g (.inl (r + r)) (total A p) =
      total A ((restrict A g).toEmbedding.mapAssignment p) :=
    (restrict A g).toEmbedding.realize_term (sumTerm L) p
  rcases (fixes_iff A r g p).mp hg with h | h
  · exact he.trans (congrArg (total A) h)
  · exact he.trans ((congrArg (total A) h).trans (total_swap hA p))

/-- Lemma 11.4. Repetitions are allowed. Only the last assertion uses
distinctness and an exchange. All closures and orbits are taken in the
simultaneous expansion by completed quotient sorts. -/
theorem unit_pair (p : T) :
    IsWeakRealCode (family M) (distances M) (approximates M) (U := A)
      (s := .inr (index A r)) (image A r p) (entries A r p) ∧
    total A p ∈ definableClosure V (parameter A r p) (.inl (r + r)) ∧
    (p 0 ≠ p 1 → ∀ g : Isomorphism M M, g.toEmbedding.mapAssignment p = swap M r p →
      ∀ i : Fin 2, (automorphismOrbit V (parameter A r p) (.inl r) (p i)).ncard = 2) :=
  ⟨weak_code A r hsat hhom hκ p, total_definable hA hsat hhom hκ p,
    fun hne g hg => two_conjugates A r p hne g hg⟩

end
end NakanoLattices.MetricImaginaries.Unordered
