import NakanoLattices.MetricImaginaries.PairOrbits
import NakanoLattices.MetricImaginaries.RealCodes

/-! The unordered-pair sort inside the simultaneous expansion of Definition 11.1.
Only the first two entries of a tuple enter the formula. -/

namespace NakanoLattices.MetricImaginaries.Unordered

open ContinuousLogic ContinuousLogic.UnorderedPairImaginary
open ContinuousLogic.CountableDefinableMetricQuotient (Tuple truncate mapTuple profileCode)
open ContinuousLogic.CountableDefinableMetricQuotientFamily
open ContinuousLogic.CountableImaginaryFamily (family distances approximates isPseudometric)

noncomputable section
set_option autoImplicit false
universe v

variable {L : Signature.{0,0,0}} (A : Structure.{0,0,0,v} L) (s : L.SortType)

local notation "M" => A.toPrestructure
local notation "T" => A.Assignment (pairContext s)
local notation "Γ" => (fun _ : ℕ => s)
local notation "prefix₂" => @truncate L Γ M 2

/-- One index of the full expansion, using the same binary formula at every stage. -/
def index : CountableImaginaryFamily.QuotientData M where
  context := Γ
  schema := { arity := fun _ => 2, formulas := fun _ => distanceFormula s }
  distance a b := FormulaMetricQuotient.distanceValue M (distancePredicate s) (prefix₂ a) (prefix₂ b)
  approximates := by
    intro k a b
    have he := FormulaMetricQuotient.value_ofBinaryFormula M (distanceFormula s) (prefix₂ a) (prefix₂ b)
    exact (dist_eq_zero.mpr he.symm).trans_le (predicateApproximationError_pos k).le
  isPseudometric := {
    zero := fun a => (UnorderedPairImaginary.isPseudometric M s).zero (prefix₂ a)
    symm := fun a b => (UnorderedPairImaginary.isPseudometric M s).symm (prefix₂ a) (prefix₂ b)
    triangle := fun a b c =>
      (UnorderedPairImaginary.isPseudometric M s).triangle (prefix₂ a) (prefix₂ b) (prefix₂ c) }

/-- All admissible completed quotients together, including the pair sort. -/
abbrev expanded := expandStructure (family M) A (distances M) (approximates M)

local notation "V" => expanded A
local notation "q" => Sum.inr (index A s)
local notation "F" => family M
local notation "δ" => distances M
local notation "hδ" => CountableImaginaryFamily.isPseudometric M
local notation "h" => approximates M

/-- Fill unused positions by repeating the second coordinate. This choice
commutes with every map on the real sorts. -/
def pad (p : T) : Tuple Γ M := fun n => p (if n = 0 then 0 else 1)

theorem read_pad (p : T) : prefix₂ (pad A s p) = p := by
  funext i
  fin_cases i <;> rfl

def image (p : T) : (V).Carrier q :=
  profileCode M (index A s).distance (pad A s p)

def parameter (p : T) := pointParameterFamily V (s := q) (image A s p)

/-- The formula in the book gives the actual distance in the joint expansion. -/
theorem image_distance (p b : T) :
    dist (image A s p) (image A s b) = pairDistance M s p b := by
  refine ((index A s).isPseudometric.isometry_profileCode.dist_eq (pad A s p) (pad A s b)).trans ?_
  change (FormulaMetricQuotient.distanceValue M (distancePredicate s)
    (prefix₂ (pad A s p)) (prefix₂ (pad A s b)) : ℝ) = _
  rw [read_pad, read_pad, distanceValue_distancePredicate]

theorem image_eq_iff (p b : T) :
    image A s p = image A s b ↔ p = b ∨ p = swap M s b := by
  have hd := image_distance A s p b
  rw [← PairOrbits.zero_iff, ← hd]
  exact (show (profileCode M (index A s).distance (pad A s p) =
    profileCode M (index A s).distance (pad A s b)) ↔ _ from dist_eq_zero.symm)

abbrev restrict (g : Isomorphism (V).toPrestructure (V).toPrestructure) :=
  restrictAutomorphism F δ h g

abbrev lift (g : Isomorphism M M) : Isomorphism (V).toPrestructure (V).toPrestructure :=
  CountableImaginaryFamily.mapAutomorphism M g

theorem lift_real (g : Isomorphism M M) (t : L.SortType) (x : A.Carrier t) :
    lift A g (.inl t) x = g t x :=
  (mapAutomorphism_isCodeLift F δ h hδ g).1 t x

/-- Every automorphism, even when given on the full expansion, acts on an
unordered pair by applying its real restriction to the two entries. -/
theorem map_image (g : Isomorphism (V).toPrestructure (V).toPrestructure) (p : T) :
    g q (image A s p) = image A s ((restrict A g).toEmbedding.mapAssignment p) := by
  have hg : lift A (restrict A g) = g := mapAutomorphism_restrictAutomorphism F δ h hδ g
  exact (congrArg (fun k : Isomorphism (V).toPrestructure (V).toPrestructure =>
    k q (image A s p)) hg.symm).trans
      (CountableImaginaryFamily.mapAutomorphism_profileCode M (restrict A g) (index A s) (pad A s p))

theorem fixes_iff (g : Isomorphism (V).toPrestructure (V).toPrestructure) (p : T) :
    g.Fixes (parameter A s p) ↔ (restrict A g).toEmbedding.mapAssignment p = p ∨
      (restrict A g).toEmbedding.mapAssignment p = swap M s p := by
  rw [← image_eq_iff, ← map_image]
  constructor
  · exact fun hg => hg q (image A s p) rfl
  · intro hg t x hx
    change (⟨t, x⟩ : Σ t, (V).Carrier t) = ⟨q, image A s p⟩ at hx
    cases hx
    exact hg

theorem lift_fixes_iff (g : Isomorphism M M) (p : T) :
    (lift A g).Fixes (parameter A s p) ↔ g.toEmbedding.mapAssignment p = p ∨
      g.toEmbedding.mapAssignment p = swap M s p := by
  have he : (restrict A (lift A g)).toEmbedding.mapAssignment p = g.toEmbedding.mapAssignment p :=
    funext fun i => lift_real A g s (p i)
  refine (fixes_iff A s (lift A g) p).trans ?_
  rw [he]

end
end NakanoLattices.MetricImaginaries.Unordered
