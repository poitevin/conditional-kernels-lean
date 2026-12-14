import NakanoLattices.Signatures.BooleanNakanoBalls
import NakanoLattices.Stability.FiniteBandNorm

/-! Projecting terms and recovering their modular, norm and distance in §5.4. -/

namespace NakanoLattices.BooleanNakanoSpace

open ContinuousLogic Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section

variable {C : Type*} [BooleanAlgebra C] {cSup : (ℕ → C) → C}
  {hcSup : ∀ u, IsLUB (range u) (cSup u)} {m : BooleanSigmaMeasureData C cSup}
  {p : BooleanNakanoExponent cSup hcSup}

local notation "X" => BooleanNakanoSpace m p
local notation "Θ" => cutModular (m := m) (p := p)

/-- Projection keeps each argument in its declared ball. -/
def projectBall (e : C) {r : BallRadius} (x : ClosedBall X r) : ClosedBall X r :=
  ⟨eventProjection e x.1, (norm_eventProjection_le e x.1).trans x.2⟩

/-- Substitution of projected arguments computes the projection of the term value. -/
theorem eventProjection_realize {L : LanguageParameters} (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)
    {n : ℕ} {Γ : Context (nakanoSignature L) n} {r : BallRadius}
    (t : Term (nakanoSignature L) Γ r) (e : C) (a : ∀ i, ClosedBall X (Γ i)) :
    eventProjection e (t.realize (originalBallStructure L hp).toPrestructure a).1 =
      (t.realize (originalBallStructure L hp).toPrestructure (fun i => projectBall e (a i))).1 := by
  let M := (originalBallStructure (m := m) L hp).toPrestructure
  let b := fun i => projectBall e (a i)
  refine Term.rec (motive := fun _ t => eventProjection e (t.realize M a).1 =
    (t.realize M b).1) ?_ ?_ t
  · intro _ v
    cases v
    rfl
  · intro k Δ r symbol args ih
    change BanachLatticeFunction _ _ at symbol
    cases symbol with
    | zero => exact eventProjection_zero e
    | inclusion => exact ih 0
    | smul c =>
      exact (eventProjection_smul e (c : ℝ) _).trans (congrArg ((c : ℝ) • ·) (ih 0))
    | add => exact (eventProjection_add e _ _).trans (congrArg₂ (· + ·) (ih 0) (ih 1))
    | inf => exact (eventProjection_inf e _ _).trans (congrArg₂ (· ⊓ ·) (ih 0) (ih 1))
    | sup => exact (eventProjection_sup e _ _).trans (congrArg₂ (· ⊔ ·) (ih 0) (ih 1))
    | abs => exact (eventProjection_abs e _).trans (congrArg (fun x => |x|) (ih 0))

namespace FiniteExponentBands

variable {ι : Type*} [Fintype ι] (bands : FiniteExponentBands p ι)

section Terms

variable {L : LanguageParameters} (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)
  {n : ℕ} {Γ : Context (nakanoSignature L) n} {r : BallRadius}

local notation "M" => Structure.toPrestructure (originalBallStructure (m := m) L hp)

/-- The coordinate list consists of term norms on the original bands, with the
projected free variables still in their prescribed balls. -/
def projectedTermNorms (t : Term (nakanoSignature L) Γ r) (a : ∀ i, ClosedBall X (Γ i)) :
    ι → ℝ :=
  fun i => ‖(t.realize M (fun j => projectBall (bands.event i) (a j))).1‖

theorem term_realModular_eq_sum (t : Term (nakanoSignature L) Γ r) (a : ∀ i, ClosedBall X (Γ i)) :
    (Θ (t.realize M a).1).toReal =
      ∑ i, (bands.projectedTermNorms hp t a i) ^ bands.exponent i := by
  rw [bands.realModular_eq_sum]
  simp only [projectedTermNorms, eventProjection_realize hp t]

theorem term_norm_eq_finiteBandLuxemburgNorm
    (t : Term (nakanoSignature L) Γ r) (a : ∀ i, ClosedBall X (Γ i)) :
    ‖(t.realize M a).1‖ = finiteBandLuxemburgNorm bands.exponent (bands.projectedTermNorms hp t a) := by
  rw [bands.norm_eq_finiteBandLuxemburgNorm]
  simp only [eventProjection_realize hp t]
  rfl

theorem term_distance_eq_finiteBandLuxemburgNorm
    (s t : Term (nakanoSignature L) Γ r) (a : ∀ i, ClosedBall X (Γ i)) :
    dist (s.realize M a).1 (t.realize M a).1 =
      finiteBandLuxemburgNorm bands.exponent (fun i =>
        dist (s.realize M (fun j => projectBall (bands.event i) (a j))).1
          (t.realize M (fun j => projectBall (bands.event i) (a j))).1) := by
  simp only [dist_eq_norm, bands.norm_eq_finiteBandLuxemburgNorm ((s.realize M a).1 - (t.realize M a).1),
    eventProjection_sub, eventProjection_realize hp]

end Terms
end FiniteExponentBands
end
end NakanoLattices.BooleanNakanoSpace
