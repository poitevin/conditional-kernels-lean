import ConditionalKernelsNondividing.SignedDyadicScalars
import ConditionalKernelsNondividing.TermRealizers
import GurarijBanachLattice.Foundations.LatticeEmbedding

/-! Every actual rational many-ball term is approximated by signed-dyadic
terms in its ORIGINAL output ball. The syntax sequence is independent of
the model and the assignment. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter GurarijBanachLattice MeasureTheory Nakano.Analysis Nakano.ContinuousLogic
open scoped Topology

noncomputable section

def IsDyadicFunction {k : ℕ} {domain : Fin k → BallRadius} {r : BallRadius} :
    BanachLatticeFunction domain r → Prop
  | .smul q _ _ _ => IsSignedDyadicRat q
  | _ => True

def dyadicFunctionApprox {k : ℕ} {domain : Fin k → BallRadius} {r : BallRadius}
    (symbol : BanachLatticeFunction domain r) (j : ℕ) : BanachLatticeFunction domain r := by
  cases symbol with
  | smul q n m h =>
    exact .smul (signedDyadicApprox q j) _ _
      ((mul_le_mul_of_nonneg_right (signedDyadicApprox_nnabs_le q j) (by positivity)).trans h)
  | zero n => exact .zero _
  | inclusion h => exact .inclusion h
  | add n => exact .add _
  | inf n => exact .inf _
  | sup n => exact .sup _
  | abs n => exact .abs _

theorem isDyadicFunction_dyadicFunctionApprox {k : ℕ} {domain : Fin k → BallRadius}
    {r : BallRadius} (symbol : BanachLatticeFunction domain r) (j : ℕ) :
    IsDyadicFunction (dyadicFunctionApprox symbol j) := by
  cases symbol <;> simp only [dyadicFunctionApprox, IsDyadicFunction]
  exact (signedDyadicApprox_spec _ j).1

variable {parameters : LanguageParameters} {n : ℕ}
  {Γ : Context (nakanoSignature parameters) n}

def IsDyadicTerm : {r : BallRadius} → Term (nakanoSignature parameters) Γ r → Prop
  | _, .variable _ => True
  | _, .func symbol args => IsDyadicFunction symbol ∧ ∀ i, IsDyadicTerm (args i)

def dyadicTermApprox : {r : BallRadius} → Term (nakanoSignature parameters) Γ r →
    ℕ → Term (nakanoSignature parameters) Γ r
  | _, .variable v, _ => .variable v
  | _, .func symbol args, j => .func (dyadicFunctionApprox symbol j)
      (fun i => dyadicTermApprox (args i) j)

theorem isDyadicTerm_dyadicTermApprox {r : BallRadius}
    (t : Term (nakanoSignature parameters) Γ r) (j : ℕ) : IsDyadicTerm (dyadicTermApprox t j) := by
  refine Term.rec (motive := fun _ t => IsDyadicTerm (dyadicTermApprox t j)) ?_ ?_ t
  · intro _ v
    trivial
  · intro k Δ r symbol args ih
    exact ⟨isDyadicFunction_dyadicFunctionApprox symbol j, ih⟩

/-- Convergence for one primitive operation, including its changing scalar. -/
theorem tendsto_dyadicFunctionApprox_on_balls {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [RealBanachLattice E] {k : ℕ} {Δ : Fin k → BallRadius} {r : BallRadius}
    (symbol : BanachLatticeFunction Δ r)
    (x : ℕ → Assignment (L := nakanoSignature parameters) (ClosedBall E) Δ)
    (z : Assignment (L := nakanoSignature parameters) (ClosedBall E) Δ)
    (h : ∀ i, Tendsto (fun j => (x j i).1) atTop (𝓝 (z i).1)) :
    Tendsto (fun j => (standardFunctionInterpretation (dyadicFunctionApprox symbol j) (x j)).1)
      atTop (𝓝 (standardFunctionInterpretation symbol z).1) := by
  cases symbol with
  | zero r => exact tendsto_const_nhds
  | inclusion hinc => exact h 0
  | smul q r s hbound => exact (tendsto_signedDyadicApprox q).smul (h 0)
  | add r => exact (h 0).add (h 1)
  | inf r =>
    have hc : Continuous (fun y : E × E => y.1 ⊓ y.2) :=
      continuous_fst.inf continuous_snd
    exact (hc.tendsto _).comp ((h 0).prodMk_nhds (h 1))
  | sup r =>
    have hc : Continuous (fun y : E × E => y.1 ⊔ y.2) :=
      continuous_fst.sup continuous_snd
    exact (hc.tendsto _).comp ((h 0).prodMk_nhds (h 1))
  | abs r =>
    exact ((lipschitzWith_latticeAbs (E := E)).continuous.tendsto _).comp (h 0)

variable {Ω : Type*} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}
  (hp : parameters.Compatible p)

local instance dyadicTermApproxRealBanachLattice : RealBanachLattice (p.Space μ) where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

local notation "M" => Structure.toPrestructure (standardNakanoStructure parameters p μ hp)

/-- Convergence for one primitive operation in a represented Nakano lattice. -/
theorem tendsto_dyadicFunctionApprox {k : ℕ} {Δ : Fin k → BallRadius} {r : BallRadius}
    (symbol : BanachLatticeFunction Δ r)
    (x : ℕ → Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Δ)
    (z : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Δ)
    (h : ∀ i, Tendsto (fun j => (x j i).1) atTop (𝓝 (z i).1)) :
    Tendsto (fun j => (standardFunctionInterpretation (dyadicFunctionApprox symbol j) (x j)).1)
      atTop (𝓝 (standardFunctionInterpretation symbol z).1) :=
  tendsto_dyadicFunctionApprox_on_balls symbol x z h

/-- Convergence of the same syntactic sequence in every canonical model.
Original output sorts stay fixed even at a sharp scalar bound. -/
theorem tendsto_dyadicTermApprox
    (a : (M).Assignment Γ) {r : BallRadius} (t : Term (nakanoSignature parameters) Γ r) :
    Tendsto (fun j => ((dyadicTermApprox t j).realize M a).1) atTop
      (𝓝 (t.realize M a).1) := by
  refine Term.rec (motive := fun _ t => Tendsto
    (fun j => ((dyadicTermApprox t j).realize M a).1) atTop (𝓝 (t.realize M a).1)) ?_ ?_ t
  · intro _ v
    cases v
    exact tendsto_const_nhds
  · intro k Δ r symbol args ih
    exact tendsto_dyadicFunctionApprox (parameters := parameters) symbol
      (fun j i => (dyadicTermApprox (args i) j).realize M a)
      (fun i => (args i).realize M a) ih

end
end ConditionalKernelsNondividing
