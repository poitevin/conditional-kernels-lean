import ConditionalKernelsNondividing.FairBitFlip
import ConditionalKernelsNondividing.PositiveGenerator
import ContinuousLogic.Types.DefinableAutomorphism

/-! The positive native anchor 1+u is moved by a genuine source automorphism
fixing the literal typed name of 1. The complementary fair-bit coordinates
have equal full types over that same singleton parameter family. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter GurarijBanachLattice MeasureTheory Nakano.Analysis
  Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (p : Exponent (Ω × Bool))

def fairBitOneName : ClosedBall (p.Space (μ.prod fairBitMeasure)) (1 : BallRadius) :=
  ⟨fairBitAnchor μ p, by rw [norm_fairBitAnchor]; norm_num⟩

def fairBitOneParameters (r : BallRadius) : Set (ClosedBall (p.Space (μ.prod fairBitMeasure)) r) :=
  singletonVectorParameters (fairBitOneName μ p) r

def fairBitBadAnchor : p.Space (μ.prod fairBitMeasure) :=
  fairBitAnchor μ p + fairBitVector μ p false

theorem fairBitBadAnchor_ae :
    ((fairBitBadAnchor μ p).1 : Ω × Bool → ℝ) =ᵐ[μ.prod fairBitMeasure]
      fun x => 1 + fairBitReal x.2 := by
  filter_upwards [fairBitAnchor_ae μ p, fairBitVector_ae μ p false,
    AEEqFun.coeFn_add (fairBitAnchor μ p).1 (fairBitVector μ p false).1] with x ha hu hadd
  change ((fairBitAnchor μ p).1 + (fairBitVector μ p false).1) x = _
  rw [hadd, Pi.add_apply, ha, hu]
  rfl

theorem fairBitBadAnchor_ae_pos : ∀ᵐ x ∂μ.prod fairBitMeasure, 0 < (fairBitBadAnchor μ p).1 x := by
  filter_upwards [fairBitBadAnchor_ae μ p] with x hx
  rw [hx]
  cases hb : x.2 <;> norm_num [fairBitReal, hb]

theorem norm_fairBitBadAnchor_le_two : ‖fairBitBadAnchor μ p‖ ≤ 2 := by
  calc
    _ ≤ ‖fairBitAnchor μ p‖ + ‖fairBitVector μ p false‖ := norm_add_le _ _
    _ ≤ 1 + 1 := add_le_add (norm_fairBitAnchor μ p).le (norm_fairBitVector_le_one μ p false)
    _ = 2 := by norm_num

def fairBitBadAnchorName : ClosedBall (p.Space (μ.prod fairBitMeasure)) (2 : BallRadius) :=
  ⟨fairBitBadAnchor μ p, by simpa using norm_fairBitBadAnchor_le_two μ p⟩

variable (q : Exponent Ω)

theorem fairBitFlipVector_anchor :
    fairBitFlipVector μ q (fairBitAnchor μ (fairBitFactorExponent q)) =
      fairBitAnchor μ (fairBitFactorExponent q) := by
  apply Subtype.ext
  apply AEEqFun.ext
  filter_upwards [fairBitFlipVector_ae μ q (fairBitAnchor μ (fairBitFactorExponent q)),
    (measurePreserving_fairBitFlip μ).quasiMeasurePreserving.ae_eq_comp
      (fairBitAnchor_ae μ (fairBitFactorExponent q)),
    fairBitAnchor_ae μ (fairBitFactorExponent q)] with x hJ hx hy
  exact hJ.trans (hx.trans hy.symm)

theorem fairBitFlipVector_badAnchor_ne :
    fairBitFlipVector μ q (fairBitBadAnchor μ (fairBitFactorExponent q)) ≠
      fairBitBadAnchor μ (fairBitFactorExponent q) := by
  intro h
  change fairBitFlipVector μ q
      (fairBitAnchor μ (fairBitFactorExponent q) + fairBitVector μ (fairBitFactorExponent q) false) =
      fairBitAnchor μ (fairBitFactorExponent q) + fairBitVector μ (fairBitFactorExponent q) false at h
  rw [map_add, fairBitFlipVector_anchor, fairBitFlipVector_coordinate] at h
  have hvu := add_left_cancel h
  change fairBitVector μ (fairBitFactorExponent q) true =
    fairBitVector μ (fairBitFactorExponent q) false at hvu
  have hn := norm_fairBitVector_difference μ (fairBitFactorExponent q)
  rw [← hvu, sub_self, norm_zero] at hn
  exact zero_ne_one hn

variable {parameters : LanguageParameters} (hq : parameters.Compatible q)

theorem fairBitFlipIsomorphism_one :
    fairBitFlipIsomorphism μ q hq (1 : BallRadius) (fairBitOneName μ (fairBitFactorExponent q)) =
      fairBitOneName μ (fairBitFactorExponent q) :=
  Subtype.ext (fairBitFlipVector_anchor μ q)

theorem fairBitFlipIsomorphism_fixes_one :
    (fairBitFlipIsomorphism μ q hq).Fixes (fairBitOneParameters μ (fairBitFactorExponent q)) := by
  intro r x hx
  change (⟨r, x⟩ : Σ s, ClosedBall ((fairBitFactorExponent q).Space (μ.prod fairBitMeasure)) s) =
    ⟨(1 : BallRadius), fairBitOneName μ (fairBitFactorExponent q)⟩ at hx
  cases hx
  exact fairBitFlipIsomorphism_one μ q hq

theorem fairBitCoordinates_oneProfile_eq :
    realizedCompleteTypeProfile
        (standardNakanoStructure parameters (fairBitFactorExponent q) (μ.prod fairBitMeasure) hq).toPrestructure
        (fun r (a : fairBitOneParameters μ (fairBitFactorExponent q) r) => a.1)
        (fun _ : Fin 1 => fairBitVectorName μ (fairBitFactorExponent q) false) =
      realizedCompleteTypeProfile
        (standardNakanoStructure parameters (fairBitFactorExponent q) (μ.prod fairBitMeasure) hq).toPrestructure
        (fun r (a : fairBitOneParameters μ (fairBitFactorExponent q) r) => a.1)
        (fun _ : Fin 1 => fairBitVectorName μ (fairBitFactorExponent q) true) := by
  funext φ
  let σ := fairBitFlipIsomorphism μ q hq
  have h := ParameterizedFormula.value_isomorphism σ
    (fun r (a : fairBitOneParameters μ (fairBitFactorExponent q) r) => a.1)
    (fun r (a : fairBitOneParameters μ (fairBitFactorExponent q) r) => a.1)
    (σ.fixes_parameter (fairBitFlipIsomorphism_fixes_one μ q hq)) φ
    (fun _ : Fin 1 => fairBitVectorName μ (fairBitFactorExponent q) false)
  have ha : σ.toEmbedding.mapAssignment
      (fun _ : Fin 1 => fairBitVectorName μ (fairBitFactorExponent q) false) =
      (fun _ : Fin 1 => fairBitVectorName μ (fairBitFactorExponent q) true) := by
    funext i
    exact fairBitFlipIsomorphism_coordinate μ q hq false
  rw [ha] at h
  exact h

theorem fairBitBadAnchorName_not_definable :
    fairBitBadAnchorName μ (fairBitFactorExponent q) ∉
      definableClosure (standardNakanoStructure parameters (fairBitFactorExponent q)
        (μ.prod fairBitMeasure) hq)
        (fairBitOneParameters μ (fairBitFactorExponent q)) (2 : BallRadius) := by
  intro h
  have hf := (fairBitFlipIsomorphism μ q hq).fixed_of_mem_definableClosure
    (fairBitFlipIsomorphism_fixes_one μ q hq) h
  exact fairBitFlipVector_badAnchor_ne μ q (congrArg Subtype.val hf)

end
end ConditionalKernelsNondividing
