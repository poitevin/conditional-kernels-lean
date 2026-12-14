import GurarijBanachLattice.ModelTheory.ContinuousAlgebraicClosure
import NakanoLattices.ParameterBands.DefinableClosure
import NakanoLattices.ParameterBands.RatioTrace
import NakanoLattices.ParameterBands.SupportExponentTransport
import NakanoLattices.ParameterBands.SupportRatioTransport
import NakanoLattices.Signatures.BooleanNakanoBalls

/-! Measurable multiples on the original support are fixed by the parameter stabilizer (Lemma 7.8). -/

namespace NakanoLattices.BooleanNakanoSpace

open ContinuousLogic ConditionalKernelsNondividing GurarijBanachLattice Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

universe u

variable {C : Type u} [CompleteBooleanAlgebra C]

local notation "joins" => fun a : ℕ → _ => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup
local instance definableRatiosRelative (e : C) : CompleteBooleanAlgebra (Iic e) :=
  principalIdealCompleteBooleanAlgebra e

variable {μ : BooleanSigmaMeasureData C (fun a : ℕ → C => ⨆ n, a n)}
  {p : BooleanNakanoExponent (fun a : ℕ → C => ⨆ n, a n) (fun _ => isLUB_iSup)}

local notation "X" => BooleanNakanoSpace μ p
local notation "σ" => fun x : X => booleanScalarSupport joins joinLUB x.scalar
local notation "R" => fun x : X => Iic (σ x)

private def supportEventHomTo (J : LatticeLinearIsometry X X) (a b : X) (ha : 0 ≤ a)
    (hb : J a = b) : BoundedLatticeHom (R a) (R b) :=
  hb ▸ supportEventHom J a ha

private theorem supportEventHomTo_leftOrdContinuous (J : LatticeLinearIsometry X X)
    (a b : X) (ha : 0 ≤ a) (hb : J a = b) (hJ : ∀ x, cutModular (J x) = cutModular x) :
    LeftOrdContinuous (supportEventHomTo J a b ha hb) := by
  subst b
  exact supportEventHom_leftOrdContinuous J a ha hJ

private theorem supportEventHomTo_ratioCut (J : LatticeLinearIsometry X X)
    (a b x : X) (ha : 0 ≤ a) (hb : J a = b) (r : ℚ) :
    supportEventHomTo J a b ha hb ((supportRatio a x).cut r) =
      (supportRatio b (J x)).cut r := by
  subst b
  exact supportEventHom_ratioCut J a x ha r

private theorem supportEventHomTo_exponentCut (J : LatticeLinearIsometry X X)
    (a b : X) (ha : 0 ≤ a) (hb : J a = b) (hJ : ∀ x, cutModular (J x) = cutModular x)
    (r : ℚ) :
    supportEventHomTo J a b ha hb ((conditionalScaleSupportExponent a).cut r) =
      (conditionalScaleSupportExponent b).cut r := by
  subst b
  change supportEventHom J a ha ((conditionalScaleSupportExponent a).cut r) = _
  rw [← supportScalarMap_cut J a ha hJ,
    supportScalarMap_exponent J a ha hJ isCompact_Icc p.full p.full]

/-- An isometry preserving the modular and fixing the parameters fixes every
event in the local algebra of a positive anchor from the generated lattice. -/
private theorem supportEventHomTo_fixes_supportRatioAlgebra (J : LatticeLinearIsometry X X)
    (hJ : ∀ x, cutModular (J x) = cutModular x) (S : Set X) (hS : ∀ x ∈ S, J x = x)
    (a : X) (ha : 0 ≤ a) (hJa : J a = a) (d : R a) (hd : d ∈ supportRatioAlgebra S a) :
    supportEventHomTo J a a ha hJa d = d := by
  let j := supportEventHomTo J a a ha hJa
  let H : BooleanSubalgebra (R a) :=
    { carrier := {b | j b = b}
      infClosed' := fun b hb c hc => by
        change j (b ⊓ c) = b ⊓ c
        rw [map_inf j, show j b = b from hb, show j c = c from hc]
      supClosed' := fun b hb c hc => by
        change j (b ⊔ c) = b ⊔ c
        rw [map_sup j, show j b = b from hb, show j c = c from hc]
      compl_mem' := fun {b} hb => by
        change j bᶜ = bᶜ
        rw [map_compl' j, show j b = b from hb]
      bot_mem' := map_bot j }
  have hH : IsCountableSupClosed joins H := by
    intro f hf
    change j (⨆ n, f n) = ⨆ n, f n
    exact ((supportEventHomTo_leftOrdContinuous J a a ha hJa hJ).map_iSup f).trans
      (iSup_congr (fun k => hf k))
  have hle : supportRatioAlgebra S a ≤ H := by
    apply booleanSigmaClosure_le hH
    rintro d (⟨r, rfl⟩ | ⟨x, hx, r, rfl⟩)
    · exact supportEventHomTo_exponentCut J a a ha hJa hJ r
    · change supportEventHomTo J a a ha hJa ((supportRatio a x).cut r) = _
      rw [supportEventHomTo_ratioCut, hS x hx]
  exact hle hd

/-- The original ratio measurable over the local algebra determines a
fixed vector in the anchor band. A surjectivity hypothesis is unnecessary. -/
theorem fixed_of_measurable_supportRatio (J : LatticeLinearIsometry X X)
    (hJ : ∀ x, cutModular (J x) = cutModular x) (S : Set X) (hS : ∀ x ∈ S, J x = x)
    (a f : X) (ha : 0 ≤ a) (haS : a ∈ ClosedBanachSublattice.generated S)
    (hf : f ∈ principalBand a) (hcuts : ∀ r, (supportRatio a f).cut r ∈ supportRatioAlgebra S a) :
    J f = f := by
  have hJa : J a = a :=
    (LatticeLinearIsometry.eqOn_generated (g := LatticeLinearIsometry.id) hS) haS
  have hproj : eventProjection (σ a) f = f := by
    rw [principalBand_eq_supportBand, mem_eventBand_iff] at hf
    exact (eventProjection_eq_self_iff _ _).mpr hf
  have hproj' : eventProjection (σ a) (J f) = J f := by
    have h := map_principalProjection J a f ha
    rw [hproj, hJa] at h
    exact h.symm
  have hr : supportRatio a (J f) = supportRatio a f := by
    apply IntrinsicRationalScalar.ext
    intro r
    exact (supportEventHomTo_ratioCut J a a f ha hJa r).symm.trans
      (supportEventHomTo_fixes_supportRatioAlgebra J hJ S hS a ha hJa _ (hcuts r))
  simpa only [hproj, hproj'] using principalProjection_eq_of_supportRatio_eq a (J f) f hr

section Definability

variable {L : LanguageParameters} (hL : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)

local notation "M" => originalBallStructure (m := μ) L hL
local notation "Aut" => Isomorphism (M).toPrestructure (M).toPrestructure
local notation "Θ" => cutModular (m := μ) (p := p)
local notation "hb" => cutModular_toReal_le_modularBound (m := μ) L hL
local notation "hd" => abs_cutModular_toReal_sub_le_on_ball (m := μ) L hL
local notation "J" => fun g : Aut => latticeIsometryOfModularBallEmbedding Θ Θ hb hb hd hd g.toEmbedding

/-- A vector in a generated anchor's principal band is definable when its
ratio is measurable over the trace of the manuscript's parameter algebra. -/
theorem realDefinableClosure_of_measurable_supportRatio
    {κ : Cardinal.{u}} (hsat : IsSaturated (M).toPrestructure κ)
    (hhom : IsStronglyHomogeneous M κ) (hκ : Cardinal.aleph0 ≤ κ)
    (A : ∀ r, Set (ClosedBall X r)) (hA : Cardinal.mk (Σ r, LiftedSubsetNames M A r) < κ)
    {K : Set ℝ} (hK : MeasurableSet K)
    (hp : (booleanScalarEvaluation joins joinLUB p.scalar).value K hK = ⊤)
    (a f : X) (ha : 0 ≤ a) (haA : a ∈ ClosedBanachSublattice.generated (realBallParameters A))
    (hf : f ∈ principalBand a)
    (hcuts : ∀ r, (supportRatio a f).cut r ∈ restrictBooleanSubalgebra
      (anchorSupport_le_parameterSupport haA) (parameterRatioAlgebra (realBallParameters A) hK)) :
    f ∈ realDefinableClosure («Θ» := Θ) (hbound := hb) (hdiff := hd) A := by
  rw [realDefinableClosure_eq_fixedRealSublattice hsat hhom hκ A hA]
  change ∀ g : Aut, g.Fixes A → J g f = f
  intro g hg
  have hJ : ∀ x, Θ (J g x) = Θ x :=
    modular_latticeIsometryOfModularBallEmbedding Θ Θ hb hb hd hd g.toEmbedding
      (fun x => x.finite_modular.ne) (fun x => x.finite_modular.ne)
  have hS : ∀ x ∈ realBallParameters A, J g x = x :=
    (fixes_iff_fixes_realBallParameters g A).mp hg
  have htrace := (parameterRatioAlgebra_restrictions (realBallParameters A) hK hp a haA ha).1
  exact fixed_of_measurable_supportRatio (J g) hJ (realBallParameters A) hS a f ha haA hf
    (fun r => htrace ▸ hcuts r)

end Definability
end
end NakanoLattices.BooleanNakanoSpace
