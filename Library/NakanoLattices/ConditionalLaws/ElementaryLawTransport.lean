import NakanoLattices.ConditionalLaws.SupportLawTransport
import NakanoLattices.Signatures.BooleanNakanoBalls
import NakanoLattices.Signatures.OriginalBallEmbeddings

/-! Lemma 8.3 for the original many-ball structures. -/

namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing ContinuousLogic GurarijBanachLattice MeasureTheory
  Nakano.ContinuousLogic Set
open scoped ENNReal NNReal

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

universe w

variable {C D : Type*} [CompleteBooleanAlgebra C] [CompleteBooleanAlgebra D]
  {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}
  {ν : BooleanSigmaMeasureData D (fun f : ℕ → D => ⨆ n, f n)}
  {q : BooleanNakanoExponent (fun f : ℕ → D => ⨆ n, f n) (fun _ => isLUB_iSup)}

local notation "joins" => fun f : ℕ → _ => ⨆ n, f n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "eval" => booleanScalarEvaluation joins joinLUB
local instance elementaryLawTransportIdeal {E : Type*} [CompleteBooleanAlgebra E] (e : E) :
    CompleteBooleanAlgebra (Iic e) := principalIdealCompleteBooleanAlgebra e

variable {Lang : LanguageParameters}
  (hp : (2 : ℝ≥0∞) ^ p.upper ≤ Lang.k₀) (hq : (2 : ℝ≥0∞) ^ q.upper ≤ Lang.k₀)
  (ι₀ : ElementaryEmbedding (originalBallStructure (m := μ) Lang hp).toPrestructure
    (originalBallStructure (m := ν) Lang hq).toPrestructure)

local notation "ΘX" => cutModular (m := μ) (p := p)
local notation "ΘY" => cutModular (m := ν) (p := q)
local notation "bx" => cutModular_toReal_le_modularBound (m := μ) Lang hp
local notation "by'" => cutModular_toReal_le_modularBound (m := ν) Lang hq
local notation "dx" => abs_cutModular_toReal_sub_le_on_ball (m := μ) Lang hp
local notation "dy" => abs_cutModular_toReal_sub_le_on_ball (m := ν) Lang hq

set_option maxHeartbeats 900000 in
/-- Under an elementary embedding, the anchored conditioning algebra maps
onto the target conditioning algebra, and every bounded law test
commutes with the embedding. This also applies to elementary inclusions. -/
theorem elementaryEmbedding_supportConditionalLaw_transport
    (S : Set (BooleanNakanoSpace μ p)) (a : BooleanNakanoSpace μ p) (ha : 0 ≤ a) :
    let J := latticeIsometryOfModularBallEmbedding ΘX ΘY bx by' dx dy ι₀.toEmbedding
    let hJ := modular_latticeIsometryOfModularBallEmbedding ΘX ΘY bx by' dx dy ι₀.toEmbedding
      (fun x => x.finite_modular.ne) (fun x => x.finite_modular.ne)
    (supportRatioAlgebra S a).map (supportEventHom J a ha) = supportRatioAlgebra (J '' S) (J a) ∧
      ∀ {ι : Type w} [Countable ι] (u : ι → BooleanNakanoSpace μ p)
        (L : (ι → ℝ) → ℝ) (hL : Measurable L) (R : ℝ≥0) (hR : ∀ z, |L z| ≤ (R : ℝ)),
        supportScalarMap J a ha hJ (supportConditionalLaw S a u L hL R hR) =
          supportConditionalLaw (J '' S) (J a) (fun i => J (u i)) L hL R hR := by
  intro J hJ
  let K := Icc (min p.lower q.lower) (max p.upper q.upper)
  have hK : IsCompact K := isCompact_Icc
  have hpK : (eval p.scalar).value K hK.measurableSet = ⊤ :=
    top_unique (p.full.ge.trans (coordinateValue_mono joins joinLUB (eval p.scalar)
      measurableSet_Icc hK.measurableSet (Icc_subset_Icc (min_le_left _ _) (le_max_left _ _))))
  have hqK : (eval q.scalar).value K hK.measurableSet = ⊤ :=
    top_unique (q.full.ge.trans (coordinateValue_mono joins joinLUB (eval q.scalar)
      measurableSet_Icc hK.measurableSet (Icc_subset_Icc (min_le_right _ _) (le_max_right _ _))))
  refine ⟨supportEventHom_map_supportRatioAlgebra J a ha hJ S hK hpK hqK, ?_⟩
  intro ι _ u L hL R hR
  exact supportConditionalLaw_transport J a ha hJ S hK hpK hqK u L hL R hR

end
end NakanoLattices.BooleanNakanoSpace
