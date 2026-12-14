import NakanoLattices.Conditioning.BooleanOrbitQuotient
import NakanoLattices.MeasureAlgebras.BooleanMonotoneClass

/-! Rational cuts of the conditioning tests generate the original orbit events. -/

namespace NakanoLattices

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

noncomputable section

set_option autoImplicit false

variable {C X : Type*} [CompleteBooleanAlgebra C] [MeasurableSpace X]

local notation "joinSeq" => fun a : ℕ → C => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "eval[" β "," f "," hf "]" => IntrinsicRealScalar.toRational (coordinateScalar β joinLUB f hf)

/-- The Boolean range of the coordinate on Borel events. -/
def coordinateEventAlgebra (β : SigmaBooleanEvaluation X C joinSeq) : BooleanSubalgebra C where
  carrier := {a | ∃ (D : Set X) (hD : MeasurableSet D), a = β.value D hD}
  infClosed' := by
    rintro _ ⟨D, hD, rfl⟩ _ ⟨E, hE, rfl⟩
    exact ⟨D ∩ E, hD.inter hE, (β.map_inter joinLUB D E hD hE).symm⟩
  supClosed' := by
    rintro _ ⟨D, hD, rfl⟩ _ ⟨E, hE, rfl⟩
    exact ⟨D ∪ E, hD.union hE, (β.map_union joinLUB D E hD hE).symm⟩
  compl_mem' := by
    rintro _ ⟨D, hD, rfl⟩
    exact ⟨Dᶜ, hD.compl, (β.map_compl D hD).symm⟩
  bot_mem' := ⟨∅, MeasurableSet.empty, β.map_empty.symm⟩

theorem coordinateEventAlgebra_countableSupClosed (β : SigmaBooleanEvaluation X C joinSeq) :
    IsCountableSupClosed joinSeq (coordinateEventAlgebra β) := by
  intro a ha
  change ∀ n, ∃ (D : Set X) (hD : MeasurableSet D), a n = β.value D hD at ha
  choose D hD he using ha
  exact ⟨⋃ n, D n, MeasurableSet.iUnion hD, by rw [β.map_iUnion D hD]; exact congrArg _ (funext he)⟩

namespace BooleanMeasureAction

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousSMul G X] [MeasurableSMul₂ G X]

local notation "fixed[" a "]" => booleanFixedAlgebra (BooleanMeasureAction.event a)
local notation "Ω" => MulAction.orbitRel.Quotient G X

/-- The cuts of all the bounded Borel conditional tests in Proposition 6.20. -/
def conditionalOrbitCuts {m : BooleanSigmaMeasureData C joinSeq} (act : BooleanMeasureAction G C m)
    (hm : m.mass ⊤ ≠ ∞) (β : SigmaBooleanEvaluation X C joinSeq) : Set C :=
  {a | ∃ (f : X → ℝ) (hf : Measurable f) (M : ℝ≥0) (hM : ∀ x, |f x| ≤ M) (q : ℚ),
    a = (booleanConditionalExpectation m hm (fixed[act]) (booleanFixedAlgebra_countableSupClosed act.event)
      eval[β,f,hf] M (coordinate_boundedBy_of_pointwise β f hf M hM)).cut q}

/-- Rational cuts of the conditional averages generate exactly the orbit coordinate algebra. -/
theorem conditionalOrbitCuts_generate {m : BooleanSigmaMeasureData C joinSeq}
    (act : BooleanMeasureAction G C m) (hm : m.mass ⊤ ≠ ∞)
    (β : SigmaBooleanEvaluation X C joinSeq) (he : act.CoordinateEquivariant β) :
    booleanSigmaClosure (act.conditionalOrbitCuts hm β) = coordinateEventAlgebra (orbitCoordinate (G := G) β) := by
  let H := booleanSigmaClosure (act.conditionalOrbitCuts hm β)
  apply le_antisymm
  · apply booleanSigmaClosure_le (coordinateEventAlgebra_countableSupClosed _)
    rintro _ ⟨f, hf, M, hM, q, rfl⟩
    rw [conditionalExpectation_eq_orbitQuotientTest act hm β he f hf M hM]
    exact ⟨_, measurable_orbitQuotientTest (G := G) f hf measurableSet_Ioi, rfl⟩
  · intro a ha
    obtain ⟨D, hD, rfl⟩ := ha
    let t := orbitTestSequence (G := G) (X := X)
    have ht : MeasurableEmbedding t := orbitTestSequence_closedEmbedding.measurableEmbedding
    let F (n : ℕ) := orbitQuotientTest (G := G) (denseSeq C(X, ℝ) n)
    have hF (n : ℕ) : Measurable (F n) := (continuous_orbitQuotientTest _).measurable
    let f (n : ℕ) := eval[(orbitCoordinate (G := G) β),(F n),(hF n)]
    have hf (n : ℕ) (q : ℚ) : (f n).cut q ∈ H := by
      apply subset_booleanSigmaClosure
      let v := denseSeq C(X, ℝ) n
      let M : ℝ≥0 := ‖v‖₊
      have hM (x : X) : |v x| ≤ M :=
        (Real.norm_eq_abs _).ge.trans (ContinuousMap.norm_coe_le_norm v x)
      refine ⟨v, v.continuous.measurable, M, hM, q, ?_⟩
      rw [conditionalExpectation_eq_orbitQuotientTest act hm β he _ _ _ hM]
    have hA := ht.measurableSet_image' hD
    let γ := (orbitCoordinate (G := G) β).comap t ht.measurable
    have hγ : γ.value (t '' D) hA = (orbitCoordinate (G := G) β).value D hD := by
      simp only [γ, SigmaBooleanEvaluation.comap]
      congr 1
      exact ht.injective.preimage_image D
    rw [← hγ, intrinsicJointBorel_unique joinSeq joinLUB f γ (fun _ _ => rfl) hA]
    exact conditioning_jointBorelValue_mem m hm H (booleanSigmaClosure_countableSupClosed _) f hf hA

/-- A generating equivariant coordinate makes the orbit events all the fixed events. -/
theorem orbitCoordinate_algebra_eq_fixed {m : BooleanSigmaMeasureData C joinSeq}
    (act : BooleanMeasureAction G C m) (hm : m.mass ⊤ ≠ ∞)
    (β : SigmaBooleanEvaluation X C joinSeq) (he : act.CoordinateEquivariant β)
    (hgen : booleanSigmaClosure (coordinateEventAlgebra β : Set C) = ⊤) :
    coordinateEventAlgebra (orbitCoordinate (G := G) β) = fixed[act] := by
  have htop : coordinateEventAlgebra β = ⊤ := le_antisymm le_top (hgen ▸
    booleanSigmaClosure_le (coordinateEventAlgebra_countableSupClosed β) subset_rfl)
  apply le_antisymm
  · rintro _ ⟨D, hD, rfl⟩
    exact orbitCoordinate_value_fixed act β he D hD
  · intro a ha
    have haβ : a ∈ coordinateEventAlgebra β := htop.symm ▸ (show a ∈ (⊤ : BooleanSubalgebra C) from trivial)
    obtain ⟨D, hD, rfl⟩ := haβ
    let f : X → ℝ := D.indicator (fun _ => 1)
    have hf : Measurable f := measurable_const.indicator hD
    have hM (x : X) : |f x| ≤ (1 : ℝ≥0) := by by_cases hx : x ∈ D <;> simp [f, hx]
    let a := β.value D hD
    have hχ : eval[β,f,hf] = booleanScalarIndicator joinSeq joinLUB a :=
      (booleanScalarIndicator_coordinate β D hD).symm
    have hcuts (q : ℚ) : (eval[β,f,hf]).cut q ∈ fixed[act] := by
      rw [hχ, booleanScalarIndicator_cut]
      split_ifs
      · exact (fixed[act]).top_mem
      · exact ha
      · exact (fixed[act]).bot_mem
    have hes := booleanConditionalExpectation_fix m hm (fixed[act])
      (booleanFixedAlgebra_countableSupClosed act.event) eval[β,f,hf] 1
      (coordinate_boundedBy_of_pointwise β f hf 1 hM) hcuts
    rw [conditionalExpectation_eq_orbitQuotientTest act hm β he f hf 1 hM, hχ] at hes
    have hhalf := congrArg (fun s : IntrinsicRationalScalar C ⊥ ⊤ => s.cut (1 / 2)) hes
    simp only [booleanScalarIndicator_cut, if_neg (by norm_num : ¬ (1 / 2 : ℚ) < 0),
      if_pos (by norm_num : (1 / 2 : ℚ) < 1)] at hhalf
    exact ⟨_, measurable_orbitQuotientTest (G := G) f hf measurableSet_Ioi, hhalf.symm⟩

end BooleanMeasureAction
end
end NakanoLattices
