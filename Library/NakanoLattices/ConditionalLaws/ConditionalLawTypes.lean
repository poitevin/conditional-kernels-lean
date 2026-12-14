import NakanoLattices.ConditionalLaws.DefinableLawValues
import NakanoLattices.ConditionalLaws.SupportLawTransport
import NakanoLattices.ConditionalLaws.TermLawModular
import NakanoLattices.ParameterBands.BandDisjointType

/-! Type comparison by the conditional distribution on a common anchor (Theorem 8.4). -/

namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing ContinuousLogic GurarijBanachLattice MeasureTheory
  Nakano.ContinuousLogic Set
open scoped ENNReal NNReal

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

universe u

variable {C : Type u} [CompleteBooleanAlgebra C]
  {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}
  {Lang : LanguageParameters} (hp : (2 : ℝ≥0∞) ^ p.upper ≤ Lang.k₀)

local notation "joins" => fun f : ℕ → C => ⨆ n, f n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "X" => BooleanNakanoSpace μ p
local notation "σ" => fun x : X => booleanScalarSupport joins joinLUB x.scalar
local notation "eval" => booleanScalarEvaluation joins joinLUB
local notation "Model" => originalBallStructure (m := μ) Lang hp
local notation "P" => (Model).toPrestructure
local notation "Θ" => cutModular (m := μ) (p := p)
local notation "bound" => cutModular_toReal_le_modularBound (m := μ) Lang hp
local notation "diffBound" => abs_cutModular_toReal_sub_le_on_ball (m := μ) Lang hp
local instance conditionalLawTypesIdeal (d : C) : CompleteBooleanAlgebra (Iic d) :=
  principalIdealCompleteBooleanAlgebra d

variable (A : ∀ r, Set (ClosedBall (BooleanNakanoSpace μ p) r))
  {n : ℕ} {Γ : Context (nakanoSignature Lang) n}

local notation "S" => realBallParameters A
local notation "Names" => LiftedSubsetNames (Model) A
local notation "param" => liftedSubsetParameter (Model) A
local notation "dcl" => realDefinableClosure («Θ» := Θ) (hbound := bound) (hdiff := diffBound) A
local notation "TypeEq" => ParameterizedTuplesHaveSameType P P param param
local notation "LawEq[" a "," x "," y "]" =>
  SameBooleanConditionalLaw (fun i => supportRatio a (x i).1)
    (conditionalScaleSupportMeasure a) (conditionalScaleSupportMeasure_finite a)
    (supportRatioAlgebra S a) (supportRatioAlgebra_countablyClosed S a)
    (fun i => supportRatio a (y i).1)

private def anchorLawVariableIndex {r : BallRadius} : Context.Variable Γ r → Fin n
  | .ofIndex i => i

set_option maxHeartbeats 1000000 in
/-- A parameterized term has equal modulars on tuples covered by the
anchor when their conditional laws agree there. -/
theorem parameterTerm_modular_eq_of_sameSupportLaw (a : X) (ha : 0 ≤ a)
    (x y : (P).Assignment Γ) (hcover : ∀ i, σ (x i).1 ≤ σ a ∧ σ (y i).1 ≤ σ a)
    (hLaw : LawEq[a, x, y])
    {m : ℕ} {Δ : Context (nakanoSignature Lang) m}
    (src : ∀ i, TupleVariableSource Γ Names (Δ i)) {r : BallRadius}
    (t : Term (nakanoSignature Lang) Δ r) :
    Θ (t.realize P (fun i => (src i).value P param x)).1 =
      Θ (t.realize P (fun i => (src i).value P param y)).1 := by
  let b (i : Fin m) : IntrinsicRationalScalar (Iic (σ a)) ⊥ ⊤ :=
    match src i with
    | .variable _ => booleanScalarConst (fun f : ℕ → Iic (σ a) => ⨆ n, f n) joinLUB 0
    | .parameter z => supportRatio a (param (Δ i) z).1
  let pick (i : Fin m) : Fin m ⊕ Fin n :=
    match src i with
    | .variable j => .inr (anchorLawVariableIndex (Γ := Γ) j)
    | .parameter _ => .inl i
  have hlookup (v : (P).Assignment Γ) : ∀ {r : (nakanoSignature Lang).SortType} (j : Context.Variable Γ r),
      (j.lookup v).1 = (v (anchorLawVariableIndex j)).1
    | _, .ofIndex _ => rfl
  have hb (i : Fin m) (q : ℚ) : (b i).cut q ∈ supportRatioAlgebra S a := by
    cases hs : src i with
    | «variable» j =>
      rw [show b i = booleanScalarConst (fun f : ℕ → Iic (σ a) => ⨆ n, f n) joinLUB 0 from by
        simp only [b, hs], booleanScalarConst_cut]
      split
      · exact BooleanSubalgebra.top_mem
      · exact BooleanSubalgebra.bot_mem
    | parameter z =>
      rw [show b i = supportRatio a (param (Δ i) z).1 from by simp only [b, hs]]
      exact subset_booleanSigmaClosure (Or.inr ⟨_, ⟨⟨Δ i, z.down⟩, rfl⟩, q, rfl⟩)
  have hr (v : (P).Assignment Γ) (i : Fin m) :
      supportRatio a ((src i).value P param v).1 = (Sum.elim b (fun j => supportRatio a (v j).1) ∘ pick) i := by
    cases hs : src i with
    | «variable» j => simp only [Function.comp_def, pick, hs, TupleVariableSource.value, Sum.elim_inr, hlookup]
    | parameter z => simp only [Function.comp_def, pick, hs, TupleVariableSource.value, Sum.elim_inl, b]
  have hc (i : Fin m) :
      eventProjection (σ a)ᶜ ((src i).value P param x).1 =
        eventProjection (σ a)ᶜ ((src i).value P param y).1 := by
    cases hs : src i with
    | parameter z => rfl
    | «variable» j =>
      simp only [TupleVariableSource.value, hlookup]
      have hzero (w : X) (hw : σ w ≤ σ a) : eventProjection (σ a)ᶜ w = 0 :=
        eventProjection_eq_zero_iff.mpr (disjoint_compl_left.mono_right hw).eq_bot
      rw [hzero _ (hcover (anchorLawVariableIndex j)).1, hzero _ (hcover (anchorLawVariableIndex j)).2]
  exact term_modular_eq_of_sameConditionalLaw hp a ha S b _ _ hb hLaw
    (fun i => (src i).value P param x) (fun i => (src i).value P param y) pick (hr x) (hr y) hc t

variable {K : CompactNakanoRange}

set_option maxHeartbeats 1000000 in
/-- Agreement of the conditional distributions on one common covering
anchor implies equality of the full types over the parameters. -/
theorem parameterizedSameType_of_sameSupportLaw
    (hM : (atomlessCompactRangeTheory Lang K).Models P) (a : X) (ha : 0 ≤ a)
    (x y : (P).Assignment Γ) (hcover : ∀ i, σ (x i).1 ≤ σ a ∧ σ (y i).1 ≤ σ a)
    (hLaw : LawEq[a, x, y]) : TypeEq x y := by
  have hvalue (φ : ParameterizedFormula (nakanoSignature Lang) Names Γ) :
      φ.formula.realize P (fun i => (φ.source i).value P param x) =
        φ.formula.realize P (fun i => (φ.source i).value P param y) := by
    let assign (v : (P).Assignment Γ) : (P).Assignment φ.formulaDomain :=
      fun i => (φ.source i).value P param v
    symm
    apply atomlessCompact_realize_eq_of_quantifierFree_eq hM hM (assign x) (assign y) _ φ.formula
    apply (originalBallStructure_quantifierFree_eq_iff_termModular_eq hp (assign x) (assign y)).mpr
    intro r t
    exact parameterTerm_modular_eq_of_sameSupportLaw hp A a ha x y hcover hLaw φ.source t
  intro condition
  cases h : condition.condition with
  | upper φ threshold =>
    have hφ := hvalue ⟨condition.formulaArity, condition.formulaDomain, condition.source, φ⟩
    change φ.realize P (condition.assignment P param x) = φ.realize P (condition.assignment P param y) at hφ
    simp only [ParameterizedFormulaCondition.SatisfiedBy, FormulaCondition.SatisfiedBy, h, hφ]
  | lower φ threshold =>
    have hφ := hvalue ⟨condition.formulaArity, condition.formulaDomain, condition.source, φ⟩
    change φ.realize P (condition.assignment P param x) = φ.realize P (condition.assignment P param y) at hφ
    simp only [ParameterizedFormulaCondition.SatisfiedBy, FormulaCondition.SatisfiedBy, h, hφ]

set_option maxHeartbeats 1100000 in
/-- A parameter-fixing automorphism fixes the rescaled law values at a
definable anchor. Recovering the ratios gives equality of the laws. -/
theorem sameSupportLaw_of_parameterizedSameType
    (hK : (2 : ℝ≥0∞) ^ K.upper ≤ Lang.k₀)
    (hM : (atomlessCompactRangeTheory Lang K).Models P)
    (hfull : (eval p.scalar).value K.values K.compact.measurableSet = ⊤)
    {κ : Cardinal.{u}} (hsat : IsSaturated P κ) (hhom : IsStronglyHomogeneous Model κ)
    (hκ : Cardinal.aleph0 < κ) (hA : Cardinal.mk (Σ r, Names r) < κ)
    (a : X) (ha₀ : 0 ≤ a) (ha : a ∈ dcl) (x y : (P).Assignment Γ) (hxy : TypeEq x y) :
    LawEq[a, x, y] := by
  obtain ⟨g, hg, hmap⟩ := (parameterizedSameType_iff_exists_automorphism hhom hκ.le A hA x y).mp hxy
  let J := latticeIsometryOfModularBallEmbedding Θ Θ bound bound diffBound diffBound g.toEmbedding
  have hJ := modular_latticeIsometryOfModularBallEmbedding Θ Θ bound bound diffBound diffBound g.toEmbedding
    (fun x => x.finite_modular.ne) (fun x => x.finite_modular.ne)
  have hfixed : dcl = (fixedRealSublattice («Θ» := Θ) (hbound := bound) (hdiff := diffBound) A : Set X) :=
    realDefinableClosure_eq_fixedRealSublattice hsat hhom hκ.le A hA
  have hfix (z : X) (hz : z ∈ dcl) : J z = z := by
    have hz' : z ∈ (fixedRealSublattice («Θ» := Θ) (hbound := bound) (hdiff := diffBound) A : Set X) :=
      hfixed ▸ hz
    exact (mem_fixedRealSublattice_iff A z).mp hz' g hg
  have hJa : J a = a := hfix a ha
  have hJS : J '' S = S := by
    have hS : ∀ x ∈ S, J x = x := (fixes_iff_fixes_realBallParameters g A).mp hg
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      rwa [hS z hz]
    · intro z hz
      exact ⟨z, hz, hS z hz⟩
  have hJx : (fun i => J (x i).1) = fun i => (y i).1 := by
    funext i
    exact (latticeIsometryOfModularBallEmbedding_apply_ball Θ Θ bound bound diffBound diffBound
      g.toEmbedding (Γ i) (x i)).trans (congrArg Subtype.val (hmap i))
  intro L hL R hR
  let f := supportConditionalLaw S a (fun i => (x i).1) L hL R hR
  have hf : BooleanScalarBoundedBy R f :=
    (booleanConditionalLaw_bounded (fun i => supportRatio a (x i).1)
      (conditionalScaleSupportMeasure a) (conditionalScaleSupportMeasure_finite a)
      (supportRatioAlgebra S a) (supportRatioAlgebra_countablyClosed S a) L hL R hR).1
  let v := boundedSupportProduct a f R hf
  have hv : v ∈ dcl := supportConditionalLaw_rescaled_mem_realDefinableClosure hp A
    hK hM hfull hsat hhom hκ hA a ha₀ ha (fun i => (x i).1) L hL R hR
  have hJv : J v = v := hfix v hv
  have hr : supportRatio a v = f := supportRatio_eq_of_scalar_eq_fromSupportScalar a v f rfl
  have hc : supportRatio (J a) (J v) = supportConditionalLaw (J '' S) (J a) (fun i => J (x i).1) L hL R hR := by
    rw [← supportScalarMap_ratio J a v ha₀ hJ, hr]
    exact supportConditionalLaw_transport J a ha₀ hJ S K.compact hfull hfull (fun i => (x i).1) L hL R hR
  rw [hJa, hJv, hJS, hJx] at hc
  exact hr.symm.trans hc

/-- A nonzero parameter band provides a common nonzero positive anchor
in the generated lattice, including when both tuples are zero. -/
theorem exists_commonPositiveParameterAnchor (x y : (P).Assignment Γ)
    (hband : ∀ i, σ (x i).1 ≤ parameterSupport S ∧ σ (y i).1 ≤ parameterSupport S)
    (hs : parameterSupport S ≠ ⊥) :
    ∃ a ∈ ClosedBanachSublattice.generated S, 0 < a ∧
      ∀ i, (x i).1 ∈ principalBand a ∧ (y i).1 ∈ principalBand a := by
  classical
  have hnonzero : ∃ v : S, σ v.1 ≠ ⊥ := by
    by_contra! h
    apply hs
    change (⨆ v : S, σ v.1) = ⊥
    exact le_antisymm (iSup_le fun v => (h v).le) bot_le
  obtain ⟨v, hv⟩ := hnonzero
  let w : Fin n ⊕ (Fin n ⊕ Unit) → X :=
    Sum.elim (fun i => (x i).1) (Sum.elim (fun i => (y i).1) (fun _ => v.1))
  have hw (i : Fin n ⊕ (Fin n ⊕ Unit)) : σ (w i) ≤ parameterSupport S := by
    rcases i with i | i
    · exact (hband i).1
    · rcases i with i | i
      · exact (hband i).2
      · exact support_le_parameterSupport v.2
  obtain ⟨a, ha, ha₀, hcover, hnz⟩ := exists_parameterCoveringAnchor S w hw
  have hv₀ : v.1 ≠ 0 := by
    intro h
    apply hv
    rw [h]
    change booleanScalarSupport joins joinLUB (0 : X).scalar = ⊥
    rw [booleanScalarSupport_eq_abs_cut_zero, ← scalar_abs, abs_zero, scalar_zero, booleanScalarConst_cut]
    simp
  refine ⟨a, ha, lt_of_le_of_ne ha₀ (hnz ⟨.inr (.inr ()), hv₀⟩).symm, fun i => ?_⟩
  exact ⟨hcover (.inl i), hcover (.inr (.inl i))⟩

set_option maxHeartbeats 1100000 in
/-- Theorem 8.4. For tuples in the parameter band, equality of type over
the parameters is equivalent to equality of the laws at every positive
definable common anchor. -/
theorem parameterizedSameType_iff_allCoveringAnchorLaws
    (hK : (2 : ℝ≥0∞) ^ K.upper ≤ Lang.k₀)
    (hM : (atomlessCompactRangeTheory Lang K).Models P)
    (hfull : (eval p.scalar).value K.values K.compact.measurableSet = ⊤)
    {κ : Cardinal.{u}} (hsat : IsSaturated P κ) (hhom : IsStronglyHomogeneous Model κ)
    (hκ : Cardinal.aleph0 < κ) (hA : Cardinal.mk (Σ r, Names r) < κ)
    (x y : (P).Assignment Γ)
    (hband : ∀ i, σ (x i).1 ≤ parameterSupport S ∧ σ (y i).1 ≤ parameterSupport S) :
    TypeEq x y ↔ ∀ a : X, a ∈ dcl → 0 < a →
      (∀ i, (x i).1 ∈ principalBand a ∧ (y i).1 ∈ principalBand a) → LawEq[a, x, y] := by
  constructor
  · intro hxy a ha ha₀ _
    exact sameSupportLaw_of_parameterizedSameType hp A hK hM hfull hsat hhom hκ hA a ha₀.le ha x y hxy
  · intro hall
    by_cases hs : parameterSupport S = ⊥
    · have hzero (v : X) (hv : σ v ≤ parameterSupport S) : v = 0 := by
        have hb : σ v = ⊥ := le_bot_iff.mp (hs ▸ hv)
        exact ((disjoint_iff_support v v).mpr (by rw [hb, inf_idem])).eq_zero_of_self
      have hxy : x = y := funext fun i => Subtype.ext
        ((hzero (x i).1 (hband i).1).trans (hzero (y i).1 (hband i).2).symm)
      rw [hxy]
      intro condition
      rfl
    · obtain ⟨a, ha, ha₀, hcover⟩ := exists_commonPositiveParameterAnchor hp A x y hband hs
      have haD : a ∈ dcl :=
        generated_realBallParameters_subset_realDefinableClosure hsat hhom hκ.le A hA ha
      exact parameterizedSameType_of_sameSupportLaw hp A hM a ha₀.le x y
        (fun i => ⟨(mem_principalBand_iff_support_le a _).mp (hcover i).1,
          (mem_principalBand_iff_support_le a _).mp (hcover i).2⟩) (hall a haD ha₀ hcover)

/-- In a nonzero parameter band, one common covering anchor in the closed
generated lattice suffices for the type comparison. -/
theorem parameterizedSameType_iff_exists_generatedCoveringAnchorLaw
    (hK : (2 : ℝ≥0∞) ^ K.upper ≤ Lang.k₀)
    (hM : (atomlessCompactRangeTheory Lang K).Models P)
    (hfull : (eval p.scalar).value K.values K.compact.measurableSet = ⊤)
    {κ : Cardinal.{u}} (hsat : IsSaturated P κ) (hhom : IsStronglyHomogeneous Model κ)
    (hκ : Cardinal.aleph0 < κ) (hA : Cardinal.mk (Σ r, Names r) < κ)
    (x y : (P).Assignment Γ)
    (hband : ∀ i, σ (x i).1 ≤ parameterSupport S ∧ σ (y i).1 ≤ parameterSupport S)
    (hs : parameterSupport S ≠ ⊥) :
    TypeEq x y ↔ ∃ a ∈ ClosedBanachSublattice.generated S, 0 < a ∧
      (∀ i, (x i).1 ∈ principalBand a ∧ (y i).1 ∈ principalBand a) ∧ LawEq[a, x, y] := by
  constructor
  · intro hxy
    obtain ⟨a, ha, ha₀, hcover⟩ := exists_commonPositiveParameterAnchor hp A x y hband hs
    have haD : a ∈ dcl :=
      generated_realBallParameters_subset_realDefinableClosure hsat hhom hκ.le A hA ha
    exact ⟨a, ha, ha₀, hcover,
      sameSupportLaw_of_parameterizedSameType hp A hK hM hfull hsat hhom hκ hA a ha₀.le haD x y hxy⟩
  · rintro ⟨a, _, ha₀, hcover, hLaw⟩
    exact parameterizedSameType_of_sameSupportLaw hp A hM a ha₀.le x y
      (fun i => ⟨(mem_principalBand_iff_support_le a _).mp (hcover i).1,
        (mem_principalBand_iff_support_le a _).mp (hcover i).2⟩) hLaw

end
end NakanoLattices.BooleanNakanoSpace
