import ConditionalKernelsNondividing.ModularTests
import ConditionalKernelsNondividing.Reconstruction
import ConditionalKernelsNondividing.TermRealizers
import ContinuousLogic.Types.QuantifierFree

/-! Equality of conditional kernels gives equality of quantifier-free types
in the canonical many-ball Nakano model. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic MeasureTheory Nakano.Analysis Nakano.ContinuousLogic ProbabilityTheory Set
open scoped ENNReal

noncomputable section

universe z

/-- Agreement on all atomic evaluations gives agreement on every
quantifier-free formula at the two assignments. -/
theorem realize_eq_of_atomic_eq
    {L : Signature} {M : Prestructure L} {n : ℕ} {Γ : Context L n}
    (x y : M.Assignment Γ)
    (hd : ∀ {r} (s t : Term L Γ r),
      normalizedDistance M r (s.realize M x) (t.realize M x) =
        normalizedDistance M r (s.realize M y) (t.realize M y))
    (hp : ∀ {k Δ} (symbol : L.Predicate (arity := k) Δ) (args : ∀ i, Term L Γ (Δ i)),
      M.predicateInterpretation symbol (fun i => (args i).realize M x) =
        M.predicateInterpretation symbol (fun i => (args i).realize M y))
    {φ : Formula L Γ} (hqf : φ.IsQuantifierFree) :
    φ.realize M x = φ.realize M y := by
  induction hqf with
  | distance s t => exact hd s t
  | predicate symbol args => exact hp symbol args
  | constant => rfl
  | connective gate _ _ ih => exact congrArg gate (funext ih)

variable {parameters : LanguageParameters} {n : ℕ}
  {Γ : Context (nakanoSignature parameters) n}
  {Names : (nakanoSignature parameters).SortType → Type z}

/-- The tuple index of a typed object variable. -/
def variableIndex {r : BallRadius} : Context.Variable Γ r → Fin n
  | .ofIndex i => i

private def assembleValues (φ : ParameterizedFormula (nakanoSignature parameters) Names Γ)
    (values : (Fin n → ℝ) × (Fin φ.formulaArity → ℝ))
    (i : Fin φ.formulaArity) : ℝ :=
  match φ.source i with
  | .variable v => values.1 (variableIndex v)
  | .parameter _ => values.2 i

private theorem continuous_assembleValues
    (φ : ParameterizedFormula (nakanoSignature parameters) Names Γ) :
    Continuous (assembleValues φ) := by
  apply continuous_pi
  intro i
  cases h : φ.source i with
  | «variable» v =>
    simpa only [assembleValues, h] using (continuous_apply (variableIndex v)).comp continuous_fst
  | parameter name =>
    simpa only [assembleValues, h] using (continuous_apply i).comp
      (continuous_snd (X := Fin n → ℝ))

private theorem assembleValues_smul
    (φ : ParameterizedFormula (nakanoSignature parameters) Names Γ)
    (x : Fin n → ℝ) (b : Fin φ.formulaArity → ℝ) (c : ℝ) :
    assembleValues φ (c • x, c • b) = c • assembleValues φ (x, b) := by
  funext i
  cases h : φ.source i <;> simp only [assembleValues, h, Pi.smul_apply]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}

local notation "E" => @Exponent.Space Ω mΩ p μ

private def parameterValues
    (φ : ParameterizedFormula (nakanoSignature parameters) Names Γ)
    (param : ∀ r, Names r → ClosedBall E r) (ω : Ω) (i : Fin φ.formulaArity) : ℝ :=
  match φ.source i with
  | .variable _ => 0
  | .parameter name => (param _ name).1.1 ω

private theorem assignmentValues_parameterized
    (hparameters : parameters.Compatible p)
    (φ : ParameterizedFormula (nakanoSignature parameters) Names Γ)
    (param : ∀ r, Names r → ClosedBall E r)
    (x : Assignment (L := nakanoSignature parameters) (ClosedBall E) Γ)
    (ω : Ω) :
    assignmentValues (φ.assignment (standardNakanoStructure parameters p μ hparameters).toPrestructure
      param x) ω = assembleValues φ (assignmentValues x ω, parameterValues φ param ω) := by
  funext i
  let M := (standardNakanoStructure parameters p μ hparameters).toPrestructure
  change ((φ.source i).value M param x).1.1 ω = _
  cases hi : φ.source i with
  | «variable» v =>
    simp only [hi, assembleValues, TupleVariableSource.value]
    have hv {r} (w : Context.Variable Γ r) :
        ((w.lookup x).1.1 ω) = assignmentValues x ω (variableIndex w) := by
      cases w
      rfl
    exact hv v
  | parameter name =>
    simp only [hi, assembleValues, parameterValues, TupleVariableSource.value]

/-- The joint conditional law of an assignment in the canonical
measure-space model, normalized by a finite-modular anchor. -/
def concreteAnchoredKernel (m : MeasurableSpace Ω) (a : E)
    (x : Assignment (L := nakanoSignature parameters) (ClosedBall E) Γ) :
    @Kernel Ω (Fin n → ℝ) m _ :=
  letI : MeasurableSpace Ω := mΩ
  letI : IsFiniteMeasure (anchorMeasure μ p a.1) := isFiniteMeasure_anchorMeasure a.property
  conditionalKernel m (anchorMeasure μ p a.1) (normalizeTuple a.1 (assignmentValues x))

set_option maxHeartbeats 1000000 in
/-- A common covering anchor with equal joint conditional kernels gives
equal quantifier-free profiles over all the named parameters. The
conditioning algebra must see the exponent and the parameter ratios on
the support. -/
theorem quantifierFreeRestriction_eq_of_concreteAnchoredKernel_ae_eq
    (hparameters : parameters.Compatible p)
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) (a : E)
    (ha : ∀ᵐ ω ∂μ, 0 ≤ a.1 ω)
    (he : MeasurableSet[m] {ω | 0 < a.1 ω})
    (hp : @Measurable Ω ℝ m _ ({ω | 0 < a.1 ω}.indicator (p : Ω → ℝ)))
    (param : ∀ r, Names r → ClosedBall E r)
    (hparam : ∀ r (name : Names r),
      @Measurable Ω ℝ m _ (fun ω => (param r name).1.1 ω / a.1 ω))
    {u v : Assignment (L := nakanoSignature parameters) (ClosedBall E) Γ}
    (hu : ∀ᵐ ω ∂μ, a.1 ω = 0 → @assignmentValues parameters n Γ Ω mΩ p μ u ω = 0)
    (hv : ∀ᵐ ω ∂μ, a.1 ω = 0 → @assignmentValues parameters n Γ Ω mΩ p μ v ω = 0)
    (hK : concreteAnchoredKernel (mΩ := mΩ) (p := p) (μ := μ) m a u =ᵐ[anchorMeasure μ p a.1]
      concreteAnchoredKernel (mΩ := mΩ) (p := p) (μ := μ) m a v) :
    let M := (@standardNakanoStructure Ω mΩ parameters p μ hparameters).toPrestructure
    (realizedCompleteTypeProfile M param u).quantifierFreeRestriction =
      (realizedCompleteTypeProfile M param v).quantifierFreeRestriction := by
  letI : MeasurableSpace Ω := mΩ
  let M := (standardNakanoStructure parameters p μ hparameters).toPrestructure
  letI : IsFiniteMeasure (anchorMeasure μ p a.1) := isFiniteMeasure_anchorMeasure a.property
  change conditionalKernel m (anchorMeasure μ p a.1) (normalizeTuple a.1 (assignmentValues u)) =ᵐ[
    anchorMeasure μ p a.1]
    conditionalKernel m (anchorMeasure μ p a.1) (normalizeTuple a.1 (assignmentValues v)) at hK
  funext qf
  let φ := qf.1
  let b := parameterValues φ param
  let x := φ.assignment M param u
  let y := φ.assignment M param v
  have hb : @Measurable Ω (Fin φ.formulaArity → ℝ) m _ (normalizeTuple a.1 b) := by
    letI : MeasurableSpace Ω := m
    apply measurable_pi_iff.mpr
    intro i
    cases hi : φ.source i with
    | «variable» v => simpa only [normalizeTuple, b, parameterValues, hi, zero_div] using
        (measurable_const : Measurable fun _ : Ω => (0 : ℝ))
    | parameter name =>
      simpa only [normalizeTuple, b, parameterValues, hi] using hparam _ name
  have hmod (T : (Fin n → ℝ) × (Fin φ.formulaArity → ℝ) → ℝ) (hTc : Continuous T)
      (hTh : ∀ z y {t : ℝ}, 0 < t → T (t • z, t • y) = t * T (z, y))
      {f g : E}
      (hf : (fun ω => f.1 ω) =ᵐ[μ] fun ω => T (assignmentValues u ω, b ω))
      (hg : (fun ω => g.1 ω) =ᵐ[μ] fun ω => T (assignmentValues v ω, b ω)) :
      p.modular μ f.1 = p.modular μ g.1 := by
    have hI := setLIntegral_eq_of_anchoredKernels_ae_eq (μ := μ) (φ := realizerModularTest T) hm
      p.measurable_toFun p.one_le a.1.measurable ha
      (measurable_assignmentValues u) (measurable_assignmentValues v)
      hu hv hK b hp hb (measurable_realizerModularTest hTc.measurable)
      (realizerModularTest_smul hTh) (c := univ) MeasurableSet.univ (by simpa only [univ_inter] using he)
    have hpow (ω : Ω) (w : Fin n → ℝ) :
        realizerModularTest T (w, p ω, b ω) = ENNReal.ofReal |T (w, b ω)| ^ p ω :=
      realizerModularTest_apply T w (p.one_le ω) (b ω)
    simp_rw [setLIntegral_univ, hpow] at hI
    exact (modular_congr_ae (ae_eq_refl (p : Ω → ℝ)) hf).trans
      (hI.trans (modular_congr_ae (ae_eq_refl (p : Ω → ℝ)) hg).symm)
  have hnorm (T : (Fin n → ℝ) × (Fin φ.formulaArity → ℝ) → ℝ) (hTc : Continuous T)
      (hTh : ∀ z y {t : ℝ}, 0 < t → T (t • z, t • y) = t * T (z, y))
      {f g : E}
      (hf : (fun ω => f.1 ω) =ᵐ[μ] fun ω => T (assignmentValues u ω, b ω))
      (hg : (fun ω => g.1 ω) =ᵐ[μ] fun ω => T (assignmentValues v ω, b ω)) :
      ‖f‖ = ‖g‖ := by
    apply norm_eq_of_pos_smul_modular_eq
    intro c hc
    apply hmod (fun w => c * T w) (continuous_const.mul hTc)
    · intro z y t ht
      change c * T (t • z, t • y) = t * (c * T (z, y))
      rw [hTh _ _ ht, mul_left_comm]
    · exact (AEEqFun.coeFn_smul c f.1).trans (hf.fun_comp (fun r => c * r))
    · exact (AEEqFun.coeFn_smul c g.1).trans (hg.fun_comp (fun r => c * r))
  have hcontinuous {r} (t : Term (nakanoSignature parameters) φ.formulaDomain r) :
      Continuous (termRealizer t ∘ assembleValues φ) :=
    (continuous_termRealizer t).comp (continuous_assembleValues φ)
  have hhomogeneous {r} (t : Term (nakanoSignature parameters) φ.formulaDomain r)
      (z : Fin n → ℝ) (y : Fin φ.formulaArity → ℝ) {c : ℝ} (hc : 0 < c) :
      (termRealizer t ∘ assembleValues φ) (c • z, c • y) =
        c * (termRealizer t ∘ assembleValues φ) (z, y) := by
    simp only [Function.comp_apply, assembleValues_smul, termRealizer_smul t _ hc.le]
  have hx {r} (t : Term (nakanoSignature parameters) φ.formulaDomain r) :
      (fun ω => (t.realize M x).1.1 ω) =ᵐ[μ]
        fun ω => (termRealizer t ∘ assembleValues φ) (assignmentValues u ω, b ω) := by
    filter_upwards [ae_termRealizer hparameters x t] with ω hω
    exact hω.trans (congrArg (termRealizer t) (assignmentValues_parameterized hparameters φ param u ω))
  have hy {r} (t : Term (nakanoSignature parameters) φ.formulaDomain r) :
      (fun ω => (t.realize M y).1.1 ω) =ᵐ[μ]
        fun ω => (termRealizer t ∘ assembleValues φ) (assignmentValues v ω, b ω) := by
    filter_upwards [ae_termRealizer hparameters y t] with ω hω
    exact hω.trans (congrArg (termRealizer t) (assignmentValues_parameterized hparameters φ param v ω))
  change φ.formula.realize M x = φ.formula.realize M y
  refine realize_eq_of_atomic_eq x y ?_ ?_ qf.2
  · intro r s t
    apply (normalizedDistance_eq_iff_nndist_eq M M r _ _ _ _).mpr
    apply NNReal.coe_injective
    change dist ((s.realize M x).1 : E) (t.realize M x).1 =
      dist ((s.realize M y).1 : E) (t.realize M y).1
    simp only [dist_eq_norm]
    let T := fun w => (termRealizer s ∘ assembleValues φ) w - (termRealizer t ∘ assembleValues φ) w
    apply hnorm T ((hcontinuous s).sub (hcontinuous t))
    · intro z y c hc
      simp only [T, hhomogeneous s _ _ hc, hhomogeneous t _ _ hc, mul_sub]
    · exact (AEEqFun.coeFn_sub _ _).trans ((hx s).sub (hx t))
    · exact (AEEqFun.coeFn_sub _ _).trans ((hy s).sub (hy t))
  · intro k Δ symbol args
    change (Fin k → BallRadius) at Δ
    change NakanoPredicate Δ at symbol
    cases symbol with
    | norm r =>
      have hn := hnorm _ (hcontinuous (args 0)) (hhomogeneous (args 0))
        (hx (args 0)) (hy (args 0))
      apply Subtype.ext
      exact congrArg (fun t : ℝ => t / (r : ℕ)) hn
    | modular r =>
      have hm := hmod _ (hcontinuous (args 0)) (hhomogeneous (args 0))
        (hx (args 0)) (hy (args 0))
      apply Subtype.ext
      exact congrArg (fun t : ℝ≥0∞ => t.toReal / (modularBound parameters r : ℝ)) hm

end
end ConditionalKernelsNondividing
