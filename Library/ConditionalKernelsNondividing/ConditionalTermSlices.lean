import ConditionalKernelsNondividing.ResidualTypeClassification
import ConditionalKernelsNondividing.SliceProjections

/-! Conditional slices under parameter-free rational lattice terms. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter GurarijBanachLattice MeasureTheory Nakano.Analysis
  Nakano.ContinuousLogic ProbabilityTheory Set
open scoped ENNReal

noncomputable section

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}
  {parameters : LanguageParameters}
  {n : ℕ} {Γ : Context (nakanoSignature parameters) n}

local instance termSlicesBanachLattice : RealBanachLattice (p.Space μ) where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

local instance termSlicesFiniteAnchorMeasure (a : p.Space μ) :
    IsFiniteMeasure (anchorMeasure μ p a.1) :=
  isFiniteMeasure_anchorMeasure a.property

variable (hp : parameters.Compatible p)

local notation "Model" => standardNakanoStructure parameters p μ hp
local notation "M₀" => Structure.toPrestructure Model
local notation "Assignments" => Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ

private theorem termRealizer_zero_for_slices {r : BallRadius}
    (τ : Term (nakanoSignature parameters) Γ r) : termRealizer τ 0 = 0 := by
  simpa only [zero_smul, zero_mul] using termRealizer_smul τ (0 : Fin n → ℝ) (c := 0) le_rfl

private theorem realize_term_mem_disjointComplement {S : Set (p.Space μ)}
    (u : Assignments) (hu : ∀ i, (u i).1 ∈ latticeDisjointComplement S)
    {r : BallRadius} (τ : Term (nakanoSignature parameters) Γ r) :
    (τ.realize M₀ u).1 ∈ latticeDisjointComplement S := by
  intro z hz
  apply latticeDisjoint_iff_ae_eq_zero_or.mpr
  have hcoords : ∀ᵐ ω ∂μ, ∀ i : Fin n, (u i).1.1 ω = 0 ∨ z.1 ω = 0 :=
    ae_all_iff.mpr fun i => latticeDisjoint_iff_ae_eq_zero_or.mp (hu i hz)
  filter_upwards [ae_termRealizer hp u τ, hcoords] with ω hτ hω
  by_cases hzω : z.1 ω = 0
  · exact Or.inr hzω
  · have hzero : assignmentValues u ω = 0 := funext fun i => (hω i).resolve_right hzω
    exact Or.inl (by rw [hτ, hzero, termRealizer_zero_for_slices τ])

/-- The supported part of a parameter-free term is its evaluation on the supported tuple. -/
theorem parameterBandPart_realize_term (S : Set (p.Space μ)) (w : Assignments)
    {r : BallRadius} (τ : Term (nakanoSignature parameters) Γ r) :
    parameterBandPart S (τ.realize M₀ w).1 = (τ.realize M₀ (assignmentParameterBandPart S w)).1 := by
  let u := assignmentParameterBandPart S w
  let v := assignmentParameterBandResidual S w
  have hu (i : Fin n) : (u i).1 ∈ latticeDisjointComplement (latticeDisjointComplement S) :=
    parameterBandPart_mem S (w i).1
  have hv (i : Fin n) : (v i).1 ∈ latticeDisjointComplement S :=
    parameterBandResidual_mem S (w i).1
  have hadd := realize_term_add_of_disjoint_assignments hp w u v
    (fun i => (parameterBandPart_add_residual S (w i).1).symm) (fun i j => hu i (hv j)) τ
  change parameterBandPart S (τ.realize M₀ w).1 = (τ.realize M₀ u).1
  rw [hadd]
  exact (parameterBand_parts_of_add (realize_term_mem_disjointComplement hp u hu τ)
    (realize_term_mem_disjointComplement hp v hv τ)).1

/-- The slice of a parameter-free term is computed by the pushforward of
the joint supported kernel under the term's real interpretation. -/
theorem ae_conditionalSlice_realize_term_eq_anchor_mul_lowerQuantile_map {ι : Type*}
    (b : ι → p.Space μ) (a : p.Space μ) (ha : 0 ≤ a) (haB : a ∈ parameterLatticeCarrier b)
    (w : Assignments)
    (hcover : ∀ i, (assignmentParameterBandPart (parameterLatticeCarrier b) w i).1 ∈ principalBand a)
    {r : BallRadius} (τ : Term (nakanoSignature parameters) Γ r) (t : QuantileLevel) :
    ((conditionalSlice b t (τ.realize M₀ w).1).1 : Ω → ℝ) =ᵐ[μ] fun ω =>
      a.1 ω * lowerQuantile t ((concreteAnchoredKernel (sliceConditioning b a) a
        (assignmentParameterBandPart (parameterLatticeCarrier b) w) ω).map (termRealizer τ)) := by
  let S := parameterLatticeCarrier b
  let u := assignmentParameterBandPart S w
  let ν := anchorMeasure μ p a.1
  let F := normalizeTuple a.1 (assignmentValues u)
  let g := (τ.realize M₀ u).1
  let f := (τ.realize M₀ w).1
  have hf : parameterBandPart S f = g := parameterBandPart_realize_term hp S w τ
  have hg : g ∈ principalBand a := realize_term_mem_disjointComplement hp u hcover τ
  have hF : Measurable F := measurable_normalizeTuple a.1.measurable (measurable_assignmentValues u)
  have hτ := (continuous_termRealizer τ).measurable
  have hobs : (fun ω => g.1 ω / a.1 ω) =ᵐ[ν] termRealizer τ ∘ F := by
    have hAC := withDensity_absolutelyContinuous μ (variablePower p a.1)
    filter_upwards [hAC.ae_eq (ae_termRealizer hp u τ), ae_anchorWeight_pos a ha] with ω hu hpos
    have hscale : F ω = (a.1 ω)⁻¹ • assignmentValues u ω := by
      funext i
      change (u i).1.1 ω / a.1 ω = (a.1 ω)⁻¹ * (u i).1.1 ω
      rw [div_eq_mul_inv, mul_comm]
    change g.1 ω = termRealizer τ (assignmentValues u ω) at hu
    change g.1 ω / a.1 ω = termRealizer τ (F ω)
    rw [hu, hscale, termRealizer_smul τ _ (inv_nonneg.mpr hpos.le), div_eq_mul_inv, mul_comm]
  have hK : anchoredScalarKernel b a g =ᵐ[ν] fun ω =>
      (concreteAnchoredKernel (sliceConditioning b a) a u ω).map (termRealizer τ) := by
    change conditionalKernel (sliceConditioning b a) ν (fun ω => g.1 ω / a.1 ω) =ᵐ[ν] _
    rw [conditionalKernel_congr_ae hobs]
    exact conditionalKernel_comp_measurable_ae (sliceConditioning_le_ambient b a) hF.aemeasurable hτ
  change ((conditionalSlice b t f).1 : Ω → ℝ) =ᵐ[μ] _
  change parameterBandPart (ClosedBanachSublattice.generated (range b) : Set (p.Space μ)) f = g at hf
  rw [conditionalSlice_eq_anchoredConditionalSlice b t a f ha haB (hf.symm ▸ hg), hf]
  exact ae_anchoredConditionalSlice_of_ae_eq_kernel b t a g ha hK

private theorem exists_termRealizer_eq_rationalLinearForm
    (q : Fin n → ℚ) :
    ∃ r, ∃ τ : Term (nakanoSignature parameters) Γ r, termRealizer τ = rationalLinearForm q := by
  have h (indices : Finset (Fin n)) :
      ∃ r, ∃ τ : Term (nakanoSignature parameters) Γ r,
        termRealizer τ = fun z => ∑ i ∈ indices, (q i : ℝ) * z i := by
    induction indices using Finset.induction_on with
    | empty =>
      refine ⟨(1 : BallRadius), .func (.zero 1) (fun i => i.elim0), ?_⟩
      funext z
      simp [termRealizer, realFunction]
    | @insert i s hi ih =>
      obtain ⟨r, τ, hτ⟩ := ih
      let ri : BallRadius := Γ i
      obtain ⟨N, hN⟩ := exists_nat_ge ((q i).nnabs * ((ri : ℕ) : ℚ≥0))
      let m : BallRadius := ⟨N + 1, Nat.succ_pos N⟩
      have hm : (q i).nnabs * ((ri : ℕ) : ℚ≥0) ≤ ((m : ℕ) : ℚ≥0) :=
        hN.trans (by exact_mod_cast Nat.le_succ N)
      let v : Term (nakanoSignature parameters) Γ m :=
        .func (.smul (q i) ri m hm) (fun _ => Term.variable (.ofIndex i))
      let k := max m r
      let left : Term (nakanoSignature parameters) Γ k :=
        .func (.inclusion (le_max_left m r)) (fun _ => v)
      let right : Term (nakanoSignature parameters) Γ k :=
        .func (.inclusion (le_max_right m r)) (fun _ => τ)
      let args : ∀ j : Fin 2, Term (nakanoSignature parameters) Γ (![k, k] j) :=
        fun j => Fin.cases left (fun j' => Fin.cases right (fun j'' => j''.elim0) j') j
      refine ⟨k + k, .func (.add k) args, ?_⟩
      funext z
      change (q i : ℝ) * z i + termRealizer τ z = _
      rw [hτ, Finset.sum_insert hi]
  exact h Finset.univ

/-- Every rational linear combination is realized by a term in some ball. -/
theorem exists_realize_term_eq_rationalLinearCombination (q : Fin n → ℚ) (w : Assignments) :
    ∃ r, ∃ τ : Term (nakanoSignature parameters) Γ r,
      (τ.realize M₀ w).1 = rationalLinearCombination q (fun i => (w i).1) := by
  obtain ⟨r, τ, hτ⟩ := exists_termRealizer_eq_rationalLinearForm (Γ := Γ) q
  refine ⟨r, τ, Subtype.ext (AEEqFun.ext ?_)⟩
  refine (ae_termRealizer hp w τ).trans ?_
  rw [hτ]
  exact (ae_rationalLinearCombination q (fun i => (w i).1)).symm

end

end ConditionalKernelsNondividing
