import ConditionalKernelsNondividing.KernelTypeClassification
import ConditionalKernelsNondividing.MeasurePreservingNakano
import ConditionalKernelsNondividing.ParameterBand
import ConditionalKernelsNondividing.TermBandSplitting
import ContinuousLogic.Types.DefinableRepresentation

/-! Classification by the supported type and the joint residual type. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter GurarijBanachLattice MeasureTheory Nakano.Analysis Nakano.ContinuousLogic Set
open scoped ENNReal

universe v z

variable {Ω : Type v} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}
  {parameters : LanguageParameters} {interval : WeightedDefect.ExponentInterval}
  {n : ℕ} {Γ : Context (nakanoSignature parameters) n}

local notation "E" => p.Space μ
local notation "Assignments" => Assignment (L := nakanoSignature parameters) (ClosedBall E) Γ

/-- The supported assignment has the original coordinate ball sorts. -/
noncomputable def assignmentParameterBandPart (S : Set E) (u : Assignments) : Assignments :=
  fun i => ⟨parameterBandPart S (u i).1, (norm_parameterBandPart_le S (u i).1).trans (u i).2⟩

/-- The residual assignment has the original coordinate ball sorts. -/
noncomputable def assignmentParameterBandResidual (S : Set E) (u : Assignments) : Assignments :=
  fun i => ⟨parameterBandResidual S (u i).1, (norm_parameterBandResidual_le S (u i).1).trans (u i).2⟩

variable (hp : parameters.Compatible p)

local notation "Model" => standardNakanoStructure parameters p μ hp
local notation "M₀" => Structure.toPrestructure Model

private theorem lookup_ball_val (x : Assignments) :
    ∀ {r : BallRadius} (b : Context.Variable Γ r), (b.lookup x).1 = (x (variableIndex b)).1
  | _, .ofIndex _ => rfl

private theorem map_realizedTerm_of_modularIsometry
    (J : LatticeLinearIsometry E E) (hJ : ∀ f, p.modular μ (J f).1 = p.modular μ f.1)
    {x y : Assignments} (hxy : ∀ i, J (x i).1 = (y i).1)
    {r : BallRadius} (t : Term (nakanoSignature parameters) Γ r) :
    J (t.realize M₀ x).1 = (t.realize M₀ y).1 := by
  let e := standardNakanoEmbedding hp hp J hJ
  have hass : e.mapAssignment x = y := funext fun i => Subtype.ext (hxy i)
  have h := e.realize_term t x
  rw [hass] at h
  exact congrArg Subtype.val h

private theorem modular_smul_eq_of_disjoint_images
    (J K : LatticeLinearIsometry E E)
    (hJ : ∀ f, p.modular μ (J f).1 = p.modular μ f.1)
    (hK : ∀ f, p.modular μ (K f).1 = p.modular μ f.1)
    {x₁ x₂ y₁ y₂ : E} (hx : LatticeDisjoint x₁ x₂) (hy : LatticeDisjoint y₁ y₂)
    (h₁ : J x₁ = y₁) (h₂ : K x₂ = y₂) (c : ℝ) :
    p.modular μ (c • (x₁ + x₂) : E).1 = p.modular μ (c • (y₁ + y₂) : E).1 := by
  have he₁ : p.modular μ (c • x₁ : E).1 = p.modular μ (c • y₁ : E).1 := by
    rw [← h₁, ← J.map_smul]
    exact (hJ _).symm
  have he₂ : p.modular μ (c • x₂ : E).1 = p.modular μ (c • y₂ : E).1 := by
    rw [← h₂, ← K.map_smul]
    exact (hK _).symm
  rw [modular_smul_add_of_latticeDisjoint hx, modular_smul_add_of_latticeDisjoint hy, he₁, he₂]

private theorem realize_quantifierFree_eq_of_disjoint_images
    (x x₁ x₂ y y₁ y₂ : Assignments)
    (hx : ∀ i, (x i).1 = (x₁ i).1 + (x₂ i).1) (hy : ∀ i, (y i).1 = (y₁ i).1 + (y₂ i).1)
    (hdx : ∀ i j, LatticeDisjoint (x₁ i).1 (x₂ j).1) (hdy : ∀ i j, LatticeDisjoint (y₁ i).1 (y₂ j).1)
    (J K : LatticeLinearIsometry E E)
    (hJ : ∀ f, p.modular μ (J f).1 = p.modular μ f.1)
    (hK : ∀ f, p.modular μ (K f).1 = p.modular μ f.1)
    (h₁ : ∀ i, J (x₁ i).1 = (y₁ i).1) (h₂ : ∀ i, K (x₂ i).1 = (y₂ i).1)
    {φ : Formula (nakanoSignature parameters) Γ} (hφ : φ.IsQuantifierFree) :
    φ.realize M₀ x = φ.realize M₀ y := by
  have hxT {r : BallRadius} (t : Term (nakanoSignature parameters) Γ r) :=
    realize_term_add_of_disjoint_assignments hp x x₁ x₂ hx hdx t
  have hyT {r : BallRadius} (t : Term (nakanoSignature parameters) Γ r) :=
    realize_term_add_of_disjoint_assignments hp y y₁ y₂ hy hdy t
  have hJT {r : BallRadius} (t : Term (nakanoSignature parameters) Γ r) :=
    map_realizedTerm_of_modularIsometry hp J hJ h₁ t
  have hKT {r : BallRadius} (t : Term (nakanoSignature parameters) Γ r) :=
    map_realizedTerm_of_modularIsometry hp K hK h₂ t
  have hmod {r : BallRadius} (t : Term (nakanoSignature parameters) Γ r) (c : ℝ) :
      p.modular μ (c • (t.realize M₀ x).1 : E).1 = p.modular μ (c • (t.realize M₀ y).1 : E).1 := by
    rw [hxT, hyT]
    exact modular_smul_eq_of_disjoint_images J K hJ hK
      (latticeDisjoint_realize_term_of_disjoint_assignments hp x₁ x₂ hdx t)
      (latticeDisjoint_realize_term_of_disjoint_assignments hp y₁ y₂ hdy t) (hJT t) (hKT t) c
  refine realize_eq_of_atomic_eq (M := M₀) x y ?_ ?_ hφ
  · intro r s t
    apply (normalizedDistance_eq_iff_nndist_eq M₀ M₀ r _ _ _ _).mpr
    apply NNReal.coe_injective
    change dist ((s.realize M₀ x).1 : E) (t.realize M₀ x).1 =
      dist ((s.realize M₀ y).1 : E) (t.realize M₀ y).1
    simp only [dist_eq_norm]
    apply norm_eq_of_pos_smul_modular_eq
    intro c _
    have hsplit (a b d e : E) : a + b - (d + e) = (a - d) + (b - e) := by abel
    rw [hxT s, hxT t, hyT s, hyT t, hsplit, hsplit]
    exact modular_smul_eq_of_disjoint_images J K hJ hK
      (latticeDisjoint_sub_realize_terms_of_disjoint_assignments hp x₁ x₂ hdx s t)
      (latticeDisjoint_sub_realize_terms_of_disjoint_assignments hp y₁ y₂ hdy s t)
      (by rw [J.map_sub, hJT s, hJT t]) (by rw [K.map_sub, hKT s, hKT t]) c
  · intro k Δ symbol args
    change (Fin k → BallRadius) at Δ
    change NakanoPredicate Δ at symbol
    cases symbol with
    | norm r =>
      have hn := norm_eq_of_pos_smul_modular_eq (fun c _ => hmod (args 0) c)
      apply Subtype.ext
      exact congrArg (fun t : ℝ => t / (r : ℕ)) hn
    | modular r =>
      have he := hmod (args 0) 1
      simp only [one_smul] at he
      apply Subtype.ext
      exact congrArg (fun t : ℝ≥0∞ => t.toReal / (modularBound parameters r : ℝ)) he

private theorem completeProfile_eq_of_modularIsometry {Names : BallRadius → Type z}
    (hM : Theory.Models (Axioms2.theory parameters interval) M₀)
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (J : LatticeLinearIsometry E E) (hJ : ∀ f, p.modular μ (J f).1 = p.modular μ f.1)
    (param : ∀ r, Names r → ClosedBall E r) (hparam : ∀ r b, J (param r b).1 = (param r b).1)
    {x y : Assignments} (hxy : ∀ i, J (x i).1 = (y i).1) :
    realizedCompleteTypeProfile M₀ param x = realizedCompleteTypeProfile M₀ param y := by
  let e := standardNakanoEmbedding hp hp J hJ
  let σ : ElementaryEmbedding M₀ M₀ := ⟨e, hqe.isElementary hM hM e⟩
  have hparams : (fun r b => σ r (param r b)) = param :=
    funext fun r => funext fun b => Subtype.ext (hparam r b)
  have htuple : σ.toEmbedding.mapAssignment x = y := funext fun i => Subtype.ext (hxy i)
  have he := congrArg Subtype.val (CompleteTypeSpace.typeOfElementaryExtension_mapAssignment
    (parameter := param) σ x)
  change realizedCompleteTypeProfile M₀ (fun r b => σ r (param r b)) (σ.toEmbedding.mapAssignment x) = _ at he
  rw [hparams, htuple] at he
  exact he.symm

private theorem exists_modularIsometry_of_parameterFreeProfile_eq
    {κ : Cardinal.{v}} (hhom : IsStronglyHomogeneous Model κ) (hinfinite : Cardinal.aleph0 ≤ κ)
    {u w : Assignments}
    (htype : realizedCompleteTypeProfile M₀ (parameterFreeInterpretation M₀) u =
      realizedCompleteTypeProfile M₀ (parameterFreeInterpretation M₀) w) :
    ∃ J : LatticeLinearIsometry E E,
      (∀ x, p.modular μ (J x).1 = p.modular μ x.1) ∧ J ∘ (fun i => (u i).1) = (fun i => (w i).1) := by
  let emptyParam (r : BallRadius) (name : PEmpty.{v+1}) : ClosedBall E r := nomatch name
  have hempty : Cardinal.mk (Σ _ : BallRadius, PEmpty.{v+1}) < κ := by
    have he : IsEmpty (Σ _ : BallRadius, PEmpty.{v+1}) := ⟨fun x => nomatch x.2⟩
    rw [Cardinal.mk_eq_zero_iff.mpr he]
    exact lt_of_lt_of_le Cardinal.aleph0_pos hinfinite
  have hLift : realizedCompleteTypeProfile M₀ emptyParam u = realizedCompleteTypeProfile M₀ emptyParam w := by
    funext φ
    let lower (_ : BallRadius) (b : PEmpty.{v+1}) : PEmpty := nomatch b
    have hφ := congrFun htype (φ.reindexParameters lower)
    change (φ.reindexParameters lower).value M₀ (parameterFreeInterpretation M₀) u =
      (φ.reindexParameters lower).value M₀ (parameterFreeInterpretation M₀) w at hφ
    have hparam : (fun (r : BallRadius) (b : PEmpty.{v+1}) =>
        parameterFreeInterpretation M₀ r (lower r b)) = emptyParam := by
      funext r b
      exact PEmpty.elim b
    have hval (x : Assignments) : (φ.reindexParameters lower).value M₀
        (parameterFreeInterpretation M₀) x = φ.value M₀ emptyParam x :=
      (φ.value_reindexParameters lower M₀ (parameterFreeInterpretation M₀) x).trans
        (congrArg (fun names => φ.value M₀ names x) hparam)
    exact (hval _).symm.trans (hφ.trans (hval _))
  obtain ⟨J, _, hJ, _, htuple⟩ :=
    exists_latticeIsometry_of_completeProfile_eq hp emptyParam hhom hinfinite hempty hLift
  exact ⟨J, hJ, htuple⟩

local instance nakanoRealBanachLatticeForResidualTypes : RealBanachLattice E where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

variable {Names : BallRadius → Type v}
variable (param : ∀ r : BallRadius, Names r → ClosedBall (p.Space μ) r)

local notation "params" => fun i : Σ r, Names r => (Subtype.val (param (Sigma.fst i) (Sigma.snd i)) : E)

/-- The underlying set of the closed lattice of parameter vectors. -/
noncomputable def parameterLatticeCarrier {ι : Type*} (family : ι → E) : Set E :=
  (ClosedBanachSublattice.generated (range family) : Set E)

local notation "B" => parameterLatticeCarrier params

set_option maxHeartbeats 1000000 in
/-- Two tuples have the same type over the parameters exactly when their
supported parts have the same type over those parameters and their
residual parts have the same joint type over the empty set. -/
theorem completeProfile_eq_iff_supported_and_residual
    {κ : Cardinal.{v}} (hhom : IsStronglyHomogeneous Model κ) (hinfinite : Cardinal.aleph0 ≤ κ)
    (hsmall : Cardinal.mk (Σ r, Names r) < κ)
    (hM : Theory.Models (Axioms2.theory parameters interval) M₀)
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (u w : Assignments) :
    realizedCompleteTypeProfile M₀ param u = realizedCompleteTypeProfile M₀ param w ↔
      (realizedCompleteTypeProfile M₀ param (assignmentParameterBandPart B u) =
        realizedCompleteTypeProfile M₀ param (assignmentParameterBandPart B w) ∧
      realizedCompleteTypeProfile M₀ (parameterFreeInterpretation M₀) (assignmentParameterBandResidual B u) =
        realizedCompleteTypeProfile M₀ (parameterFreeInterpretation M₀) (assignmentParameterBandResidual B w)) := by
  constructor
  · intro htype
    obtain ⟨J, honto, hJ, hparam, htuple⟩ :=
      exists_latticeIsometry_of_completeProfile_eq hp param hhom hinfinite hsmall htype
    have hfix (f : E) (hf : f ∈ B) : J f = f :=
      map_eq_of_mem_generated_parameterLattice J params hparam hf
    have hcoord (i : Fin n) : J (u i).1 = (w i).1 := congrFun htuple i
    constructor
    · apply completeProfile_eq_of_modularIsometry hp hM hqe J hJ param (fun r b => hparam ⟨r, b⟩)
      intro i
      change J (parameterBandPart B (u i).1) = parameterBandPart B (w i).1
      rw [map_parameterBandPart_of_fixes J honto B hfix, hcoord]
    · apply completeProfile_eq_of_modularIsometry hp hM hqe J hJ (parameterFreeInterpretation M₀)
        (fun _ b => nomatch b)
      intro i
      change J (parameterBandResidual B (u i).1) = parameterBandResidual B (w i).1
      rw [map_parameterBandResidual_of_fixes J honto B hfix, hcoord]
  · rintro ⟨hpart, hres⟩
    obtain ⟨J, _, hJ, hparams, htuplePart⟩ :=
      exists_latticeIsometry_of_completeProfile_eq hp param hhom hinfinite hsmall hpart
    obtain ⟨K, hK, htupleRes⟩ := exists_modularIsometry_of_parameterFreeProfile_eq hp hhom hinfinite hres
    apply completeProfile_eq_of_quantifierFreeRestriction_eq hqe hM hM
    funext qf
    let φ := qf.1
    let zeroParam (r : BallRadius) (_ : Names r) : ClosedBall E r := ⟨0, by rw [norm_zero]; exact Nat.cast_nonneg _⟩
    let whole (z : Assignments) := φ.assignment M₀ param z
    let part (z : Assignments) := φ.assignment M₀ param (assignmentParameterBandPart B z)
    let residual (z : Assignments) := φ.assignment M₀ zeroParam (assignmentParameterBandResidual B z)
    have hsum (z : Assignments) (i : Fin φ.formulaArity) :
        (whole z i).1 = (part z i).1 + (residual z i).1 := by
      cases h : φ.source i with
      | «variable» b =>
        simp only [whole, part, residual, ParameterizedFormula.assignment, h, TupleVariableSource.value]
        change (b.lookup z).1 = (b.lookup (assignmentParameterBandPart B z)).1 +
          (b.lookup (assignmentParameterBandResidual B z)).1
        rw [lookup_ball_val, lookup_ball_val, lookup_ball_val]
        exact (parameterBandPart_add_residual B (z (variableIndex b)).1).symm
      | parameter b =>
        simp only [whole, part, residual, ParameterizedFormula.assignment, h, TupleVariableSource.value,
          zeroParam, add_zero]
    have hpartMem (z : Assignments) (i : Fin φ.formulaArity) :
        (part z i).1 ∈ latticeDisjointComplement (latticeDisjointComplement B) := by
      cases h : φ.source i with
      | «variable» b =>
        simp only [part, ParameterizedFormula.assignment, h, TupleVariableSource.value]
        change (b.lookup (assignmentParameterBandPart B z)).1 ∈ _
        rw [lookup_ball_val]
        exact parameterBandPart_mem B (z (variableIndex b)).1
      | parameter b =>
        simpa only [part, ParameterizedFormula.assignment, h, TupleVariableSource.value] using
          subset_latticeDisjointComplement_latticeDisjointComplement B
            (ClosedBanachSublattice.subset_generated (range params) (mem_range_self ⟨_, b⟩))
    have hresMem (z : Assignments) (i : Fin φ.formulaArity) : (residual z i).1 ∈ latticeDisjointComplement B := by
      cases h : φ.source i with
      | «variable» b =>
        simp only [residual, ParameterizedFormula.assignment, h, TupleVariableSource.value]
        change (b.lookup (assignmentParameterBandResidual B z)).1 ∈ _
        rw [lookup_ball_val]
        exact parameterBandResidual_mem B (z (variableIndex b)).1
      | parameter b =>
        simp only [residual, ParameterizedFormula.assignment, h, TupleVariableSource.value, zeroParam]
        intro f _
        simp [LatticeDisjoint]
    have hmapPart (i : Fin φ.formulaArity) : J (part u i).1 = (part w i).1 := by
      cases h : φ.source i with
      | «variable» b =>
        simp only [part, ParameterizedFormula.assignment, h, TupleVariableSource.value]
        change J (b.lookup (assignmentParameterBandPart B u)).1 = (b.lookup (assignmentParameterBandPart B w)).1
        rw [lookup_ball_val, lookup_ball_val]
        exact congrFun htuplePart (variableIndex b)
      | parameter b =>
        simpa only [part, ParameterizedFormula.assignment, h, TupleVariableSource.value] using hparams ⟨_, b⟩
    have hmapRes (i : Fin φ.formulaArity) : K (residual u i).1 = (residual w i).1 := by
      cases h : φ.source i with
      | «variable» b =>
        simp only [residual, ParameterizedFormula.assignment, h, TupleVariableSource.value]
        change K (b.lookup (assignmentParameterBandResidual B u)).1 =
          (b.lookup (assignmentParameterBandResidual B w)).1
        rw [lookup_ball_val, lookup_ball_val]
        exact congrFun htupleRes (variableIndex b)
      | parameter b =>
        simp only [residual, ParameterizedFormula.assignment, h, TupleVariableSource.value, zeroParam, K.map_zero]
    exact realize_quantifierFree_eq_of_disjoint_images hp (whole u) (part u) (residual u)
      (whole w) (part w) (residual w) (hsum u) (hsum w)
      (fun i j => hpartMem u i (hresMem u j)) (fun i j => hpartMem w i (hresMem w j))
      J K hJ hK hmapPart hmapRes qf.2

/-- Recombining replacements for the supported and residual parts
preserves the original coordinate sorts and the complete type. -/
theorem exists_assignment_recombiningBandParts
    {κ : Cardinal.{v}} (hhom : IsStronglyHomogeneous Model κ) (hinfinite : Cardinal.aleph0 ≤ κ)
    (hsmall : Cardinal.mk (Σ r, Names r) < κ)
    (hM : Theory.Models (Axioms2.theory parameters interval) M₀)
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (u f g : Assignments)
    (hf : ∀ i, (f i).1 ∈ latticeDisjointComplement (latticeDisjointComplement B))
    (hg : ∀ i, (g i).1 ∈ latticeDisjointComplement B)
    (hpart : realizedCompleteTypeProfile M₀ param (assignmentParameterBandPart B u) =
      realizedCompleteTypeProfile M₀ param f)
    (hres : realizedCompleteTypeProfile M₀ (parameterFreeInterpretation M₀) (assignmentParameterBandResidual B u) =
      realizedCompleteTypeProfile M₀ (parameterFreeInterpretation M₀) g) :
    ∃ w : Assignments, assignmentParameterBandPart B w = f ∧ assignmentParameterBandResidual B w = g ∧
      realizedCompleteTypeProfile M₀ param u = realizedCompleteTypeProfile M₀ param w := by
  obtain ⟨J, _, hJ, _, hJtuple⟩ :=
    exists_latticeIsometry_of_completeProfile_eq hp param hhom hinfinite hsmall hpart
  obtain ⟨K, hK, hKtuple⟩ := exists_modularIsometry_of_parameterFreeProfile_eq hp hhom hinfinite hres
  have hnorm (i : Fin n) : ‖(u i).1‖ = ‖(f i).1 + (g i).1‖ := by
    apply norm_eq_of_pos_smul_modular_eq
    intro c _
    rw [← parameterBandPart_add_residual B (u i).1]
    exact modular_smul_eq_of_disjoint_images J K hJ hK
      (parameterBandPart_mem B (u i).1 (parameterBandResidual_mem B (u i).1)) (hf i (hg i))
      (congrFun hJtuple i) (congrFun hKtuple i) c
  let w : Assignments := fun i => ⟨(f i).1 + (g i).1, (hnorm i).symm.le.trans (u i).2⟩
  have hwPart : assignmentParameterBandPart B w = f := by
    funext i
    exact Subtype.ext (parameterBand_parts_of_add (hf i) (hg i)).1
  have hwRes : assignmentParameterBandResidual B w = g := by
    funext i
    exact Subtype.ext (parameterBand_parts_of_add (hf i) (hg i)).2
  refine ⟨w, hwPart, hwRes, (completeProfile_eq_iff_supported_and_residual hp param
    hhom hinfinite hsmall hM hqe u w).mpr ?_⟩
  simpa only [hwPart, hwRes] using And.intro hpart hres

end ConditionalKernelsNondividing
