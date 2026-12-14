import NakanoFoundations.StableRelation
import ConditionalKernelsNondividing.GlobalTypeCanonicalBase
import ConditionalKernelsNondividing.Stationarity
import ContinuousLogic.Types.DefinableRepresentation

/-! The finite order pattern obstruction to noncommuting definable type evaluations. -/

namespace ContinuousLogic

noncomputable section

universe u v w x z

section OrderPatterns

variable {X Y : Type*} (f : X → Y → TruthValue)

variable (left : Y → TruthValue) (right : X → TruthValue) (α β : TruthValue)

private theorem exists_approximate_triangles {ε : ℝ}
    (chooseLeft : ∀ n (b : Fin n → Y), ∃ a : X, dist (right a) α < ε ∧
      ∀ j, dist (f a (b j)) (left (b j)) < ε)
    (chooseRight : ∀ n (a : Fin n → X), ∃ b : Y, dist (left b) β < ε ∧
      ∀ i, dist (f (a i) b) (right (a i)) < ε) (n : ℕ) :
    ∃ (a : Fin n → X) (b : Fin n → Y),
      (∀ i, dist (right (a i)) α < ε) ∧ (∀ j, dist (left (b j)) β < ε) ∧
      (∀ i j, i ≤ j → dist (f (a i) (b j)) α < 2 * ε) ∧
      (∀ i j, j < i → dist (f (a i) (b j)) β < 2 * ε) := by
  induction n with
  | zero =>
    exact ⟨Fin.elim0, Fin.elim0, (fun i => i.elim0), (fun j => j.elim0),
      (fun i => i.elim0), fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨a, b, ha, hb, hu, hl⟩ := ih
    obtain ⟨x, hx, hxb⟩ := chooseLeft n b
    let rows : Fin (n + 1) → X := Fin.snoc (α := fun _ => X) a x
    obtain ⟨y, hy, hay⟩ := chooseRight (n + 1) rows
    let cols : Fin (n + 1) → Y := Fin.snoc (α := fun _ => Y) b y
    have has (i : Fin (n + 1)) : dist (right (rows i)) α < ε := by
      cases i using Fin.lastCases with
      | last => simpa only [rows, Fin.snoc_last] using hx
      | cast i => simpa only [rows, Fin.snoc_castSucc] using ha i
    have hbs (j : Fin (n + 1)) : dist (left (cols j)) β < ε := by
      cases j using Fin.lastCases with
      | last => simpa only [cols, Fin.snoc_last] using hy
      | cast j => simpa only [cols, Fin.snoc_castSucc] using hb j
    refine ⟨rows, cols, has, hbs, ?_, ?_⟩
    · intro i j hij
      cases j using Fin.lastCases with
      | last =>
        simp only [cols, Fin.snoc_last]
        exact (dist_triangle _ (right (rows i)) _).trans_lt (by linarith [hay i, has i])
      | cast j =>
        cases i using Fin.lastCases with
        | last => exact False.elim (not_le_of_gt (Fin.castSucc_lt_last j) hij)
        | cast i =>
          simpa only [rows, cols, Fin.snoc_castSucc] using hu i j (Fin.castSucc_le_castSucc_iff.mp hij)
    · intro i j hji
      cases i using Fin.lastCases with
      | last =>
        cases j using Fin.lastCases with
        | last => exact False.elim ((lt_irrefl _) hji)
        | cast j =>
          simp only [rows, cols, Fin.snoc_last, Fin.snoc_castSucc]
          exact (dist_triangle _ (left (b j)) _).trans_lt (by linarith [hxb j, hb j])
      | cast i =>
        cases j using Fin.lastCases with
        | last => exact False.elim ((not_lt_of_ge (Fin.le_last _)) hji)
        | cast j =>
          simpa only [rows, cols, Fin.snoc_castSucc] using hl i j (Fin.castSucc_lt_castSucc_iff.mp hji)

/-- Two iterated values with simultaneous finite approximations coincide for a stable relation. -/
theorem IsStableRelation.eq_of_finite_approximations (hf : IsStableRelation f)
    (chooseLeft : ∀ n (b : Fin n → Y) ε, 0 < ε → ∃ a : X, dist (right a) α < ε ∧
      ∀ j, dist (f a (b j)) (left (b j)) < ε)
    (chooseRight : ∀ n (a : Fin n → X) ε, 0 < ε → ∃ b : Y, dist (left b) β < ε ∧
      ∀ i, dist (f (a i) b) (right (a i)) < ε) : α = β := by
  have tables (ε : ℝ) (hε : 0 < ε) (n : ℕ) :=
    exists_approximate_triangles f left right α β
      (fun k b => chooseLeft k b ε hε) (fun k a => chooseRight k a ε hε) n
  apply Subtype.ext
  rcases lt_trichotomy (α : ℝ) (β : ℝ) with hlt | heq | hgt
  · let ε := ((β : ℝ) - (α : ℝ)) / 8
    have hε : 0 < ε := div_pos (sub_pos.mpr hlt) (by norm_num)
    obtain ⟨n, hn⟩ := hf ((α : ℝ) + 2 * ε) ((β : ℝ) - 2 * ε) (by dsimp [ε]; linarith)
    obtain ⟨a, b, _, _, hu, hl⟩ := tables ε hε n
    exfalso
    apply hn
    refine ⟨a, b, ?_, ?_⟩
    · intro i j hij
      have h := hu i j hij
      change |(f (a i) (b j) : ℝ) - (α : ℝ)| < 2 * ε at h
      linarith [(abs_lt.mp h).2]
    · intro i j hji
      have h := hl i j hji
      change |(f (a i) (b j) : ℝ) - (β : ℝ)| < 2 * ε at h
      linarith [(abs_lt.mp h).1]
  · exact heq
  · let ε := ((α : ℝ) - (β : ℝ)) / 8
    have hε : 0 < ε := div_pos (sub_pos.mpr hgt) (by norm_num)
    obtain ⟨n, hn⟩ := hf ((β : ℝ) + 2 * ε) ((α : ℝ) - 2 * ε) (by dsimp [ε]; linarith)
    obtain ⟨a, b, _, _, hu, hl⟩ := tables ε hε (n + 1)
    let row (i : Fin n) : Fin (n + 1) := i.rev.succ
    let col (j : Fin n) : Fin (n + 1) := j.rev.castSucc
    exfalso
    apply hn
    refine ⟨a ∘ row, b ∘ col, ?_, ?_⟩
    · intro i j hij
      have hji : col j < row i := by
        simp only [row, col, Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.val_rev]
        change i.val ≤ j.val at hij
        omega
      have h := hl _ _ hji
      change |(f (a (row i)) (b (col j)) : ℝ) - (β : ℝ)| < 2 * ε at h
      change (f (a (row i)) (b (col j)) : ℝ) ≤ _
      linarith [(abs_lt.mp h).2]
    · intro i j hji
      have hij : row i ≤ col j := by
        simp only [row, col, Fin.le_def, Fin.val_castSucc, Fin.val_succ, Fin.val_rev]
        have hi := i.isLt
        have hj := j.isLt
        change j.val < i.val at hji
        omega
      have h := hu _ _ hij
      change |(f (a (row i)) (b (col j)) : ℝ) - (α : ℝ)| < 2 * ε at h
      change _ ≤ (f (a (row i)) (b (col j)) : ℝ)
      linarith [(abs_lt.mp h).1]

end OrderPatterns

namespace CompleteTypeSpace

variable {L : Signature.{u, v, w}} {n : ℕ} {Γ : Context L n}
  {M : Prestructure.{u, v, w, x} L} {Names : L.SortType → Type z}
  {parameter : ∀ s, Names s → M.Carrier s}

namespace FormulaSchema

/-- Interchange the roles of the object variables and the parameter variables. -/
def transpose (θ : FormulaSchema Γ) : FormulaSchema θ.domain where
  arity := n
  domain := Γ
  formula :=
    { formulaArity := θ.formula.formulaArity
      formulaDomain := θ.formula.formulaDomain
      formula := θ.formula.formula
      source j := match θ.formula.source j with
        | .variable v => .parameter v
        | .parameter p => .variable p }

@[simp]
theorem value_transpose (θ : FormulaSchema Γ) (a : M.Assignment Γ) (b : M.Assignment θ.domain) :
    θ.transpose.formula.value M (fun _ v => v.lookup a) b =
      θ.formula.value M (fun _ v => v.lookup b) a := by
  apply congrArg (θ.formula.formula.realize M)
  funext i
  unfold ParameterizedFormula.assignment
  cases h : θ.formula.source i <;> simp only [transpose, h, TupleVariableSource.value]

/-- A section of a definable global type as a structure definable predicate. -/
def sectionDefinition (θ : FormulaSchema Γ) (p : OverModel M Γ)
    (hp : HasDefinableFormulaSections parameter p) :
    StructureDefinablePredicate L Names θ.domain M parameter where
  toFun := θ.sectionValue p
  exists_formula_uniformly_close := fun hε => hp θ hε

end FormulaSchema

/-- Each real formula on two finite tuples has bounded separated order patterns in this model. -/
def HasStableFormulas (M : Prestructure L) : Prop :=
  ∀ (n : ℕ) (Γ : Context L n) (θ : FormulaSchema Γ),
    IsStableRelation (fun (a : M.Assignment Γ) (b : M.Assignment θ.domain) =>
      θ.formula.value M (fun _ v => v.lookup b) a)

/-- Approximate a continuous type predicate and finitely many formula values by one realized tuple. -/
theorem exists_realizedType_close
    (p : OverModel M Γ) (g : OverModel M Γ → TruthValue) (hg : Continuous g)
    {I : Type*} [Finite I] (φ : I → ParameterizedFormula L M.Carrier Γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : M.Assignment Γ,
      dist (g (realizedType M (fun _ p => p) a)) (g p) < ε ∧
      ∀ j, dist ((φ j).value M (fun _ p => p) a) (p.1 (φ j)) < ε := by
  let V : I → Set (OverModel M Γ) := fun j => {q | dist (q.1 (φ j)) (p.1 (φ j)) < ε}
  let W : Set (OverModel M Γ) := {q | dist (g q) (g p) < ε}
  have hW : IsOpen W := isOpen_lt (hg.dist continuous_const) continuous_const
  have hV (j : I) : IsOpen (V j) :=
    isOpen_lt ((continuous_evaluation (M := M) (parameter := fun _ p => p) (φ j)).dist continuous_const)
      continuous_const
  have hp : p ∈ W ∩ ⋂ j, V j :=
    ⟨by simpa only [W, Set.mem_setOf_eq, dist_self] using hε,
      Set.mem_iInter.mpr fun _ => by simpa only [V, Set.mem_setOf_eq, dist_self] using hε⟩
  obtain ⟨a, ha⟩ := (denseRange_realizedType (domain := Γ) M (fun _ p => p)).exists_mem_open
    (hW.inter (isOpen_iInter_of_finite hV)) ⟨p, hp⟩
  exact ⟨a, ha.1, fun j => Set.mem_iInter.mp ha.2 j⟩

/-- A finite family of formula values of a complete type can be approximated simultaneously in the model. -/
theorem exists_tuple_approximate_formulaValues
    (p : OverModel M Γ) {I : Type*} [Finite I]
    (φ : I → ParameterizedFormula L M.Carrier Γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : M.Assignment Γ, ∀ j, dist ((φ j).value M (fun _ p => p) a) (p.1 (φ j)) < ε := by
  obtain ⟨a, _, hφ⟩ := exists_realizedType_close p (fun _ => trueValue) continuous_const φ hε
  exact ⟨a, hφ⟩

private theorem definition_apply_restricted_realizedType
    (d : StructureDefinablePredicate L Names Γ M parameter) (a : M.Assignment Γ) :
    d.toContinuousMap (parameterRestriction parameter M (fun _ p => p)
      (realizedType M (fun _ p => p) a)) = d a := by
  rw [parameterRestriction_realizedType, StructureDefinablePredicate.toContinuousMap_realizedType]

/-- For a stable formula, the two global definable types can be evaluated in either order. -/
theorem FormulaSchema.commute_sectionDefinitions (θ : FormulaSchema Γ)
    (hstable : IsStableRelation (fun (a : M.Assignment Γ) (b : M.Assignment θ.domain) =>
      θ.formula.value M (fun _ v => v.lookup b) a))
    (p : OverModel M Γ) (q : OverModel M θ.domain)
    (hp : HasDefinableFormulaSections parameter p) (hq : HasDefinableFormulaSections parameter q) :
    (θ.transpose.sectionDefinition q hq).toContinuousMap
        (parameterRestriction parameter M (fun _ b => b) p) =
    (θ.sectionDefinition p hp).toContinuousMap
        (parameterRestriction parameter M (fun _ b => b) q) := by
  let gx : OverModel M Γ → TruthValue :=
    (θ.transpose.sectionDefinition q hq).toContinuousMap ∘
      parameterRestriction parameter M (fun _ b => b)
  let gy : OverModel M θ.domain → TruthValue :=
    (θ.sectionDefinition p hp).toContinuousMap ∘ parameterRestriction parameter M (fun _ b => b)
  have hx (a : M.Assignment Γ) : gx (realizedType M (fun _ b => b) a) = θ.transpose.sectionValue q a :=
    definition_apply_restricted_realizedType (θ.transpose.sectionDefinition q hq) a
  have hy (b : M.Assignment θ.domain) : gy (realizedType M (fun _ a => a) b) = θ.sectionValue p b :=
    definition_apply_restricted_realizedType (θ.sectionDefinition p hp) b
  change gx p = gy q
  apply IsStableRelation.eq_of_finite_approximations _ (θ.sectionValue p) (θ.transpose.sectionValue q)
    (gx p) (gy q) hstable
  · intro k b ε hε
    let φ (j : Fin k) := θ.formula.reindexParameters (fun _ v => v.lookup (b j))
    obtain ⟨a, ha, hφ⟩ := exists_realizedType_close p gx
      ((θ.transpose.sectionDefinition q hq).toContinuousMap.continuous.comp
        (continuous_parameterRestriction parameter M (fun _ a => a))) φ hε
    rw [hx a] at ha
    refine ⟨a, ha, ?_⟩
    simpa only [φ, ParameterizedFormula.value_reindexParameters, FormulaSchema.sectionValue] using hφ
  · intro k a ε hε
    let φ (i : Fin k) := θ.transpose.formula.reindexParameters (fun _ v => v.lookup (a i))
    obtain ⟨b, hb, hφ⟩ := exists_realizedType_close q gy
      ((θ.sectionDefinition p hp).toContinuousMap.continuous.comp
        (continuous_parameterRestriction parameter M (fun _ a => a))) φ hε
    rw [hy b] at hb
    refine ⟨b, hb, fun i => ?_⟩
    calc
      _ = dist (θ.transpose.formula.value M (fun _ v => v.lookup (a i)) b)
          (θ.transpose.sectionValue q (a i)) :=
        congrArg (fun value => dist value (θ.transpose.sectionValue q (a i))) (θ.value_transpose (a i) b).symm
      _ < ε := by
        simpa only [φ, ParameterizedFormula.value_reindexParameters, FormulaSchema.sectionValue] using hφ i

private theorem eq_of_formulaSections_eq {p q : OverModel M Γ}
    (hsections : ∀ (θ : FormulaSchema Γ) (b : M.Assignment θ.domain), θ.sectionValue p b = θ.sectionValue q b) :
    p = q := by
  apply CompleteTypeSpace.ext
  intro φ
  let θ : FormulaSchema Γ := ⟨_, φ.finiteCodeDomain, φ.finiteCodeSchema⟩
  let b := φ.restrictFormulaCode M (fun _ a => a)
  have hφ : θ.formula.reindexParameters (fun _ v => v.lookup b) = φ := by
    refine (φ.reindex_finiteCodeSchema_restrictFormulaCode M (fun _ a => a)).trans ?_
    cases φ with
    | mk k Δ source formula =>
      have hs (i : Fin k) : (source i).reindexParameters (fun _ a => a) = source i := by
        cases source i <;> rfl
      simp only [ParameterizedFormula.reindexParameters, funext hs]
  simpa only [FormulaSchema.sectionValue, hφ] using hsections θ b

/-- Global definable extensions of a type over a base agree in a stable model if each
parameter tuple admits a global definable extension of its type over that base. -/
theorem eq_of_definable_of_restriction_eq
    (hstable : HasStableFormulas M)
    (hexists : ∀ (m : ℕ) (Δ : Context L m) (b : M.Assignment Δ),
      ∃ r : OverModel M Δ, HasDefinableFormulaSections parameter r ∧
        parameterRestriction parameter M (fun _ a => a) r = realizedType M parameter b)
    {p q : OverModel M Γ} (hp : HasDefinableFormulaSections parameter p)
    (hq : HasDefinableFormulaSections parameter q)
    (heq : parameterRestriction parameter M (fun _ a => a) p =
      parameterRestriction parameter M (fun _ a => a) q) : p = q := by
  have hsections (θ : FormulaSchema Γ) (b : M.Assignment θ.domain) :
      θ.sectionValue p b = θ.sectionValue q b := by
    obtain ⟨r, hr, hrb⟩ := hexists _ θ.domain b
    let g (t : CompleteTypeSpace M parameter Γ) := (θ.transpose.sectionDefinition r hr).toContinuousMap t
    have hvalue (s : OverModel M Γ) (hs : HasDefinableFormulaSections parameter s) :
        g (parameterRestriction parameter M (fun _ a => a) s) = θ.sectionValue s b := by
      refine (θ.commute_sectionDefinitions (hstable _ Γ θ) s r hs hr).trans ?_
      exact (congrArg (fun t => (θ.sectionDefinition s hs).toContinuousMap t) hrb).trans
        ((θ.sectionDefinition s hs).toContinuousMap_realizedType b)
    exact (hvalue p hp).symm.trans ((congrArg g heq).trans (hvalue q hq))
  exact eq_of_formulaSections_eq hsections


section InvariantExtensions

variable {U : Structure.{u, v, w, x} L} {κ : Cardinal.{max u v w x}}
  {D : ∀ s, Set (U.Carrier s)}

local notation "U₀" => Structure.toPrestructure U
local notation "base" => liftedSubsetParameter U D
local notation "restrictToBase" => parameterRestriction base U₀ (fun _ a => a)

private theorem exists_realize_over_base_and_instances
    (hsat : IsSaturated U₀ κ) (hκ : Cardinal.aleph0 ≤ κ)
    (hsmall : Cardinal.mk (Σ s, LiftedSubsetNames U D s) < κ)
    (θ : FormulaSchema Γ) (r : OverModel U₀ θ.domain) {k : ℕ} (a : Fin k → (U₀).Assignment Γ) :
    ∃ b : (U₀).Assignment θ.domain, realizedType U₀ base b = restrictToBase r ∧
      ∀ i, θ.formula.value U₀ (fun _ v => v.lookup b) (a i) = θ.transpose.sectionValue r (a i) := by
  classical
  let points : Finset (Σ s, U.Carrier s) :=
    Finset.univ.image (fun ij : Fin k × Fin n => ⟨Γ ij.2, a ij.1 ij.2⟩)
  let PointNames (s : L.SortType) := ULift.{max u v w x} {b : U.Carrier s // Sigma.mk s b ∈ points}
  let e : (Σ s, PointNames s) ≃ ↥points :=
    { toFun := fun ⟨s, b⟩ => ⟨⟨s, b.down.val⟩, b.down.property⟩
      invFun := fun b => ⟨b.val.1, ULift.up ⟨b.val.2, b.property⟩⟩
      left_inv := by rintro ⟨s, ⟨⟨b, hb⟩⟩⟩; rfl
      right_inv := by rintro ⟨⟨s, b⟩, hb⟩; rfl }
  haveI : Finite (Σ s, PointNames s) := Finite.of_equiv ↥points e.symm
  let ExtraNames (s : L.SortType) := LiftedSubsetNames U D s ⊕ PointNames s
  have hExtra : Cardinal.mk (Σ s, ExtraNames s) < κ := by
    change Cardinal.mk (Σ s, LiftedSubsetNames U D s ⊕ PointNames s) < κ
    rw [Cardinal.mk_congr (Equiv.sigmaSumDistrib (LiftedSubsetNames U D) PointNames), Cardinal.mk_sum,
      Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hκ hsmall ((Cardinal.lt_aleph0_of_finite _).trans_le hκ)
  let names (s : L.SortType) : ExtraNames s → U.Carrier s
    | .inl b => base s b
    | .inr b => b.down.val
  let q := parameterRestriction names U₀ (fun _ a => a) r
  obtain ⟨b, hb⟩ := realizedType_surjective_of_isSaturated hsat names hExtra q
  refine ⟨b, ?_, ?_⟩
  · apply CompleteTypeSpace.ext
    intro ψ
    let ψ' := ψ.reindexParameters (fun s (p : LiftedSubsetNames U D s) => (Sum.inl p : ExtraNames s))
    have hbψ := congrFun (congrArg Subtype.val hb) ψ'
    change ψ'.value U₀ names b = r.1 (ψ'.reindexParameters names) at hbψ
    rw [ParameterizedFormula.value_reindexParameters, reindexParameters_reindexParameters] at hbψ
    exact hbψ
  · intro i
    let name (s : L.SortType) : Context.Variable Γ s → ExtraNames s
      | .ofIndex j =>
        .inr (ULift.up ⟨a i j, Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩⟩)
    have hname (s : L.SortType) (v : Context.Variable Γ s) : names s (name s v) = v.lookup (a i) := by
      cases v
      rfl
    let ψ := θ.transpose.formula.reindexParameters name
    have hbψ := congrFun (congrArg Subtype.val hb) ψ
    change ψ.value U₀ names b = r.1 (ψ.reindexParameters names) at hbψ
    rw [ParameterizedFormula.value_reindexParameters, reindexParameters_reindexParameters] at hbψ
    simpa only [hname, FormulaSchema.value_transpose, FormulaSchema.sectionValue] using hbψ

/-- An invariant type's evaluation at a parameter tuple is determined by its restriction
via any definable extension of the parameter tuple's type over the base. -/
theorem FormulaSchema.sectionValue_eq_of_invariant
    (θ : FormulaSchema Γ)
    (hstable : IsStableRelation (fun (a : (U₀).Assignment Γ) (b : (U₀).Assignment θ.domain) =>
      θ.formula.value U₀ (fun _ v => v.lookup b) a))
    (hsat : IsSaturated U₀ κ) (hhom : IsStronglyHomogeneous U κ) (hκ : Cardinal.aleph0 ≤ κ)
    (hsmall : Cardinal.mk (Σ s, LiftedSubsetNames U D s) < κ)
    (p : OverModel U₀ Γ) (hp : IsInvariantOver base p) (b : (U₀).Assignment θ.domain)
    (r : OverModel U₀ θ.domain) (hr : HasDefinableFormulaSections base r)
    (hrb : restrictToBase r = realizedType U₀ base b) :
    (θ.transpose.sectionDefinition r hr).toContinuousMap (restrictToBase p) = θ.sectionValue p b := by
  let Parameters := {b' : (U₀).Assignment θ.domain // realizedType U₀ base b' = restrictToBase r}
  let relation (a : (U₀).Assignment Γ) (b' : Parameters) :=
    θ.formula.value U₀ (fun _ v => v.lookup b'.val) a
  have hstable' : IsStableRelation relation := by
    intro l u hlu
    obtain ⟨k, hk⟩ := hstable l u hlu
    refine ⟨k, ?_⟩
    rintro ⟨a, b', ha, hb⟩
    exact hk ⟨a, fun j => (b' j).val, ha, hb⟩
  have hconst (b' : Parameters) : θ.sectionValue p b'.val = θ.sectionValue p b := by
    have hsame : TuplesHaveSameTypeOver U D θ.domain b b'.val := (b'.property.trans hrb).symm
    obtain ⟨σ, hfix, hσ⟩ :=
      (tuplesHaveSameTypeOver_iff_exists_automorphism hhom hκ D θ.domain b b'.val hsmall).mp hsame
    rw [← hσ, FormulaSchema.sectionValue_mapAssignment]
    exact hp σ (fun s d => hfix s d.down.1 d.down.2) _
  let g : OverModel U₀ Γ → TruthValue :=
    (θ.transpose.sectionDefinition r hr).toContinuousMap ∘ restrictToBase
  have hg (a : (U₀).Assignment Γ) : g (realizedType U₀ (fun _ a => a) a) = θ.transpose.sectionValue r a :=
    definition_apply_restricted_realizedType (θ.transpose.sectionDefinition r hr) a
  change g p = θ.sectionValue p b
  apply IsStableRelation.eq_of_finite_approximations relation (fun _ => θ.sectionValue p b)
    (θ.transpose.sectionValue r) (g p) (θ.sectionValue p b) hstable'
  · intro k bs ε hε
    let φ (j : Fin k) := θ.formula.reindexParameters (fun _ v => v.lookup (bs j).val)
    obtain ⟨a, ha, hφ⟩ := exists_realizedType_close p g
      ((θ.transpose.sectionDefinition r hr).toContinuousMap.continuous.comp
        (continuous_parameterRestriction base U₀ (fun _ a => a))) φ hε
    rw [hg a] at ha
    refine ⟨a, ha, fun j => ?_⟩
    change dist (θ.formula.value U₀ (fun _ v => v.lookup (bs j).val) a) (θ.sectionValue p b) < ε
    rw [← hconst (bs j)]
    simpa only [φ, ParameterizedFormula.value_reindexParameters, FormulaSchema.sectionValue] using hφ j
  · intro k a ε hε
    obtain ⟨b', hb', hφ⟩ := exists_realize_over_base_and_instances hsat hκ hsmall θ r a
    refine ⟨⟨b', hb'⟩, ?_, fun j => ?_⟩
    · simpa only [dist_self] using hε
    · change dist (θ.formula.value U₀ (fun _ v => v.lookup b') (a j))
        (θ.transpose.sectionValue r (a j)) < ε
      rw [hφ j, dist_self]
      exact hε

/-- Over a small base, stable formulas and definable extensions of parameter-tuple
types give uniqueness of global invariant extensions. -/
theorem eq_of_invariant_of_restriction_eq_of_stable
    (hsat : IsSaturated U₀ κ) (hhom : IsStronglyHomogeneous U κ) (hκ : Cardinal.aleph0 ≤ κ)
    (hsmall : Cardinal.mk (Σ s, LiftedSubsetNames U D s) < κ)
    (hstable : HasStableFormulas U₀)
    (hexists : ∀ (m : ℕ) (Δ : Context L m) (b : (U₀).Assignment Δ),
      ∃ r : OverModel U₀ Δ, HasDefinableFormulaSections base r ∧ restrictToBase r = realizedType U₀ base b)
    {p q : OverModel U₀ Γ} (hp : IsInvariantOver base p) (hq : IsInvariantOver base q)
    (heq : restrictToBase p = restrictToBase q) :
    p = q := by
  apply eq_of_formulaSections_eq
  intro θ b
  obtain ⟨r, hr, hrb⟩ := hexists _ θ.domain b
  let g (t : CompleteTypeSpace U₀ base Γ) := (θ.transpose.sectionDefinition r hr).toContinuousMap t
  calc
    θ.sectionValue p b = g (restrictToBase p) :=
      (θ.sectionValue_eq_of_invariant (hstable _ Γ θ) hsat hhom hκ hsmall p hp b r hr hrb).symm
    _ = g (restrictToBase q) := congrArg g heq
    _ = θ.sectionValue q b :=
      θ.sectionValue_eq_of_invariant (hstable _ Γ θ) hsat hhom hκ hsmall q hq b r hr hrb

/-- Apply stable invariant-extension uniqueness to the transitive-action stationarity argument. -/
theorem existsUnique_nondividingExtension_of_stable
    (hsat : IsSaturated U₀ κ) (hhom : IsStronglyHomogeneous U κ) (hκ : Cardinal.aleph0 < κ)
    {A B : ∀ s, Set (U.Carrier s)} (hAD : ∀ s, A s ⊆ D s) (hAB : ∀ s, A s ⊆ B s)
    (hA : Cardinal.mk (Σ s, LiftedSubsetNames U A s) < κ)
    (hD : Cardinal.mk (Σ s, LiftedSubsetNames U D s) < κ)
    (hB : Cardinal.mk (Σ s, LiftedSubsetNames U B s) < κ)
    (hpreserved : ∀ σ : Isomorphism U₀ U₀, σ.Fixes A → ∀ s a, a ∈ D s → σ s a ∈ D s)
    (criterion : ExactValueInvariantExtensionCriterion (U := U) (liftedSubsetParameter U A) base Γ)
    (hstable : HasStableFormulas U₀)
    (hexists : ∀ (m : ℕ) (Δ : Context L m) (b : (U₀).Assignment Δ),
      ∃ r : OverModel U₀ Δ, HasDefinableFormulaSections base r ∧ restrictToBase r = realizedType U₀ base b)
    {q : OverModel U₀ Γ} (hq : IsInvariantOver (liftedSubsetParameter U A) q) :
    ∃! p : CompleteTypeSpace U₀ (liftedSubsetParameter U B) Γ,
      subsetRestriction hAB p = parameterRestriction (liftedSubsetParameter U A) U₀ (fun _ a => a) q ∧
        DoesNotDivideOverInExtensions (U := U) (liftedSubsetParameter U A) p := by
  refine existsUnique_nondividingExtension_of_invariant hsat hhom hκ hAD hAB hA hD hB hpreserved criterion ?_ hq
  exact fun hp hr heq => eq_of_invariant_of_restriction_eq_of_stable hsat hhom hκ.le hD hstable hexists hp hr heq

end InvariantExtensions

end CompleteTypeSpace

end

end ContinuousLogic
