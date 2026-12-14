import ConditionalKernelsNondividing.StableMorleyObstruction

/-! Bringing nondividing realizations of countable Morley tests back into the monster. -/

namespace ContinuousLogic.CompleteTypeSpace

noncomputable section

universe u v w x y

variable {L : Signature.{u, v, w}} {n : ℕ} {Γ : Context L n}

/-- Finite tuple coordinates, lifted to the universe of named parameter families. -/
abbrev LiftedVariableNames (Γ : Context L n) (s : L.SortType) :=
  ULift.{max u v w x} (Context.Variable Γ s)

instance finite_liftedVariableNames : Finite (Σ s, LiftedVariableNames.{u, v, w, x} Γ s) := by
  let position : (Σ s, LiftedVariableNames.{u, v, w, x} Γ s) → Fin n
    | ⟨_, ⟨.ofIndex j⟩⟩ => j
  apply Finite.of_injective position
  rintro ⟨s, ⟨a⟩⟩ ⟨t, ⟨b⟩⟩ h
  cases a with
  | ofIndex i =>
    cases b with
    | ofIndex j =>
      change i = j at h
      subst j
      rfl

/-- The parameters of a tuple, indexed by lifted coordinate variables. -/
def liftedTupleParameters {M : Prestructure.{u, v, w, y} L} (a : M.Assignment Γ) :
    ∀ s, LiftedVariableNames.{u, v, w, x} Γ s → M.Carrier s :=
  fun _ v => v.down.lookup a

/-- A formula schema with its finite parameter coordinates lifted to the naming universe. -/
def FormulaSchema.liftedFormula (θ : FormulaSchema Γ) :
    ParameterizedFormula L (LiftedVariableNames.{u, v, w, x} θ.domain) Γ :=
  θ.formula.reindexParameters (fun _ v => ULift.up v)

variable {U : Structure.{u, v, w, x} L} {κ : Cardinal.{max u v w x}}
  {B : L.SortType → Type (max u v w x)}

/-- A nondividing zero condition along a countable indiscernible sequence has a common
realization inside an uncountably saturated ambient model. -/
theorem FormulaSchema.exists_realization_of_nondividing_sequence (θ : FormulaSchema Γ)
    (hsat : IsSaturated U.toPrestructure κ) (hcountable : Cardinal.aleph0 < κ)
    (base : ∀ s, B s → U.Carrier s) (sequence : ℕ → U.toPrestructure.Assignment θ.domain)
    (hind : IsIndiscernibleOver base
      (fun i s (v : Context.Variable θ.domain s) => v.lookup (sequence i)))
    (hnd : (FormulaSchema.liftedFormula.{u, v, w, x} θ).ValueDoesNotDivideOver base
      (liftedTupleParameters (sequence 0)) trueValue) :
    ∃ a : U.toPrestructure.Assignment Γ, ∀ i,
      θ.formula.value U.toPrestructure (fun _ v => v.lookup (sequence i)) a = trueValue := by
  let copies (i : ℕ) := liftedTupleParameters.{u, v, w, x, x} (sequence i)
  have hindCopies : IsIndiscernibleOver base copies :=
    hind.reindex_names (fun _ (v : LiftedVariableNames.{u, v, w, x} θ.domain _) => v.down)
  obtain ⟨W, f, b, hb⟩ := hnd U (ElementaryEmbedding.id U.toPrestructure) copies rfl hindCopies
  let params (s : L.SortType) (v : ℕ × LiftedVariableNames.{u, v, w, x} θ.domain s) := copies v.1 s v.2
  have hparamsSmall : Cardinal.mk (Σ s, ℕ × LiftedVariableNames.{u, v, w, x} θ.domain s) < κ :=
    sequenceNames_small hcountable (Cardinal.mk_lt_aleph0.trans_le hcountable.le)
  let t := typeOfElementaryExtension (parameter := params) f b
  obtain ⟨a, ha⟩ := realizedType_surjective_of_isSaturated hsat params hparamsSmall t
  refine ⟨a, fun i => ?_⟩
  let φ := (FormulaSchema.liftedFormula.{u, v, w, x} θ).reindexParameters (fun _ v => (i, v))
  have hv := congrFun (congrArg Subtype.val ha) φ
  change φ.value U.toPrestructure params a = φ.value W (fun s v => f s (params s v)) b at hv
  simp only [φ, ParameterizedFormula.value_reindexParameters] at hv
  have hz := hv.trans (hb i)
  simpa only [FormulaSchema.liftedFormula, ParameterizedFormula.value_reindexParameters,
    copies, liftedTupleParameters] using hz

/-- A stable formula whose invariant parameter-type sections have a positive uniform gap
cannot give a nondividing zero condition along a Morley sequence starting at those parameters. -/
theorem FormulaSchema.not_valueDoesNotDivideOver_of_morley_gap (θ : FormulaSchema Γ)
    (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
    (hcountable : Cardinal.aleph0 < κ) (base : ∀ s, B s → U.Carrier s)
    (hB : Cardinal.mk (Σ s, B s) < κ) {q : OverModel U.toPrestructure θ.domain}
    (hq : IsTypeInvariantOver base q) {sequence : ℕ → U.toPrestructure.Assignment θ.domain}
    (hseq : IsMorleySequenceOver base q sequence) {ε : ℝ} (hε : 0 < ε)
    (hgap : ∀ a : U.toPrestructure.Assignment Γ, ε ≤ (θ.transpose.sectionValue q a : ℝ))
    (hstable : IsStableRelation (fun (b : U.toPrestructure.Assignment θ.domain)
      (a : U.toPrestructure.Assignment Γ) => θ.formula.value U.toPrestructure (fun _ v => v.lookup b) a)) :
    ¬ (FormulaSchema.liftedFormula.{u, v, w, x} θ).ValueDoesNotDivideOver base
      (liftedTupleParameters (sequence 0)) trueValue := by
  intro hnd
  obtain ⟨a, ha⟩ := θ.exists_realization_of_nondividing_sequence hsat hcountable base sequence
    (hq.isIndiscernibleOver_of_isMorleySequence hseq) hnd
  apply θ.not_exists_low_on_morleySequence hsat hhom hcountable.le base hB hq hseq hε hgap hstable
  exact ⟨a, fun i => by rw [ha i]; exact le_rfl⟩

end

end ContinuousLogic.CompleteTypeSpace
