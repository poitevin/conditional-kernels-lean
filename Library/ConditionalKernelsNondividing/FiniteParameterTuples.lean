import ConditionalKernelsNondividing.StableMorleyNondividing

/-! Coding an entire finite named parameter family by one intrinsically sorted tuple. -/

namespace ContinuousLogic.CompleteTypeSpace

noncomputable section

universe u v w x y z

variable {L : Signature.{u, v, w}} {Names : L.SortType → Type z}
  [Fintype (Σ s, Names s)] {n : ℕ} {Γ : Context L n}

private def finiteNameSort (p : Σ s, Names s) : L.SortType := p.1

/-- One coordinate for every member of a finite named family, including names unused by a formula. -/
def finiteNamesContext : Context L (Fintype.card (Σ s, Names s)) :=
  fun i => finiteNameSort ((Fintype.equivFin (Σ s, Names s)).symm i)

/-- The tuple enumerating the values of a finite named family. -/
def finiteParameterTuple (M : Prestructure.{u, v, w, y} L) (parameter : ∀ s, Names s → M.Carrier s) :
    M.Assignment (finiteNamesContext (Names := Names)) :=
  fun i => let p := (Fintype.equivFin (Σ s, Names s)).symm i
    parameter p.1 p.2

/-- The intrinsically typed coordinate corresponding to an original parameter name. -/
def finiteNameVariable {s : L.SortType} (p : Names s) :
    Context.Variable (finiteNamesContext (Names := Names)) s :=
  let e := Fintype.equivFin (Σ s, Names s)
  have hsort : finiteNamesContext (Names := Names) (e ⟨s, p⟩) = s :=
    congrArg (finiteNameSort (Names := Names)) (e.symm_apply_apply ⟨s, p⟩)
  hsort ▸ .ofIndex (e ⟨s, p⟩)

theorem finiteNameVariable_lookup (M : Prestructure.{u, v, w, y} L)
    (parameter : ∀ s, Names s → M.Carrier s) {s : L.SortType} (p : Names s) :
    (finiteNameVariable p).lookup (finiteParameterTuple M parameter) = parameter s p := by
  let e := Fintype.equivFin (Σ s, Names s)
  have hsort : finiteNamesContext (Names := Names) (e ⟨s, p⟩) = s :=
    congrArg (finiteNameSort (Names := Names)) (e.symm_apply_apply ⟨s, p⟩)
  rw [show finiteNameVariable p =
    hsort ▸ Context.Variable.ofIndex (Γ := finiteNamesContext (Names := Names)) (e ⟨s, p⟩) from rfl,
    Context.Variable.lookup_castSort]
  have hentry (j : Σ s, Names s) (h : j = ⟨s, p⟩) :
      (congrArg (finiteNameSort (Names := Names)) h ▸ parameter j.1 j.2 :
        M.Carrier (finiteNameSort (Names := Names) ⟨s, p⟩)) = parameter s p := by
    subst j
    rfl
  exact hentry (e.symm (e ⟨s, p⟩)) (e.symm_apply_apply ⟨s, p⟩)

/-- Express a formula on a finite named family as a schema on its full parameter tuple. -/
def finiteParameterSchema (φ : ParameterizedFormula L Names Γ) : FormulaSchema Γ :=
  ⟨_, finiteNamesContext (Names := Names), φ.reindexParameters (fun _ p => finiteNameVariable p)⟩

theorem finiteParameterSchema_reindex (φ : ParameterizedFormula L Names Γ)
    (M : Prestructure.{u, v, w, y} L) (parameter : ∀ s, Names s → M.Carrier s) :
    (finiteParameterSchema φ).formula.reindexParameters
        (fun _ v => v.lookup (finiteParameterTuple M parameter)) = φ.reindexParameters parameter := by
  change (φ.reindexParameters (fun _ p => finiteNameVariable p)).reindexParameters _ = _
  rw [reindexParameters_reindexParameters]
  apply congrArg φ.reindexParameters
  funext s p
  exact finiteNameVariable_lookup M parameter p

variable {U : Structure.{u, v, w, x} L}
  {B A : L.SortType → Type (max u v w x)} [Fintype (Σ s, A s)]

/-- Nondividing of an exact condition passes to its full finite parameter-tuple presentation. -/
theorem valueDoesNotDivideOver_finiteParameterSchema
    (base : ∀ s, B s → U.Carrier s) (parameter : ∀ s, A s → U.Carrier s)
    (φ : ParameterizedFormula L A Γ) (value : TruthValue)
    (hnd : φ.ValueDoesNotDivideOver base parameter value) :
    (FormulaSchema.liftedFormula.{u, v, w, x} (finiteParameterSchema φ)).ValueDoesNotDivideOver base
      (liftedTupleParameters (finiteParameterTuple U.toPrestructure parameter)) value := by
  intro V e copies hfirst hind
  let rename (s : L.SortType) (p : A s) :
      LiftedVariableNames.{u, v, w, x} (finiteParameterSchema φ).domain s := ULift.up (finiteNameVariable p)
  let original (i : ℕ) (s : L.SortType) (p : A s) := copies i s (rename s p)
  have hfirstOriginal : original 0 = fun s p => e s (parameter s p) := by
    funext s p
    have hv := congrFun (congrFun hfirst s) (rename s p)
    change copies 0 s (rename s p) =
      e s ((finiteNameVariable p).lookup (finiteParameterTuple U.toPrestructure parameter)) at hv
    rw [finiteNameVariable_lookup] at hv
    exact hv
  obtain ⟨W, f, a, ha⟩ := hnd V e original hfirstOriginal (hind.reindex_names rename)
  refine ⟨W, f, a, fun i => ?_⟩
  simpa only [FormulaSchema.liftedFormula, finiteParameterSchema, ParameterizedFormula.value_reindexParameters,
    original, rename] using ha i

end

end ContinuousLogic.CompleteTypeSpace
