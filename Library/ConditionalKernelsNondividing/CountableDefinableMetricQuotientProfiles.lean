import ConditionalKernelsNondividing.CountableDefinableMetricQuotientTranslation
import ConditionalKernelsNondividing.DefinableMetricQuotientTranslation

/-! Real tuple profiles over the finitary expansion by a countable quotient. -/

namespace ContinuousLogic.CountableDefinableMetricQuotient

open Filter
open DefinableMetricQuotient (objectSources realize_objectSources)
open scoped Topology

noncomputable section

universe u v w x y z

variable {L : Signature.{u, v, w}} {Γ : RealContext L} (F : Schema Γ)
  {M : Prestructure.{u, v, w, x} L} {N : Prestructure.{u, v, w, y} L}
  (δ : DistancePredicate Γ M) (h : Approximates F δ)
  {δN : DistancePredicate Γ N} {hN : Approximates F δN}

section CodeLift

variable {F δ h}

/-- A lift acts by the given embedding on real elements and carries tuple codes to their images. -/
def IsCodeLift (e : ElementaryEmbedding M N)
    (E : Embedding (expandQuotient F δ h) (expandQuotient F δN hN)) : Prop :=
  (∀ s (p : M.Carrier s), E (some s) p = e s p) ∧
    (∀ a : Tuple Γ M, E none (profileCode M δ a) = profileCode N δN (mapTuple e.toEmbedding a))

theorem embedQuotient_isCodeLift (hδ : IsPseudometric M δ) (e : ElementaryEmbedding M N) :
    IsCodeLift e (embedQuotient F δ h hδ e) :=
  ⟨fun _ _ => rfl, embedQuotient_profileCode F δ h hδ e⟩

theorem IsCodeLift.comp {P : Prestructure.{u, v, w, z} L}
    {δP : DistancePredicate Γ P} {hP : Approximates F δP}
    {e : ElementaryEmbedding M N} {g : ElementaryEmbedding N P}
    {E : Embedding (expandQuotient F δ h) (expandQuotient F δN hN)}
    {G : Embedding (expandQuotient F δN hN) (expandQuotient F δP hP)}
    (hg : IsCodeLift g G) (he : IsCodeLift e E) : IsCodeLift (g.comp e) (G.comp E) := by
  constructor
  · intro s p
    change G (some s) (E (some s) p) = g s (e s p)
    rw [he.1, hg.1]
  · intro a
    change G none (E none (profileCode M δ a)) = profileCode P δP (mapTuple g.toEmbedding (mapTuple e.toEmbedding a))
    rw [he.2, hg.2]

private theorem IsCodeLift.realizeValueCode_map
    {e : ElementaryEmbedding M N} {E : Embedding (expandQuotient F δ h) (expandQuotient F δN hN)}
    (he : IsCodeLift e E) {s : Option L.SortType} (p : ValueCode Γ M s) :
    realizeValueCode F δN hN (mapValueCode e p) = E s (realizeValueCode F δ h p) := by
  cases s with
  | some r => exact (he.1 r p).symm
  | none => exact (he.2 p).symm

end CodeLift

variable {d m : ℕ} {Ω : Context L d} {Δ : Context L m}

/-- Regard a real tuple as an assignment to the real sorts of the quotient expansion. -/
def realAssignment (a : M.Assignment Ω) : (expandQuotient F δ h).Assignment (some ∘ Ω) :=
  fun j => a j

private abbrev RealObjectFormula :=
  ParameterizedFormula (prefixSignature F) (expandQuotient F δ h).Carrier (some ∘ Ω)

private def objectOrParameterCode (stage : ℕ) {s : Option L.SortType}
    (source : TupleVariableSource (L := prefixSignature F) (some ∘ Ω) (expandQuotient F δ h).Carrier s)
    (ts : TermCode F stage Δ s) : TermCode F stage (Context.prepend (Context.sorts Ω) Δ) s :=
  match source with
  | .variable v => match v with
    | @Context.Variable.ofIndex _ _ _ j => fun _ =>
      .variable ((Context.Variable.ofIndex (Γ := Ω) j).inSortsPrepend (suffix := Δ))
  | .parameter _ => fun i => (ts i).rename (fun v => v.prependSuffix (Context.sorts Ω))

private def selectSourceCode (a : N.Assignment Ω) {s : Option L.SortType}
    (source : TupleVariableSource (L := prefixSignature F) (some ∘ Ω) (expandQuotient F δ h).Carrier s)
    (p : ValueCode Γ N s) : ValueCode Γ N s :=
  match source with
  | .variable v => match v with
    | @Context.Variable.ofIndex _ _ _ j => a j
  | .parameter _ => p

private theorem realize_objectOrParameterCode (stage : ℕ) (a : N.Assignment Ω) (b : N.Assignment Δ)
    {s : Option L.SortType}
    (source : TupleVariableSource (L := prefixSignature F) (some ∘ Ω) (expandQuotient F δ h).Carrier s)
    (ts : TermCode F stage Δ s) (p : ValueCode Γ N s)
    (hp : (fun i => (ts i).realize N b) = truncateCode F stage p) :
    (fun i => (objectOrParameterCode F δ h stage source ts i).realize N
      (Context.prependSortsAssignment N Ω a Δ b)) = truncateCode F stage (selectSourceCode F δ h a source p) := by
  cases source with
  | «variable» v =>
    refine Context.Variable.rec (L := prefixSignature F) (Γ := some ∘ Ω)
      (motive := fun s v => ∀ (ts : TermCode F stage Δ s) (p : ValueCode Γ N s),
        (fun i => (objectOrParameterCode F δ h stage (.variable v) ts i).realize N
          (Context.prependSortsAssignment N Ω a Δ b)) =
            truncateCode F stage (selectSourceCode F δ h a (.variable v) p)) ?_ v ts p
    intro j ts p
    funext i
    exact (Term.realize_variable _ _ _).trans
      (Context.Variable.lookup_inSortsPrepend_prependSortsAssignment N Ω a Δ b (.ofIndex j))
  | parameter p' =>
    have hb : (fun i => ((Context.Variable.ofIndex (Γ := Δ) i).prependSuffix (Context.sorts Ω)).lookup
        (Context.prependSortsAssignment N Ω a Δ b)) = b :=
      funext fun i => Context.Variable.lookup_prependSuffix_prependSortsAssignment N Ω a Δ b (.ofIndex i)
    funext i
    change ((ts i).rename (fun v => v.prependSuffix (Context.sorts Ω))).realize N
      (Context.prependSortsAssignment N Ω a Δ b) = _
    rw [Term.realize_rename, hb]
    exact congrFun hp i

private def objectOrParameterSubstitution (stage : ℕ) (f : RealObjectFormula (Ω := Ω) F δ h)
    (σ : CodeSubstitution F stage f.formulaDomain Δ) :
    CodeSubstitution F stage f.formulaDomain (Context.prepend (Context.sorts Ω) Δ) :=
  fun {_} v =>
    Context.Variable.rec (L := prefixSignature F) (Γ := f.formulaDomain)
      (motive := fun s _ => TermCode F stage (Context.prepend (Context.sorts Ω) Δ) s)
      (fun j => objectOrParameterCode F δ h stage (f.source j) (σ (.ofIndex j))) v

variable (e : ElementaryEmbedding M N)

private def codesWithParameters (a : N.Assignment Ω) (f : RealObjectFormula (Ω := Ω) F δ h)
    (c : ∀ j, ValueCode Γ M (f.formulaDomain j)) : ∀ j, ValueCode Γ N (f.formulaDomain j) :=
  fun j => selectSourceCode F δ h a (f.source j) (mapValueCode e (c j))

private theorem matches_objectOrParameterSubstitution (stage : ℕ) (a : N.Assignment Ω)
    (f : RealObjectFormula (Ω := Ω) F δ h) (σ : CodeSubstitution F stage f.formulaDomain Δ)
    (b : M.Assignment Δ) (c : ∀ j, ValueCode Γ M (f.formulaDomain j)) (hc : Matches F stage σ b c) :
    Matches F stage (objectOrParameterSubstitution F δ h stage f σ)
      (Context.prependSortsAssignment N Ω a Δ (e.toEmbedding.mapAssignment b)) (codesWithParameters F δ h e a f c) := by
  intro j
  exact realize_objectOrParameterCode F δ h stage a (e.toEmbedding.mapAssignment b) (f.source j)
    (σ (.ofIndex j)) (mapValueCode e (c j)) (matches_mapAssignment F e stage σ b c hc j)

private def valueWithParameterAssignment
    (E : Embedding (expandQuotient F δ h) (expandQuotient F δN hN)) (a : N.Assignment Ω)
    (f : RealObjectFormula (Ω := Ω) F δ h) (c : (expandQuotient F δ h).Assignment f.formulaDomain) : TruthValue :=
  f.formula.realize (expandQuotient F δN hN) fun j =>
    match f.source j with
    | .variable v => v.lookup (realAssignment F δN hN a)
    | .parameter _ => E (f.formulaDomain j) (c j)

private theorem continuous_valueWithParameterAssignment
    (E : Embedding (expandQuotient F δ h) (expandQuotient F δN hN)) (a : N.Assignment Ω)
    (f : RealObjectFormula (Ω := Ω) F δ h) : Continuous (valueWithParameterAssignment F δ h E a f) := by
  unfold valueWithParameterAssignment
  apply (f.formula.realize_uniformContinuous (expandQuotient F δN hN)).continuous.comp
  apply continuous_pi
  intro j
  cases f.source j with
  | «variable» v => exact continuous_const
  | parameter p => exact (E.isometry (f.formulaDomain j)).continuous.comp (continuous_apply j)

private theorem realize_codesWithParameters
    (E : Embedding (expandQuotient F δ h) (expandQuotient F δN hN)) (he : IsCodeLift e E)
    (a : N.Assignment Ω) (f : RealObjectFormula (Ω := Ω) F δ h) (c : ∀ j, ValueCode Γ M (f.formulaDomain j)) :
    f.formula.realize (expandQuotient F δN hN) (realizeCodes F δN hN (codesWithParameters F δ h e a f c)) =
      valueWithParameterAssignment F δ h E a f (realizeCodes F δ h c) := by
  apply congrArg (f.formula.realize (expandQuotient F δN hN))
  funext j
  unfold realizeCodes codesWithParameters
  cases f.source j with
  | «variable» v =>
    exact Context.Variable.rec (L := prefixSignature F) (Γ := some ∘ Ω)
      (motive := fun s v => ∀ p : ValueCode Γ N s,
        realizeValueCode F δN hN (selectSourceCode F δ h a (.variable v) p) =
          v.lookup (realAssignment F δN hN a)) (fun _ _ => rfl) v (mapValueCode e (c j))
  | parameter p => exact he.realizeValueCode_map (c j)

private def translateParameterizedFormula (stage : ℕ) (f : RealObjectFormula (Ω := Ω) F δ h)
    (σ : CodeSubstitution F stage f.formulaDomain Δ) (b : M.Assignment Δ) :
    ParameterizedFormula L M.Carrier Ω where
  formulaArity := m + (Context.sorts Ω).length
  formulaDomain := Context.prepend (Context.sorts Ω) Δ
  source := objectSources b Ω (fun j => .ofIndex j)
  formula := translateFormula F stage (objectOrParameterSubstitution F δ h stage f σ) f.formula

private theorem value_translateParameterizedFormula (stage : ℕ) (a : N.Assignment Ω)
    (f : RealObjectFormula (Ω := Ω) F δ h) (σ : CodeSubstitution F stage f.formulaDomain Δ)
    (b : M.Assignment Δ) :
    (translateParameterizedFormula F δ h stage f σ b).value N (fun s p => e s p) a =
      (translateFormula F stage (objectOrParameterSubstitution F δ h stage f σ) f.formula).realize N
        (Context.prependSortsAssignment N Ω a Δ (e.toEmbedding.mapAssignment b)) := by
  unfold ParameterizedFormula.value ParameterizedFormula.assignment
  simp only [translateParameterizedFormula, realize_objectSources, Context.Variable.lookup]

private theorem tendsto_value_translateParameterizedFormula (hδN : IsPseudometric N δN)
    (E : Embedding (expandQuotient F δ h) (expandQuotient F δN hN)) (he : IsCodeLift e E)
    (a : N.Assignment Ω) (f : RealObjectFormula (Ω := Ω) F δ h) (c : ∀ j, ValueCode Γ M (f.formulaDomain j))
    {m : ℕ → ℕ} {Δ : (k : ℕ) → Context L (m k)}
    (σ : (k : ℕ) → CodeSubstitution F k f.formulaDomain (Δ k)) (b : ∀ k, M.Assignment (Δ k))
    (hb : ∀ k, Matches F k (σ k) (b k) c) :
    Tendsto (fun k => (translateParameterizedFormula F δ h k f (σ k) (b k)).value N (fun s p => e s p) a) atTop
      (𝓝 (valueWithParameterAssignment F δ h E a f (realizeCodes F δ h c))) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [eventually_dist_translateFormula_lt F δN hN hδN f.formula hε] with k hk
  rw [value_translateParameterizedFormula, ← realize_codesWithParameters F δ h e E he a f c]
  exact hk (objectOrParameterSubstitution F δ h k f (σ k))
    (Context.prependSortsAssignment N Ω a (Δ k) (e.toEmbedding.mapAssignment (b k)))
    (codesWithParameters F δ h e a f c) (matches_objectOrParameterSubstitution F δ h e k a f (σ k) (b k) c (hb k))

private def actualParameterAssignment (f : RealObjectFormula (Ω := Ω) F δ h) :
    (expandQuotient F δ h).Assignment f.formulaDomain :=
  fun j => match f.source j with
    | .variable _ => Classical.choice ((expandQuotient F δ h).carrierNonempty (f.formulaDomain j))
    | .parameter p => p

private theorem valueWithParameterAssignment_actual
    (E : Embedding (expandQuotient F δ h) (expandQuotient F δN hN)) (a : N.Assignment Ω)
    (f : RealObjectFormula (Ω := Ω) F δ h) :
    valueWithParameterAssignment F δ h E a f (actualParameterAssignment F δ h f) =
      f.value (expandQuotient F δN hN) (fun s p => E s p) (realAssignment F δN hN a) := by
  apply congrArg (f.formula.realize (expandQuotient F δN hN))
  funext j
  dsimp only [ParameterizedFormula.assignment, actualParameterAssignment]
  cases f.source j <;> rfl

variable {P : Prestructure.{u, v, w, z} L} {δP : DistancePredicate Γ P} {hP : Approximates F δP}

/-- Expanded real tuple profiles over a countable quotient depend only on the original profiles. -/
theorem realizedCompleteTypeProfile_expandQuotient_eq_of_isCodeLift
    (hδN : IsPseudometric N δN) (hδP : IsPseudometric P δP)
    (g : ElementaryEmbedding M P)
    (E : Embedding (expandQuotient F δ h) (expandQuotient F δN hN))
    (G : Embedding (expandQuotient F δ h) (expandQuotient F δP hP))
    (he : IsCodeLift e E) (hg : IsCodeLift g G) (a : N.Assignment Ω) (b : P.Assignment Ω)
    (hsame : realizedCompleteTypeProfile N (fun s (p : M.Carrier s) => e s p) a =
      realizedCompleteTypeProfile P (fun s (p : M.Carrier s) => g s p) b) :
    realizedCompleteTypeProfile (expandQuotient F δN hN)
        (fun s (p : (expandQuotient F δ h).Carrier s) => E s p) (realAssignment F δN hN a) =
      realizedCompleteTypeProfile (expandQuotient F δP hP)
        (fun s (p : (expandQuotient F δ h).Carrier s) => G s p) (realAssignment F δP hP b) := by
  funext f
  have hvalues := (denseRange_realizeCodes (Ξ := f.formulaDomain) F δ h).equalizer
    (continuous_valueWithParameterAssignment F δ h E a f)
    (continuous_valueWithParameterAssignment F δ h G b f) (by
      funext cs
      choose m Δ σ c hc using fun k => exists_matching_codes (M := M) F k f.formulaDomain cs
      exact tendsto_nhds_unique
        (tendsto_value_translateParameterizedFormula F δ h e hδN E he a f cs σ c hc)
        ((tendsto_value_translateParameterizedFormula F δ h g hδP G hg b f cs σ c hc).congr
          (fun k => (congrFun hsame (translateParameterizedFormula F δ h k f (σ k) (c k))).symm)))
  exact (valueWithParameterAssignment_actual F δ h E a f).symm.trans
    ((congrFun hvalues (actualParameterAssignment F δ h f)).trans
      (valueWithParameterAssignment_actual F δ h G b f))

/-- The canonical lifts give the same expanded profile for all realizations of a real profile. -/
theorem realizedCompleteTypeProfile_expandQuotient_eq (hδ : IsPseudometric M δ) (g : ElementaryEmbedding M P)
    (a : N.Assignment Ω) (b : P.Assignment Ω)
    (hsame : realizedCompleteTypeProfile N (fun s (p : M.Carrier s) => e s p) a =
      realizedCompleteTypeProfile P (fun s (p : M.Carrier s) => g s p) b) :
    realizedCompleteTypeProfile (expandQuotient F (extendDistance F h e) (Approximates.extend F h e))
        (fun s (p : (expandQuotient F δ h).Carrier s) => embedQuotient F δ h hδ e s p)
        (realAssignment F (extendDistance F h e) (Approximates.extend F h e) a) =
      realizedCompleteTypeProfile (expandQuotient F (extendDistance F h g) (Approximates.extend F h g))
        (fun s (p : (expandQuotient F δ h).Carrier s) => embedQuotient F δ h hδ g s p)
        (realAssignment F (extendDistance F h g) (Approximates.extend F h g) b) :=
  realizedCompleteTypeProfile_expandQuotient_eq_of_isCodeLift F δ h e (hδ.extend F h e) (hδ.extend F h g) g
    _ _ (embedQuotient_isCodeLift hδ e) (embedQuotient_isCodeLift hδ g) a b hsame

end

end ContinuousLogic.CountableDefinableMetricQuotient
