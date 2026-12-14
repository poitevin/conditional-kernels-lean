import ConditionalKernelsNondividing.CountableDefinableMetricQuotientFamilyTranslation
import ConditionalKernelsNondividing.DefinableMetricQuotientTranslation

/-! Real tuple profiles over simultaneous countable quotient expansions. -/

namespace ContinuousLogic.CountableDefinableMetricQuotientFamily

open Filter
open CountableDefinableMetricQuotient (Tuple profileCode mapTuple)
open DefinableMetricQuotient (objectSources realize_objectSources reindex_objectSources)
open scoped Topology

noncomputable section

universe u v w a x y z

variable {L : Signature.{u, v, w}} {ι : Type a} (F : Schema L ι)
  {M : Prestructure.{u, v, w, x} L} {N : Prestructure.{u, v, w, y} L}
  (δ : Distances F M) (h : Approximates F δ)
  {δN : Distances F N} {hN : Approximates F δN}

section CodeLift

variable {F δ h}

/-- A lift acts by the given embedding on real elements and carries tuple codes to their images. -/
def IsCodeLift (e : ElementaryEmbedding M N)
    (E : Embedding (expand F δ h) (expand F δN hN)) : Prop :=
  (∀ s (p : M.Carrier s), E (.inl s) p = e s p) ∧
    (∀ i (a : Tuple (F.domain i) M), E (.inr i) (profileCode M (δ i) a) =
      profileCode N (δN i) (mapTuple e.toEmbedding a))

theorem embed_isCodeLift (hδ : IsPseudometric F δ) (e : ElementaryEmbedding M N) :
    IsCodeLift e (embed F δ h hδ e) :=
  ⟨fun _ _ => rfl, embed_profileCode F δ h hδ e⟩

theorem IsCodeLift.comp {P : Prestructure.{u, v, w, z} L}
    {δP : Distances F P} {hP : Approximates F δP}
    {e : ElementaryEmbedding M N} {g : ElementaryEmbedding N P}
    {E : Embedding (expand F δ h) (expand F δN hN)}
    {G : Embedding (expand F δN hN) (expand F δP hP)}
    (hg : IsCodeLift g G) (he : IsCodeLift e E) : IsCodeLift (g.comp e) (G.comp E) := by
  constructor
  · intro s p
    change G (.inl s) (E (.inl s) p) = g s (e s p)
    rw [he.1, hg.1]
  · intro i a
    change G (.inr i) (E (.inr i) (profileCode M (δ i) a)) =
      profileCode P (δP i) (mapTuple g.toEmbedding (mapTuple e.toEmbedding a))
    rw [he.2, hg.2]

private theorem IsCodeLift.realizeValueCode_map
    {e : ElementaryEmbedding M N} {E : Embedding (expand F δ h) (expand F δN hN)}
    (he : IsCodeLift e E) {s : L.SortType ⊕ ι} (p : ValueCode F M s) :
    realizeValueCode F δN hN (mapValueCode F e p) = E s (realizeValueCode F δ h p) := by
  cases s with
  | inl r => exact (he.1 r p).symm
  | inr i => exact (he.2 i p).symm

end CodeLift

variable {d m : ℕ} {Ω : Context L d} {Δ : Context L m}

/-- Regard a real tuple as an assignment to the real sorts of the quotient expansion. -/
def realAssignment (a : M.Assignment Ω) : (expand F δ h).Assignment (Sum.inl ∘ Ω) :=
  fun j => a j

private abbrev RealObjectFormula :=
  ParameterizedFormula (signature F) (expand F δ h).Carrier (Sum.inl ∘ Ω)

private def objectOrParameterCode (stage : ℕ) {s : L.SortType ⊕ ι}
    (source : TupleVariableSource (L := signature F) (Sum.inl ∘ Ω) (expand F δ h).Carrier s)
    (ts : TermCode F stage Δ s) : TermCode F stage (Context.prepend (Context.sorts Ω) Δ) s :=
  match source with
  | .variable v => match v with
    | @Context.Variable.ofIndex _ _ _ j => fun _ =>
      .variable ((Context.Variable.ofIndex (Γ := Ω) j).inSortsPrepend (suffix := Δ))
  | .parameter _ => fun i => (ts i).rename (fun v => v.prependSuffix (Context.sorts Ω))

private def selectSourceCode (a : N.Assignment Ω) {s : L.SortType ⊕ ι}
    (source : TupleVariableSource (L := signature F) (Sum.inl ∘ Ω) (expand F δ h).Carrier s)
    (p : ValueCode F N s) : ValueCode F N s :=
  match source with
  | .variable v => match v with
    | @Context.Variable.ofIndex _ _ _ j => a j
  | .parameter _ => p

private theorem realize_objectOrParameterCode (stage : ℕ) (a : N.Assignment Ω) (b : N.Assignment Δ)
    {s : L.SortType ⊕ ι}
    (source : TupleVariableSource (L := signature F) (Sum.inl ∘ Ω) (expand F δ h).Carrier s)
    (ts : TermCode F stage Δ s) (p : ValueCode F N s)
    (hp : (fun i => (ts i).realize N b) = truncateCode F stage p) :
    (fun i => (objectOrParameterCode F δ h stage source ts i).realize N
      (Context.prependSortsAssignment N Ω a Δ b)) = truncateCode F stage (selectSourceCode F δ h a source p) := by
  cases source with
  | «variable» v =>
    refine Context.Variable.rec (L := signature F) (Γ := Sum.inl ∘ Ω)
      (motive := fun s v => ∀ (ts : TermCode F stage Δ s) (p : ValueCode F N s),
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
    Context.Variable.rec (L := signature F) (Γ := f.formulaDomain)
      (motive := fun s _ => TermCode F stage (Context.prepend (Context.sorts Ω) Δ) s)
      (fun j => objectOrParameterCode F δ h stage (f.source j) (σ (.ofIndex j))) v

variable (e : ElementaryEmbedding M N)

private def codesWithParameters (a : N.Assignment Ω) (f : RealObjectFormula (Ω := Ω) F δ h)
    (c : ∀ j, ValueCode F M (f.formulaDomain j)) : ∀ j, ValueCode F N (f.formulaDomain j) :=
  fun j => selectSourceCode F δ h a (f.source j) (mapValueCode F e (c j))

private theorem matches_objectOrParameterSubstitution (stage : ℕ) (a : N.Assignment Ω)
    (f : RealObjectFormula (Ω := Ω) F δ h) (σ : CodeSubstitution F stage f.formulaDomain Δ)
    (b : M.Assignment Δ) (c : ∀ j, ValueCode F M (f.formulaDomain j)) (hc : Matches F stage σ b c) :
    Matches F stage (objectOrParameterSubstitution F δ h stage f σ)
      (Context.prependSortsAssignment N Ω a Δ (e.toEmbedding.mapAssignment b)) (codesWithParameters F δ h e a f c) := by
  intro j
  exact realize_objectOrParameterCode F δ h stage a (e.toEmbedding.mapAssignment b) (f.source j)
    (σ (.ofIndex j)) (mapValueCode F e (c j)) (matches_mapAssignment F e stage σ b c hc j)

private def valueWithParameterAssignment
    (E : Embedding (expand F δ h) (expand F δN hN)) (a : N.Assignment Ω)
    (f : RealObjectFormula (Ω := Ω) F δ h) (c : (expand F δ h).Assignment f.formulaDomain) : TruthValue :=
  f.formula.realize (expand F δN hN) fun j =>
    match f.source j with
    | .variable v => v.lookup (realAssignment F δN hN a)
    | .parameter _ => E (f.formulaDomain j) (c j)

private theorem continuous_valueWithParameterAssignment
    (E : Embedding (expand F δ h) (expand F δN hN)) (a : N.Assignment Ω)
    (f : RealObjectFormula (Ω := Ω) F δ h) : Continuous (valueWithParameterAssignment F δ h E a f) := by
  unfold valueWithParameterAssignment
  apply (f.formula.realize_uniformContinuous (expand F δN hN)).continuous.comp
  apply continuous_pi
  intro j
  cases f.source j with
  | «variable» v => exact continuous_const
  | parameter p => exact (E.isometry (f.formulaDomain j)).continuous.comp (continuous_apply j)

private theorem realize_codesWithParameters
    (E : Embedding (expand F δ h) (expand F δN hN)) (he : IsCodeLift e E)
    (a : N.Assignment Ω) (f : RealObjectFormula (Ω := Ω) F δ h) (c : ∀ j, ValueCode F M (f.formulaDomain j)) :
    f.formula.realize (expand F δN hN) (realizeCodes F δN hN (codesWithParameters F δ h e a f c)) =
      valueWithParameterAssignment F δ h E a f (realizeCodes F δ h c) := by
  apply congrArg (f.formula.realize (expand F δN hN))
  funext j
  unfold realizeCodes codesWithParameters
  cases f.source j with
  | «variable» v =>
    exact Context.Variable.rec (L := signature F) (Γ := Sum.inl ∘ Ω)
      (motive := fun s v => ∀ p : ValueCode F N s,
        realizeValueCode F δN hN (selectSourceCode F δ h a (.variable v) p) =
          v.lookup (realAssignment F δN hN a)) (fun _ _ => rfl) v (mapValueCode F e (c j))
  | parameter p => exact he.realizeValueCode_map (c j)

private def translateParameterizedFormula {Names : L.SortType → Type z}
    (stage : ℕ) (f : RealObjectFormula (Ω := Ω) F δ h)
    (σ : CodeSubstitution F stage f.formulaDomain Δ) (b : ∀ j, Names (Δ j)) :
    ParameterizedFormula L Names Ω where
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

private theorem tendsto_value_translateParameterizedFormula (hδN : IsPseudometric F δN)
    (E : Embedding (expand F δ h) (expand F δN hN)) (he : IsCodeLift e E)
    (a : N.Assignment Ω) (f : RealObjectFormula (Ω := Ω) F δ h) (c : ∀ j, ValueCode F M (f.formulaDomain j))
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
    (expand F δ h).Assignment f.formulaDomain :=
  fun j => match f.source j with
    | .variable _ => Classical.choice ((expand F δ h).carrierNonempty (f.formulaDomain j))
    | .parameter p => p

private theorem valueWithParameterAssignment_actual
    (E : Embedding (expand F δ h) (expand F δN hN)) (a : N.Assignment Ω)
    (f : RealObjectFormula (Ω := Ω) F δ h) :
    valueWithParameterAssignment F δ h E a f (actualParameterAssignment F δ h f) =
      f.value (expand F δN hN) (fun s p => E s p) (realAssignment F δN hN a) := by
  apply congrArg (f.formula.realize (expand F δN hN))
  funext j
  dsimp only [ParameterizedFormula.assignment, actualParameterAssignment]
  cases f.source j <;> rfl

private def variableCode (a : M.Assignment Ω) :
    {s : (signature F).SortType} → Context.Variable (L := signature F) (Sum.inl ∘ Ω) s → ValueCode F M s
  | _, .ofIndex j => a j

private theorem variableCode_mem {A : ∀ r, Set (M.Carrier r)} (a : M.Assignment Ω)
    (ha : ∀ j, a j ∈ A (Ω j)) {s : (signature F).SortType}
    (v : Context.Variable (L := signature F) (Sum.inl ∘ Ω) s) : CodeIn F A (variableCode F a v) := by
  cases v with
  | ofIndex j => exact fun _ => ha j

/-- Expanded formulas can be approximated using only the real coordinates supporting their parameters. -/
theorem exists_realFormula_approximation_over (hδ : IsPseudometric F δ)
    (f : RealObjectFormula (Ω := Ω) F δ h)
    {A : ∀ r, Set (M.Carrier r)} (dummy : M.Assignment Ω) (hdummy : ∀ j, dummy j ∈ A (Ω j))
    (hparam : ∀ j p, f.source j = .parameter p → ∀ η > (0 : ℝ),
      ∃ c : ValueCode F M (f.formulaDomain j), CodeIn F A c ∧ dist (realizeValueCode F δ h c) p < η)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : ParameterizedFormula L (fun r => A r) Ω, ∀ a : M.Assignment Ω,
      dist (ψ.value M (fun _ p => p.val) a)
        (f.value (expand F δ h) (fun _ p => p) (realAssignment F δ h a)) < ε := by
  let e := ElementaryEmbedding.id M
  let E := Embedding.id (expand F δ h)
  have he : IsCodeLift e E := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨η, hη, hcont⟩ := Metric.uniformContinuous_iff.mp
    (f.formula.realize_uniformContinuous (expand F δ h)) (ε / 2) (half_pos hε)
  have hcodes (j : Fin f.formulaArity) :
      ∃ c : ValueCode F M (f.formulaDomain j), CodeIn F A c ∧
        ∀ p, f.source j = .parameter p → dist (realizeValueCode F δ h c) p < η := by
    cases hj : f.source j with
    | «variable» v => exact ⟨variableCode F dummy v, variableCode_mem F dummy hdummy v, fun _ h => by cases h⟩
    | parameter p =>
      obtain ⟨c, hc, hp⟩ := hparam j p hj η hη
      exact ⟨c, hc, fun p' h => (TupleVariableSource.parameter.inj h) ▸ hp⟩
  choose c hc hclose using hcodes
  obtain ⟨k, hk⟩ := (eventually_dist_translateFormula_lt F δ h hδ f.formula (half_pos hε)).exists
  obtain ⟨m, Δ, σ, b, hb, hbA⟩ := exists_matching_codes_in F k A f.formulaDomain c hc
  let ψ : ParameterizedFormula L M.Carrier Ω := translateParameterizedFormula F δ h k f σ b
  let ψA : ParameterizedFormula L (fun s => A s) Ω :=
    translateParameterizedFormula F δ h k f σ (fun j => ⟨b j, hbA j⟩)
  have hψA : ψA.reindexParameters (fun _ p => p.val) = ψ := by
    have hs := funext (reindex_objectSources (M := M) (Δ := Δ) (Names := fun s => A s)
      (fun j => ⟨b j, hbA j⟩) (fun s (p : A s) => p.val) Ω (fun j => .ofIndex j))
    unfold ψA ψ ParameterizedFormula.reindexParameters translateParameterizedFormula
    rw [hs]
  refine ⟨ψA, fun a => ?_⟩
  rw [← ParameterizedFormula.value_reindexParameters ψA (fun _ p => p.val) M (fun _ p => p) a, hψA]
  let z := valueWithParameterAssignment F δ h E a f (realizeCodes F δ h c)
  have hψ : dist (ψ.value M (fun _ p => p) a) z < ε / 2 := by
    change dist (ψ.value M (fun s p => e s p) a) (valueWithParameterAssignment F δ h E a f _) < _
    rw [value_translateParameterizedFormula F δ h e, ← realize_codesWithParameters F δ h e E he]
    exact hk (objectOrParameterSubstitution F δ h k f σ)
      (Context.prependSortsAssignment M Ω a Δ (e.toEmbedding.mapAssignment b))
      (codesWithParameters F δ h e a f c) (matches_objectOrParameterSubstitution F δ h e k a f σ b c hb)
  have hz : dist z (f.value (expand F δ h) (fun _ p => p) (realAssignment F δ h a)) < ε / 2 := by
    change dist (valueWithParameterAssignment F δ h E a f _) (f.value _ (fun s p => E s p) _) < _
    rw [← valueWithParameterAssignment_actual]
    apply hcont
    apply (dist_pi_lt_iff hη).mpr
    intro j
    cases hj : f.source j with
    | «variable» v => simpa only [hj, dist_self] using hη
    | parameter p =>
      change dist (realizeValueCode F δ h (c j)) (actualParameterAssignment F δ h f j) < η
      simpa only [actualParameterAssignment, hj] using hclose j p hj
  exact (dist_triangle _ z _).trans_lt (by linarith)

/-- On real tuples in the base model, each expanded formula with parameters is uniformly
approximated by a real formula with real parameters. -/
theorem exists_realFormula_approximation (hδ : IsPseudometric F δ)
    (f : RealObjectFormula (Ω := Ω) F δ h) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : ParameterizedFormula L M.Carrier Ω, ∀ a : M.Assignment Ω,
      dist (ψ.value M (fun _ p => p) a)
        (f.value (expand F δ h) (fun _ p => p) (realAssignment F δ h a)) < ε := by
  let dummy : M.Assignment Ω := fun j => Classical.choice (M.carrierNonempty (Ω j))
  have hparam (j : Fin f.formulaArity) (p : (expand F δ h).Carrier (f.formulaDomain j))
      (η : ℝ) (hη : 0 < η) :
      ∃ c : ValueCode F M (f.formulaDomain j), CodeIn F (fun _ => Set.univ) c ∧
        dist (realizeValueCode F δ h c) p < η := by
    obtain ⟨c, hc⟩ := Metric.denseRange_iff.mp (denseRange_realizeValueCode F δ h (f.formulaDomain j)) p η hη
    exact ⟨c, fun _ => Set.mem_univ _, by rwa [dist_comm]⟩
  obtain ⟨ψ, hψ⟩ := exists_realFormula_approximation_over F δ h hδ f dummy (fun _ => Set.mem_univ _)
    (fun j p _ => hparam j p) hε
  exact ⟨ψ.reindexParameters (fun _ p => p.val), fun a => by
    rw [ParameterizedFormula.value_reindexParameters]
    exact hψ a⟩

variable {P : Prestructure.{u, v, w, z} L} {δP : Distances F P} {hP : Approximates F δP}

/-- Real tuple profiles over the simultaneous quotient expansion depend only on the original profiles. -/
theorem realizedCompleteTypeProfile_expand_eq_of_isCodeLift
    (hδN : IsPseudometric F δN) (hδP : IsPseudometric F δP)
    (g : ElementaryEmbedding M P)
    (E : Embedding (expand F δ h) (expand F δN hN))
    (G : Embedding (expand F δ h) (expand F δP hP))
    (he : IsCodeLift e E) (hg : IsCodeLift g G) (a : N.Assignment Ω) (b : P.Assignment Ω)
    (hsame : realizedCompleteTypeProfile N (fun s (p : M.Carrier s) => e s p) a =
      realizedCompleteTypeProfile P (fun s (p : M.Carrier s) => g s p) b) :
    realizedCompleteTypeProfile (expand F δN hN)
        (fun s (p : (expand F δ h).Carrier s) => E s p) (realAssignment F δN hN a) =
      realizedCompleteTypeProfile (expand F δP hP)
        (fun s (p : (expand F δ h).Carrier s) => G s p) (realAssignment F δP hP b) := by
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
theorem realizedCompleteTypeProfile_expand_eq (hδ : IsPseudometric F δ) (g : ElementaryEmbedding M P)
    (a : N.Assignment Ω) (b : P.Assignment Ω)
    (hsame : realizedCompleteTypeProfile N (fun s (p : M.Carrier s) => e s p) a =
      realizedCompleteTypeProfile P (fun s (p : M.Carrier s) => g s p) b) :
    realizedCompleteTypeProfile (expand F (extendDistances F δ h e) (h.extend e))
        (fun s (p : (expand F δ h).Carrier s) => embed F δ h hδ e s p)
        (realAssignment F (extendDistances F δ h e) (h.extend e) a) =
      realizedCompleteTypeProfile (expand F (extendDistances F δ h g) (h.extend g))
        (fun s (p : (expand F δ h).Carrier s) => embed F δ h hδ g s p)
        (realAssignment F (extendDistances F δ h g) (h.extend g) b) :=
  realizedCompleteTypeProfile_expand_eq_of_isCodeLift F δ h e (hδ.extend h e) (hδ.extend h g) g
    _ _ (embed_isCodeLift hδ e) (embed_isCodeLift hδ g) a b hsame

end

end ContinuousLogic.CountableDefinableMetricQuotientFamily
