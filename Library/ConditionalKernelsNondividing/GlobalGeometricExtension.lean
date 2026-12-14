import ConditionalKernelsNondividing.GeometricExtension

/-! Gluing geometric extensions to a complete type over the ambient model. -/

namespace ContinuousLogic

open Set

universe u v w x z

variable {L : Signature.{u, v, w}} {Names : L.SortType → Type z}
  {M : Prestructure.{u, v, w, x} L} {n : ℕ} {Γ : Context L n}

/-- Names for a parameter family enlarged by a finite set of tagged points. -/
abbrev SupplementNames (M : Prestructure L) (Names : L.SortType → Type z)
    (F : Finset (Σ r, M.Carrier r)) (r : L.SortType) :=
  Names r ⊕ {a : M.Carrier r // Sigma.mk r a ∈ F}

/-- Interpret the original names and the additional points in the same model. -/
def supplementParameter (base : ∀ r, Names r → M.Carrier r)
    (F : Finset (Σ r, M.Carrier r)) (r : L.SortType) :
    SupplementNames M Names F r → M.Carrier r
  | .inl a => base r a
  | .inr a => a.1

/-- Inclusion of the names for one finite supplement in another. -/
def supplementInclusion {F G : Finset (Σ r, M.Carrier r)} (h : F ⊆ G) (r : L.SortType) :
    SupplementNames M Names F r → SupplementNames M Names G r
  | .inl a => .inl a
  | .inr a => .inr ⟨a.1, h a.2⟩

@[simp]
theorem supplementParameter_inclusion (base : ∀ r, Names r → M.Carrier r)
    {F G : Finset (Σ r, M.Carrier r)} (h : F ⊆ G) (r : L.SortType)
    (a : SupplementNames M Names F r) :
    supplementParameter base G r (supplementInclusion h r a) = supplementParameter base F r a := by
  cases a <;> rfl

/-- A finite supplement stays below any infinite cardinal controlling
the original parameter family. -/
theorem supplementNames_small {Base : L.SortType → Type (max u x)}
    {κ : Cardinal.{max u x}} (hinfinite : Cardinal.aleph0 ≤ κ)
    (hbase : Cardinal.mk (Σ r, Base r) < κ) (F : Finset (Σ r, M.Carrier r)) :
    Cardinal.mk (Σ r, SupplementNames M Base F r) < κ := by
  let Points (r : L.SortType) := {a : M.Carrier r // Sigma.mk r a ∈ F}
  let e : (Σ r, Points r) ≃ ↥F :=
    { toFun := fun ⟨r, a, ha⟩ => ⟨⟨r, a⟩, ha⟩
      invFun := fun ⟨⟨r, a⟩, ha⟩ => ⟨r, a, ha⟩
      left_inv := by
        rintro ⟨r, a, ha⟩
        rfl
      right_inv := by
        rintro ⟨⟨r, a⟩, ha⟩
        rfl }
  have hpoints := (Cardinal.mk_congr e).trans_lt ((Cardinal.lt_aleph0_of_finite ↥F).trans_le hinfinite)
  rw [Cardinal.mk_congr (Equiv.sigmaSumDistrib Base Points), Cardinal.mk_sum, Cardinal.lift_id,
    Cardinal.lift_id]
  exact Cardinal.add_lt_of_lt hinfinite hbase hpoints

namespace CompleteTypeSpace

/-- Two reindexings of parameter names compose to a single reindexing. -/
theorem reindexParameters_reindexParameters
    {First : L.SortType → Type*} {Second : L.SortType → Type*} {Third : L.SortType → Type*}
    (φ : ParameterizedFormula L First Γ)
    (f : ∀ r, First r → Second r) (g : ∀ r, Second r → Third r) :
    (φ.reindexParameters f).reindexParameters g =
      φ.reindexParameters (fun r x => g r (f r x)) := by
  cases φ with
  | mk k Δ source formula =>
    have hs (i : Fin k) : ((source i).reindexParameters f).reindexParameters g =
        (source i).reindexParameters (fun r x => g r (f r x)) := by
      cases source i <;> rfl
    simp only [ParameterizedFormula.reindexParameters, funext hs]

/-- Restrict a global type to the base family and a finite supplement. -/
def supplementRestriction (base : ∀ r, Names r → M.Carrier r)
    (F : Finset (Σ r, M.Carrier r)) :
    CompleteTypeSpace M (fun _ a => a) Γ → CompleteTypeSpace M (supplementParameter base F) Γ :=
  parameterRestriction (supplementParameter base F) M (fun _ a => a)

private theorem exists_formula_reindexSupplement (base : ∀ r, Names r → M.Carrier r)
    (φ : ParameterizedFormula L M.Carrier Γ) (S : Set (Σ r, M.Carrier r))
    (hS : ∀ i (a : M.Carrier (φ.formulaDomain i)), φ.source i = .parameter a →
      Sigma.mk (φ.formulaDomain i) a ∈ S) :
    ∃ (F : Finset (Σ r, M.Carrier r)) (ψ : ParameterizedFormula L (SupplementNames M Names F) Γ),
      ψ.reindexParameters (supplementParameter base F) = φ ∧ (↑F : Set _) ⊆ S := by
  classical
  let used (i : Fin φ.formulaArity) : Finset (Σ r, M.Carrier r) :=
    match φ.source i with
    | .variable _ => ∅
    | .parameter a => {⟨φ.formulaDomain i, a⟩}
  let F := Finset.univ.biUnion used
  let source (i : Fin φ.formulaArity) :
      TupleVariableSource Γ (SupplementNames M Names F) (φ.formulaDomain i) :=
    match h : φ.source i with
    | .variable v => .variable v
    | .parameter a => .parameter (.inr ⟨a, Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ _, by simp [used, h]⟩⟩)
  have hs (i : Fin φ.formulaArity) :
      (source i).reindexParameters (supplementParameter base F) = φ.source i := by
    unfold source
    split <;> simp_all only [TupleVariableSource.reindexParameters, supplementParameter]
  refine ⟨F, ⟨φ.formulaArity, φ.formulaDomain, source, φ.formula⟩, ?_, ?_⟩
  · unfold ParameterizedFormula.reindexParameters
    rw [funext hs]
  · intro a ha
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ha
    change a ∈ used i at hi
    cases h : φ.source i with
    | «variable» v => simp [used, h] at hi
    | parameter b =>
      have : a = ⟨φ.formulaDomain i, b⟩ := by simpa [used, h] using hi
      exact this ▸ hS i b h

/-- Global types are determined by their restrictions to a fixed parameter
family together with each finite supplement. -/
theorem eq_of_supplementRestrictions (base : ∀ r, Names r → M.Carrier r)
    {q q' : CompleteTypeSpace M (fun _ a => a) Γ}
    (h : ∀ F, supplementRestriction base F q = supplementRestriction base F q') : q = q' := by
  apply CompleteTypeSpace.ext
  intro φ
  obtain ⟨F, ψ, rfl, _⟩ := exists_formula_reindexSupplement base φ Set.univ (fun _ _ _ => trivial)
  exact congrArg (fun z => z.1 ψ) (h F)

/-- A coherent family of complete types on finite supplements has a unique
global type. Existence uses compactness of the global type space. -/
theorem existsUnique_of_coherent_supplements (base : ∀ r, Names r → M.Carrier r)
    (localType : ∀ F, CompleteTypeSpace M (supplementParameter base F) Γ)
    (hcoherent : ∀ {F G} (h : F ⊆ G),
      CompleteTypeProfile.restrictParameters (supplementInclusion h) (localType G).1 =
        (localType F).1) :
    ∃! q : CompleteTypeSpace M (fun _ a => a) Γ,
      ∀ F, supplementRestriction base F q = localType F := by
  classical
  let fiber (F : Finset (Σ r, M.Carrier r)) : Set (CompleteTypeSpace M (fun _ a => a) Γ) :=
    {q | supplementRestriction base F q = localType F}
  have hclosed (F : Finset (Σ r, M.Carrier r)) : IsClosed (fiber F) :=
    isClosed_eq (continuous_parameterRestriction (supplementParameter base F) M (fun _ a => a))
      continuous_const
  have hnonempty (F : Finset (Σ r, M.Carrier r)) : (fiber F).Nonempty :=
    parameterRestriction_surjective (supplementParameter base F) M (fun _ a => a) (localType F)
  have hanti {F G : Finset (Σ r, M.Carrier r)} (hFG : F ⊆ G) : fiber G ⊆ fiber F := by
    intro q hq
    change supplementRestriction base G q = localType G at hq
    change supplementRestriction base F q = localType F
    apply Subtype.ext
    rw [← hcoherent hFG, ← hq]
    funext φ
    change q.1 (φ.reindexParameters (supplementParameter base F)) =
      q.1 ((φ.reindexParameters (supplementInclusion hFG)).reindexParameters
        (supplementParameter base G))
    rw [reindexParameters_reindexParameters]
    simp only [supplementParameter_inclusion]
  have hdir : Directed (· ⊇ ·) fiber := fun F G =>
    ⟨F ∪ G, hanti Finset.subset_union_left, hanti Finset.subset_union_right⟩
  obtain ⟨q, hq⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    fiber hdir hnonempty (fun F => (hclosed F).isCompact) hclosed
  have hrestriction (F : Finset (Σ r, M.Carrier r)) : supplementRestriction base F q = localType F :=
    mem_iInter.mp hq F
  exact ⟨q, hrestriction, fun q' hq' =>
    eq_of_supplementRestrictions base (fun F => (hq' F).trans (hrestriction F).symm)⟩

end CompleteTypeSpace
end ContinuousLogic

namespace ConditionalKernelsNondividing

open ContinuousLogic GurarijBanachLattice MeasureTheory Nakano.Analysis Nakano.ContinuousLogic Set

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}
  {parameters : LanguageParameters} {interval : WeightedDefect.ExponentInterval}
  {n : ℕ} {Γ : Context (nakanoSignature parameters) n}

variable (hp : parameters.Compatible p)

local notation "Model" => standardNakanoStructure parameters p μ hp
local notation "M₀" => Structure.toPrestructure Model
local notation "Assignments" => Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ
local notation "latticeOf(" param ")" => parameterLatticeCarrier (namedVectors param)

private theorem supplementNames_small {Names : BallRadius → Type v}
    {κ : Cardinal.{v}} (hinfinite : Cardinal.aleph0 ≤ κ)
    (hsmall : Cardinal.mk (Σ r, Names r) < κ)
    (F : Finset (Σ r, (M₀).Carrier r)) :
    Cardinal.mk (Σ r, SupplementNames M₀ Names F r) < κ := by
  let extra (r : BallRadius) := {x : (M₀).Carrier r // Sigma.mk r x ∈ F}
  let equiv : (Σ r, extra r) ≃ (↑F : Type v) :=
    { toFun := fun i => ⟨⟨i.1, i.2.1⟩, i.2.2⟩
      invFun := fun i => ⟨i.1.1, ⟨i.1.2, i.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change Cardinal.mk (Σ r, Names r ⊕ extra r) < κ
  rw [Cardinal.mk_congr (Equiv.sigmaSumDistrib Names extra), Cardinal.mk_sum, Cardinal.mk_congr equiv]
  simpa only [Cardinal.lift_id] using
    Cardinal.add_lt_of_lt hinfinite hsmall
      ((Cardinal.mk_lt_aleph0 (α := (↑F : Type v))).trans_le hinfinite)

/-- The global type has the prescribed geometric restriction on each finite
enlargement of the named base. -/
def HasGeometricSupplementRestrictions {Names : BallRadius → Type v}
    (base : ∀ r : BallRadius, Names r → ClosedBall (p.Space μ) r) (a : p.Space μ)
    (u : Assignments) (q : CompleteTypeSpace M₀ (fun _ x => x) Γ) : Prop :=
  ∀ (F : Finset (Σ r, (M₀).Carrier r)) (w : Assignments),
    IsGeometricExtension hp base (supplementParameter (M := M₀) base F) a u w →
      CompleteTypeSpace.supplementRestriction (M := M₀) base F q =
        CompleteTypeSpace.realizedType M₀ (supplementParameter (M := M₀) base F) w

/-- Agreement over the finite enlargements determines the geometric
restriction over any larger named family admitting a realization. -/
theorem HasGeometricSupplementRestrictions.parameterRestriction_realizedType
    {Names More : BallRadius → Type v}
    {base : ∀ r : BallRadius, Names r → ClosedBall (p.Space μ) r}
    (large : ∀ r : BallRadius, More r → ClosedBall (p.Space μ) r)
    (inc : ∀ r, Names r → More r) (hinc : ∀ r x, base r x = large r (inc r x))
    {a : p.Space μ} {u w : Assignments}
    {q : CompleteTypeSpace M₀ (fun _ x => x) Γ}
    (hq : HasGeometricSupplementRestrictions hp base a u q)
    (hw : IsGeometricExtension hp base large a u w) :
    CompleteTypeSpace.parameterRestriction large M₀ (fun _ x => x) q =
      CompleteTypeSpace.realizedType M₀ large w := by
  classical
  apply CompleteTypeSpace.ext
  intro φ
  let S : Set (Σ r, (M₀).Carrier r) := range (fun i : Σ r, More r => ⟨i.1, large i.1 i.2⟩)
  have hS (i : Fin φ.formulaArity) (a : (M₀).Carrier (φ.formulaDomain i))
      (h : (φ.reindexParameters large).source i = .parameter a) :
      Sigma.mk (φ.formulaDomain i) a ∈ S := by
    change (φ.source i).reindexParameters large = .parameter a at h
    cases hs : φ.source i with
    | «variable» v => simp [hs, TupleVariableSource.reindexParameters] at h
    | parameter b =>
      have he : large (φ.formulaDomain i) b = a := by
        simpa only [hs, TupleVariableSource.reindexParameters, TupleVariableSource.parameter.injEq] using h
      exact ⟨⟨φ.formulaDomain i, b⟩, congrArg (Sigma.mk (φ.formulaDomain i)) he⟩
  obtain ⟨F, ψ, hψ, hF⟩ := CompleteTypeSpace.exists_formula_reindexSupplement
    (M := M₀) base (φ.reindexParameters large) S hS
  have hpre (r : BallRadius) (x : {b : (M₀).Carrier r // Sigma.mk r b ∈ F}) :
      ∃ y : More r, large r y = x.1 := by
    rcases x with ⟨b, hb⟩
    obtain ⟨⟨s, y⟩, hy⟩ := hF hb
    change (⟨s, large s y⟩ : Σ r, (M₀).Carrier r) = ⟨r, b⟩ at hy
    cases hy
    exact ⟨y, rfl⟩
  let middle := supplementParameter (M := M₀) base F
  let lift (r : BallRadius) : SupplementNames M₀ Names F r → More r :=
    Sum.elim (inc r) (fun x => Classical.choose (hpre r x))
  have hlift (r : BallRadius) (x : SupplementNames M₀ Names F r) : middle r x = large r (lift r x) := by
    cases x with
    | inl x => exact hinc r x
    | inr x => exact (Classical.choose_spec (hpre r x)).symm
  have hmiddle : IsGeometricExtension hp base middle a u w :=
    isGeometricExtension_of_larger_family hp middle large lift (fun _ => Sum.inl) hlift hw
  have heval := congrFun (congrArg Subtype.val (hq F w hmiddle)) ψ
  change q.1 (ψ.reindexParameters middle) = ψ.value M₀ middle w at heval
  change q.1 (φ.reindexParameters large) = φ.value M₀ large w
  calc
    q.1 (φ.reindexParameters large) = q.1 (ψ.reindexParameters middle) := congrArg q.1 hψ.symm
    _ = ψ.value M₀ middle w := heval
    _ = (ψ.reindexParameters middle).value M₀ (fun _ x => x) w :=
      (ψ.value_reindexParameters middle M₀ (fun _ x => x) w).symm
    _ = (φ.reindexParameters large).value M₀ (fun _ x => x) w :=
      congrArg (fun θ => θ.value M₀ (fun _ x => x) w) hψ
    _ = φ.value M₀ large w := φ.value_reindexParameters large M₀ (fun _ x => x) w

/-- Realized geometric extensions over finite supplements determine one
complete type over the entire concrete model. -/
theorem existsUnique_globalType_of_geometricExtensions {Names : BallRadius → Type v}
    (base : ∀ r : BallRadius, Names r → ClosedBall (p.Space μ) r)
    {κ : Cardinal.{v}} (hhom : IsStronglyHomogeneous Model κ) (hinfinite : Cardinal.aleph0 ≤ κ)
    (hsmall : Cardinal.mk (Σ r, Names r) < κ)
    (hM : Theory.Models (Axioms2.theory parameters interval) M₀)
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (a : p.Space μ) (ha : 0 ≤ a) (haS : a ∈ latticeOf(base))
    (u : Assignments) (hua : ∀ i, (assignmentParameterBandPart latticeOf(base) u i).1 ∈ principalBand a)
    (hex : ∀ F : Finset (Σ r, (M₀).Carrier r), ∃ w : Assignments,
      IsGeometricExtension hp base (supplementParameter (M := M₀) base F) a u w) :
    ∃! q, HasGeometricSupplementRestrictions hp base a u q := by
  choose w hw using hex
  let localType (F : Finset (Σ r, (M₀).Carrier r)) :=
    CompleteTypeSpace.realizedType M₀ (supplementParameter (M := M₀) base F) (w F)
  have hcoherent {F G : Finset (Σ r, (M₀).Carrier r)} (hFG : F ⊆ G) :
      CompleteTypeProfile.restrictParameters (supplementInclusion hFG) (localType G).1 =
        (localType F).1 := by
    let mid := supplementParameter (M := M₀) base F
    let large := supplementParameter (M := M₀) base G
    let inc := supplementInclusion (M := M₀) (Names := Names) hFG
    let baseInc (r : BallRadius) (i : Names r) : SupplementNames M₀ Names F r := Sum.inl i
    have hres : IsGeometricExtension hp base mid a u (w G) :=
      isGeometricExtension_of_larger_family hp mid large inc baseInc
        (fun r x => (supplementParameter_inclusion base hFG r x).symm) (hw G)
    have heq := completeProfile_eq_of_isGeometricExtension hp base mid baseInc (fun _ _ => rfl)
      hhom hinfinite hsmall (supplementNames_small hp hinfinite hsmall F)
      hM hqe a a ha ha haS haS (u := u) (w₁ := w G) (w₂ := w F) hua hua hres (hw F)
    change CompleteTypeProfile.restrictParameters inc (realizedCompleteTypeProfile M₀ large (w G)) = _
    rw [CompleteTypeProfile.restrictParameters_realizedCompleteTypeProfile]
    have hparam : (fun r x => large r (inc r x)) = mid :=
      funext fun r => funext (supplementParameter_inclusion base hFG r)
    rw [hparam]
    exact heq
  obtain ⟨q, hq, huniq⟩ := CompleteTypeSpace.existsUnique_of_coherent_supplements
    (M := M₀) (Γ := Γ) base localType (fun {_ _} h => hcoherent h)
  refine ⟨q, ?_, ?_⟩
  · intro F y hy
    rw [hq F]
    apply Subtype.ext
    let mid := supplementParameter (M := M₀) base F
    let baseInc (r : BallRadius) (i : Names r) : SupplementNames M₀ Names F r := Sum.inl i
    change realizedCompleteTypeProfile M₀ mid (w F) = realizedCompleteTypeProfile M₀ mid y
    exact completeProfile_eq_of_isGeometricExtension hp base mid baseInc (fun _ _ => rfl)
      hhom hinfinite hsmall (supplementNames_small hp hinfinite hsmall F)
      hM hqe a a ha ha haS haS (u := u) (w₁ := w F) (w₂ := y) hua hua (hw F) hy
  · intro q' hq'
    exact huniq q' (fun F => hq' F (w F) (hw F))

/-- The global geometric type is invariant on formula values under every
automorphism fixing the base names. -/
theorem globalType_of_geometricExtensions_invariant {Names : BallRadius → Type v}
    (base : ∀ r : BallRadius, Names r → ClosedBall (p.Space μ) r)
    {κ : Cardinal.{v}} (hhom : IsStronglyHomogeneous Model κ) (hinfinite : Cardinal.aleph0 ≤ κ)
    (hsmall : Cardinal.mk (Σ r, Names r) < κ)
    (hM : Theory.Models (Axioms2.theory parameters interval) M₀)
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (a : p.Space μ) (ha : 0 ≤ a) (haS : a ∈ latticeOf(base))
    (u : Assignments) (hua : ∀ i, (assignmentParameterBandPart latticeOf(base) u i).1 ∈ principalBand a)
    (hex : ∀ F : Finset (Σ r, (M₀).Carrier r), ∃ w : Assignments,
      IsGeometricExtension hp base (supplementParameter (M := M₀) base F) a u w)
    (q : CompleteTypeSpace M₀ (fun _ x => x) Γ)
    (hq : HasGeometricSupplementRestrictions hp base a u q)
    (σ : Isomorphism M₀ M₀) (hfix : ∀ r x, σ r (base r x) = base r x)
    (φ : ParameterizedFormula (nakanoSignature parameters) (M₀).Carrier Γ) :
    q.1 (φ.reindexParameters (fun r x => σ r x)) = q.1 φ := by
  classical
  obtain ⟨F, ψ, hψ, _⟩ := CompleteTypeSpace.exists_formula_reindexSupplement
    (M := M₀) (Γ := Γ) base φ Set.univ (fun _ _ _ => trivial)
  rw [← hψ]
  let tagImage (i : Σ r, (M₀).Carrier r) : Σ r, (M₀).Carrier r := ⟨i.1, σ i.1 i.2⟩
  let G := F.image tagImage
  let middle (r : BallRadius) (x : SupplementNames M₀ Names F r) := σ r (supplementParameter base F r x)
  let large := supplementParameter (M := M₀) base G
  let inc (r : BallRadius) : SupplementNames M₀ Names F r → SupplementNames M₀ Names G r
    | .inl x => .inl x
    | .inr x => .inr ⟨σ r x.1, Finset.mem_image.mpr ⟨⟨r, x.1⟩, x.2, rfl⟩⟩
  let baseInc (r : BallRadius) (x : Names r) : SupplementNames M₀ Names F r := Sum.inl x
  have hinc (r : BallRadius) (x : SupplementNames M₀ Names F r) : middle r x = large r (inc r x) := by
    cases x with
    | inl x => exact hfix r x
    | inr x => rfl
  have hbase : (fun r x => middle r (baseInc r x)) = base :=
    funext fun r => funext (hfix r)
  obtain ⟨wF, hwF⟩ := hex F
  obtain ⟨wG, hwG⟩ := hex G
  have hF : IsGeometricExtension hp base middle a u (σ.toEmbedding.mapAssignment wF) :=
    isGeometricExtension_mapAssignment_of_fixes hp σ base (supplementParameter (M := M₀) base F)
      baseInc (fun _ _ => rfl) hfix hhom hinfinite hsmall hM hqe a ha haS hwF
  have hwG' : IsGeometricExtension hp (fun r x => middle r (baseInc r x)) large a u wG := by
    rw [hbase]
    exact hwG
  have hG : IsGeometricExtension hp (fun r x => middle r (baseInc r x)) middle a u wG :=
    isGeometricExtension_of_larger_family hp middle large inc baseInc hinc hwG'
  rw [hbase] at hG
  have heq := completeProfile_eq_of_isGeometricExtension hp base middle baseInc
    (fun r x => (hfix r x).symm) hhom hinfinite hsmall (supplementNames_small hp hinfinite hsmall F)
    hM hqe a a ha ha haS haS (u := u) (w₁ := wG) (w₂ := σ.toEmbedding.mapAssignment wF)
    hua hua hG hF
  have hparam : (fun r x => large r (inc r x)) = middle := funext fun r => funext fun x => (hinc r x).symm
  have hleft := congrFun (congrArg Subtype.val (hq G wG hwG)) (ψ.reindexParameters inc)
  change q.1 ((ψ.reindexParameters inc).reindexParameters large) =
    (ψ.reindexParameters inc).value M₀ large wG at hleft
  rw [CompleteTypeSpace.reindexParameters_reindexParameters, ParameterizedFormula.value_reindexParameters,
    hparam] at hleft
  have hright := congrFun (congrArg Subtype.val (hq F wF hwF)) ψ
  change q.1 (ψ.reindexParameters (supplementParameter base F)) =
    ψ.value M₀ (supplementParameter base F) wF at hright
  rw [CompleteTypeSpace.reindexParameters_reindexParameters]
  exact hleft.trans ((congrFun heq ψ).trans
    ((ParameterizedFormula.value_isomorphism σ (supplementParameter base F) middle
      (fun _ _ => rfl) ψ wF).symm.trans hright.symm))

end ConditionalKernelsNondividing
