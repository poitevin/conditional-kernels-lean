import ConditionalKernelsNondividing.CountableDefinableMetricQuotientFamilyTypes
import ConditionalKernelsNondividing.SignatureMorphism

/-! Real restriction and the logic topology of types over countable quotient expansions. -/

namespace ContinuousLogic.CountableDefinableMetricQuotientFamily

open CompleteTypeSpace

noncomputable section

universe u v w a x y z

variable {L : Signature.{u, v, w}} {ι : Type a} {n : ℕ} {Ω : Context L n}
  {M : Prestructure.{u, v, w, x} L} {N : Prestructure.{u, v, w, y} L}
  (F : Schema L ι) (δ : Distances F M) (h : Approximates F δ) (hδ : IsPseudometric F δ)

/-- The original language embeds as the real sorts and original symbols of the expansion. -/
def realLanguage : SignatureMorphism L (signature F) where
  sort := Sum.inl
  func f := .real f
  pred r := .real r
  metricBound_eq _ := rfl
  functionModulus_eq _ := rfl
  predicateModulus_eq _ := rfl

/-- Read a formula with real model parameters in the expansion. -/
def liftRealParameterizedFormula (f : ParameterizedFormula L M.Carrier Ω) :
    ParameterizedFormula (signature F) (expand F δ h).Carrier (Sum.inl ∘ Ω) :=
  (realLanguage F).liftParameterizedFormula (fun _ p => p) f

@[simp]
theorem value_liftRealParameterizedFormula (f : ParameterizedFormula L M.Carrier Ω)
    {δN : Distances F N} {hN : Approximates F δN}
    (parameter : ∀ s, (expand F δ h).Carrier s → (expand F δN hN).Carrier s) (a : N.Assignment Ω) :
    (liftRealParameterizedFormula F δ h f).value (expand F δN hN) parameter (realAssignment F δN hN a) =
      f.value N (fun s p => parameter (.inl s) p) a :=
  (realLanguage F).value_liftParameterizedFormula (expand F δN hN)
    (Names := M.Carrier) (OtherNames := (expand F δ h).Carrier) (fun _ p => p) f parameter a

/-- Restrict a complete type of real variables in the expansion to the original language. -/
def restrictRealType (q : OverModel (expand F δ h) (Sum.inl ∘ Ω)) : OverModel M Ω :=
  (realLanguage F).restrictType (expand F δ h) (fun _ p => p) (fun _ p => p) q

theorem continuous_restrictRealType : Continuous (restrictRealType (Ω := Ω) F δ h) :=
  (realLanguage F).continuous_restrictType (expand F δ h) (fun _ p => p) (fun _ p => p)

@[simp]
theorem restrictRealType_interpretType (q : OverModel M Ω) :
    restrictRealType F δ h (interpretType F δ h hδ q) = q := by
  let e := ultrapowerElementaryEmbedding q
  let a := ultrapowerTuple q
  apply CompleteTypeSpace.ext
  intro f
  calc
    _ = f.value _ (fun s p => embed F δ h hδ e (.inl s) p) a :=
      value_liftRealParameterizedFormula F δ h f (fun s p => embed F δ h hδ e s p) a
    _ = q.1 f := congrFun (realizedCompleteTypeProfile_ultrapowerTuple q) f

private theorem expandedValue_eq_of_approximation
    (q r : OverModel (expand F δ h) (Sum.inl ∘ Ω))
    (φ : ParameterizedFormula (signature F) (expand F δ h).Carrier (Sum.inl ∘ Ω))
    (approx : ∀ ε > (0 : ℝ), ∃ ψ : ParameterizedFormula L M.Carrier Ω,
      (restrictRealType F δ h q).1 ψ = (restrictRealType F δ h r).1 ψ ∧
      ∀ a : M.Assignment Ω, dist (ψ.value M (fun _ p => p) a)
        (φ.value (expand F δ h) (fun _ p => p) (realAssignment F δ h a)) < ε) :
    q.1 φ = r.1 φ := by
  apply eq_of_dist_eq_zero
  refine le_antisymm (le_of_not_gt fun hpos => ?_) dist_nonneg
  let ε := dist (q.1 φ) (r.1 φ) / 3
  have hε : 0 < ε := div_pos hpos (by norm_num)
  obtain ⟨ψ, heval, hψ⟩ := approx ε hε
  let f := liftRealParameterizedFormula F δ h ψ
  have hbound (t : OverModel (expand F δ h) (Sum.inl ∘ Ω)) : dist (t.1 f) (t.1 φ) ≤ ε := by
    refine (denseRange_realizedType (domain := Sum.inl ∘ Ω) (expand F δ h) (fun _ p => p)).induction_on t
      (p := fun s => dist (s.1 f) (s.1 φ) ≤ ε)
      (isClosed_le ((continuous_evaluation f).dist (continuous_evaluation φ)) continuous_const) ?_
    intro b
    let a : M.Assignment Ω := fun j => b j
    change dist (f.value (expand F δ h) (fun _ p => p) (realAssignment F δ h a))
      (φ.value (expand F δ h) (fun _ p => p) (realAssignment F δ h a)) ≤ ε
    rw [show f = liftRealParameterizedFormula F δ h ψ from rfl, value_liftRealParameterizedFormula]
    exact (hψ a).le
  change q.1 f = r.1 f at heval
  have htri := dist_triangle (q.1 φ) (q.1 f) (r.1 φ)
  rw [dist_comm (q.1 φ) (q.1 f)] at htri
  have hleft := hbound q
  have hright := hbound r
  rw [← heval] at hright
  dsimp [ε] at hleft hright
  linarith

include hδ in
/-- An expanded type of real variables is determined by its original-language formula values. -/
theorem restrictRealType_injective : Function.Injective (restrictRealType (Ω := Ω) F δ h) := by
  intro q r he
  apply CompleteTypeSpace.ext
  intro φ
  apply expandedValue_eq_of_approximation F δ h q r φ
  intro ε hε
  obtain ⟨ψ, hψ⟩ := exists_realFormula_approximation F δ h hδ φ hε
  exact ⟨ψ, congrFun (congrArg Subtype.val he) ψ, hψ⟩

include hδ in
/-- The restriction of an expanded real-tuple type to a named family depends only on the real
type over a set containing approximating code coordinates for those names. -/
theorem parameterRestriction_eq_of_agree_on_codes
    {Names : (signature F).SortType → Type z} (parameter : ∀ s, Names s → (expand F δ h).Carrier s)
    {A : ∀ r, Set (M.Carrier r)} (dummy : M.Assignment Ω) (hdummy : ∀ j, dummy j ∈ A (Ω j))
    (hcodes : ∀ s (p : Names s) (η : ℝ), 0 < η →
      ∃ c : ValueCode F M s, CodeIn F A c ∧ dist (realizeValueCode F δ h c) (parameter s p) < η)
    {q r : OverModel (expand F δ h) (Sum.inl ∘ Ω)}
    (heq : ∀ ψ : ParameterizedFormula L (fun s => A s) Ω,
      (restrictRealType F δ h q).1 (ψ.reindexParameters (fun _ p => p.val)) =
        (restrictRealType F δ h r).1 (ψ.reindexParameters (fun _ p => p.val))) :
    parameterRestriction parameter (expand F δ h) (fun _ p => p) q =
      parameterRestriction parameter (expand F δ h) (fun _ p => p) r := by
  apply CompleteTypeSpace.ext
  intro f
  let φ := f.reindexParameters parameter
  change q.1 φ = r.1 φ
  apply expandedValue_eq_of_approximation F δ h q r φ
  intro ε hε
  have hparam (j : Fin φ.formulaArity) (p : (expand F δ h).Carrier (φ.formulaDomain j))
      (hp : φ.source j = .parameter p) (η : ℝ) (hη : 0 < η) :
      ∃ c : ValueCode F M (φ.formulaDomain j), CodeIn F A c ∧ dist (realizeValueCode F δ h c) p < η := by
    change (f.source j).reindexParameters parameter = .parameter p at hp
    cases hj : f.source j with
    | «variable» v =>
      rw [hj] at hp
      cases hp
    | parameter name =>
      rw [hj] at hp
      have hname : parameter (f.formulaDomain j) name = p := TupleVariableSource.parameter.inj hp
      rw [← hname]
      exact hcodes _ name η hη
  obtain ⟨ψ, hψ⟩ := exists_realFormula_approximation_over F δ h hδ φ dummy hdummy hparam hε
  exact ⟨ψ.reindexParameters (fun _ p => p.val), heq ψ, fun a => by
    rw [ParameterizedFormula.value_reindexParameters]
    exact hψ a⟩

@[simp]
theorem interpretType_restrictRealType (q : OverModel (expand F δ h) (Sum.inl ∘ Ω)) :
    interpretType F δ h hδ (restrictRealType F δ h q) = q :=
  restrictRealType_injective F δ h hδ (restrictRealType_interpretType F δ h hδ _)

/-- Real restriction and interpretation are inverse homeomorphisms for the logic topology. -/
def realTypeHomeomorph : OverModel (expand F δ h) (Sum.inl ∘ Ω) ≃ₜ OverModel M Ω :=
  (Equiv.mk (restrictRealType F δ h) (interpretType F δ h hδ)
    (interpretType_restrictRealType F δ h hδ) (restrictRealType_interpretType F δ h hδ))
    |>.toHomeomorphOfContinuousClosed (continuous_restrictRealType F δ h)
      (continuous_restrictRealType F δ h).isClosedMap

/-- An interpreted type is fixed by a lifted automorphism exactly when the real type is fixed. -/
theorem interpretType_fixed_iff (σ : Isomorphism M M) (q : OverModel M Ω) :
    pullbackAlong (ElementaryEmbedding.ofIsomorphism (mapAutomorphism F δ h hδ σ))
        (interpretType F δ h hδ q) = interpretType F δ h hδ q ↔
      pullbackAlong (ElementaryEmbedding.ofIsomorphism σ) q = q := by
  rw [← interpretType_pullbackAlong_automorphism]
  exact (show Function.LeftInverse (restrictRealType F δ h) (interpretType F δ h hδ) from
    restrictRealType_interpretType F δ h hδ).injective.eq_iff

end

end ContinuousLogic.CountableDefinableMetricQuotientFamily
