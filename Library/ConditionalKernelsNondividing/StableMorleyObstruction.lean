import ConditionalKernelsNondividing.MorleySequenceExistence
import ConditionalKernelsNondividing.StableElementaryExtensions

/-! The finite order-pattern obstruction to a common low realization of a Morley sequence. -/

namespace ContinuousLogic.CompleteTypeSpace

noncomputable section

universe u v w x

variable {L : Signature.{u, v, w}} {U : Structure.{u, v, w, x} L}
  {B : L.SortType → Type (max u v w x)} {κ : Cardinal.{max u v w x}}
  {n : ℕ} {Γ : Context L n} (θ : FormulaSchema Γ)

private abbrev relationValue (M : Prestructure L) (θ : FormulaSchema Γ)
    (a : M.Assignment Γ) (b : M.Assignment θ.domain) : TruthValue :=
  θ.formula.value M (fun _ v => v.lookup b) a

local notation "R" => relationValue U.toPrestructure θ

private theorem exists_gap_triangles
    (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
    (hκ : Cardinal.aleph0 ≤ κ) (base : ∀ s, B s → U.Carrier s)
    (hB : Cardinal.mk (Σ s, B s) < κ) {q : OverModel U.toPrestructure θ.domain}
    (hq : IsTypeInvariantOver base q) {sequence : ℕ → U.toPrestructure.Assignment θ.domain}
    (hseq : IsMorleySequenceOver base q sequence) {l t : ℝ}
    (hgap : ∀ a : U.toPrestructure.Assignment Γ, t ≤ (θ.transpose.sectionValue q a : ℝ))
    (realization : U.toPrestructure.Assignment Γ)
    (hlow : ∀ i, (R realization (sequence i) : ℝ) ≤ l) :
    ∀ k : ℕ, ∃ (a : Fin k → U.toPrestructure.Assignment Γ)
      (b : Fin k → U.toPrestructure.Assignment θ.domain),
      IsMorleyArrayOver base q b ∧
      (∀ i j, j < i → (R (a i) (b j) : ℝ) ≤ l) ∧
      (∀ i j, i ≤ j → t ≤ (R (a i) (b j) : ℝ)) := by
  intro k
  induction k with
  | zero => exact ⟨Fin.elim0, Fin.elim0, trivial, (fun i => Fin.elim0 i), (fun i => Fin.elim0 i)⟩
  | succ k ih =>
    obtain ⟨a, b, hb, hlowOld, hhighOld⟩ := ih
    have hinitial : IsMorleyArrayOver base q (fun j : Fin k => sequence j) :=
      hseq.isMorleyArrayOver (fun j : Fin k => (j : ℕ)) (fun _ _ hij => hij)
    obtain ⟨σ, hfix, hσ⟩ := hq.exists_automorphism_morleyArrays hhom hκ hB hinitial hb
    let c := σ.toEmbedding.mapAssignment realization
    have hlowRow (j : Fin k) : (R c (b j) : ℝ) ≤ l := by
      have hv := θ.value_map_elementaryEmbedding (ElementaryEmbedding.ofIsomorphism σ) realization (sequence j)
      change R c (σ.toEmbedding.mapAssignment (sequence j)) = R realization (sequence j) at hv
      rw [hσ j] at hv
      rw [hv]
      exact hlow j
    let rows : Fin (k + 1) → U.toPrestructure.Assignment Γ :=
      Fin.snoc (α := fun _ => U.toPrestructure.Assignment Γ) a c
    let params := morleyParameters (morleyParameters base rows) b
    have hparamsSmall : Cardinal.mk (Σ s, MorleyNames (MorleyNames B Γ (k + 1)) θ.domain k s) < κ :=
      morleyNames_small (Γ := θ.domain) hκ (morleyNames_small (Γ := Γ) hκ hB (k + 1)) k
    obtain ⟨d, hd⟩ := realizedType_surjective_of_isSaturated hsat params hparamsSmall
      (parameterRestriction params U.toPrestructure (fun _ a => a) q)
    let keepNames (s : L.SortType) : MorleyNames B θ.domain k s →
        MorleyNames (MorleyNames B Γ (k + 1)) θ.domain k s
      | .inl c => .inl (.inl c)
      | .inr j => .inr j
    have hkeep : (fun s v => params s (keepNames s v)) = morleyParameters base b := by
      funext s v
      cases v <;> rfl
    have hlast (φ : ParameterizedFormula L (MorleyNames B θ.domain k) θ.domain) :
        φ.value U.toPrestructure (morleyParameters base b) d =
          q.1 (φ.reindexParameters (morleyParameters base b)) := by
      have hv := congrFun (congrArg Subtype.val hd) (φ.reindexParameters keepNames)
      change (φ.reindexParameters keepNames).value U.toPrestructure params d =
        q.1 ((φ.reindexParameters keepNames).reindexParameters params) at hv
      simp only [ParameterizedFormula.value_reindexParameters, reindexParameters_reindexParameters] at hv
      rwa [hkeep] at hv
    have hhighColumn (i : Fin (k + 1)) : t ≤ (R (rows i) d : ℝ) := by
      let rowNames (s : L.SortType) (v : Context.Variable Γ s) :
          MorleyNames (MorleyNames B Γ (k + 1)) θ.domain k s := .inl (.inr (i, v))
      have hv := congrFun (congrArg Subtype.val hd) (θ.transpose.formula.reindexParameters rowNames)
      change (θ.transpose.formula.reindexParameters rowNames).value U.toPrestructure params d =
        q.1 ((θ.transpose.formula.reindexParameters rowNames).reindexParameters params) at hv
      simp only [ParameterizedFormula.value_reindexParameters, reindexParameters_reindexParameters] at hv
      change θ.transpose.formula.value U.toPrestructure (fun _ v => v.lookup (rows i)) d =
        θ.transpose.sectionValue q (rows i) at hv
      rw [FormulaSchema.value_transpose] at hv
      change R (rows i) d = θ.transpose.sectionValue q (rows i) at hv
      rw [hv]
      exact hgap (rows i)
    let cols : Fin (k + 1) → U.toPrestructure.Assignment θ.domain :=
      Fin.snoc (α := fun _ => U.toPrestructure.Assignment θ.domain) b d
    refine ⟨rows, cols, hb.snoc d hlast, ?_, ?_⟩
    · intro i j hji
      cases i using Fin.lastCases with
      | last =>
        cases j using Fin.lastCases with
        | last => exact False.elim ((lt_irrefl _) hji)
        | cast j => simpa only [rows, cols, Fin.snoc_last, Fin.snoc_castSucc] using hlowRow j
      | cast i =>
        cases j using Fin.lastCases with
        | last => exact False.elim ((not_lt_of_ge (Fin.le_last _)) hji)
        | cast j =>
          simpa only [rows, cols, Fin.snoc_castSucc] using hlowOld i j (Fin.castSucc_lt_castSucc_iff.mp hji)
    · intro i j hij
      cases j using Fin.lastCases with
      | last => simpa only [cols, Fin.snoc_last] using hhighColumn i
      | cast j =>
        cases i using Fin.lastCases with
        | last => exact False.elim (not_le_of_gt (Fin.castSucc_lt_last j) hij)
        | cast i =>
          simpa only [rows, cols, Fin.snoc_castSucc] using hhighOld i j (Fin.castSucc_le_castSucc_iff.mp hij)

/-- If every instance of the invariant parameter type has value at least `t`, a stable formula
cannot have value at most `l < t` simultaneously along a Morley sequence of that type. -/
theorem FormulaSchema.not_exists_low_on_morleySequence
    (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
    (hκ : Cardinal.aleph0 ≤ κ) (base : ∀ s, B s → U.Carrier s)
    (hB : Cardinal.mk (Σ s, B s) < κ) {q : OverModel U.toPrestructure θ.domain}
    (hq : IsTypeInvariantOver base q) {sequence : ℕ → U.toPrestructure.Assignment θ.domain}
    (hseq : IsMorleySequenceOver base q sequence) {l t : ℝ} (hlt : l < t)
    (hgap : ∀ a : U.toPrestructure.Assignment Γ, t ≤ (θ.transpose.sectionValue q a : ℝ))
    (hstable : IsStableRelation (fun (b : U.toPrestructure.Assignment θ.domain)
      (a : U.toPrestructure.Assignment Γ) => θ.formula.value U.toPrestructure (fun _ v => v.lookup b) a)) :
    ¬ ∃ a : U.toPrestructure.Assignment Γ, ∀ i,
      (θ.formula.value U.toPrestructure (fun _ v => v.lookup (sequence i)) a : ℝ) ≤ l := by
  rintro ⟨realization, hlow⟩
  obtain ⟨k, hk⟩ := hstable l t hlt
  obtain ⟨a, b, _, ha, hb⟩ := exists_gap_triangles θ hsat hhom hκ base hB hq hseq hgap realization hlow (k + 1)
  apply hk
  refine ⟨fun i => b i.castSucc, fun j => a j.succ, ?_, ?_⟩
  · intro i j hij
    exact ha j.succ i.castSucc (by
      change (i : ℕ) < (j : ℕ) + 1
      exact Nat.lt_succ_of_le hij)
  · intro i j hji
    exact hb j.succ i.castSucc (by
      change (j : ℕ) + 1 ≤ (i : ℕ)
      exact Nat.succ_le_of_lt hji)

end

end ContinuousLogic.CompleteTypeSpace
