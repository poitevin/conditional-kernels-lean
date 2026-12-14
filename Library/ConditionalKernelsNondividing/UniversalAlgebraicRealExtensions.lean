import ConditionalKernelsNondividing.UniversalCanonicalAlgebraicity
import ConditionalKernelsNondividing.InvariantTypeConjugacy
import ConditionalKernelsNondividing.CompactIndexedExtensions

/-! Invariant extensions of prescribed REAL object types over actual
imaginary algebraic closure in the same fixed universal expansion. -/

namespace ContinuousLogic.CountableImaginaryFamily

open CompleteTypeSpace CountableDefinableMetricQuotientFamily Set

noncomputable section

universe u v w x z

variable {L : Signature.{u, v, w}} {U : Structure.{u, v, w, x} L}

local notation "F" => family U.toPrestructure
local notation "δ" => distances U.toPrestructure
local notation "h" => approximates U.toPrestructure
local notation "hδ" => isPseudometric U.toPrestructure
local notation "V" => expandStructure F U δ h

/-- Prescribed real types over the actual imaginary algebraic closure
have invariant global extensions. The closure's smallness is explicit;
no equality with definable closure or invariant existence is assumed.
The statement covers real OBJECT tuples, with arbitrary mixed parameters. -/
theorem exists_invariantExtension_real_over_algebraicClosure
    [Nonempty L.SortType] {n : ℕ} {Γ : Context L n}
    {κ : Cardinal.{max u v w x}} (hsat : IsSaturated U.toPrestructure κ)
    (hhom : IsStronglyHomogeneous U κ) (hκ : Cardinal.aleph0 < κ)
    (hstable : HasStableFormulas U.toPrestructure)
    (A : ∀ s, Set (U.Carrier s))
    (hA : Cardinal.mk (Σ s, LiftedSubsetNames U A s) < κ)
    (hD : Cardinal.mk (Σ s, LiftedSubsetNames V
      (algebraicClosure V (realBase F δ h A)) s) < κ)
    (p : CompleteTypeSpace (V).toPrestructure
      (liftedSubsetParameter V (algebraicClosure V (realBase F δ h A))) (Sum.inl ∘ Γ)) :
    ∃ Q : OverModel (V).toPrestructure (Sum.inl ∘ Γ),
      IsInvariantOver (liftedSubsetParameter V (algebraicClosure V (realBase F δ h A))) Q ∧
      parameterRestriction (liftedSubsetParameter V (algebraicClosure V (realBase F δ h A)))
        (V).toPrestructure (fun _ a => a) Q = p := by
  let E := realBase F δ h A
  let D := algebraicClosure V E
  let base := liftedSubsetParameter U A
  let namedD := liftedSubsetParameter V D
  have hsatV := isSaturated_expansion hsat hκ
  letI : ∀ s, CompleteSpace ((V).Carrier s) :=
    hsatV.completeSpace_carrier (Cardinal.aleph0_lt_iff_aleph_one_le.mp hκ)
  obtain ⟨b, hb⟩ := realizedType_surjective_of_isSaturated hsatV namedD hD p
  have hrange : (fun s => range (base s)) = A := by
    funext s
    ext a
    constructor
    · rintro ⟨name, rfl⟩
      exact name.down.2
    · intro ha
      exact ⟨ULift.up ⟨a, ha⟩, rfl⟩
  obtain ⟨q, hq, hdefs⟩ := exists_extension_with_algebraic_formulaSections hsat hhom hκ hstable
    base (by simpa only [hrange] using hA)
    (realizedType U.toPrestructure base (fun j => b j))
  have hQdefs : HasDefinableFormulaSections namedD (interpretType F δ h hδ q) := by
    have hclosure : algebraicClosure V (realBase F δ h (fun s => range (base s))) = D :=
      congrArg (fun B : ∀ s, Set (U.Carrier s) => algebraicClosure V (realBase F δ h B)) hrange
    exact Eq.mp (congrArg (fun B : ∀ s, Set ((V).Carrier s) =>
      HasDefinableFormulaSections (liftedSubsetParameter V B)
        (interpretType F δ h hδ q)) hclosure) hdefs
  let Q : OverModel (V).toPrestructure (Sum.inl ∘ Γ) := interpretType F δ h hδ q
  obtain ⟨c, hc⟩ := realizedType_surjective_of_isSaturated hsatV namedD hD
    (parameterRestriction namedD (V).toPrestructure (fun _ a => a) Q)
  let embedName (s : L.SortType) (a : LiftedSubsetNames U A s) :
      LiftedSubsetNames V D (.inl s) :=
    ULift.up ⟨a.down.1, subset_algebraicClosure V E (.inl s) a.down.2⟩
  have hsame : TuplesHaveSameTypeOver U A Γ (fun j => c j) (fun j => b j) := by
    apply CompleteTypeSpace.ext
    intro φ
    let lifted := (realLanguage F).liftParameterizedFormula embedName φ
    have hlift : lifted.reindexParameters namedD =
        liftRealParameterizedFormula F δ h (φ.reindexParameters base) := by
      cases φ with
      | mk k Δ source formula =>
        dsimp [lifted, liftRealParameterizedFormula, SignatureMorphism.liftParameterizedFormula,
          ParameterizedFormula.reindexParameters]
        congr 1
        funext j
        cases source j <;> rfl
    have hv := congrFun (congrArg Subtype.val hc) lifted
    change lifted.value (V).toPrestructure namedD c = Q.1 (lifted.reindexParameters namedD) at hv
    have hv' := hv.trans (congrArg Q.1 hlift)
    have hreal := congrArg (fun r : OverModel U.toPrestructure Γ =>
      r.1 (φ.reindexParameters base)) (restrictRealType_interpretType F δ h hδ q)
    change Q.1 (liftRealParameterizedFormula F δ h (φ.reindexParameters base)) =
      q.1 (φ.reindexParameters base) at hreal
    have hqb := congrFun (congrArg Subtype.val hq) φ
    exact ((realLanguage F).value_liftParameterizedFormula (V).toPrestructure
      embedName φ namedD c).symm.trans (hv'.trans (hreal.trans hqb))
  obtain ⟨σ, hfix, hσ⟩ :=
    (tuplesHaveSameTypeOver_iff_exists_automorphism hhom hκ.le A Γ
      (fun j => c j) (fun j => b j) hA).mp hsame
  let τ : Isomorphism (V).toPrestructure (V).toPrestructure := mapAutomorphism U.toPrestructure σ
  have hτfix : τ.Fixes E := mapAutomorphism_fixes_realBase F δ h hδ σ hfix
  have hpreserved (ρ : Isomorphism (V).toPrestructure (V).toPrestructure)
      (hρ : ρ.Fixes E) : ∀ s a, a ∈ D s → ρ s a ∈ D s := by
    intro s a ha
    let e := ElementaryEmbedding.ofIsomorphism ρ
    have he (t : (signature F).SortType) : e.parameterImage E t ⊆ E t := by
      rintro _ ⟨d, hd, rfl⟩
      change ρ t d ∈ E t
      rw [hρ t d hd]
      exact hd
    exact algebraicClosure_mono V he s (e.map_mem_algebraicClosure E s a ha)
  have hτinv : τ⁻¹.Fixes E := (Isomorphism.fixingSubgroup E).inv_mem hτfix
  refine ⟨τ • Q, hQdefs.isInvariantOver.automorphism_smul_of_preserves τ
    (hpreserved τ hτfix), ?_⟩
  have he := restriction_automorphism_smul_of_realized τ (hpreserved τ⁻¹ hτinv) Q c hc.symm
  have hmap : τ.toEmbedding.mapAssignment c = b := by
    funext j
    exact ((mapAutomorphism_isCodeLift F δ h hδ σ).1 (Γ j) (c j)).trans (congrFun hσ j)
  exact he.trans ((congrArg (realizedType (V).toPrestructure namedD) hmap).trans hb)

/-- All finite real-coordinate extensions over imaginary acl(A) can be
chosen coherently for an arbitrary indexed real tuple. This is an indexed
type in the SAME universal expansion, retaining the mixed base diagram. -/
theorem exists_indexedInvariantExtension_real_over_algebraicClosure
    [Nonempty L.SortType] {I : Type z} (sorts : I → L.SortType)
    (tuple : ∀ i, U.Carrier (sorts i))
    {κ : Cardinal.{max u v w x}} (hsat : IsSaturated U.toPrestructure κ)
    (hhom : IsStronglyHomogeneous U κ) (hκ : Cardinal.aleph0 < κ)
    (hstable : HasStableFormulas U.toPrestructure)
    (A : ∀ s, Set (U.Carrier s))
    (hA : Cardinal.mk (Σ s, LiftedSubsetNames U A s) < κ)
    (hD : Cardinal.mk (Σ s, LiftedSubsetNames V
      (algebraicClosure V (realBase F δ h A)) s) < κ) :
    ∃ Q : IndexedGlobalType (V).toPrestructure (Sum.inl ∘ sorts),
      ∀ m indices,
        IsInvariantOver (liftedSubsetParameter V
          (algebraicClosure V (realBase F δ h A))) (Q.finiteType m indices) ∧
        parameterRestriction (liftedSubsetParameter V
          (algebraicClosure V (realBase F δ h A))) (V).toPrestructure (fun _ a => a)
            (Q.finiteType m indices) =
          realizedType (V).toPrestructure (liftedSubsetParameter V
            (algebraicClosure V (realBase F δ h A)))
            (fun j => show (V).Carrier (.inl (sorts (indices j))) from tuple (indices j)) := by
  let namedD := liftedSubsetParameter V (algebraicClosure V (realBase F δ h A))
  let liftedSorts : I → (signature F).SortType := fun i => .inl (sorts i)
  apply exists_indexedInvariantExtension_of_finite liftedSorts namedD namedD (fun i => tuple i)
  intro m indices
  exact exists_invariantExtension_real_over_algebraicClosure hsat hhom hκ hstable A hA hD
    (realizedType (V).toPrestructure namedD
      (fun j => show (V).Carrier (.inl (sorts (indices j))) from tuple (indices j)))

end
end ContinuousLogic.CountableImaginaryFamily
