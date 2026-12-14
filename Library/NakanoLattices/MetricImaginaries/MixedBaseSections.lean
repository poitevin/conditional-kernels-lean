import ConditionalKernelsNondividing.UniversalCanonicalAlgebraicity
import ConditionalKernelsNondividing.RealFormulaSections
import ConditionalKernelsNondividing.StableStationaryExtensions

/-! The finite stationarity input to Lemma 11.11. The base here contains
imaginary names. Restricting it to real names would lose the prescribed
type. We use stable sections over the actual base in the full expansion. -/

namespace NakanoLattices.MetricImaginaries.Stationary

open ContinuousLogic ContinuousLogic.CompleteTypeSpace Set
open ContinuousLogic.CountableImaginaryFamily
open ContinuousLogic.CountableDefinableMetricQuotientFamily

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
universe v

variable {L : Signature.{0,0,0}} {U : Structure.{0,0,0,v} L}

local notation "P" => U.toPrestructure
local notation "F" => family P
local notation "δ" => distances P
local notation "ha" => approximates P
local notation "hd" => isPseudometric P
local notation "V" => expandStructure F U δ ha
local notation "W" => expansion P
local notation "names(" D ")" => liftedSubsetParameter V D
local notation "stable(" h ")" => hasStableFormulas_expand F δ ha hd h
local notation "Aut" => Isomorphism W W

variable {n : ℕ} {Γ : Context L n}
local notation "real(" q ")" => restrictRealType F δ ha q
local notation "res(" g ")" => restrictAutomorphism F δ ha g
local notation "Mixed" => OverModel W (Sum.inl ∘ Γ)

/-- A section with real object and parameter variables can be read
unchanged in the expansion, also after transporting the global type. -/
private theorem moved_section (θ : FormulaSchema Γ) (q : Mixed) (g : Aut)
    (b : (P).Assignment θ.domain) :
    (liftRealFormulaSchema F θ).sectionValue (g • q) (realAssignment F δ ha b) =
      θ.sectionValue (res(g) • real(q)) b := by
  rw [FormulaSchema.sectionValue_automorphism_smul, FormulaSchema.sectionValue_automorphism_smul]
  exact sectionValue_liftRealFormulaSchema F δ ha θ q
    (((res(g))⁻¹).toEmbedding.mapAssignment b)

private theorem code_moved (q : Mixed) (R : CanonicalBaseRepresentation (real(q)))
    (θ : FormulaSchema Γ) (g : Aut) :
    g (.inr (canonicalIndex R θ)) (canonicalCode R θ) =
      R.liftAutomorphism (res(g)) (.inr θ) (R.canonicalParameter θ) := by
  have h := mapAutomorphism_canonicalCode R (res(g)) θ
  change CountableDefinableMetricQuotientFamily.mapAutomorphism F δ ha hd (res(g))
    (.inr (canonicalIndex R θ)) (canonicalCode R θ) = _ at h
  rw [mapAutomorphism_restrictAutomorphism] at h
  exact h.trans (R.liftAutomorphism_canonicalParameter (res(g)) θ).symm

/-- Compare both metrics on the very same orbit under the mixed stabilizer. -/
theorem code_distance (hstable : HasStableFormulas P) (q : Mixed)
    (R : CanonicalBaseRepresentation (real(q))) (θ : FormulaSchema Γ) (g k : Aut) :
    dist (g (.inr (canonicalIndex R θ)) (canonicalCode R θ))
        (k (.inr (canonicalIndex R θ)) (canonicalCode R θ)) =
      dist ((liftRealFormulaSchema F θ).stableSection (stable(hstable)) (g • q))
        ((liftRealFormulaSchema F θ).stableSection (stable(hstable)) (k • q)) := by
  refine (congrArg₂ dist (code_moved q R θ g) (code_moved q R θ k)).trans ?_
  refine (R.dist_liftAutomorphism_canonicalParameter hstable (res(g)) (res(k)) θ).trans ?_
  rw [FormulaSchema.dist_stableSection_eq_uniform_sectionValues,
    FormulaSchema.dist_stableSection_eq_uniform_sectionValues]
  have he (f : Aut) :
      (liftRealFormulaSchema F θ).sectionValue (f • q) =
        (θ.sectionValue (res(f) • real(q)) : (P).Assignment θ.domain → TruthValue) :=
    funext fun b => moved_section θ q f b
  exact congrArg₂ dist (congrArg UniformFun.ofFun (he g).symm)
    (congrArg UniformFun.ofFun (he k).symm)

variable {κ : Cardinal.{v}}
    (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
    (hκ : Cardinal.aleph0 < κ) (hstable : HasStableFormulas U.toPrestructure)

include hsat hhom hκ hstable in
/-- Existence for real variables over an algebraically closed family
of mixed parameters. The formula definitions lie in this expansion. -/
theorem real_extension [Nonempty L.SortType] (D : ∀ s, Set ((V).Carrier s))
    (hsmall : Cardinal.mk (Σ s, LiftedSubsetNames V D s) < κ)
    (hclosed : ∀ s, algebraicClosure V D s = D s)
    (p : CompleteTypeSpace W (names(D)) (Sum.inl ∘ Γ)) :
    ∃ q : Mixed, IsInvariantOver (names(D)) q ∧
      parameterRestriction (names(D)) W (fun _ x => x) q = p := by
  obtain ⟨K, _, ⟨q,hq⟩, hres, hinv, hcompact⟩ :=
    exists_compact_stableSection_extension_family (stable(hstable)) (names(D)) p
  let R := (hasDefinableFormulaSections_of_stable hstable (real(q))).canonicalBaseRepresentation
  have hcodes : ∀ s, canonicalFamily R s ⊆ D s := by
    rintro s x ⟨θ, he⟩
    cases he
    rw [← hclosed]
    apply (mem_algebraicClosure_iff_totallyBounded_automorphismOrbit
      (isSaturated_expansion hsat hκ) (isStronglyHomogeneous_expansion hsat hhom hκ)
      (Cardinal.aleph0_lt_iff_aleph_one_le.mp hκ) D hsmall).mpr
    let orbit := fun g : Isomorphism.fixingSubgroup D =>
      g.val (.inr (canonicalIndex R θ)) (canonicalCode R θ)
    let sections := fun g : Isomorphism.fixingSubgroup D =>
      (liftRealFormulaSchema F θ).stableSection (stable(hstable)) ((show Aut from g.val) • (show Mixed from q))
    have ht : TotallyBounded (range sections) := by
      apply (hcompact (liftRealFormulaSchema F θ)).totallyBounded.subset
      rintro _ ⟨g, rfl⟩
      have hg : g.val.Fixes (fun s => range (names(D) s)) := by
        rintro s _ ⟨a, rfl⟩
        exact g.property s a.down.1 a.down.2
      exact ⟨_, hinv ⟨g.val,hg⟩ q hq, rfl⟩
    apply ((totallyBounded_range_iff_of_dist_eq orbit sections
      (fun g k => code_distance hstable q R θ g.val k.val)).mpr ht).subset
    rintro _ ⟨g,hg,rfl⟩
    exact ⟨⟨g,hg⟩,rfl⟩
  refine ⟨q, ?_, hres q hq⟩
  have hdef : HasDefinableFormulaSections (names(D)) (interpretType F δ ha hd (real(q))) :=
    (hasDefinableFormulaSections_canonicalFamily R hsat hhom hκ hstable).reindexParameters
    (subsetNameInclusion hcodes) (fun _ _ => rfl)
  rw [interpretType_restrictRealType] at hdef
  exact hdef.isInvariantOver

end
end NakanoLattices.MetricImaginaries.Stationary
