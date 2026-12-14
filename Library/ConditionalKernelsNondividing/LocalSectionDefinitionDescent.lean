import ConditionalKernelsNondividing.StableTypeDefinability

/-! A SINGLE stable formula section descends from its own small
automorphism-invariance base. The entire global type need not be invariant
over that base. -/

namespace ContinuousLogic.CompleteTypeSpace

open Set

noncomputable section

universe u v w x

variable {L : Signature.{u, v, w}} {U : Structure.{u, v, w, x} L}
  {κ : Cardinal.{max u v w x}} {n : ℕ} {Γ : Context L n}
  {D : ∀ s, Set (U.Carrier s)}

local notation "U₀" => U.toPrestructure
local notation "base" => liftedSubsetParameter U D

private theorem realize_base_type_with_formula
    (hsat : IsSaturated U₀ κ) (hκ : Cardinal.aleph0 ≤ κ)
    (hD : Cardinal.mk (Σ s, LiftedSubsetNames U D s) < κ)
    (q : OverModel U₀ Γ) (ψ : ParameterizedFormula L (U₀).Carrier Γ) :
    ∃ a : (U₀).Assignment Γ,
      realizedType U₀ base a = parameterRestriction base U₀ (fun _ p => p) q ∧
      ψ.value U₀ (fun _ p => p) a = q.1 ψ := by
  let parameters := ψ.restrictFormulaCode U₀ (fun _ p => p)
  let names := extendParameterInterpretation base parameters
  obtain ⟨a, ha⟩ := realizedType_surjective_of_isSaturated hsat names
    (extendedParameters_small ψ.finiteCodeDomain hκ hD)
    (parameterRestriction names U₀ (fun _ p => p) q)
  refine ⟨a, ?_, ?_⟩
  · apply CompleteTypeSpace.ext
    intro φ
    let lifted := φ.reindexParameters (fun s p =>
      (Sum.inl p : ExtendedParameters (LiftedSubsetNames U D) ψ.finiteCodeDomain s))
    have hlift := congrFun (congrArg Subtype.val ha) lifted
    change lifted.value U₀ names a = q.1 (lifted.reindexParameters names) at hlift
    rw [ParameterizedFormula.value_reindexParameters, reindexParameters_reindexParameters] at hlift
    exact hlift
  · let lifted := ψ.finiteCodeSchema.reindexParameters (fun s v =>
      (Sum.inr v : ExtendedParameters (LiftedSubsetNames U D) ψ.finiteCodeDomain s))
    have hψ : lifted.reindexParameters names = ψ := by
      unfold lifted
      rw [reindexParameters_reindexParameters]
      refine (ψ.reindex_finiteCodeSchema_restrictFormulaCode U₀ (fun _ a => a)).trans ?_
      cases ψ with
      | mk k Δ source formula =>
        have hs (j : Fin k) : (source j).reindexParameters (fun _ p => p) = source j := by
          cases source j <;> rfl
        simp only [ParameterizedFormula.reindexParameters, funext hs]
    have hlift := congrFun (congrArg Subtype.val ha) lifted
    change lifted.value U₀ names a = q.1 (lifted.reindexParameters names) at hlift
    rw [← ParameterizedFormula.value_reindexParameters lifted names U₀ (fun _ p => p) a] at hlift
    exact (congrArg (fun f => f.value U₀ (fun _ p => p) a) hψ).symm.trans
      (hlift.trans (congrArg q.1 hψ))

/-- Continuous functions on the global type space descend to a small
base when their REALIZED values are invariant over that base. This does
not assume stability or invariance of any whole global type. -/
theorem exists_baseFormula_of_invariant_continuousTypeFunction
    (hsat : IsSaturated U₀ κ) (hhom : IsStronglyHomogeneous U κ)
    (hκ : Cardinal.aleph0 ≤ κ)
    (hD : Cardinal.mk (Σ s, LiftedSubsetNames U D s) < κ)
    (g : C(OverModel U₀ Γ, TruthValue))
    (hinv : ∀ (σ : Isomorphism U₀ U₀), σ.Fixes D → ∀ a : U.Assignment Γ,
      g (realizedType U₀ (fun _ p => p) (σ.toEmbedding.mapAssignment a)) =
        g (realizedType U₀ (fun _ p => p) a))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ParameterizedFormula L (LiftedSubsetNames U D) Γ,
      ∀ a : U.Assignment Γ,
        dist (φ.value U₀ base a) (g (realizedType U₀ (fun _ p => p) a)) < ε := by
  let restriction : C(OverModel U₀ Γ, CompleteTypeSpace U₀ base Γ) :=
    ⟨parameterRestriction base U₀ (fun _ p => p),
      continuous_parameterRestriction base U₀ (fun _ p => p)⟩
  have hquotient : Topology.IsQuotientMap restriction := IsQuotientMap.of_surjective_continuous
    (parameterRestriction_surjective base U₀ (fun _ p => p)) restriction.continuous
  have hfactors : Function.FactorsThrough g restriction := by
    intro s t hst
    by_contra hne
    have hgap := dist_pos.mpr hne
    let η := dist (g s) (g t) / 5
    have hη : 0 < η := div_pos hgap (by norm_num)
    obtain ⟨ψ, hψ⟩ := exists_formula_uniformly_close g hη
    obtain ⟨b, hb, hbψ⟩ := realize_base_type_with_formula hsat hκ hD s ψ
    obtain ⟨c, hc, hcψ⟩ := realize_base_type_with_formula hsat hκ hD t ψ
    have hbc : realizedType U₀ base b = realizedType U₀ base c := hb.trans (hst.trans hc.symm)
    obtain ⟨σ, hfix, hσ⟩ :=
      (tuplesHaveSameTypeOver_iff_exists_automorphism hhom hκ D Γ b c hD).mp hbc
    have hgsame : g (realizedType U₀ (fun _ p => p) b) =
        g (realizedType U₀ (fun _ p => p) c) := by
      rw [← hσ]
      exact (hinv σ hfix b).symm
    have hs := hψ s
    have ht := hψ t
    have hsb := hψ (realizedType U₀ (fun _ p => p) b)
    have htc := hψ (realizedType U₀ (fun _ p => p) c)
    simp only [formulaEvaluation_apply, realizedType_apply, hbψ, hcψ, hgsame] at hs ht hsb htc
    have hlt : dist (g s) (g t) < 4 * η := by
      change |(g s : ℝ) - (g t : ℝ)| < 4 * η
      have hs' := abs_lt.mp hs
      have ht' := abs_lt.mp ht
      have hsb' := abs_lt.mp hsb
      have htc' := abs_lt.mp htc
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    dsimp [η] at hlt
    linarith
  let d := hquotient.lift g hfactors
  have hd (b : U.Assignment Γ) :
      d (realizedType U₀ base b) = g (realizedType U₀ (fun _ p => p) b) := by
    have h := congrArg (fun f : C(OverModel U₀ Γ, TruthValue) =>
      f (realizedType U₀ (fun _ p => p) b)) (hquotient.lift_comp g hfactors)
    change d (parameterRestriction base U₀ (fun _ p => p)
      (realizedType U₀ (fun _ p => p) b)) = _ at h
    rw [parameterRestriction_realizedType] at h
    exact h
  obtain ⟨φ, hφ⟩ := exists_formula_uniformly_close d hε
  refine ⟨φ, fun b => ?_⟩
  simpa only [hd b, formulaEvaluation_apply, realizedType_apply] using
    hφ (realizedType U₀ base b)

/-- A SINGLE stable section needs only its OWN small invariance base.
Other sections of p may vary under the same automorphisms. -/
theorem FormulaSchema.exists_baseDefinition_of_section_invariant
    (hstable : HasStableFormulas U₀) (hsat : IsSaturated U₀ κ)
    (hhom : IsStronglyHomogeneous U κ) (hκ : Cardinal.aleph0 ≤ κ)
    (hD : Cardinal.mk (Σ s, LiftedSubsetNames U D s) < κ)
    (θ : FormulaSchema Γ) (p : OverModel U₀ Γ)
    (hinv : ∀ (σ : Isomorphism U₀ U₀), σ.Fixes D → ∀ b : U.Assignment θ.domain,
      θ.sectionValue p (σ.toEmbedding.mapAssignment b) = θ.sectionValue p b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ParameterizedFormula L (LiftedSubsetNames U D) θ.domain,
      ∀ b : U.Assignment θ.domain, dist (φ.value U₀ base b) (θ.sectionValue p b) < ε := by
  obtain ⟨g, hg⟩ := θ.exists_continuous_section hstable p
  obtain ⟨φ, hφ⟩ := exists_baseFormula_of_invariant_continuousTypeFunction
    hsat hhom hκ hD g (fun σ hfix b => by simpa only [hg] using hinv σ hfix b) hε
  exact ⟨φ, fun b => by simpa only [hg] using hφ b⟩

end
end ContinuousLogic.CompleteTypeSpace
