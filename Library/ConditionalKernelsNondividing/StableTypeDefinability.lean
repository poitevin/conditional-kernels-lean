import ConditionalKernelsNondividing.StableTypeUniqueness
import ContinuousLogic.Types.Metric

/-! Definability of global types from bounded finite order patterns. -/

namespace ContinuousLogic.CompleteTypeSpace

open Set

noncomputable section

universe u v w x

variable {L : Signature.{u, v, w}} {n : ℕ} {Γ : Context L n} {M : Prestructure.{u, v, w, x} L}

private def realizedGraph (f : M.Assignment Γ → TruthValue) :
    Set (OverModel M Γ × TruthValue) :=
  closure (range fun b => (realizedType M (fun _ a => a) b, f b))

private theorem exists_near_realizedGraph (f : M.Assignment Γ → TruthValue)
    {t : OverModel M Γ} {v : TruthValue} (h : (t, v) ∈ realizedGraph f)
    {I : Type*} [Finite I] (φ : I → ParameterizedFormula L M.Carrier Γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : M.Assignment Γ, dist (f b) v < ε ∧
      ∀ i, dist ((φ i).value M (fun _ a => a) b) (t.1 (φ i)) < ε := by
  let V (i : I) : Set (OverModel M Γ × TruthValue) := {p | dist (p.1.1 (φ i)) (t.1 (φ i)) < ε}
  let W : Set (OverModel M Γ × TruthValue) := {p | dist p.2 v < ε}
  have hV (i : I) : IsOpen (V i) := by
    apply isOpen_lt _ continuous_const
    exact ((continuous_evaluation (M := M) (parameter := fun _ p => p) (φ i)).comp continuous_fst).dist
      continuous_const
  have hW : IsOpen W := isOpen_lt (continuous_snd.dist continuous_const) continuous_const
  have hmem : (t, v) ∈ W ∩ ⋂ i, V i := by
    refine ⟨?_, Set.mem_iInter.mpr fun i => ?_⟩
    · change dist v v < ε
      rwa [dist_self]
    · change dist (t.1 (φ i)) (t.1 (φ i)) < ε
      rwa [dist_self]
  obtain ⟨_, hb, ⟨b, rfl⟩⟩ := mem_closure_iff.mp h _ (hW.inter (isOpen_iInter_of_finite hV)) hmem
  exact ⟨b, hb.1, fun i => Set.mem_iInter.mp hb.2 i⟩

private theorem exists_continuousMap_of_graph_fibres (f : M.Assignment Γ → TruthValue)
    (h : ∀ t : OverModel M Γ, ∀ v w, (t, v) ∈ realizedGraph f → (t, w) ∈ realizedGraph f → v = w) :
    ∃ d : C(OverModel M Γ, TruthValue), ∀ b, d (realizedType M (fun _ a => a) b) = f b := by
  let G := realizedGraph f
  haveI : CompactSpace ↥G := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  let first : C(↥G, OverModel M Γ) := ⟨fun z => z.val.1, continuous_fst.comp continuous_subtype_val⟩
  let second : C(↥G, TruthValue) := ⟨fun z => z.val.2, continuous_snd.comp continuous_subtype_val⟩
  let point (b : M.Assignment Γ) : ↥G := ⟨_, subset_closure ⟨b, rfl⟩⟩
  have hclosed : IsClosed (range first) := (isCompact_range first.continuous).isClosed
  have hsub : range (realizedType (domain := Γ) M (fun _ a => a)) ⊆ range first := by
    rintro _ ⟨b, rfl⟩
    exact ⟨point b, rfl⟩
  have hsurj : Function.Surjective first := by
    intro t
    apply closure_minimal hsub hclosed
    exact denseRange_realizedType M (fun _ a => a) t
  have hq : Topology.IsQuotientMap first := IsQuotientMap.of_surjective_continuous hsurj first.continuous
  have hfactors : Function.FactorsThrough second first := by
    intro z w hzw
    change z.val.1 = w.val.1 at hzw
    exact h z.val.1 z.val.2 w.val.2 z.property (by rw [hzw]; exact w.property)
  refine ⟨hq.lift second hfactors, fun b => ?_⟩
  exact congrArg (fun g : C(↥G, TruthValue) => g (point b)) (hq.lift_comp second hfactors)

private def differenceSchema (θ : FormulaSchema Γ) : FormulaSchema Γ where
  arity := θ.arity + (Context.sorts θ.domain).length
  domain := Context.double θ.domain
  formula := ParameterizedFormula.applyConnective Connective.truthValueDistance
    (Fin.cases (θ.formula.reindexParameters (fun _ v => Context.leftDoubleRenaming v))
      (fun _ => θ.formula.reindexParameters (fun _ v => Context.rightDoubleRenaming v)))

private theorem value_differenceSchema (θ : FormulaSchema Γ)
    (a : M.Assignment Γ) (b c : M.Assignment θ.domain) :
    (differenceSchema θ).formula.value M (fun _ v => v.lookup (Context.doubleAssignment M θ.domain b c)) a =
      TruthValue.metricDistance (θ.formula.value M (fun _ v => v.lookup b) a)
        (θ.formula.value M (fun _ v => v.lookup c) a) := by
  simp only [differenceSchema, ParameterizedFormula.value_applyConnective, Connective.truthValueDistance_apply,
    Fin.cases_zero, show (1 : Fin 2) = Fin.succ 0 from rfl, Fin.cases_succ,
    ParameterizedFormula.value_reindexParameters, Context.leftDoubleRenaming_lookup_doubleAssignment,
    Context.rightDoubleRenaming_lookup_doubleAssignment]

private theorem stable_pair_distances (hstable : HasStableFormulas M) (θ : FormulaSchema Γ) :
    IsStableRelation (fun (a : M.Assignment Γ) (bc : M.Assignment θ.domain × M.Assignment θ.domain) =>
      TruthValue.metricDistance (θ.formula.value M (fun _ v => v.lookup bc.1) a)
        (θ.formula.value M (fun _ v => v.lookup bc.2) a)) := by
  intro l r hlr
  obtain ⟨k, hk⟩ := hstable _ Γ (differenceSchema θ) l r hlr
  refine ⟨k, ?_⟩
  rintro ⟨a, bc, hl, hr⟩
  apply hk
  refine ⟨a, (fun i => Context.doubleAssignment M θ.domain (bc i).1 (bc i).2), ?_, ?_⟩
  · intro i j hij
    change ((differenceSchema θ).formula.value M
      (fun _ v => v.lookup (Context.doubleAssignment M θ.domain (bc j).1 (bc j).2)) (a i) : ℝ) ≤ l
    rw [value_differenceSchema]
    exact hl i j hij
  · intro i j hij
    change r ≤ ((differenceSchema θ).formula.value M
      (fun _ v => v.lookup (Context.doubleAssignment M θ.domain (bc j).1 (bc j).2)) (a i) : ℝ)
    rw [value_differenceSchema]
    exact hr i j hij

private theorem dist_metricDistance_le (a b c d : TruthValue) :
    dist (TruthValue.metricDistance a b) (TruthValue.metricDistance c d) ≤ dist a c + dist b d := by
  change dist ((TruthValue.metricDistance a b) : ℝ) ((TruthValue.metricDistance c d) : ℝ) ≤ _
  simp only [TruthValue.metricDistance_coe]
  exact dist_dist_dist_le a b c d

private theorem dist_metricDistance_trueValue (a b : TruthValue) :
    dist (TruthValue.metricDistance a b) trueValue = dist a b := by
  change |((TruthValue.metricDistance a b) : ℝ) - (trueValue : ℝ)| = dist a b
  rw [trueValue_coe, sub_zero, TruthValue.metricDistance_coe, abs_of_nonneg dist_nonneg]

private theorem section_graph_fibres (hstable : HasStableFormulas M)
    (θ : FormulaSchema Γ) (p : OverModel M Γ) (t : OverModel M θ.domain) (v w : TruthValue)
    (hv : (t, v) ∈ realizedGraph (θ.sectionValue p)) (hw : (t, w) ∈ realizedGraph (θ.sectionValue p)) :
    v = w := by
  let value (a : M.Assignment Γ) (b : M.Assignment θ.domain) :=
    θ.formula.value M (fun _ v => v.lookup b) a
  let difference (a : M.Assignment Γ) (bc : M.Assignment θ.domain × M.Assignment θ.domain) :=
    TruthValue.metricDistance (value a bc.1) (value a bc.2)
  let sectionDifference (bc : M.Assignment θ.domain × M.Assignment θ.domain) :=
    TruthValue.metricDistance (θ.sectionValue p bc.1) (θ.sectionValue p bc.2)
  have heq : trueValue = TruthValue.metricDistance v w := by
    apply IsStableRelation.eq_of_finite_approximations difference sectionDifference
      (fun _ => trueValue) trueValue (TruthValue.metricDistance v w) (stable_pair_distances hstable θ)
    · intro k bc ε hε
      let φ : Fin k ⊕ Fin k → ParameterizedFormula L M.Carrier Γ
        | .inl j => θ.formula.reindexParameters (fun _ v => v.lookup (bc j).1)
        | .inr j => θ.formula.reindexParameters (fun _ v => v.lookup (bc j).2)
      obtain ⟨a, ha⟩ := exists_tuple_approximate_formulaValues p φ (half_pos hε)
      refine ⟨a, by rwa [dist_self], fun j => ?_⟩
      have hleft : dist (value a (bc j).1) (θ.sectionValue p (bc j).1) < ε / 2 := by
        simpa only [value, φ, ParameterizedFormula.value_reindexParameters, FormulaSchema.sectionValue]
          using ha (Sum.inl j)
      have hright : dist (value a (bc j).2) (θ.sectionValue p (bc j).2) < ε / 2 := by
        simpa only [value, φ, ParameterizedFormula.value_reindexParameters, FormulaSchema.sectionValue]
          using ha (Sum.inr j)
      exact (dist_metricDistance_le _ _ _ _).trans_lt (by linarith)
    · intro k a ε hε
      let φ (i : Fin k) := θ.transpose.formula.reindexParameters (fun _ v => v.lookup (a i))
      obtain ⟨b, hb, hbval⟩ := exists_near_realizedGraph (θ.sectionValue p) hv φ (half_pos hε)
      obtain ⟨c, hc, hcval⟩ := exists_near_realizedGraph (θ.sectionValue p) hw φ (half_pos hε)
      refine ⟨(b, c), (dist_metricDistance_le _ _ _ _).trans_lt (by linarith), fun i => ?_⟩
      have hf (d : M.Assignment θ.domain) :
          (φ i).value M (fun _ p => p) d = value (a i) d :=
        (ParameterizedFormula.value_reindexParameters _ _ _ _ _).trans (θ.value_transpose (a i) d)
      have hbi := hbval i
      have hci := hcval i
      rw [hf] at hbi hci
      rw [dist_comm] at hci
      change dist (TruthValue.metricDistance (value (a i) b) (value (a i) c)) trueValue < ε
      rw [dist_metricDistance_trueValue]
      exact (dist_triangle _ (t.1 (φ i)) _).trans_lt (by linarith)
  apply dist_eq_zero.mp
  have hc := congrArg Subtype.val heq
  simpa only [trueValue_coe, TruthValue.metricDistance_coe] using hc.symm

/-- Every section of a global type in a stable model is continuous on the parameter type space. -/
theorem FormulaSchema.exists_continuous_section (hstable : HasStableFormulas M)
    (θ : FormulaSchema Γ) (p : OverModel M Γ) :
    ∃ d : C(OverModel M θ.domain, TruthValue), ∀ b,
      d (realizedType M (fun _ a => a) b) = θ.sectionValue p b :=
  exists_continuousMap_of_graph_fibres (θ.sectionValue p) (section_graph_fibres hstable θ p)

/-- In a stable model every complete global type has formula definitions over the model. -/
theorem hasDefinableFormulaSections_of_stable (hstable : HasStableFormulas M) (p : OverModel M Γ) :
    HasDefinableFormulaSections (fun _ a => a) p := by
  intro θ ε hε
  obtain ⟨d, hd⟩ := θ.exists_continuous_section hstable p
  obtain ⟨φ, hφ⟩ := exists_formula_uniformly_close d hε
  refine ⟨φ, fun b => ?_⟩
  simpa only [hd b, formulaEvaluation_apply, realizedType_apply] using hφ (realizedType M (fun _ a => a) b)

section InvariantDefinitions

variable {U : Structure.{u, v, w, x} L} {κ : Cardinal.{max u v w x}}
  {D : ∀ s, Set (U.Carrier s)}

local notation "U₀" => Structure.toPrestructure U
local notation "base" => liftedSubsetParameter U D
local notation "restrictToBase" => parameterRestriction base U₀ (fun _ a => a)

private theorem exists_realizedType_agrees_on_base_and_formula
    (hsat : IsSaturated U₀ κ) (hκ : Cardinal.aleph0 ≤ κ)
    (hD : Cardinal.mk (Σ s, LiftedSubsetNames U D s) < κ)
    (q : OverModel U₀ Γ) (ψ : ParameterizedFormula L (U₀).Carrier Γ) :
    ∃ a : (U₀).Assignment Γ, realizedType U₀ base a = restrictToBase q ∧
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
      refine (ψ.reindex_finiteCodeSchema_restrictFormulaCode U₀ (fun _ p => p)).trans ?_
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

private theorem section_value_eq_of_realizedType_eq
    (hhom : IsStronglyHomogeneous U κ) (hκ : Cardinal.aleph0 ≤ κ)
    (hD : Cardinal.mk (Σ s, LiftedSubsetNames U D s) < κ)
    (θ : FormulaSchema Γ) (p : OverModel U₀ Γ) (hp : IsInvariantOver base p)
    {b c : (U₀).Assignment θ.domain} (h : realizedType U₀ base b = realizedType U₀ base c) :
    θ.sectionValue p b = θ.sectionValue p c := by
  obtain ⟨σ, hfix, hσ⟩ :=
    (tuplesHaveSameTypeOver_iff_exists_automorphism hhom hκ D θ.domain b c hD).mp h
  rw [← hσ, FormulaSchema.sectionValue_mapAssignment]
  exact (hp σ (fun s d => hfix s d.down.1 d.down.2) _).symm

/-- In a stable saturated strongly homogeneous model, definitions of a global invariant type
descend to its small invariance base. -/
theorem hasDefinableFormulaSections_of_invariant_of_stable
    (hstable : HasStableFormulas U₀) (hsat : IsSaturated U₀ κ) (hhom : IsStronglyHomogeneous U κ)
    (hκ : Cardinal.aleph0 ≤ κ) (hD : Cardinal.mk (Σ s, LiftedSubsetNames U D s) < κ)
    {p : OverModel U₀ Γ} (hp : IsInvariantOver base p) :
    HasDefinableFormulaSections base p := by
  intro θ ε hε
  obtain ⟨g, hg⟩ := θ.exists_continuous_section hstable p
  let restriction : C(OverModel U₀ θ.domain, CompleteTypeSpace U₀ base θ.domain) :=
    ⟨restrictToBase, continuous_parameterRestriction base U₀ (fun _ a => a)⟩
  have hquotient : Topology.IsQuotientMap restriction := IsQuotientMap.of_surjective_continuous
    (parameterRestriction_surjective base U₀ (fun _ a => a)) restriction.continuous
  have hfactors : Function.FactorsThrough g restriction := by
    intro s t hst
    by_contra hne
    have hgap := dist_pos.mpr hne
    let η := dist (g s) (g t) / 5
    have hη : 0 < η := div_pos hgap (by norm_num)
    obtain ⟨ψ, hψ⟩ := exists_formula_uniformly_close g hη
    obtain ⟨b, hb, hbψ⟩ := exists_realizedType_agrees_on_base_and_formula hsat hκ hD s ψ
    obtain ⟨c, hc, hcψ⟩ := exists_realizedType_agrees_on_base_and_formula hsat hκ hD t ψ
    have hbc : realizedType U₀ base b = realizedType U₀ base c := hb.trans (hst.trans hc.symm)
    have hgsame : g (realizedType U₀ (fun _ a => a) b) = g (realizedType U₀ (fun _ a => a) c) :=
      (hg b).trans ((section_value_eq_of_realizedType_eq hhom hκ hD θ p hp hbc).trans (hg c).symm)
    have hs := hψ s
    have ht := hψ t
    have hsb := hψ (realizedType U₀ (fun _ a => a) b)
    have htc := hψ (realizedType U₀ (fun _ a => a) c)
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
  have hd (b : (U₀).Assignment θ.domain) : d (realizedType U₀ base b) = θ.sectionValue p b := by
    have h := congrArg (fun f : C(OverModel U₀ θ.domain, TruthValue) =>
      f (realizedType U₀ (fun _ a => a) b)) (hquotient.lift_comp g hfactors)
    change d (restrictToBase (realizedType U₀ (fun _ a => a) b)) = _ at h
    rw [parameterRestriction_realizedType] at h
    exact h.trans (hg b)
  obtain ⟨φ, hφ⟩ := exists_formula_uniformly_close d hε
  refine ⟨φ, fun b => ?_⟩
  simpa only [hd b, formulaEvaluation_apply, realizedType_apply] using hφ (realizedType U₀ base b)

end InvariantDefinitions

end

end ContinuousLogic.CompleteTypeSpace
