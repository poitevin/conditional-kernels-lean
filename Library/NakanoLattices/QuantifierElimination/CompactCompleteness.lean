import NakanoLattices.QuantifierElimination.CompactAtomlessSource
import NakanoLattices.QuantifierElimination.CompactQuantifierElimination
import NakanoLattices.Signatures.OriginalBallEmbeddings

/-! Completeness and elementarity for the compact atomless theory. -/

namespace NakanoLattices

open Axioms2 ContinuousLogic GurarijBanachLattice
  Nakano.ContinuousLogic Nakano.ContinuousLogic.NakanoTheory BanachLatticeTheory
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000

section Lattices

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [RealBanachLattice E]
  {L : LanguageParameters} (Θ : E → ℝ≥0∞)
  (hbound : ∀ r (x : ClosedBall E r), (Θ x.1).toReal ≤ modularBound L r)
  (hdiff : ∀ r (x y : ClosedBall E r), |(Θ x.1).toReal - (Θ y.1).toReal| ≤
    ((modularBound L (r + r) : ℝ) / (r : ℕ)) * ‖x.1 - y.1‖)

local notation "P" => (modularLatticeStructure L Θ hbound hdiff).toPrestructure

/-- The closed terms of the modular signature evaluate to zero on the
original lattice balls. -/
theorem modularLatticeStructure_closedTerm_eq_zero
    {r : BallRadius} (t : Term (nakanoSignature L) (Context.empty _) r) :
    (t.realize P (fun i => i.elim0)).1 = 0 := by
  refine Term.rec (motive := fun _ t => (t.realize P (fun i => i.elim0)).1 = 0) ?_ ?_ t
  · intro _ var
    cases var with
    | ofIndex i => exact i.elim0
  · intro _ _ _ symbol args ih
    cases symbol with
    | zero => rfl
    | inclusion => exact ih 0
    | smul c =>
      change (c : ℝ) • (Term.realize P (args 0) (fun i => i.elim0)).1 = 0
      rw [ih 0, smul_zero]
    | add =>
      change (Term.realize P (args 0) (fun i => i.elim0)).1 +
        (Term.realize P (args 1) (fun i => i.elim0)).1 = 0
      rw [ih 0, ih 1, zero_add]
    | inf =>
      change (Term.realize P (args 0) (fun i => i.elim0)).1 ⊓
        (Term.realize P (args 1) (fun i => i.elim0)).1 = 0
      rw [ih 0, ih 1, inf_idem]
    | sup =>
      change (Term.realize P (args 0) (fun i => i.elim0)).1 ⊔
        (Term.realize P (args 1) (fun i => i.elim0)).1 = 0
      rw [ih 0, ih 1, sup_idem]
    | abs =>
      change |(Term.realize P (args 0) (fun i => i.elim0)).1| = 0
      rw [ih 0, abs_zero]

end Lattices

section Sentences

universe v w

variable {K : CompactNakanoRange} {L : LanguageParameters}

@[reducible] private def reconstructedRealBanachLattice {I : WeightedDefect.ExponentInterval}
    {M : Structure.{0, 0, 0, v} (nakanoSignature L)} [∀ r, CompleteSpace (M.Carrier r)]
    (hM : (reconstructionTheory L I).Models M.toPrestructure) :
    RealBanachLattice (modelReduct hM).CompletedSeparatedDirectedPoint where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

/-- In a complete reconstructed model, every closed term is the named zero
of its original sort. -/
theorem model_closedTerm_eq_zero {I : WeightedDefect.ExponentInterval}
    {M : Structure.{0, 0, 0, v} (nakanoSignature L)} [∀ r, CompleteSpace (M.Carrier r)]
    (hM : (reconstructionTheory L I).Models M.toPrestructure)
    {r : BallRadius} (t : Term (nakanoSignature L) (Context.empty _) r) :
    t.realize M.toPrestructure (fun i => i.elim0) =
      M.functionInterpretation (.zero r) (fun i => i.elim0) := by
  letI := reconstructedRealBanachLattice hM
  let J := modelReconstructedModularIsomorphism hM
  let z : Term (nakanoSignature L) (Context.empty _) r :=
    .func (.zero r) (fun i => i.elim0)
  have hz : z.realize M.toPrestructure (fun i => i.elim0) =
      M.functionInterpretation (.zero r) (fun i => i.elim0) := by
    change M.functionInterpretation (.zero r) _ = _
    congr 1
    funext i
    exact i.elim0
  rw [← hz]
  apply (J.bijective r).injective
  rw [J.toEmbedding.realize_term, J.toEmbedding.realize_term]
  have he : J.toEmbedding.mapAssignment (Γ := Context.empty (nakanoSignature L)) (fun i => i.elim0) =
      (fun i : Fin 0 => i.elim0) := funext fun i => i.elim0
  rw [he]
  apply Subtype.ext
  exact modularLatticeStructure_closedTerm_eq_zero (fun x => ENNReal.ofReal (modelModular hM x))
    (modelModular_reconstructedBall_bound hM) (modelModular_reconstructedBall_diff hM) t

/-- Quantifier-free sentence values are fixed by the reconstructed ball
operations and the zero modular, including for incomplete prestructures. -/
theorem reconstruction_quantifierFree_sentenceValue_eq
    {I : WeightedDefect.ExponentInterval}
    {M : Prestructure.{0, 0, 0, v} (nakanoSignature L)}
    {N : Prestructure.{0, 0, 0, w} (nakanoSignature L)}
    (hM : (reconstructionTheory L I).Models M) (hN : (reconstructionTheory L I).Models N)
    (φ : Formula.Sentence (nakanoSignature L)) (hφ : φ.IsQuantifierFree) :
    φ.sentenceValue M = φ.sentenceValue N := by
  let e := M.completionElementaryEmbedding
  let f := N.completionElementaryEmbedding
  let T := reconstructionTheory L I
  have hS : T.Models M.completion.toPrestructure := (e.models_iff T).mp hM
  have hU : T.Models N.completion.toPrestructure := (f.models_iff T).mp hN
  letI : ∀ r, CompleteSpace (M.completion.Carrier r) := fun r =>
    show CompleteSpace (M.CompletedCarrier r) from inferInstance
  letI : ∀ r, CompleteSpace (N.completion.Carrier r) := fun r =>
    show CompleteSpace (N.CompletedCarrier r) from inferInstance
  letI := reconstructedRealBanachLattice hS
  letI := reconstructedRealBanachLattice hU
  let J := modelReconstructedModularIsomorphism hS
  let H := modelReconstructedModularIsomorphism hU
  let PS := (modelReconstructedModularStructure hS).toPrestructure
  let PU := (modelReconstructedModularStructure hU).toPrestructure
  have hunitS (x : (modelReduct hS).CompletedSeparatedDirectedPoint) :
      ‖x‖ ≤ 1 ↔ ENNReal.ofReal (modelModular hS x) ≤ 1 := by
    rw [ENNReal.ofReal_le_one, model_norm_le_one_iff_modular_le_one hS]
  have hunitU (x : (modelReduct hU).CompletedSeparatedDirectedPoint) :
      ‖x‖ ≤ 1 ↔ ENNReal.ofReal (modelModular hU x) ≤ 1 := by
    rw [ENNReal.ofReal_le_one, model_norm_le_one_iff_modular_le_one hU]
  have hclosed :
      φ.realize PU (fun i => i.elim0) = φ.realize PS (fun i => i.elim0) := by
    apply (modularLatticeStructure_quantifierFree_eq_iff_term_modular_eq
      (Γ := Context.empty (nakanoSignature L))
      (fun x => ENNReal.ofReal (modelModular hS x)) (fun x => ENNReal.ofReal (modelModular hU x))
      (modelModular_reconstructedBall_bound hS) (modelModular_reconstructedBall_bound hU)
      (modelModular_reconstructedBall_diff hS) (modelModular_reconstructedBall_diff hU)
      hunitS hunitU
      (fun _ => ENNReal.ofReal_ne_top) (fun _ => ENNReal.ofReal_ne_top)
      (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0)).mpr _ φ hφ
    intro r t
    rw [modularLatticeStructure_closedTerm_eq_zero, modularLatticeStructure_closedTerm_eq_zero,
      modelModular_zero, modelModular_zero]
  change φ.realize M (fun i => i.elim0) = φ.realize N (fun i => i.elim0)
  rw [e.map_formula, f.map_formula, Formula.realize_isomorphism J, Formula.realize_isomorphism H]
  have ha : J.toEmbedding.mapAssignment (Γ := Context.empty (nakanoSignature L))
      (e.mapAssignment (fun i => i.elim0)) = (fun i => i.elim0) := funext fun i => i.elim0
  have hb : H.toEmbedding.mapAssignment (Γ := Context.empty (nakanoSignature L))
      (f.mapAssignment (fun i => i.elim0)) = (fun i => i.elim0) := funext fun i => i.elim0
  rw [ha, hb]
  exact hclosed.symm

/-- Quantifier elimination and the common quantifier-free sentence values
give elementary equivalence of all models of the compact atomless theory. -/
theorem atomlessCompact_elementarilyEquivalent
    {M N : Prestructure.{0, 0, 0, v} (nakanoSignature L)}
    (hM : (atomlessCompactRangeTheory L K).Models M) (hN : (atomlessCompactRangeTheory L K).Models N) :
    ElementarilyEquivalent M N := by
  intro φ
  apply Subtype.ext
  by_contra hne
  let δ := |(φ.sentenceValue M : ℝ) - φ.sentenceValue N|
  have hδ : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨ψ, hψ, hclose⟩ := atomlessCompact_hasUniformQuantifierElimination (K := K) φ (half_pos hδ)
  have hMc : (reconstructionTheory L K.enclosingInterval).Models M :=
    fun c hc => hM c (Or.inl (Or.inl (Or.inl hc)))
  have hNc : (reconstructionTheory L K.enclosingInterval).Models N :=
    fun c hc => hN c (Or.inl (Or.inl (Or.inl hc)))
  have hEq := reconstruction_quantifierFree_sentenceValue_eq hMc hNc ψ hψ
  have hleft : |(ψ.sentenceValue M : ℝ) - φ.sentenceValue M| < δ / 2 :=
    hclose M hM (fun i => i.elim0)
  have hright : |(ψ.sentenceValue N : ℝ) - φ.sentenceValue N| < δ / 2 :=
    hclose N hN (fun i => i.elim0)
  rw [← hEq] at hright
  rw [abs_sub_comm] at hleft
  have htri := abs_sub_le (φ.sentenceValue M : ℝ) (ψ.sentenceValue M : ℝ) (φ.sentenceValue N : ℝ)
  change δ ≤ _ at htri
  linarith

/-- Under the manuscript's language bound the theory has a model and all
its models agree on every sentence. -/
theorem atomlessCompact_complete
    (hL : (2 : ℝ≥0∞) ^ K.upper ≤ (L.k₀ : ℝ≥0∞)) :
    Theory.SatisfiableIn.{0, 0, 0, v} (atomlessCompactRangeTheory L K) ∧
      ∀ M N : Prestructure.{0, 0, 0, v} (nakanoSignature L),
        (atomlessCompactRangeTheory L K).Models M → (atomlessCompactRangeTheory L K).Models N →
          ElementarilyEquivalent M N :=
  ⟨atomlessCompact_satisfiable L K hL, fun _ _ hM hN => atomlessCompact_elementarilyEquivalent hM hN⟩

/-- Every embedding of models of the compact atomless theory is elementary
in the original modular signature. -/
theorem atomlessCompact_embedding_isElementary
    {M N : Prestructure.{0, 0, 0, v} (nakanoSignature L)}
    (hM : (atomlessCompactRangeTheory L K).Models M) (hN : (atomlessCompactRangeTheory L K).Models N)
    (e : Embedding M N) : e.IsElementary :=
  Theory.HasUniformQuantifierElimination.isElementary atomlessCompact_hasUniformQuantifierElimination hM hN e

end Sentences

section LatticeEmbeddings

universe v

variable {E F : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [RealBanachLattice E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [RealBanachLattice F]
  {K : CompactNakanoRange} {L : LanguageParameters}
  (ΘE : E → ℝ≥0∞) (ΘF : F → ℝ≥0∞)
  (hboundE : ∀ r (x : ClosedBall E r), (ΘE x.1).toReal ≤ modularBound L r)
  (hboundF : ∀ r (x : ClosedBall F r), (ΘF x.1).toReal ≤ modularBound L r)
  (hdiffE : ∀ r (x y : ClosedBall E r), |(ΘE x.1).toReal - (ΘE y.1).toReal| ≤
    ((modularBound L (r + r) : ℝ) / (r : ℕ)) * ‖x.1 - y.1‖)
  (hdiffF : ∀ r (x y : ClosedBall F r), |(ΘF x.1).toReal - (ΘF y.1).toReal| ≤
    ((modularBound L (r + r) : ℝ) / (r : ℕ)) * ‖x.1 - y.1‖)

/-- The Chapter 2 ball embedding of a modular-preserving lattice isometry
between compact atomless models is elementary on those balls. -/
theorem atomlessCompact_modularBallEmbedding_isElementary
    (hE : (atomlessCompactRangeTheory L K).Models
      (modularLatticeStructure L ΘE hboundE hdiffE).toPrestructure)
    (hF : (atomlessCompactRangeTheory L K).Models
      (modularLatticeStructure L ΘF hboundF hdiffF).toPrestructure)
    (J : LatticeLinearIsometry E F) (hJ : ∀ x, ΘF (J x) = ΘE x) :
    (modularBallEmbedding ΘE ΘF hboundE hboundF hdiffE hdiffF J hJ).IsElementary :=
  atomlessCompact_embedding_isElementary hE hF _

end LatticeEmbeddings

end
end NakanoLattices
