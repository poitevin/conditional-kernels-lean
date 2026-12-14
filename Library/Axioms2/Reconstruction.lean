import Axioms2.ModelGlobalNakano

/-! Reconstruction of complete models from the five axiom families. -/

namespace Axioms2

open ContinuousLogic MeasureTheory Set GurarijBanachLattice Nakano.Analysis
open Nakano.ContinuousLogic Nakano.ContinuousLogic.NakanoTheory BanachLatticeTheory
open scoped ENNReal

noncomputable section

section ClosedBalls

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
  (J : LatticeLinearIsometry E F)

private def mapClosedBall (n : BallRadius) (a : ClosedBall E n) : ClosedBall F n :=
  ⟨J a.1, (J.norm_map a.1).symm ▸ a.2⟩

variable [IsOrderedAddMonoid E] [HasSolidNorm E] [IsOrderedAddMonoid F] [HasSolidNorm F]

private theorem mapClosedBall_function {arity : ℕ} {domain : Fin arity → BallRadius}
    {codomain : BallRadius} (symbol : BanachLatticeFunction domain codomain)
    (a : Assignment (L := banachLatticeSignature) (ClosedBall E) domain) :
    mapClosedBall J codomain (standardFunctionInterpretation symbol a) =
      standardFunctionInterpretation symbol (fun i => mapClosedBall J (domain i) (a i)) := by
  cases symbol <;> apply Subtype.ext <;>
    simp [standardFunctionInterpretation, mapClosedBall,
      J.map_zero, J.map_smul, J.map_add, J.map_inf, J.map_sup, J.map_latticeAbs]

end ClosedBalls

universe v

section Identification

variable {parameters : LanguageParameters} {interval : WeightedDefect.ExponentInterval}
  {M : Structure.{0, 0, 0, v} (nakanoSignature parameters)}
  (hM : Theory.Models (reconstructionTheory parameters interval) M.toPrestructure)
  [hcomplete : ∀ n, CompleteSpace (M.Carrier n)]

set_option maxHeartbeats 1000000 in
/-- The global isometry induces an isomorphism of the original many-ball
structure with the canonical Nakano structure, including the modular predicate. -/
def modelCanonicalNakanoIsomorphism
    (hparameters : let R := modelGlobalNakanoRepresentation hM
      @LanguageParameters.Compatible _ R.measurable parameters R.exponent) :
    let R := modelGlobalNakanoRepresentation hM
    Isomorphism M.toPrestructure
      (@standardNakanoStructure _ R.measurable parameters R.exponent R.measure hparameters).toPrestructure := by
  let A := modelReduct hM
  letI : ∀ n, CompleteSpace (A.model.Carrier n) := hcomplete
  let E := A.CompletedSeparatedDirectedPoint
  let R := modelGlobalNakanoRepresentation hM
  letI := R.measurable
  let f := A.reconstructionIsomorphism
  let J := R.map
  let S := (standardNakanoStructure parameters R.exponent R.measure hparameters).toPrestructure
  let T (n : BallRadius) (a : M.Carrier n) : S.Carrier n := mapClosedBall J n (f n a)
  have hreal (x : E) : R.exponent.realModular R.measure (J x) = modelModular hM x := by
    simpa only [ENNReal.toReal_ofReal (modelModular_nonneg hM x)] using
      congrArg ENNReal.toReal (R.modular_eq x)
  change Isomorphism M.toPrestructure S
  have hIso (n : BallRadius) : Isometry (T n) := by
    apply Isometry.of_dist_eq
    intro a b
    change dist (J (f n a).1) (J (f n b).1) = dist a b
    rw [J.toLinearIsometry.isometry.dist_eq]
    exact (f.toEmbedding.isometry n).dist_eq a b
  refine
    { toEmbedding :=
        { toFun := T
          isometry := hIso
          map_function := ?_
          map_predicate := ?_ }
      bijective := ?_ }
  · intro arity domain codomain symbol a
    change mapClosedBall J codomain
        (f codomain (A.model.functionInterpretation symbol a)) = _
    rw [f.toEmbedding.map_function]
    exact mapClosedBall_function J symbol (f.toEmbedding.mapAssignment a)
  · intro arity domain symbol a
    change (Fin arity → BallRadius) at domain
    cases symbol with
    | norm n =>
      apply Subtype.ext
      change (M.predicateInterpretation (.norm n) a : ℝ) = ‖J (f n (a 0)).1‖ / (n : ℕ)
      rw [J.norm_map]
      exact congrArg Subtype.val (f.toEmbedding.map_predicate (.norm n) a)
    | modular n =>
      apply Subtype.ext
      change (M.predicateInterpretation (.modular n) a : ℝ) =
        R.exponent.realModular R.measure (J (f n (a 0)).1) / modularBound parameters n
      rw [hreal]
      change _ = modelModular hM (A.ballToCompletedSeparatedDirectedPoint n (a 0)) / _
      rw [modelModular_ball, rawModularValue, mul_div_cancel_left₀ _ (by
        exact_mod_cast (modularBound_pos parameters n).ne')]
      have ha : (fun _ : Fin 1 => a 0) = a := by
        funext i
        fin_cases i
        rfl
      rw [ha]
  · intro n
    constructor
    · intro a b hab
      apply M.eq_of_nndist_eq_zero
      rw [← (hIso n).nndist_eq, hab, nndist_self]
    · intro y
      obtain ⟨x, hx⟩ := R.surjective y.1
      let xBall : ClosedBall E n := ⟨x, by rw [← J.norm_map x, hx]; exact y.2⟩
      obtain ⟨a, ha⟩ := (f.bijective n).surjective xBall
      exact ⟨a, Subtype.ext (show J (f n a).1 = y.1 by rw [ha]; exact hx)⟩

end Identification

/-- A presentation over a strictly localizable measure space with exponent
in the enclosing interval and the original many-ball modular predicate. -/
def HasNakanoPresentation (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval)
    (M : Structure.{0, 0, 0, v} (nakanoSignature parameters)) : Prop :=
  ∃ (Ω : Type v) (m : MeasurableSpace Ω) (μ : @Measure Ω m) (p : @Exponent Ω m),
    letI := m
    ∃ _ : StrictLocalization.{v, v} μ,
      ∃ hparameters : parameters.Compatible p,
        interval.Contains p ∧ Nonempty (Isomorphism M.toPrestructure
          (standardNakanoStructure parameters p μ hparameters).toPrestructure)

/-- Complete models of the five reconstruction families are precisely the
many-ball Nakano structures with exponent in the enclosing interval. -/
theorem models_reconstructionTheory_iff_hasNakanoPresentation
    {parameters : LanguageParameters} {interval : WeightedDefect.ExponentInterval}
    (hbound : (2 : ℝ≥0∞) ^ interval.upper ≤ (parameters.k₀ : ℝ≥0∞))
    (M : Structure.{0, 0, 0, v} (nakanoSignature parameters))
    [∀ n, CompleteSpace (M.Carrier n)] :
    Theory.Models (reconstructionTheory parameters interval) M.toPrestructure ↔
      HasNakanoPresentation parameters interval M := by
  constructor
  · intro hM
    let R := modelGlobalNakanoRepresentation hM
    letI := R.measurable
    have hp : parameters.Compatible R.exponent := by
      change (2 : ℝ≥0∞) ^ R.exponent.upper ≤ (parameters.k₀ : ℝ≥0∞)
      rw [R.upper_eq]
      exact hbound
    have hi : interval.Contains R.exponent := by
      unfold WeightedDefect.ExponentInterval.Contains
      rw [R.lower_eq, R.upper_eq]
      exact ⟨le_rfl, le_rfl⟩
    exact ⟨R.carrier, R.measurable, R.measure, R.exponent, R.localization, hp, hi,
      ⟨modelCanonicalNakanoIsomorphism hM hp⟩⟩
  · rintro ⟨Ω, m, μ, p, _, hp, hi, ⟨f⟩⟩
    letI := m
    exact ((ElementaryEmbedding.ofIsomorphism f).models_iff _).mpr
      (standard_models_reconstructionTheory parameters interval p μ hp hi)

end
end Axioms2
