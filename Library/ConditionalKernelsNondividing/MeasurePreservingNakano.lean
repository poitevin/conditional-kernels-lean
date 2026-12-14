import Axioms2.BandNakano
import Nakano.ContinuousLogic.StandardModel

/-! Pullback along a measure-preserving map in Nakano spaces. -/

namespace ConditionalKernelsNondividing

open Filter GurarijBanachLattice MeasureTheory Nakano.Analysis Nakano.ContinuousLogic
open scoped ENNReal

noncomputable section

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  {μ : Measure Ω} {ν : Measure Y} {π : Y → Ω}
  {p : Exponent Ω} {q : Exponent Y}

/-- An exponent pulled back along a measurable map has the same declared bounds. -/
def pullbackExponent (p : Exponent Ω) (hπ : Measurable π) : Exponent Y where
  lower := p.lower
  upper := p.upper
  one_le_lower := p.one_le_lower
  lower_le_upper := p.lower_le_upper
  toFun := p ∘ π
  measurable_toFun := p.measurable_toFun.comp hπ
  lower_le y := p.lower_le (π y)
  le_upper y := p.le_upper (π y)

/-- Pullback preserves the modular when the map preserves measure and
the target exponent agrees almost everywhere with the pulled-back exponent. -/
theorem modular_compMeasurePreserving (hπ : MeasurePreserving π ν μ)
    (hq : (q : Y → ℝ) =ᵐ[ν] ((p : Ω → ℝ) ∘ π)) (f : Ω →ₘ[μ] ℝ) :
    q.modular ν (f.compMeasurePreserving π hπ) = p.modular μ f := by
  unfold Exponent.modular
  exact (modular_congr_ae hq (AEEqFun.coeFn_compMeasurePreserving f hπ)).trans
    (hπ.lintegral_comp (variablePower_measurable p.measurable_toFun f.measurable p.one_le))

private def pullbackNakanoLinear (hπ : MeasurePreserving π ν μ)
    (hq : (q : Y → ℝ) =ᵐ[ν] ((p : Ω → ℝ) ∘ π)) : p.Space μ →ₗ[ℝ] q.Space ν where
  toFun f := ⟨f.1.compMeasurePreserving π hπ,
    show q.modular ν (f.1.compMeasurePreserving π hπ) < ∞ by
      rw [modular_compMeasurePreserving hπ hq]
      exact f.property⟩
  map_add' f g := by
    apply Subtype.ext
    apply AEEqFun.ext
    let pull := fun x : Ω →ₘ[μ] ℝ => x.compMeasurePreserving π hπ
    change (pull (f.1 + g.1) : Y → ℝ) =ᵐ[ν] (pull f.1 + pull g.1 : Y →ₘ[ν] ℝ)
    filter_upwards [AEEqFun.coeFn_compMeasurePreserving (f.1 + g.1) hπ,
      AEEqFun.coeFn_compMeasurePreserving f.1 hπ, AEEqFun.coeFn_compMeasurePreserving g.1 hπ,
      AEEqFun.coeFn_add (pull f.1) (pull g.1),
      (AEEqFun.coeFn_add f.1 g.1).comp_tendsto hπ.quasiMeasurePreserving.tendsto_ae]
      with y hfg hf hg hlocal hglobal
    change pull f.1 y = f.1 (π y) at hf
    change pull g.1 y = g.1 (π y) at hg
    exact hfg.trans (hglobal.trans (by simpa [hf, hg] using hlocal.symm))
  map_smul' c f := by
    apply Subtype.ext
    apply AEEqFun.ext
    let pull := fun x : Ω →ₘ[μ] ℝ => x.compMeasurePreserving π hπ
    change (pull (c • f.1) : Y → ℝ) =ᵐ[ν] (c • pull f.1 : Y →ₘ[ν] ℝ)
    filter_upwards [AEEqFun.coeFn_compMeasurePreserving (c • f.1) hπ,
      AEEqFun.coeFn_compMeasurePreserving f.1 hπ, AEEqFun.coeFn_smul c (pull f.1),
      (AEEqFun.coeFn_smul c f.1).comp_tendsto hπ.quasiMeasurePreserving.tendsto_ae]
      with y hcf hf hlocal hglobal
    change pull f.1 y = f.1 (π y) at hf
    exact hcf.trans (hglobal.trans (by simpa [hf] using hlocal.symm))

/-- Measure-preserving pullback is a lattice-linear isometry for compatible
exponents, by the same modular unit-ball argument as in `axioms2`. -/
def pullbackNakano (hπ : MeasurePreserving π ν μ)
    (hq : (q : Y → ℝ) =ᵐ[ν] ((p : Ω → ℝ) ∘ π)) : LatticeLinearIsometry (p.Space μ) (q.Space ν) where
  toLinearIsometry :=
    { toLinearMap := pullbackNakanoLinear hπ hq
      norm_map' := Axioms2.norm_map_of_unitBall_iff _ fun f => by
        rw [Exponent.Space.norm_eq_luxemburgGauge, Exponent.Space.norm_eq_luxemburgGauge,
          q.luxemburgGauge_le_one_iff_modular_le_one, p.luxemburgGauge_le_one_iff_modular_le_one]
        change q.modular ν (f.1.compMeasurePreserving π hπ) ≤ 1 ↔ p.modular μ f.1 ≤ 1
        rw [modular_compMeasurePreserving hπ hq] }
  map_latticeAbs' f := by
    apply Subtype.ext
    apply AEEqFun.ext
    let pull := fun x : Ω →ₘ[μ] ℝ => x.compMeasurePreserving π hπ
    change (pull |f.1| : Y → ℝ) =ᵐ[ν] (|pull f.1| : Y →ₘ[ν] ℝ)
    filter_upwards [AEEqFun.coeFn_compMeasurePreserving |f.1| hπ,
      AEEqFun.coeFn_compMeasurePreserving f.1 hπ, AEEqFun.coeFn_abs (pull f.1),
      (AEEqFun.coeFn_abs f.1).comp_tendsto hπ.quasiMeasurePreserving.tendsto_ae]
      with y habs hf hlocal hglobal
    change pull f.1 y = f.1 (π y) at hf
    exact habs.trans (hglobal.trans (by simpa [hf] using hlocal.symm))

theorem ae_pullbackNakano (hπ : MeasurePreserving π ν μ)
    (hq : (q : Y → ℝ) =ᵐ[ν] ((p : Ω → ℝ) ∘ π)) (f : p.Space μ) :
    ((pullbackNakano hπ hq f).1 : Y → ℝ) =ᵐ[ν] ((f.1 : Ω → ℝ) ∘ π) :=
  AEEqFun.coeFn_compMeasurePreserving f.1 hπ

theorem modular_pullbackNakano (hπ : MeasurePreserving π ν μ)
    (hq : (q : Y → ℝ) =ᵐ[ν] ((p : Ω → ℝ) ∘ π)) (f : p.Space μ) :
    q.modular ν (pullbackNakano hπ hq f).1 = p.modular μ f.1 :=
  modular_compMeasurePreserving hπ hq f.1

/-- A modular-preserving lattice-linear isometry gives an embedding of the
canonical many-ball structures. -/
def standardNakanoEmbedding {parameters : LanguageParameters}
    (hp : parameters.Compatible p) (hq : parameters.Compatible q)
    (J : LatticeLinearIsometry (p.Space μ) (q.Space ν))
    (hmod : ∀ f, q.modular ν (J f).1 = p.modular μ f.1) :
    _root_.ContinuousLogic.Embedding
      (standardNakanoStructure parameters p μ hp).toPrestructure
      (standardNakanoStructure parameters q ν hq).toPrestructure := by
  let mapBall (n : BallRadius) (x : ClosedBall (p.Space μ) n) : ClosedBall (q.Space ν) n :=
    ⟨J x.1, (J.norm_map x.1).symm ▸ x.2⟩
  refine { toFun := mapBall, isometry := ?_, map_function := ?_, map_predicate := ?_ }
  · intro n
    apply Isometry.of_dist_eq
    intro x y
    exact J.toLinearIsometry.isometry.dist_eq x.1 y.1
  · intro arity domain codomain symbol a
    change mapBall codomain (standardFunctionInterpretation symbol a) =
      standardFunctionInterpretation symbol (fun i => mapBall (domain i) (a i))
    cases symbol <;> apply Subtype.ext <;>
      simp [standardFunctionInterpretation, mapBall,
        J.map_zero, J.map_smul, J.map_add, J.map_inf, J.map_sup, J.map_latticeAbs]
  · intro arity domain symbol a
    change (Fin arity → BallRadius) at domain
    cases symbol with
    | norm n =>
      apply Subtype.ext
      change ‖(a 0).1‖ / (n : ℕ) = ‖J (a 0).1‖ / (n : ℕ)
      rw [J.norm_map]
    | modular n =>
      apply Subtype.ext
      change p.realModular μ (a 0).1 / modularBound parameters n =
        q.realModular ν (J (a 0).1) / modularBound parameters n
      rw [Exponent.realModular, Exponent.realModular, hmod]

end
end ConditionalKernelsNondividing
