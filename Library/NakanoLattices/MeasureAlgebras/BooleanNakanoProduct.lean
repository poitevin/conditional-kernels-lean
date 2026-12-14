import NakanoLattices.MeasureAlgebras.BooleanNakanoData
import NakanoLattices.MeasureAlgebras.BooleanProduct
import NakanoLattices.MeasureAlgebras.SumEvents
import Axioms2.SigmaNakano
import ConditionalKernelsNondividing.IntrinsicEssentialRange
import ConditionalKernelsNondividing.StrictLocalizationMeasureAlgebra

/-! The product of the original measure algebras, with its sum mass and coordinate exponent. -/

namespace NakanoLattices.BooleanNakanoData

open Axioms2 ConditionalKernelsNondividing Filter MeasureTheory Nakano.Analysis Set
open scoped ENNReal

noncomputable section

universe u v

variable {ι : Type u} {K : CompactNakanoRange} (B : ι → BooleanNakanoData.{v} K)

abbrev ProductEvents := ∀ i, (B i).Events

abbrev productSup (a : ℕ → ProductEvents B) : ProductEvents B :=
  booleanProductSup (fun i => (B i).countableSup) a

theorem isLUB_productSup (a : ℕ → ProductEvents B) : IsLUB (range a) (productSup B a) :=
  isLUB_booleanProductSup (fun i => (B i).isLUB_countableSup) a

/-- The mass of the original product is the sum over all coordinates. -/
def productMeasure : BooleanSigmaMeasureData (ProductEvents B) (productSup B) :=
  booleanProductMeasure (fun i => (B i).measure)

/-- A scalar on the original product has the given rational cuts in each coordinate. -/
def scalarProduct (f : ∀ i, (B i).Scalar) : IntrinsicRationalScalar (ProductEvents B) ⊥ ⊤ :=
  booleanProductScalar f

/-- Restrict an original product scalar to one coordinate of its cut family. -/
def scalarCoordinate (f : IntrinsicRationalScalar (ProductEvents B) ⊥ ⊤) (i : ι) :
    (B i).Scalar := booleanProductScalarCoordinate f i

@[simp] theorem scalarCoordinate_product (f : ∀ i, (B i).Scalar) (i : ι) :
    scalarCoordinate B (scalarProduct B f) i = f i :=
  IntrinsicRationalScalar.ext fun _ => rfl

abbrev fiberMeasure (i : ι) := (B i).stoneMeasure
abbrev sumMeasure := SigmaMeasure.measure (fiberMeasure B)
abbrev fiberPoints (i : ι) := BooleanStonePoint (B i).Events

local notation "Ω" => fiberPoints B
local notation "ν" => sumMeasure B
local notation "μ" => fiberMeasure B

private def fromSumEventIso : MeasureAlgebra ν ≃o ProductEvents B :=
  (sumEventOrderIso μ).trans
    { toEquiv := Equiv.piCongrRight fun i => ((B i).eventIso).symm.toEquiv
      map_rel_iff' := fun {_ _} => forall_congr' fun i => ((B i).eventIso).symm.le_iff_le }

def sumEventIso : ProductEvents B ≃o MeasureAlgebra ν := (fromSumEventIso B).symm

private theorem sumEventIso_section (a : ProductEvents B) (i : ι) :
    sumEventOrderIso μ (sumEventIso B a) i = (B i).eventIso (a i) := by
  have h := congrFun ((fromSumEventIso B).apply_symm_apply a) i
  exact ((B i).eventIso.symm_apply_eq).mp h

theorem sumEventIso_bot : sumEventIso B ⊥ = MeasureAlgebra.ofSet ν ∅ MeasurableSet.empty := by
  apply (sumEventOrderIso μ).injective
  funext i
  rw [sumEventIso_section, sumEventOrderIso_ofSet]
  exact (B i).eventIso_bot

theorem sumEventIso_top : sumEventIso B ⊤ = MeasureAlgebra.ofSet ν univ MeasurableSet.univ := by
  apply (sumEventOrderIso μ).injective
  funext i
  rw [sumEventIso_section, sumEventOrderIso_ofSet]
  exact (B i).eventIso_top

theorem productMass_eq (a : ProductEvents B) :
    (productMeasure B).mass a = MeasureAlgebra.mass ν (sumEventIso B a) := by
  rw [sumEventOrderIso_mass μ]
  exact tsum_congr fun i => by rw [sumEventIso_section, ← (B i).mass_eq]

abbrev sumScalarIso :=
  intrinsicScalarRepresentation ν (sumEventIso B) (sumEventIso_bot B) (sumEventIso_top B)

theorem fiber_sumScalarIso_cut (f : IntrinsicRationalScalar (ProductEvents B) ⊥ ⊤)
    (i : ι) (r : ℚ) :
    ((B i).scalarIso.symm (SigmaMeasure.fiber μ i (sumScalarIso B f))).cut r = f.cut r i := by
  let F := sumScalarIso B f
  have h := intrinsicScalarRepresentation_cut ν (sumEventIso B)
    (sumEventIso_bot B) (sumEventIso_top B) f r
  have hsection := congrFun (congrArg (sumEventOrderIso μ) h) i
  rw [sumEventIso_section, sumEventOrderIso_ofSet] at hsection
  let g := (B i).scalarIso.symm (SigmaMeasure.fiber μ i F)
  have hlocal := intrinsicScalarRepresentation_cut (μ i) (B i).eventIso
    (B i).eventIso_bot (B i).eventIso_top g r
  change (B i).eventIso (g.cut r) =
    MeasureAlgebra.ofSet (μ i) ((B i).scalarIso g ⁻¹' Ioi (r : ℝ)) _ at hlocal
  apply (B i).eventIso.injective
  change (B i).eventIso (g.cut r) = _
  rw [hlocal, hsection]
  have hAE : ((B i).scalarIso g : Ω i → ℝ) =ᵐ[μ i] fun x => F ⟨i, x⟩ := by
    simpa only [g, OrderIso.apply_symm_apply] using SigmaMeasure.ae_fiber μ i F
  exact (MeasureAlgebra.ofSet_eq_iff _ _ _).mpr (hAE.mono
    fun _ hω => congrArg (fun t : ℝ => t ∈ Ioi (r : ℝ)) hω)

theorem productExponent_rep :
    (sumScalarIso B (scalarProduct B (fun i => (B i).exponent)) : Sigma Ω → ℝ) =ᵐ[ν]
      fun x => (B x.1).representedExponent x.2 := by
  let p := scalarProduct B (fun i => (B i).exponent)
  let F := sumScalarIso B p
  have hmeas : Measurable (fun x : Sigma Ω => (B x.1).representedExponent x.2) :=
    SigmaMeasure.measurable_iff.mpr fun i => (B i).representedExponent.measurable_toFun
  apply (SigmaMeasure.ae_iff μ (measurableSet_eq_fun F.measurable hmeas)).mpr
  intro i
  have hf : SigmaMeasure.fiber μ i F = (B i).scalarIso (B i).exponent := by
    apply (B i).scalarIso.symm.injective
    rw [OrderIso.symm_apply_apply]
    exact IntrinsicRationalScalar.ext (fiber_sumScalarIso_cut B p i)
  exact (SigmaMeasure.ae_fiber μ i F).symm.trans (hf ▸ (B i).exponent_rep)

private theorem productExponent_mem :
    (booleanStoneUnaryBorelEvaluation (productSup B) (isLUB_productSup B) (productMeasure B)
      (scalarProduct B fun i => (B i).exponent)).value K.values K.compact.isClosed.measurableSet = ⊤ := by
  unfold booleanStoneUnaryBorelEvaluation
  rw [intrinsicUnaryBorelEvaluation_independent _ _ _ _ _ ν (sumEventIso B)
    (sumEventIso_bot B) (sumEventIso_top B)]
  change (sumEventIso B).symm (MeasureAlgebra.ofSet ν
    ((sumScalarIso B (scalarProduct B fun i => (B i).exponent) : Sigma Ω → ℝ) ⁻¹' K.values) _) = ⊤
  apply (sumEventIso B).injective
  rw [OrderIso.apply_symm_apply, sumEventIso_top]
  apply (MeasureAlgebra.ofSet_eq_iff _ _ _).mpr
  filter_upwards [productExponent_rep B] with x hx
  refine propext ⟨fun _ => mem_univ x, fun _ => ?_⟩
  change sumScalarIso B (scalarProduct B fun i => (B i).exponent) x ∈ K.values
  rw [hx]
  exact (B x.1).representedExponent_mem x.2

/-- The event type, mass, and exponent are the original product, its sum mass,
and the original coordinate exponents. -/
def product : BooleanNakanoData.{max u v} K where
  Events := ProductEvents B
  boolean := inferInstance
  countableSup := productSup B
  isLUB_countableSup := isLUB_productSup B
  measure := productMeasure B
  exponent := scalarProduct B fun i => (B i).exponent
  exponent_mem := productExponent_mem B

theorem product_localizable (hfin : ∀ i, (B i).measure.mass ⊤ < ∞) :
    (∀ A : Set (ProductEvents B), ∃ a, IsLUB A a) ∧
    ∀ a : ProductEvents B, a ≠ ⊥ → ∃ b, b ≤ a ∧ b ≠ ⊥ ∧ (productMeasure B).mass b < ∞ := by
  letI (i : ι) := (B i).isFinite_stoneMeasure (hfin i)
  let D := SigmaMeasure.strictLocalization μ
  letI := strictLocalizationCompleteBooleanAlgebra D
  let e := sumEventIso B
  constructor
  · intro A
    refine ⟨e.symm (sSup (e '' A)), e.isLUB_image'.mp ?_⟩
    rw [e.apply_symm_apply]
    exact isLUB_sSup _
  · intro a ha
    have hne := fun hz : e a = ⊥ => ha (e.injective (hz.trans e.map_bot.symm))
    obtain ⟨b, hba, hb, hfin⟩ := strictLocalizationBooleanSigmaMeasureData_semifinite D _ hne
    have hm := productMass_eq B (e.symm b)
    change _ = MeasureAlgebra.mass ν (e (e.symm b)) at hm
    rw [e.apply_symm_apply] at hm
    exact ⟨e.symm b, e.symm_apply_le.mpr hba,
      fun hz => hb (by rw [← e.apply_symm_apply b, hz, e.map_bot]), hm ▸ hfin⟩

end

end NakanoLattices.BooleanNakanoData
