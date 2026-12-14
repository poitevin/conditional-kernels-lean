import ConditionalKernelsNondividing.BooleanStoneNakano
import GurarijBanachLattice.Foundations.LatticeEmbedding
import Mathlib.Topology.Order.Compact

/-! Nakano spaces specified by an abstract measure algebra and a compact exponent range. -/

namespace NakanoLattices

open ConditionalKernelsNondividing Filter GurarijBanachLattice MeasureTheory Nakano.Analysis Set
open scoped ENNReal

noncomputable section

universe v

structure CompactNakanoRange where
  values : Set ℝ
  compact : IsCompact values
  nonempty : values.Nonempty
  one_le : values ⊆ Ici 1

namespace CompactNakanoRange

def lower (K : CompactNakanoRange) : ℝ := (K.compact.exists_isLeast K.nonempty).choose
def upper (K : CompactNakanoRange) : ℝ := (K.compact.exists_isGreatest K.nonempty).choose

theorem isLeast_lower (K : CompactNakanoRange) : IsLeast K.values K.lower :=
  (K.compact.exists_isLeast K.nonempty).choose_spec

theorem isGreatest_upper (K : CompactNakanoRange) : IsGreatest K.values K.upper :=
  (K.compact.exists_isGreatest K.nonempty).choose_spec

end CompactNakanoRange

/-- The original countable joins, mass, and exponent of a Nakano measure algebra. -/
structure BooleanNakanoData (K : CompactNakanoRange) where
  Events : Type v
  boolean : BooleanAlgebra Events
  countableSup : (ℕ → Events) → Events
  isLUB_countableSup : ∀ a, IsLUB (range a) (countableSup a)
  measure : BooleanSigmaMeasureData Events countableSup
  exponent : IntrinsicRationalScalar Events ⊥ ⊤
  exponent_mem : (booleanStoneUnaryBorelEvaluation countableSup isLUB_countableSup measure
    exponent).value K.values K.compact.isClosed.measurableSet = ⊤

attribute [instance] BooleanNakanoData.boolean

namespace BooleanNakanoData

variable {K : CompactNakanoRange} (B : BooleanNakanoData.{v} K)

abbrev Scalar := IntrinsicRationalScalar B.Events ⊥ ⊤
abbrev stoneMeasure := booleanStoneMeasure B.countableSup B.isLUB_countableSup B.measure
abbrev eventIso := booleanStoneEventOrderIso B.countableSup B.isLUB_countableSup B.measure
abbrev scalarIso := booleanStoneScalarOrderIso B.countableSup B.isLUB_countableSup B.measure
abbrev eventIso_bot := booleanStoneEventOrderIso_bot B.countableSup B.isLUB_countableSup B.measure
abbrev eventIso_top := booleanStoneEventOrderIso_top B.countableSup B.isLUB_countableSup B.measure

theorem mass_eq (a : B.Events) : B.measure.mass a = MeasureAlgebra.mass B.stoneMeasure (B.eventIso a) :=
  (booleanStoneEventOrderIso_mass B.countableSup B.isLUB_countableSup B.measure a).symm

theorem isFinite_stoneMeasure (h : B.measure.mass ⊤ < ∞) : IsFiniteMeasure B.stoneMeasure where
  measure_univ_lt_top := by
    rwa [B.mass_eq, B.eventIso_top, MeasureAlgebra.mass_ofSet] at h

/-- Choose the original exponent representative on its full-measure range and
use the minimum of the same compact set on the exceptional set. -/
def representedExponent : Exponent (BooleanStonePoint B.Events) where
  lower := K.lower
  upper := K.upper
  one_le_lower := K.one_le K.isLeast_lower.1
  lower_le_upper := K.isGreatest_upper.2 K.isLeast_lower.1
  toFun := by
    classical
    exact fun x => if B.scalarIso B.exponent x ∈ K.values then B.scalarIso B.exponent x else K.lower
  measurable_toFun := by
    classical
    exact (B.scalarIso B.exponent).measurable.piecewise
      ((B.scalarIso B.exponent).measurable K.compact.isClosed.measurableSet) measurable_const
  lower_le x := by
    classical
    split_ifs with h
    · exact K.isLeast_lower.2 h
    · exact le_rfl
  le_upper x := by
    classical
    split_ifs with h
    · exact K.isGreatest_upper.2 h
    · exact K.isGreatest_upper.2 K.isLeast_lower.1

theorem representedExponent_mem (x : BooleanStonePoint B.Events) :
    B.representedExponent x ∈ K.values := by
  classical
  change (if B.scalarIso B.exponent x ∈ K.values then B.scalarIso B.exponent x else K.lower) ∈ K.values
  split_ifs with h
  · exact h
  · exact K.isLeast_lower.1

theorem exponent_rep :
    (B.scalarIso B.exponent : BooleanStonePoint B.Events → ℝ) =ᵐ[B.stoneMeasure]
      B.representedExponent := by
  classical
  filter_upwards [booleanStone_scalar_ae_mem_of_value_top B.countableSup
    B.isLUB_countableSup B.measure B.exponent K.compact.isClosed.measurableSet B.exponent_mem] with x hx
  change B.scalarIso B.exponent x =
    if B.scalarIso B.exponent x ∈ K.values then B.scalarIso B.exponent x else K.lower
  rw [if_pos hx]

abbrev modular := booleanStoneNakanoModular B.countableSup B.isLUB_countableSup B.measure
abbrev Space := BooleanStoneNakanoSpace B.countableSup B.isLUB_countableSup B.measure B.exponent
abbrev spaceEquiv :=
  intrinsicNakanoSpaceEquiv B.stoneMeasure B.eventIso B.eventIso_bot B.eventIso_top
    B.measure.mass B.mass_eq B.exponent B.representedExponent B.exponent_rep

instance spaceNormedAddCommGroup : NormedAddCommGroup B.Space := B.spaceEquiv.normedAddCommGroup
instance spaceNormedSpace : NormedSpace ℝ B.Space := B.spaceEquiv.normedSpace ℝ
instance spaceLattice : Lattice B.Space :=
  intrinsicNakanoLattice B.stoneMeasure B.eventIso B.eventIso_bot B.eventIso_top B.measure.mass
    B.mass_eq B.exponent B.representedExponent B.exponent_rep

instance spaceRealBanachLattice : RealBanachLattice B.Space where
  toCompleteSpace := intrinsicNakano_completeSpace B.stoneMeasure B.eventIso B.eventIso_bot
    B.eventIso_top B.measure.mass B.mass_eq B.exponent B.representedExponent B.exponent_rep
  toIsOrderedAddMonoid := intrinsicNakano_isOrderedAddMonoid B.stoneMeasure B.eventIso B.eventIso_bot
    B.eventIso_top B.measure.mass B.mass_eq B.exponent B.representedExponent B.exponent_rep
  toIsOrderedModule := intrinsicNakano_isOrderedModule B.stoneMeasure B.eventIso B.eventIso_bot
    B.eventIso_top B.measure.mass B.mass_eq B.exponent B.representedExponent B.exponent_rep
  toHasSolidNorm := intrinsicNakano_hasSolidNorm B.stoneMeasure B.eventIso B.eventIso_bot
    B.eventIso_top B.measure.mass B.mass_eq B.exponent B.representedExponent B.exponent_rep

/-- The represented coordinates give the chapter's literal Luxemburg norm on the original scalars. -/
theorem norm_eq (x : B.Space) :
    ‖x‖ = booleanStoneNakanoLuxemburgGauge B.countableSup B.isLUB_countableSup B.measure
      x.1 B.exponent :=
  intrinsicNakano_norm_eq B.stoneMeasure B.eventIso B.eventIso_bot B.eventIso_top B.measure.mass
    B.mass_eq B.exponent B.representedExponent B.exponent_rep x

abbrev linearIsometryEquiv :=
  intrinsicNakanoLinearIsometryEquiv B.stoneMeasure B.eventIso B.eventIso_bot B.eventIso_top
    B.measure.mass B.mass_eq B.exponent B.representedExponent B.exponent_rep

abbrev orderIso :=
  intrinsicNakanoOrderIso B.stoneMeasure B.eventIso B.eventIso_bot B.eventIso_top
    B.measure.mass B.mass_eq B.exponent B.representedExponent B.exponent_rep

theorem modular_rep (f : B.Scalar) :
    B.modular f B.exponent = B.representedExponent.modular B.stoneMeasure (B.scalarIso f) :=
  intrinsicNakanoModular_eq B.stoneMeasure B.eventIso B.eventIso_bot B.eventIso_top
    B.measure.mass B.mass_eq B.exponent B.representedExponent B.exponent_rep f

end BooleanNakanoData

end

end NakanoLattices
