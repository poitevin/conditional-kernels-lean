import Axioms2.ModelBandNakano
import Axioms2.PrincipalBandAssembly

/-! The strictly localizable Nakano representation in `prop:direct-global`. -/

namespace Axioms2

open GurarijBanachLattice
open ContinuousLogic Nakano.ContinuousLogic BanachLatticeTheory

noncomputable section

universe v

variable {parameters : LanguageParameters} {interval : WeightedDefect.ExponentInterval}
  {M : Structure.{0, 0, 0, v} (nakanoSignature parameters)}
  (hM : Theory.Models (reconstructionTheory parameters interval) M.toPrestructure)
  [∀ n, CompleteSpace (M.Carrier n)]

local notation "E" => ClosedBallModel.CompletedSeparatedDirectedPoint (modelReduct hM)

local instance modelGlobalBanachLattice : RealBanachLattice E where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

local instance modelGlobalOrder : ConditionallyCompleteLattice E :=
  modelConditionallyCompleteLattice hM

set_option maxHeartbeats 800000 in
/-- Every complete model has a surjective lattice-linear Nakano isometry
on a strictly localizable measure space, preserving its modular. -/
def modelGlobalNakanoRepresentation :
    GlobalNakanoRepresentation.{v, v} E (modelModular hM) interval.lower interval.upper := by
  let C := maximalPrincipalBandCover E
  let R (i : C.Index) := modelPrincipalBandNakanoRepresentation hM (C.generator i) (C.nonneg i)
  exact C.nakanoRepresentation (modelModular hM) (modelModular_zero hM)
    (modelModular_nonneg hM) (fun hd => modelModular_disjoint_add hM hd) R
    (model_disjointSequences_normNull hM) (continuous_modelModular hM)
    (model_norm_le_one_iff_modular_le_one hM) interval.one_le_lower interval.lower_le_upper
    (fun _ => rfl) (fun _ => rfl)

end
end Axioms2
