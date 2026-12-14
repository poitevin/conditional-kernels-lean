import NakanoLattices.QuantifierElimination.DisjointFamilies
import NakanoLattices.QuantifierElimination.ModelDecomposition

/-! Modular and formula comparisons of disjoint families in abstract compact-range models. -/

namespace NakanoLattices

open Axioms2 ContinuousLogic GurarijBanachLattice
  Nakano.ContinuousLogic Nakano.ContinuousLogic.NakanoTheory BanachLatticeTheory
open scoped ENNReal

noncomputable section

universe v w

set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K : CompactNakanoRange} {L : LanguageParameters}
  {S : Structure.{0, 0, 0, w} (nakanoSignature L)}
  {M : Structure.{0, 0, 0, v} (nakanoSignature L)}
  [∀ n, CompleteSpace (S.Carrier n)] [∀ n, CompleteSpace (M.Carrier n)]
  (hS : Theory.Models (reconstructionTheory L K.enclosingInterval) S.toPrestructure)
  (hM : Theory.Models (reconstructionTheory L K.enclosingInterval) M.toPrestructure)

local notation "E" => ClosedBallModel.CompletedSeparatedDirectedPoint (modelReduct hS)
local notation "F" => ClosedBallModel.CompletedSeparatedDirectedPoint (modelReduct hM)
local notation "Θ" => fun x => ENNReal.ofReal (modelModular hS x)
local notation "Ψ" => fun y => ENNReal.ofReal (modelModular hM y)

local instance familyComparisonSourceLattice : RealBanachLattice E where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

local instance familyComparisonTargetLattice : RealBanachLattice F where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

private theorem modelModular_sum_of_pairwise {ι : Type*}
    (f : ι → E) (hd : Pairwise fun i j => LatticeDisjoint (f i) (f j)) (s : Finset ι) :
    modelModular hS (∑ i ∈ s, f i) = ∑ i ∈ s, modelModular hS (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [modelModular_zero]
  | @insert i s hi ih =>
    let pieces (j : s) := f j.1
    have hp : Pairwise fun j k => LatticeDisjoint (pieces j) (pieces k) :=
      fun _ _ hjk => hd (fun h => hjk (Subtype.ext h))
    have hdis : LatticeDisjoint (f i) (∑ j ∈ s, f j) := by
      simpa only [pieces, Finset.sum_coe_sort] using
        LatticeDisjoint.sum_right_of_pairwise (f i) pieces hp
          (fun j => hd (fun h => hi (h ▸ j.property))) Finset.univ
    rw [Finset.sum_insert hi, modelModular_disjoint_add hS hdis, ih, Finset.sum_insert hi]

private theorem modelModular_smul_eq_abs_smul (t : ℝ) (x : E) :
    modelModular hS (t • x) = modelModular hS (|t| • x) := by
  have heq : |t • x| = |(|t| • x)| := by
    rw [latticeAbs_smul_real t x, latticeAbs_smul_real |t| x, abs_abs]
  exact le_antisymm (modelModular_mono_abs hS heq.le) (modelModular_mono_abs hS heq.ge)

/-- Matching compact exponent laws of finite positive disjoint families
determine the modular of every real linear combination. -/
theorem modelModular_sum_smul_eq_of_matching_compact_laws
    (CS : PrincipalBandCover E) (CM : PrincipalBandCover F)
    (hSC : Theory.Models (compactContainmentTheory L (CompactContainmentPolynomials.choose K)) S.toPrestructure)
    (hMC : Theory.Models (compactContainmentTheory L (CompactContainmentPolynomials.choose K)) M.toPrestructure)
    {ι : Type*} [Fintype ι] (f : ι → E) (g : ι → F)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hdf : Pairwise fun i j => LatticeDisjoint (f i) (f j))
    (hdg : Pairwise fun i j => LatticeDisjoint (g i) (g j))
    (hlaw : ∀ i, modelOrderProductCompactLaw hS CS (f i) = modelOrderProductCompactLaw hM CM (g i))
    (c : ι → ℝ) :
    modelModular hS (∑ i, c i • f i) = modelModular hM (∑ i, c i • g i) := by
  have hsc : Pairwise fun i j => LatticeDisjoint (c i • f i) (c j • f j) :=
    fun i j hij => LatticeDisjoint.smul (hf i) (hf j) (hdf hij) _ _
  have htc : Pairwise fun i j => LatticeDisjoint (c i • g i) (c j • g j) :=
    fun i j hij => LatticeDisjoint.smul (hg i) (hg j) (hdg hij) _ _
  rw [modelModular_sum_of_pairwise hS _ hsc, modelModular_sum_of_pairwise hM _ htc]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hc : c i = 0
  · rw [hc, zero_smul ℝ (f i), zero_smul ℝ (g i), modelModular_zero hS, modelModular_zero hM]
  · have hp : 0 < |c i| := abs_pos.mpr hc
    rw [modelModular_smul_eq_abs_smul hS, modelModular_smul_eq_abs_smul hM,
      modelOrderProductCompactLaw_scaling hS CS hSC _ hp, modelOrderProductCompactLaw_scaling hM CM hMC _ hp,
      hlaw i]

/-- The unit-ball test for the extended-real form of the reconstructed modular. -/
theorem modelReconstructedModular_unitBall (x : E) : ‖x‖ ≤ 1 ↔ Θ x ≤ 1 := by
  rw [ENNReal.ofReal_le_one, model_norm_le_one_iff_modular_le_one hS]

end
end NakanoLattices
