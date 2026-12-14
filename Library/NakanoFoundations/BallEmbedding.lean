import GurarijBanachLattice.Foundations.LatticeEmbedding
import Nakano.ContinuousLogic.ManyBall

/-! Restriction of lattice-linear isometries to the many-ball language. -/

namespace NakanoLattices
open ContinuousLogic GurarijBanachLattice Nakano.ContinuousLogic
noncomputable section

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [CompleteSpace E]
  [IsOrderedAddMonoid E] [IsOrderedModule ℝ E] [HasSolidNorm E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [CompleteSpace F]
  [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [HasSolidNorm F]

local notation "M" => ContinuousLogic.Structure.toPrestructure (standardBanachLatticeStructure (E := E))
local notation "N" => ContinuousLogic.Structure.toPrestructure (standardBanachLatticeStructure (E := F))

/-- Restrict a lattice linear isometry to every ball in the norm language. -/
def banachLatticeBallEmbedding (J : LatticeLinearIsometry E F) : Embedding M N := by
  let restrict (n : BallRadius) (x : ClosedBall E n) : ClosedBall F n :=
    ⟨J x.1, (J.norm_map x.1).symm ▸ x.2⟩
  refine ⟨restrict, ?_, ?_, ?_⟩
  · intro n
    apply Isometry.of_dist_eq
    intro x y
    exact J.toLinearIsometry.isometry.dist_eq x.1 y.1
  · intro arity domain codomain symbol args
    change restrict codomain (standardFunctionInterpretation symbol args) =
      standardFunctionInterpretation symbol (fun i => restrict (domain i) (args i))
    cases symbol <;> apply Subtype.ext <;>
      simp [standardFunctionInterpretation, restrict, J.map_zero, J.map_smul,
        J.map_add, J.map_inf, J.map_sup, J.map_latticeAbs]
  · intro arity domain symbol args
    cases symbol with
    | norm n =>
      apply Subtype.ext
      change ‖(args 0).1‖ / (n : ℕ) = ‖J (args 0).1‖ / (n : ℕ)
      rw [J.norm_map]

@[simp]
theorem banachLatticeBallEmbedding_apply_val (J : LatticeLinearIsometry E F)
    (n : BallRadius) (x : ClosedBall E n) :
    (banachLatticeBallEmbedding J n x).1 = J x.1 := rfl

end
end NakanoLattices
