import NakanoFoundations.BallEmbedding
import ConditionalKernelsNondividing.StandardNakanoReductMorphism
import NakanoLattices.Signatures.ManyBall

/-! Embeddings between the actual many-ball structures, obtained by restricting
or gluing maps on the original real Banach lattices. -/

namespace NakanoLattices

open ContinuousLogic ConditionalKernelsNondividing GurarijBanachLattice Nakano.ContinuousLogic
open scoped ENNReal

noncomputable section

section ModularBallEmbeddings

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [RealBanachLattice E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [RealBanachLattice F]
  {L : LanguageParameters}
  (ΘE : E → ℝ≥0∞) (ΘF : F → ℝ≥0∞)
  (hboundE : ∀ n (x : ClosedBall E n), (ΘE x.1).toReal ≤ modularBound L n)
  (hboundF : ∀ n (x : ClosedBall F n), (ΘF x.1).toReal ≤ modularBound L n)
  (hdiffE : ∀ n (x y : ClosedBall E n), |(ΘE x.1).toReal - (ΘE y.1).toReal| ≤
    ((modularBound L (n + n) : ℝ) / (n : ℕ)) * ‖x.1 - y.1‖)
  (hdiffF : ∀ n (x y : ClosedBall F n), |(ΘF x.1).toReal - (ΘF y.1).toReal| ≤
    ((modularBound L (n + n) : ℝ) / (n : ℕ)) * ‖x.1 - y.1‖)

local notation "M" => Structure.toPrestructure (modularLatticeStructure L ΘE hboundE hdiffE)
local notation "N" => Structure.toPrestructure (modularLatticeStructure L ΘF hboundF hdiffF)
local notation "M₀" => Structure.toPrestructure (standardBanachLatticeStructure (E := E))
local notation "N₀" => Structure.toPrestructure (standardBanachLatticeStructure (E := F))

/-- The literal norm-language reduct keeps the same balls and sort maps. -/
def normBallEmbeddingOfModularBallEmbedding (e : Embedding M N) : Embedding M₀ N₀ where
  toFun := e.toFun
  isometry := e.isometry
  map_function := e.map_function
  map_predicate := by
    intro _ _ symbol args
    cases symbol with
    | norm n => exact e.map_predicate (.norm n) args

/-- Restrict a modular-preserving lattice linear isometry to the modular balls. -/
def modularBallEmbedding (J : LatticeLinearIsometry E F) (hmod : ∀ x, ΘF (J x) = ΘE x) :
    Embedding M N where
  toFun := (banachLatticeBallEmbedding J).toFun
  isometry := (banachLatticeBallEmbedding J).isometry
  map_function := (banachLatticeBallEmbedding J).map_function
  map_predicate := by
    intro _ _ symbol args
    cases symbol with
    | norm n => exact (banachLatticeBallEmbedding J).map_predicate (.norm n) args
    | modular n =>
        apply Subtype.ext
        change (ΘE (args 0).1).toReal / (modularBound L n : ℝ) =
          (ΘF (J (args 0).1)).toReal / (modularBound L n : ℝ)
        rw [hmod]

@[simp]
theorem modularBallEmbedding_apply_val (J : LatticeLinearIsometry E F)
    (hmod : ∀ x, ΘF (J x) = ΘE x) (n : BallRadius) (x : ClosedBall E n) :
    (modularBallEmbedding ΘE ΘF hboundE hboundF hdiffE hdiffF J hmod n x).1 = J x.1 := rfl

/-- Glue the modular ball maps using the same inclusions and lattice operations
as in the norm language. -/
def latticeIsometryOfModularBallEmbedding (e : Embedding M N) : LatticeLinearIsometry E F :=
  latticeIsometryOfBanachLatticeBallEmbedding (E := E) (F := F)
    (normBallEmbeddingOfModularBallEmbedding ΘE ΘF hboundE hboundF hdiffE hdiffF e)

local notation "glue" => latticeIsometryOfModularBallEmbedding ΘE ΘF hboundE hboundF hdiffE hdiffF

theorem latticeIsometryOfModularBallEmbedding_apply_ball (e : Embedding M N)
    (n : BallRadius) (x : ClosedBall E n) : glue e x.1 = (e n x).1 :=
  latticeIsometryOfBanachLatticeBallEmbedding_apply_ball (E := E) (F := F)
    (normBallEmbeddingOfModularBallEmbedding ΘE ΘF hboundE hboundF hdiffE hdiffF e) n x

/-- On a ball, cancel the common normalizer in the modular predicate. Finiteness
recovers equality of the original extended-valued modulars. -/
theorem modular_latticeIsometryOfModularBallEmbedding (e : Embedding M N)
    (hfiniteE : ∀ x, ΘE x ≠ ∞) (hfiniteF : ∀ x, ΘF x ≠ ∞) (x : E) :
    ΘF (glue e x) = ΘE x := by
  obtain ⟨n, hn⟩ := exists_ballRadius_ge ‖x‖
  let x' : ClosedBall E n := ⟨x, hn⟩
  have h := congrArg (fun t : TruthValue => (t : ℝ))
    (e.map_predicate (.modular n) (fun _ => x'))
  change (ΘE x).toReal / (modularBound L n : ℝ) =
    (ΘF (e n x').1).toReal / (modularBound L n : ℝ) at h
  have hM : (modularBound L n : ℝ) ≠ 0 := by
    exact_mod_cast (modularBound_pos L n).ne'
  rw [show glue e x = (e n x').1 from
    latticeIsometryOfModularBallEmbedding_apply_ball ΘE ΘF hboundE hboundF hdiffE hdiffF e n x']
  exact (ENNReal.toReal_eq_toReal_iff' (hfiniteF _) (hfiniteE _)).mp
    ((div_left_inj' hM).mp h).symm

end ModularBallEmbeddings

namespace BooleanNakanoData

universe u v

variable {K K' : CompactNakanoRange} (B : BooleanNakanoData.{u} K) (C : BooleanNakanoData.{v} K')

/-- The norm signature uses the closed balls of the original lattice alone. -/
abbrev originalNormBallStructure : Structure banachLatticeSignature :=
  standardBanachLatticeStructure (E := B.Space)

variable {L : LanguageParameters} (hB : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
  (hC : (2 : ℝ≥0∞) ^ K'.upper ≤ L.k₀)

local notation "M" => Structure.toPrestructure (B.originalBallStructure L hB)
local notation "N" => Structure.toPrestructure (C.originalBallStructure L hC)
local notation "M₀" => Structure.toPrestructure B.originalNormBallStructure
local notation "N₀" => Structure.toPrestructure C.originalNormBallStructure

/-- The norm-language correspondence in Proposition 2.8, on the original spaces. -/
abbrev originalLatticeIsometryOfNormEmbedding (e : Embedding M₀ N₀) :
    LatticeLinearIsometry B.Space C.Space :=
  latticeIsometryOfBanachLatticeBallEmbedding (E := B.Space) (F := C.Space) e

theorem originalLatticeIsometryOfNormEmbedding_apply_ball (e : Embedding M₀ N₀)
    (n : BallRadius) (x : ClosedBall B.Space n) :
    B.originalLatticeIsometryOfNormEmbedding C e x.1 = (e n x).1 :=
  latticeIsometryOfBanachLatticeBallEmbedding_apply_ball (E := B.Space) (F := C.Space) e n x

/-- The ball restrictions of a lattice isometry in the original norm language. -/
abbrev originalNormEmbeddingOfLatticeIsometry (J : LatticeLinearIsometry B.Space C.Space) :
    Embedding M₀ N₀ :=
  banachLatticeBallEmbedding J

@[simp]
theorem originalNormEmbeddingOfLatticeIsometry_apply_ball (J : LatticeLinearIsometry B.Space C.Space)
    (n : BallRadius) (x : ClosedBall B.Space n) :
    (B.originalNormEmbeddingOfLatticeIsometry C J n x).1 = J x.1 := rfl

/-- The lattice isometry induced by the original modular ball embedding. -/
def originalLatticeIsometryOfModularEmbedding (e : Embedding M N) :
    LatticeLinearIsometry B.Space C.Space :=
  latticeIsometryOfModularBallEmbedding B.cutModular C.cutModular
    (B.cutModular_toReal_le_modularBound L hB) (C.cutModular_toReal_le_modularBound L hC)
    (B.abs_cutModular_toReal_sub_le_on_ball L hB) (C.abs_cutModular_toReal_sub_le_on_ball L hC) e

theorem originalLatticeIsometryOfModularEmbedding_apply_ball (e : Embedding M N)
    (n : BallRadius) (x : ClosedBall B.Space n) :
    B.originalLatticeIsometryOfModularEmbedding C hB hC e x.1 = (e n x).1 :=
  latticeIsometryOfModularBallEmbedding_apply_ball B.cutModular C.cutModular
    (B.cutModular_toReal_le_modularBound L hB) (C.cutModular_toReal_le_modularBound L hC)
    (B.abs_cutModular_toReal_sub_le_on_ball L hB) (C.abs_cutModular_toReal_sub_le_on_ball L hC) e n x

theorem modular_originalLatticeIsometryOfModularEmbedding (e : Embedding M N) (x : B.Space) :
    C.modular (B.originalLatticeIsometryOfModularEmbedding C hB hC e x).1 C.exponent =
      B.modular x.1 B.exponent := by
  have h := modular_latticeIsometryOfModularBallEmbedding B.cutModular C.cutModular
    (B.cutModular_toReal_le_modularBound L hB) (C.cutModular_toReal_le_modularBound L hC)
    (B.abs_cutModular_toReal_sub_le_on_ball L hB) (C.abs_cutModular_toReal_sub_le_on_ball L hC) e
    (fun x => by rw [B.cutModular_eq]; exact x.2.ne)
    (fun x => by rw [C.cutModular_eq]; exact x.2.ne) x
  simpa only [B.cutModular_eq, C.cutModular_eq] using h

/-- A modular-preserving lattice isometry restricts to an original modular embedding. -/
def originalModularEmbeddingOfLatticeIsometry (J : LatticeLinearIsometry B.Space C.Space)
    (hmod : ∀ x, C.modular (J x).1 C.exponent = B.modular x.1 B.exponent) : Embedding M N :=
  modularBallEmbedding B.cutModular C.cutModular
    (B.cutModular_toReal_le_modularBound L hB) (C.cutModular_toReal_le_modularBound L hC)
    (B.abs_cutModular_toReal_sub_le_on_ball L hB) (C.abs_cutModular_toReal_sub_le_on_ball L hC) J
    (fun x => by simpa only [B.cutModular_eq, C.cutModular_eq] using hmod x)

@[simp]
theorem originalModularEmbeddingOfLatticeIsometry_apply_ball (J : LatticeLinearIsometry B.Space C.Space)
    (hmod : ∀ x, C.modular (J x).1 C.exponent = B.modular x.1 B.exponent)
    (n : BallRadius) (x : ClosedBall B.Space n) :
    (B.originalModularEmbeddingOfLatticeIsometry C hB hC J hmod n x).1 = J x.1 := rfl

end BooleanNakanoData

end
end NakanoLattices
