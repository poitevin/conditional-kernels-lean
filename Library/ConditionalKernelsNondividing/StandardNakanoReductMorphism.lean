import NakanoFoundations.BallEmbedding
import ConditionalKernelsNondividing.StandardNakanoMorphism
import ConditionalKernelsNondividing.NakanoReductLanguage

/-! A genuine norm-only many-ball embedding induces an actual ambient
lattice-linear isometry. No modular predicate is present in the hypothesis. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic GurarijBanachLattice MeasureTheory Nakano.Analysis Nakano.ContinuousLogic

noncomputable section

section BanachLatticeBalls

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [CompleteSpace E]
  [IsOrderedAddMonoid E] [IsOrderedModule ℝ E] [HasSolidNorm E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [CompleteSpace F]
  [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [HasSolidNorm F]

local notation "M" => ContinuousLogic.Structure.toPrestructure (standardBanachLatticeStructure (E := E))
local notation "N" => ContinuousLogic.Structure.toPrestructure (standardBanachLatticeStructure (E := F))

export NakanoLattices (banachLatticeBallEmbedding banachLatticeBallEmbedding_apply_val)

private def normEmbeddingValue
    (e : Embedding M N)
    (x : E) : F := by
  let n := Classical.choose (exists_ballRadius_ge ‖x‖)
  let x' : ClosedBall E n := ⟨x, Classical.choose_spec (exists_ballRadius_ge ‖x‖)⟩
  exact (e n x').1

variable (e : Embedding (standardBanachLatticeStructure (E := E)).toPrestructure
  (standardBanachLatticeStructure (E := F)).toPrestructure)

include e

local notation "EVal" => normEmbeddingValue (E := E) (F := F) e

private theorem normEmbedding_ballInclusion {n m : BallRadius} (hnm : n ≤ m)
    (x : ClosedBall E n) :
    (e m (ballInclusion hnm x)).1 = (e n x).1 :=
  congrArg Subtype.val (e.map_function (.inclusion hnm) (fun _ => x))

private theorem normEmbeddingValue_eq {n : BallRadius} (x : ClosedBall E n) :
    EVal x.1 = (e n x).1 := by
  let m := Classical.choose (exists_ballRadius_ge ‖x.1‖)
  let y : ClosedBall E m := ⟨x.1, Classical.choose_spec (exists_ballRadius_ge ‖x.1‖)⟩
  change (e m y).1 = (e n x).1
  rcases le_total m n with h | h
  · exact (normEmbedding_ballInclusion (E := E) (F := F) e h y).symm
  · exact normEmbedding_ballInclusion (E := E) (F := F) e h x

local notation "EVal_eq" => normEmbeddingValue_eq (E := E) (F := F) e

private theorem normEmbeddingValue_isometry : Isometry EVal := by
  apply Isometry.of_dist_eq
  intro x y
  obtain ⟨n, hn⟩ := exists_ballRadius_ge (max ‖x‖ ‖y‖)
  let x' : ClosedBall E n := ⟨x, (le_max_left _ _).trans hn⟩
  let y' : ClosedBall E n := ⟨y, (le_max_right _ _).trans hn⟩
  rw [show EVal x = (e n x').1 from EVal_eq x',
    show EVal y = (e n y').1 from EVal_eq y']
  exact (e.isometry n).dist_eq x' y'

private theorem normEmbeddingValue_add (x y : E) : EVal (x + y) = EVal x + EVal y := by
  obtain ⟨n, hn⟩ := exists_ballRadius_ge (max ‖x‖ ‖y‖)
  let x' : ClosedBall E n := ⟨x, (le_max_left _ _).trans hn⟩
  let y' : ClosedBall E n := ⟨y, (le_max_right _ _).trans hn⟩
  let xy : Assignment (L := banachLatticeSignature) (ClosedBall E) ![n, n] :=
    Fin.cons x' (Fin.cons y' (fun i => Fin.elim0 i))
  have h := congrArg Subtype.val (e.map_function (.add n) xy)
  change (e (n + n) (ballAdd n xy)).1 = (e n x').1 + (e n y').1 at h
  calc
    EVal (x + y) = (e (n + n) (ballAdd n xy)).1 := EVal_eq (ballAdd n xy)
    _ = (e n x').1 + (e n y').1 := h
    _ = EVal x + EVal y := congrArg₂ (· + ·) (EVal_eq x').symm (EVal_eq y').symm

private theorem normEmbeddingValue_abs (x : E) : EVal |x| = |EVal x| := by
  obtain ⟨n, hn⟩ := exists_ballRadius_ge ‖x‖
  let x' : ClosedBall E n := ⟨x, hn⟩
  have h := congrArg Subtype.val (e.map_function (.abs n) (fun _ => x'))
  change (e n (ballAbs n x')).1 = |(e n x').1| at h
  calc
    EVal |x| = (e n (ballAbs n x')).1 := EVal_eq (ballAbs n x')
    _ = |(e n x').1| := h
    _ = |EVal x| := congrArg abs (EVal_eq x').symm

/-- Glue the compatible sort maps into a real-linear lattice isometry. -/
def latticeIsometryOfBanachLatticeBallEmbedding : LatticeLinearIsometry E F := by
  have he := normEmbeddingValue_isometry (E := E) (F := F) e
  let A : E →+ F := AddMonoidHom.mk' EVal (normEmbeddingValue_add (E := E) (F := F) e)
  let L := A.toRealLinearMap he.continuous
  let I : E →ₗᵢ[ℝ] F :=
    { toLinearMap := L.toLinearMap
      norm_map' := by
        intro x
        change ‖EVal x‖ = ‖x‖
        have hzero : EVal 0 = 0 := A.map_zero
        simpa only [hzero, dist_zero_right] using he.dist_eq x 0 }
  refine { toLinearIsometry := I, map_latticeAbs' := ?_ }
  intro x
  change EVal |x| = |EVal x|
  exact normEmbeddingValue_abs (E := E) (F := F) e x

theorem latticeIsometryOfBanachLatticeBallEmbedding_apply_ball
    (n : BallRadius) (x : ClosedBall E n) :
    latticeIsometryOfBanachLatticeBallEmbedding (E := E) (F := F) e x.1 = (e n x).1 := by
  change EVal x.1 = (e n x).1
  exact EVal_eq x

theorem latticeIsometryOfBanachLatticeBallEmbedding_surjective
    (he : ∀ n, Function.Surjective (e n)) :
    Function.Surjective (latticeIsometryOfBanachLatticeBallEmbedding (E := E) (F := F) e) := by
  intro y
  obtain ⟨n, hn⟩ := exists_ballRadius_ge ‖y‖
  obtain ⟨x, hx⟩ := he n ⟨y, hn⟩
  exact ⟨x.1, (latticeIsometryOfBanachLatticeBallEmbedding_apply_ball (E := E) (F := F) e n x).trans
    (congrArg Subtype.val hx)⟩

end BanachLatticeBalls

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  {μ : Measure Ω} {ν : Measure Y} {p : Exponent Ω} {q : Exponent Y}
  {parameters : LanguageParameters} {hp : parameters.Compatible p} {hq : parameters.Compatible q}

abbrev standardNakanoNormReduct (parameters : LanguageParameters) (p : Exponent Ω) (μ : Measure Ω)
    (hp : parameters.Compatible p) :=
  (banachLatticeLanguageInclusion parameters).reduct (standardNakanoStructure parameters p μ hp).toPrestructure

variable (e : Embedding (standardNakanoNormReduct parameters p μ hp)
  (standardNakanoNormReduct parameters q ν hq))

private def asBallEmbedding :
    Embedding (standardBanachLatticeStructure (E := p.Space μ)).toPrestructure
      (standardBanachLatticeStructure (E := q.Space ν)).toPrestructure where
  toFun := e.toFun
  isometry := e.isometry
  map_function := e.map_function
  map_predicate := by
    intro _ _ symbol args
    cases symbol with
    | norm n => exact e.map_predicate (.norm n) args

/-- The norm-reduct embedding glues to an isometry of the Luxemburg lattices. -/
def latticeIsometryOfStandardNakanoNormEmbedding : LatticeLinearIsometry (p.Space μ) (q.Space ν) :=
  latticeIsometryOfBanachLatticeBallEmbedding (E := p.Space μ) (F := q.Space ν) (asBallEmbedding e)

theorem latticeIsometryOfStandardNakanoNormEmbedding_apply_ball
    (n : BallRadius) (x : ClosedBall (p.Space μ) n) :
    latticeIsometryOfStandardNakanoNormEmbedding e x.1 = (e n x).1 :=
  latticeIsometryOfBanachLatticeBallEmbedding_apply_ball (E := p.Space μ) (F := q.Space ν) (asBallEmbedding e) n x

theorem latticeIsometryOfStandardNakanoNormEmbedding_surjective
    (he : ∀ n, Function.Surjective (e n)) :
    Function.Surjective (latticeIsometryOfStandardNakanoNormEmbedding e) :=
  latticeIsometryOfBanachLatticeBallEmbedding_surjective (E := p.Space μ) (F := q.Space ν) (asBallEmbedding e) he

end
end ConditionalKernelsNondividing
