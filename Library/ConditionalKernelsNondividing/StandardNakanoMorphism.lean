import GurarijBanachLattice.Foundations.LatticeEmbedding
import Mathlib.Topology.Instances.RealVectorSpace
import Nakano.Analysis.LuxemburgLattice
import Nakano.ContinuousLogic.StandardModel

/-! A many-ball embedding induces a modular-preserving lattice isometry. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic GurarijBanachLattice MeasureTheory Nakano.Analysis Nakano.ContinuousLogic

noncomputable section

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  {μ : Measure Ω} {ν : Measure Y} {p : Exponent Ω} {q : Exponent Y}
  {parameters : LanguageParameters} {hp : parameters.Compatible p} {hq : parameters.Compatible q}

theorem exists_ballRadius_ge (r : ℝ) : ∃ n : BallRadius, r ≤ (n : ℕ) := by
  obtain ⟨k, hk⟩ := exists_nat_ge r
  refine ⟨⟨k + 1, Nat.succ_pos k⟩, hk.trans ?_⟩
  exact_mod_cast Nat.le_succ k

private def embeddingValue
    (e : Embedding (standardNakanoStructure parameters p μ hp).toPrestructure
      (standardNakanoStructure parameters q ν hq).toPrestructure)
    (x : p.Space μ) : q.Space ν := by
  let n := Classical.choose (exists_ballRadius_ge ‖x‖)
  let x' : ClosedBall (p.Space μ) n := ⟨x, Classical.choose_spec (exists_ballRadius_ge ‖x‖)⟩
  exact (e n x').1

variable (e : Embedding (standardNakanoStructure parameters p μ hp).toPrestructure
  (standardNakanoStructure parameters q ν hq).toPrestructure)

include e

local notation "EVal" => embeddingValue (p := p) (q := q) (μ := μ) (ν := ν) e

private theorem embedding_ballInclusion {n m : BallRadius} (hnm : n ≤ m)
    (x : ClosedBall (p.Space μ) n) :
    (e m (ballInclusion hnm x)).1 = (e n x).1 :=
  congrArg Subtype.val (e.map_function (.inclusion hnm) (fun _ => x))

private theorem embeddingValue_eq {n : BallRadius} (x : ClosedBall (p.Space μ) n) :
    EVal x.1 = (e n x).1 := by
  let m := Classical.choose (exists_ballRadius_ge ‖x.1‖)
  let y : ClosedBall (p.Space μ) m := ⟨x.1, Classical.choose_spec (exists_ballRadius_ge ‖x.1‖)⟩
  change (e m y).1 = (e n x).1
  rcases le_total m n with h | h
  · exact (embedding_ballInclusion (q := q) (ν := ν) e h y).symm
  · exact embedding_ballInclusion (q := q) (ν := ν) e h x

local notation "EVal_eq" => embeddingValue_eq (p := p) (q := q) (μ := μ) (ν := ν) e

private theorem embeddingValue_isometry : Isometry EVal := by
  apply Isometry.of_dist_eq
  intro x y
  obtain ⟨n, hn⟩ := exists_ballRadius_ge (max ‖x‖ ‖y‖)
  let x' : ClosedBall (p.Space μ) n := ⟨x, (le_max_left _ _).trans hn⟩
  let y' : ClosedBall (p.Space μ) n := ⟨y, (le_max_right _ _).trans hn⟩
  rw [show EVal x = (e n x').1 from EVal_eq x',
    show EVal y = (e n y').1 from EVal_eq y']
  exact (e.isometry n).dist_eq x' y'

private theorem embeddingValue_add (x y : p.Space μ) :
    EVal (x + y) = EVal x + EVal y := by
  obtain ⟨n, hn⟩ := exists_ballRadius_ge (max ‖x‖ ‖y‖)
  let x' : ClosedBall (p.Space μ) n := ⟨x, (le_max_left _ _).trans hn⟩
  let y' : ClosedBall (p.Space μ) n := ⟨y, (le_max_right _ _).trans hn⟩
  let xy : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) ![n, n] :=
    Fin.cons x' (Fin.cons y' (fun i => Fin.elim0 i))
  have h := congrArg Subtype.val (e.map_function (.add n) xy)
  change (e (n + n) (ballAdd n xy)).1 = (e n x').1 + (e n y').1 at h
  calc
    EVal (x + y) = (e (n + n) (ballAdd n xy)).1 := EVal_eq (ballAdd n xy)
    _ = (e n x').1 + (e n y').1 := h
    _ = EVal x + EVal y := congrArg₂ (· + ·) (EVal_eq x').symm (EVal_eq y').symm

private theorem embeddingValue_abs (x : p.Space μ) :
    EVal |x| = |EVal x| := by
  obtain ⟨n, hn⟩ := exists_ballRadius_ge ‖x‖
  let x' : ClosedBall (p.Space μ) n := ⟨x, hn⟩
  have h := congrArg Subtype.val (e.map_function (.abs n) (fun _ => x'))
  change (e n (ballAbs n x')).1 = |(e n x').1| at h
  calc
    EVal |x| = (e n (ballAbs n x')).1 := EVal_eq (ballAbs n x')
    _ = |(e n x').1| := h
    _ = |EVal x| := congrArg abs (EVal_eq x').symm

/-- An embedding of canonical many-ball Nakano structures induces a
lattice-linear isometry between their ambient Luxemburg spaces. -/
def latticeIsometryOfStandardNakanoEmbedding : LatticeLinearIsometry (p.Space μ) (q.Space ν) := by
  have he := embeddingValue_isometry (p := p) (q := q) (μ := μ) (ν := ν) e
  let A : p.Space μ →+ q.Space ν :=
    AddMonoidHom.mk' EVal (embeddingValue_add (q := q) (ν := ν) e)
  let L := A.toRealLinearMap he.continuous
  let I : p.Space μ →ₗᵢ[ℝ] q.Space ν :=
    { toLinearMap := L.toLinearMap
      norm_map' := by
        intro x
        change ‖EVal x‖ = ‖x‖
        have hzero : EVal 0 = 0 := A.map_zero
        simpa only [hzero, dist_zero_right] using he.dist_eq x 0 }
  refine { toLinearIsometry := I, map_latticeAbs' := ?_ }
  intro x
  change EVal |x| = |EVal x|
  exact embeddingValue_abs (q := q) (ν := ν) e x

local notation "J" => latticeIsometryOfStandardNakanoEmbedding (p := p) (q := q) (μ := μ) (ν := ν) e

theorem latticeIsometryOfStandardNakanoEmbedding_apply_ball
    (n : BallRadius) (x : ClosedBall (p.Space μ) n) :
    J x.1 = (e n x).1 := by
  change EVal x.1 = (e n x).1
  exact EVal_eq x

/-- The induced isometry preserves the full, unnormalized modular. -/
theorem modular_latticeIsometryOfStandardNakanoEmbedding (x : p.Space μ) :
    q.modular ν (J x).1 = p.modular μ x.1 := by
  obtain ⟨n, hn⟩ := exists_ballRadius_ge ‖x‖
  let x' : ClosedBall (p.Space μ) n := ⟨x, hn⟩
  have h := congrArg (fun t : TruthValue => (t : ℝ)) (e.map_predicate (.modular n) (fun _ => x'))
  change p.realModular μ x / (modularBound parameters n : ℝ) =
    q.realModular ν (e n x').1 / (modularBound parameters n : ℝ) at h
  have hbound : (modularBound parameters n : ℝ) ≠ 0 := by
    exact_mod_cast (modularBound_pos parameters n).ne'
  have hx' : J x = (e n x').1 :=
    latticeIsometryOfStandardNakanoEmbedding_apply_ball (q := q) (ν := ν) e n x'
  rw [hx']
  exact (ENNReal.toReal_eq_toReal_iff' (ne_of_lt (e n x').1.property) (ne_of_lt x.property)).mp
    ((div_left_inj' hbound).mp h).symm

/-- Sortwise surjectivity gives surjectivity of the induced lattice map. -/
theorem latticeIsometryOfStandardNakanoEmbedding_surjective
    (he : ∀ n, Function.Surjective (e n)) :
    Function.Surjective J := by
  intro y
  obtain ⟨n, hn⟩ := exists_ballRadius_ge ‖y‖
  obtain ⟨x, hx⟩ := he n ⟨y, hn⟩
  exact ⟨x.1, (latticeIsometryOfStandardNakanoEmbedding_apply_ball (q := q) (ν := ν) e n x).trans
    (congrArg Subtype.val hx)⟩

end
end ConditionalKernelsNondividing
