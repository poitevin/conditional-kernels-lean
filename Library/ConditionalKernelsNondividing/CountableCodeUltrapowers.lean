import ConditionalKernelsNondividing.CountableCodeContexts
import ContinuousLogic.Los

/-! Formula values of mixed real/imaginary codes in completed real ultrapowers. -/

namespace ContinuousLogic.CountableDefinableMetricQuotientFamily

open Filter
open scoped Topology

noncomputable section

universe u v w a x t

variable {L : Signature.{u, v, w}} {ι : Type a} {Index : Type t}
  (F : Schema L ι) (V : Ultrafilter Index) (M : Prestructure.{u, v, w, x} L)

local notation "Raw" => ReducedProduct.rawPrestructure V (fun _ : Index => M)
local notation "Power" => Structure.toPrestructure (ReducedProduct.completedReducedProduct V (fun _ : Index => M))
local notation "e₀" => ReducedProduct.diagonalCompletedElementaryEmbedding V M

/-- A family of full real codes regarded as a code in the raw real reduced product. -/
def representativeValueCode : {s : (signature F).SortType} →
    (Index → ValueCode F M s) → ValueCode F Raw s
  | .inl _, c => fun index => c index
  | .inr _, c => fun j index => c index j

/-- Map the representative code into the completed real ultrapower. -/
def internalValueCode {s : (signature F).SortType} (c : Index → ValueCode F M s) : ValueCode F Power s :=
  mapValueCode F ((Raw).completionElementaryEmbedding) (representativeValueCode F V M c)

/-- Internal codes for a finite array of mixed real and imaginary variables. -/
def internalCodes {k : ℕ} {Ξ : Context (signature F) k}
    (c : Index → ∀ j, ValueCode F M (Ξ j)) : ∀ j, ValueCode F Power (Ξ j) :=
  fun j => internalValueCode F V M (fun index => c index j)

private theorem coordinateAssignment_prependSortsAssignment (index : Index) :
    {k : ℕ} → (head : Context L k) → (b : (Raw).Assignment head) →
    {m : ℕ} → (tail : Context L m) → (c : (Raw).Assignment tail) →
    ReducedProduct.coordinateAssignment V (fun _ : Index => M)
      (Context.prependSortsAssignment Raw head b tail c) index =
      Context.prependSortsAssignment M head
        (ReducedProduct.coordinateAssignment V (fun _ : Index => M) b index) tail
        (ReducedProduct.coordinateAssignment V (fun _ : Index => M) c index)
  | 0, _, _, _, _, _ => rfl
  | k + 1, head, b, _, tail, c => by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      exact congrFun (coordinateAssignment_prependSortsAssignment index
        (fun i : Fin k => head i.succ) (fun i => b i.succ) tail c) j

private theorem coordinateAssignment_truncateRepresentative (stage : ℕ)
    {s : (signature F).SortType} (c : Index → ValueCode F M s) (index : Index) :
    ReducedProduct.coordinateAssignment V (fun _ : Index => M)
      (truncateCode F stage (representativeValueCode F V M c)) index = truncateCode F stage (c index) := by
  cases s <;> rfl

/-- Evaluating a raw finite code assignment at a factor yields the source finite code assignment. -/
theorem coordinateAssignment_finiteCodeAssignment (stage : ℕ) (index : Index) :
    {k : ℕ} → (Ξ : Context (signature F) k) → (c : Index → ∀ j, ValueCode F M (Ξ j)) →
    ReducedProduct.coordinateAssignment V (fun _ : Index => M)
      (finiteCodeAssignment F stage Raw Ξ (fun j => representativeValueCode F V M (fun i => c i j))) index =
      finiteCodeAssignment F stage M Ξ (c index)
  | 0, _, _ => by funext j; exact Fin.elim0 j
  | k + 1, Ξ, c => by
    let tail : Context (signature F) k := fun j => Ξ j.succ
    change ReducedProduct.coordinateAssignment V (fun _ : Index => M)
      (Context.prependSortsAssignment Raw (codeContext F stage (Ξ 0))
        (truncateCode F stage (representativeValueCode F V M (fun i => c i 0)))
        (finiteCodeDomain F stage tail)
        (finiteCodeAssignment F stage Raw tail
          (fun j => representativeValueCode F V M (fun i => c i j.succ)))) index = _
    rw [coordinateAssignment_prependSortsAssignment]
    have hhead : ReducedProduct.coordinateAssignment V (fun _ : Index => M)
        (truncateCode F stage (representativeValueCode F V M (fun i => c i 0))) index =
        truncateCode F stage (c index 0) :=
      coordinateAssignment_truncateRepresentative F V M stage (fun i => c i 0) index
    rw [hhead, coordinateAssignment_finiteCodeAssignment stage index tail (fun i j => c i j.succ)]
    rfl

/-- Real formulas on the fixed finite code blocks satisfy Los in the completed real ultrapower. -/
theorem realFormula_value_internalCodes (stage : ℕ) {k : ℕ}
    (Ξ : Context (signature F) k) (f : Formula L (finiteCodeDomain F stage Ξ))
    (c : Index → ∀ j, ValueCode F M (Ξ j)) :
    f.realize Power (finiteCodeAssignment F stage Power Ξ (internalCodes F V M c)) =
      TruthValue.ultralimit V (fun index => f.realize M (finiteCodeAssignment F stage M Ξ (c index))) := by
  let reps := fun j => representativeValueCode F V M (fun index => c index j)
  have hmap := mapAssignment_finiteCodeAssignment F ((Raw).completionElementaryEmbedding) stage Ξ reps
  have hleft : f.realize Power (finiteCodeAssignment F stage Power Ξ (internalCodes F V M c)) =
      f.realize Power (((Raw).completionEmbedding).mapAssignment (finiteCodeAssignment F stage Raw Ξ reps)) :=
    congrArg (f.realize Power) hmap.symm
  have hLos := ReducedProduct.formula_realize_completed V (fun _ : Index => M) f
    (finiteCodeAssignment F stage Raw Ξ reps)
  refine hleft.trans (hLos.trans ?_)
  apply congrArg (TruthValue.ultralimit V)
  funext index
  exact congrArg (f.realize M) (coordinateAssignment_finiteCodeAssignment F V M stage index Ξ c)

private theorem dist_ultralimit_le_of_forall_dist_le
    (b c : Index → TruthValue) (ε : ℝ) (h : ∀ i, dist (b i) (c i) ≤ ε) :
    dist (TruthValue.ultralimit V b) (TruthValue.ultralimit V c) ≤ ε := by
  have hbc := TruthValue.ultralimit_coe_le_of_eventually_le_add_const V b c ε
    (Eventually.of_forall fun i => by have hi := (abs_le.mp (h i)).2; linarith only [hi])
  have hcb := TruthValue.ultralimit_coe_le_of_eventually_le_add_const V c b ε
    (Eventually.of_forall fun i => by have hi := (abs_le.mp (h i)).1; linarith only [hi])
  change |(TruthValue.ultralimit V b : ℝ) - (TruthValue.ultralimit V c : ℝ)| ≤ ε
  exact abs_le.mpr ⟨by linarith only [hcb], by linarith only [hbc]⟩

variable (δ : Distances F M) (h : Approximates F δ) (hδ : IsPseudometric F δ)

include hδ

set_option maxHeartbeats 1500000 in
/-- Coded expanded formula values are ultralimits of their source values, even for imaginary
object variables. The real ultrapower is expanded by the transported quotient distances;
no saturation, stability, or homogeneity assumption is required. -/
theorem formula_value_internalCodes {k : ℕ} {Ξ : Context (signature F) k}
    (f : Formula (signature F) Ξ) (c : Index → ∀ j, ValueCode F M (Ξ j)) :
    f.realize (expand F (extendDistances F δ h e₀) (h.extend e₀))
      (realizeCodes F (extendDistances F δ h e₀) (h.extend e₀) (internalCodes F V M c)) =
      TruthValue.ultralimit V (fun index => f.realize (expand F δ h) (realizeCodes F δ h (c index))) := by
  let δN := extendDistances F δ h e₀
  let hN := h.extend e₀
  have hδN : IsPseudometric F δN := hδ.extend h e₀
  let target := f.realize (expand F δN hN) (realizeCodes F δN hN (internalCodes F V M c))
  let values (index : Index) := f.realize (expand F δ h) (realizeCodes F δ h (c index))
  change target = TruthValue.ultralimit V values
  have hclose (ε : ℝ) (hε : 0 < ε) : dist target (TruthValue.ultralimit V values) < ε := by
    let η := ε / 3
    have hη : 0 < η := div_pos hε (by norm_num)
    obtain ⟨stage, hsource, htarget⟩ :=
      ((eventually_dist_translateFormula_lt F δ h hδ f hη).and
        (eventually_dist_translateFormula_lt F δN hN hδN f hη)).exists
    let σ : CodeSubstitution F stage Ξ (finiteCodeDomain F stage Ξ) := finiteCodeSubstitution F stage Ξ
    let translated := translateFormula F stage σ f
    have hsourceBound (index : Index) :
        dist (translated.realize M (finiteCodeAssignment F stage M Ξ (c index))) (values index) < η :=
      hsource σ (finiteCodeAssignment F stage M Ξ (c index)) (c index)
        (finiteCodeAssignment_matches F stage M Ξ (c index))
    have htargetBound :
        dist (translated.realize Power (finiteCodeAssignment F stage Power Ξ (internalCodes F V M c))) target < η :=
      htarget σ (finiteCodeAssignment F stage Power Ξ (internalCodes F V M c)) (internalCodes F V M c)
        (finiteCodeAssignment_matches F stage Power Ξ (internalCodes F V M c))
    have hreal := realFormula_value_internalCodes F V M stage Ξ translated c
    have hlimits : dist
        (TruthValue.ultralimit V (fun index => translated.realize M (finiteCodeAssignment F stage M Ξ (c index))))
        (TruthValue.ultralimit V values) ≤ η :=
      dist_ultralimit_le_of_forall_dist_le V _ _ _ (fun index => (hsourceBound index).le)
    have hfirst : dist target
        (translated.realize Power (finiteCodeAssignment F stage Power Ξ (internalCodes F V M c))) < η := by
      rw [dist_comm]
      exact htargetBound
    have hsecond : dist
        (translated.realize Power (finiteCodeAssignment F stage Power Ξ (internalCodes F V M c)))
        (TruthValue.ultralimit V values) ≤ η := by
      rw [hreal]
      exact hlimits
    calc
      dist target (TruthValue.ultralimit V values) ≤ dist target
          (translated.realize Power (finiteCodeAssignment F stage Power Ξ (internalCodes F V M c))) +
          dist (translated.realize Power (finiteCodeAssignment F stage Power Ξ (internalCodes F V M c)))
            (TruthValue.ultralimit V values) := dist_triangle _ _ _
      _ < η + η := add_lt_add_of_lt_of_le hfirst hsecond
      _ < ε := by dsimp [η]; linarith
  by_contra hne
  have hpos : 0 < dist target (TruthValue.ultralimit V values) := dist_pos.mpr hne
  exact (lt_irrefl _) (hclose _ hpos)

end

end ContinuousLogic.CountableDefinableMetricQuotientFamily
