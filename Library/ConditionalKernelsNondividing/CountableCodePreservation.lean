import ConditionalKernelsNondividing.CountableDefinableMetricQuotientFamily
import ContinuousLogic.Elementary.StrongHomogeneity

/-! Finite-prefix determination of full quotient codes under partial elementary maps. -/

namespace ContinuousLogic

noncomputable section

open Filter
open scoped Topology

universe u v w a x y

namespace CountableDefinableMetricQuotient

variable {L : Signature.{u, v, w}} {Γ : RealContext L}

/-- Evaluations on sufficiently long finite prefixes converge to full profile evaluation. -/
theorem tendsto_prefixEvaluation_truncate
    {M : Prestructure.{u, v, w, x} L} {δ : DistancePredicate Γ M} {F : Schema Γ}
    (h : Approximates F δ) (hδ : IsPseudometric M δ)
    (q : ProfileSpace M δ) (c : Tuple Γ M) :
    Tendsto (fun stage => prefixEvaluation q (truncate (F.arity stage) c)) atTop
      (𝓝 (UniformFun.toFun q.1 c)) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have herr : Tendsto (fun stage => 2 * predicateApproximationError stage) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto predicateApproximationError atTop (𝓝 0)).const_mul (2 : ℝ)
  exact (herr.eventually_lt_const hε).mono fun stage hs =>
    (dist_prefixEvaluation_truncate_le h hδ stage q c).trans_lt hs

/-- Matching self-prefix evaluations in two models force the target point to be the code
of the target coordinate tuple. No saturation or elementary embedding is required. -/
theorem eq_profileCode_of_selfPrefixEvaluation_eq
    {M : Prestructure.{u, v, w, x} L} {N : Prestructure.{u, v, w, y} L}
    {δM : DistancePredicate Γ M} {δN : DistancePredicate Γ N} (F : Schema Γ)
    (hM : Approximates F δM) (hδM : IsPseudometric M δM)
    (hN : Approximates F δN) (hδN : IsPseudometric N δN)
    (c : Tuple Γ M) (d : Tuple Γ N) (q : ProfileSpace N δN)
    (heval : ∀ n, prefixEvaluation (profileCode M δM c) (truncate n c) =
      prefixEvaluation q (truncate n d)) :
    q = profileCode N δN d := by
  have he : δM c c = UniformFun.toFun q.1 d :=
    tendsto_nhds_unique (tendsto_prefixEvaluation_truncate hM hδM (profileCode M δM c) c)
      ((tendsto_prefixEvaluation_truncate hN hδN q d).congr
        (fun stage => (heval (F.arity stage)).symm))
  have hzero : ((UniformFun.toFun q.1 d : TruthValue) : ℝ) = 0 :=
    (congrArg (fun t : TruthValue => (t : ℝ)) he).symm.trans (hδM.zero c)
  exact dist_eq_zero.mp ((hδN.evaluate_eq_dist_profileCode q d).symm.trans hzero)

end CountableDefinableMetricQuotient

namespace CountableDefinableMetricQuotientFamily

open CountableDefinableMetricQuotient (Tuple prefixContext truncate profileCode prefixEvaluation)

variable {L : Signature.{u, v, w}} {ι : Type a} (F : Schema L ι)

/-- A partial elementary map between quotient expansions preserves a full code whenever
its domain contains the code point and every real coordinate of that code. -/
theorem partialMap_profileCode
    {M N : Prestructure.{u, v, w, x} L}
    (δM : Distances F M) (hM : Approximates F δM) (hδM : IsPseudometric F δM)
    (δN : Distances F N) (hN : Approximates F δN) (hδN : IsPseudometric F δN)
    (p : CarrierSubsetPartialMap (expand F δM hM) (expand F δN hN))
    (i : ι) (c : Tuple (F.domain i) M)
    (hcode : (⟨.inr i, profileCode M (δM i) c⟩ : TotalCarrier (expand F δM hM)) ∈ p.domain)
    (hcoords : ∀ j, (⟨.inl (F.domain i j), c j⟩ : TotalCarrier (expand F δM hM)) ∈ p.domain) :
    p.target (.inr i) (p.nameOfMem (.inr i) (profileCode M (δM i) c) hcode) =
      profileCode N (δN i) (fun j => p.target (.inl (F.domain i j))
        (p.nameOfMem (.inl (F.domain i j)) (c j) (hcoords j))) := by
  let q := p.target (.inr i) (p.nameOfMem (.inr i) (profileCode M (δM i) c) hcode)
  let d : Tuple (F.domain i) N := fun j => p.target (.inl (F.domain i j))
    (p.nameOfMem (.inl (F.domain i j)) (c j) (hcoords j))
  change q = profileCode N (δN i) d
  apply CountableDefinableMetricQuotient.eq_profileCode_of_selfPrefixEvaluation_eq
    (F.distances i) (hM i) (hδM i) (hN i) (hδN i) c d q
  intro n
  let Δ : Context (signature F) (n + 1) :=
    Fin.cons (.inr i) (Sum.inl ∘ prefixContext (F.domain i) n)
  let φ : Formula (signature F) Δ :=
    .predicate (.evaluate i n) (fun j => .variable (.ofIndex j))
  let names : Assignment p.Names Δ :=
    Fin.cons (p.nameOfMem (.inr i) (profileCode M (δM i) c) hcode)
      (fun j : Fin n => p.nameOfMem (.inl (F.domain i j.val)) (c j.val) (hcoords j.val))
  have hv := p.sameType φ names
  change prefixEvaluation (profileCode M (δM i) c) (truncate n c) =
    prefixEvaluation q (truncate n d) at hv
  exact hv

end CountableDefinableMetricQuotientFamily

end

end ContinuousLogic
