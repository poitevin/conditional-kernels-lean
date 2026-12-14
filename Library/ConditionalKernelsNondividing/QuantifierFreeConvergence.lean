import ContinuousLogic.Types.QuantifierFree

/-! Atomic convergence passes through the actual continuous connectives
to every quantifier-free formula, across possibly different structures. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter
open scoped Topology

universe u v w x y z

/-- If all distance and predicate atoms at a family of target assignments
converge to their source values, then every quantifier-free formula does.
The convergence filter and the two carrier universes are unrestricted. -/
theorem tendsto_realize_of_atomic_tendsto
    {L : Signature.{u, v, w}} {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L} {κ : Type z} {l : Filter κ}
    {n : ℕ} {Γ : Context L n} (a : M.Assignment Γ) (b : κ → N.Assignment Γ)
    (hd : ∀ {r} (s t : Term L Γ r),
      Tendsto (fun k => normalizedDistance N r (s.realize N (b k)) (t.realize N (b k))) l
        (𝓝 (normalizedDistance M r (s.realize M a) (t.realize M a))))
    (hp : ∀ {k Δ} (symbol : L.Predicate (arity := k) Δ) (args : ∀ i, Term L Γ (Δ i)),
      Tendsto (fun j => N.predicateInterpretation symbol (fun i => (args i).realize N (b j))) l
        (𝓝 (M.predicateInterpretation symbol (fun i => (args i).realize M a))))
    {φ : Formula L Γ} (hφ : φ.IsQuantifierFree) :
    Tendsto (fun k => φ.realize N (b k)) l (𝓝 (φ.realize M a)) := by
  induction hφ with
  | distance s t => exact hd s t
  | predicate symbol args => exact hp symbol args
  | constant => exact tendsto_const_nhds
  | connective gate _ _ ih =>
      exact gate.uniformContinuous.continuous.continuousAt.tendsto.comp
        (tendsto_pi_nhds.mpr ih)

end ConditionalKernelsNondividing
