import ConditionalKernelsNondividing.SaturatedFiniteTupleLimits
import Mathlib.Topology.UniformSpace.Pi

/-! Formula uniform continuity replaces a converging moving base by its
literal limit, uniformly in a varying bounded object. Saturation then
realizes an exact qf diagram over the literal original finite base. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter
open scoped Topology Uniformity

universe u v w x y z

/-- Changing only a convergent tail is uniformly small even when the
head coordinate has no convergence at all. -/
theorem cons_movingBase_tendsto_uniformity
    {L : Signature.{u, v, w}} (N : Prestructure.{u, v, w, y} L)
    {m : ℕ} {Γ : Context L m} {r : L.SortType}
    {J : Type z} {l : Filter J} (b : N.Assignment Γ)
    (moving : J → N.Assignment Γ) (hmoving : Tendsto moving l (𝓝 b))
    (head : J → N.Carrier r) :
    Tendsto (fun j =>
      ((Fin.cons (head j) (moving j) : N.Assignment (Context.cons (L := L) r Γ)),
       (Fin.cons (head j) b : N.Assignment (Context.cons (L := L) r Γ)))) l
      (𝓤 (N.Assignment (Context.cons (L := L) r Γ))) := by
  rw [Pi.uniformity]
  apply tendsto_iInf.mpr
  intro i
  rw [tendsto_comap_iff]
  change Tendsto (fun j =>
    ((Fin.cons (head j) (moving j) : N.Assignment (Context.cons (L := L) r Γ)) i,
      (Fin.cons (head j) b : N.Assignment (Context.cons (L := L) r Γ)) i)) l
    (𝓤 (N.Carrier (Context.cons (L := L) r Γ i)))
  exact Fin.cases (tendsto_diag_uniformity head l)
    (fun i => Uniform.tendsto_nhds_left.mp (hmoving.apply_nhds i)) i

/-- Formula values over a moving base have the same limit after the
base is replaced by its literal limit. No convergence of the object is needed. -/
theorem tendsto_formula_of_movingBase_tendsto
    {L : Signature.{u, v, w}} (N : Prestructure.{u, v, w, y} L)
    {m : ℕ} {Γ : Context L m} {r : L.SortType}
    {J : Type z} {l : Filter J} (b : N.Assignment Γ)
    (moving : J → N.Assignment Γ) (hmoving : Tendsto moving l (𝓝 b))
    (head : J → N.Carrier r) (φ : Formula L (Context.cons (L := L) r Γ))
    {value : TruthValue}
    (hlim : Tendsto (fun j => φ.realize N (Fin.cons (head j) (moving j))) l (𝓝 value)) :
    Tendsto (fun j => φ.realize N (Fin.cons (head j) b)) l (𝓝 value) := by
  have hmap : Tendsto
      (fun pair : N.Assignment (Context.cons (L := L) r Γ) × N.Assignment (Context.cons (L := L) r Γ) =>
        (φ.realize N pair.1, φ.realize N pair.2))
      (𝓤 (N.Assignment (Context.cons (L := L) r Γ))) (𝓤 TruthValue) :=
    φ.realize_uniformContinuous N
  exact hlim.congr_uniformity
    (hmap.comp (cons_movingBase_tendsto_uniformity N b moving hmoving head))

/-- Exact moving-base qf copies converge to a realizable diagram over
the fixed original base. Only the original base length bounds the names. -/
theorem exists_fixedTuple_quantifierFree_of_movingBase_tendsto
    {L : Signature.{u, v, w}} {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L} {κ : Cardinal.{max u v w y}}
    {m : ℕ} {Γ : Context L m} (hsat : IsSaturated N κ) (hκ : (m : Cardinal) < κ)
    (r : L.SortType) (a : M.Assignment Γ) (object : M.Carrier r) (b : N.Assignment Γ)
    {J : Type z} {l : Filter J} [NeBot l]
    (source : J → M.Assignment Γ) (hsource : Tendsto source l (𝓝 a))
    (target : J → N.Assignment Γ) (htarget : Tendsto target l (𝓝 b))
    (head : J → N.Carrier r)
    (hcopy : ∀ j, ∀ φ : Formula L (Context.cons (L := L) r Γ), φ.IsQuantifierFree →
      φ.realize N (Fin.cons (head j) (target j)) =
        φ.realize M (Fin.cons object (source j))) :
    ∃ z : N.Carrier r, ∀ φ : Formula L (Context.cons (L := L) r Γ), φ.IsQuantifierFree →
      φ.realize N (Fin.cons z b) = φ.realize M (Fin.cons object a) := by
  have htuple : Tendsto
      (fun j => (Fin.cons object (source j) : M.Assignment (Context.cons (L := L) r Γ))) l
      (𝓝 (Fin.cons object a)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    exact Fin.cases tendsto_const_nhds (fun i => hsource.apply_nhds i) i
  apply exists_fixedTuple_quantifierFree_limit_of_isSaturated (l := l) hsat hκ r a object b head
  intro φ hφ
  have hlim := ((φ.realize_uniformContinuous M).continuous.tendsto _).comp htuple
  have hcopylim : Tendsto (fun j => φ.realize N (Fin.cons (head j) (target j))) l
      (𝓝 (φ.realize M (Fin.cons object a))) :=
    hlim.congr (fun j => (hcopy j φ hφ).symm)
  exact tendsto_formula_of_movingBase_tendsto N b target htarget head φ hcopylim

end ConditionalKernelsNondividing
