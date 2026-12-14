import ConditionalKernelsNondividing.InvariantAlgebraicClosure
import ConditionalKernelsNondividing.StableExactConditions
import ContinuousLogic.Types.AlgebraicTransitivity

/-! Nondividing and global definitions over the actual algebraic closure. -/

namespace ContinuousLogic.CompleteTypeSpace

noncomputable section

universe u v w x y z

variable {L : Signature.{u, v, w}} {M : Prestructure.{u, v, w, x} L}
    {n : ℕ} {Γ : Context L n}

/-- Definability of all formula sections is preserved by an interpretation-preserving
map of parameter names, with no cardinality restriction on the enlarged family. -/
theorem HasDefinableFormulaSections.reindexParameters
    {P : L.SortType → Type y} {Q : L.SortType → Type z}
    {source : ∀ s, P s → M.Carrier s} {target : ∀ s, Q s → M.Carrier s}
    {q : OverModel M Γ} (hq : HasDefinableFormulaSections source q)
    (map : ∀ s, P s → Q s) (hmap : ∀ s p, target s (map s p) = source s p) :
    HasDefinableFormulaSections target q := by
  intro θ ε hε
  obtain ⟨ψ, hψ⟩ := hq θ hε
  refine ⟨ψ.reindexParameters map, ?_⟩
  intro b
  have hparameters : (fun s p => target s (map s p)) = source := funext fun s => funext (hmap s)
  have hv := ψ.value_reindexParameters map M target b
  rw [hparameters] at hv
  rw [hv]
  exact hψ b

variable {U : Structure.{u, v, w, x} L} {κ : Cardinal.{max u v w x}}
    {A : ∀ s, Set (U.Carrier s)}

/-- If acl(A)=dcl(A), stable formula definitions over the actual algebraic closure
are equivalent to invariance over the original small base. No bound on acl(A)
is assumed, since automorphisms fixing A already fix each algebraic point. -/
theorem isInvariantOver_iff_hasDefinableFormulaSections_algebraicClosure
    (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
    (hκ : Cardinal.aleph0 ≤ κ)
    (hA : Cardinal.mk (Σ s, LiftedSubsetNames U A s) < κ)
    (hstable : HasStableFormulas U.toPrestructure)
    (hclosure : algebraicClosure U A = definableClosure U A)
    {q : OverModel U.toPrestructure Γ} :
    IsInvariantOver (liftedSubsetParameter U A) q ↔
      HasDefinableFormulaSections (liftedSubsetParameter U (algebraicClosure U A)) q := by
  constructor
  · intro hq
    have hdefs := hasDefinableFormulaSections_of_invariant_of_stable hstable hsat hhom hκ hA hq
    exact hdefs.reindexParameters (target := liftedSubsetParameter U (algebraicClosure U A))
      (subsetNameInclusion (subset_algebraicClosure U A)) (fun _ _ => rfl)
  · intro hdefs σ hσ φ
    apply hdefs.isInvariantOver σ ?_ φ
    intro s p
    have hp : p.down.1 ∈ definableClosure U A s := by
      rw [← hclosure]
      exact p.down.2
    exact σ.fixed_of_mem_definableClosure (fun r a ha => hσ r (ULift.up ⟨a, ha⟩)) hp

/-- Ordinary nondividing is equivalent to a global extension whose formula
definitions are over the actual algebraic closure, whenever invariant extensions
exist over the original small base. No auxiliary closure family or bound on acl(A)
appears, and the existing nondividing relation is used unchanged. -/
theorem doesNotDivideOverInExtensions_iff_exists_algebraicDefinableExtension
    (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
    (hκ : Cardinal.aleph0 < κ)
    (hA : Cardinal.mk (Σ s, LiftedSubsetNames U A s) < κ)
    (hstable : HasStableFormulas U.toPrestructure) (hexists : HasInvariantExtensions U A)
    {Names : L.SortType → Type (max u v w x)}
    (hnames : Cardinal.mk (Σ s, Names s) < κ)
    {parameter : ∀ s, Names s → U.Carrier s} (p : CompleteTypeSpace U.toPrestructure parameter Γ) :
    DoesNotDivideOverInExtensions (U := U) (liftedSubsetParameter U A) p ↔
      ∃ q : OverModel U.toPrestructure Γ,
        HasDefinableFormulaSections (liftedSubsetParameter U (algebraicClosure U A)) q ∧
          parameterRestriction parameter U.toPrestructure (fun _ a => a) q = p := by
  letI : ∀ s, CompleteSpace (U.Carrier s) :=
    hsat.completeSpace_carrier (Cardinal.aleph0_lt_iff_aleph_one_le.mp hκ)
  have hclosure := hexists.algebraicClosure_eq_definableClosure hsat hhom hκ.le hA
  rw [doesNotDivideOverInExtensions_iff_exists_invariantExtension_of_hasInvariantExtensions
    hsat hhom hκ hA hstable hexists hnames p]
  exact exists_congr fun q => and_congr
    (isInvariantOver_iff_hasDefinableFormulaSections_algebraicClosure hsat hhom hκ.le hA hstable hclosure)
    Iff.rfl

end

end ContinuousLogic.CompleteTypeSpace
