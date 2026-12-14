import ConditionalKernelsNondividing.ElementaryTypeExtensions
import ConditionalKernelsNondividing.StableTypePairing
import Mathlib.Topology.Algebra.ConstMulAction

/-! The actual structure automorphism group and its action on global types.

Multiplication is composition of structure isomorphisms. Since parameter
pullback is contravariant, the left action on types pulls back along the
inverse automorphism. Every element acts continuously in the logic topology.
No stability, saturation, or size assumption is required.
-/

namespace ContinuousLogic

noncomputable section

universe u v w x y

namespace Isomorphism

variable {L : Signature.{u, v, w}} {M : Prestructure.{u, v, w, x} L}
  {N : Prestructure.{u, v, w, y} L}

/-- Isomorphisms are determined by their sortwise maps. -/
@[ext]
theorem ext {f g : Isomorphism M N}
    (h : ∀ sort value, f sort value = g sort value) : f = g := by
  cases f with
  | mk f hf =>
    cases g with
    | mk g hg =>
      congr
      cases f with
      | mk f fi ff fp =>
        cases g with
        | mk g gi gf gp =>
          congr
          funext sort value
          exact h sort value

/-- The group of genuine automorphisms of a prestructure. -/
instance automorphismGroup : Group (Isomorphism M M) where
  mul := Isomorphism.comp
  one := Isomorphism.id M
  inv := Isomorphism.symm
  mul_assoc := by intros; apply ext; intros; rfl
  one_mul := by intro; apply ext; intros; rfl
  mul_one := by intro; apply ext; intros; rfl
  inv_mul_cancel := by
    intro σ
    apply ext
    intro sort a
    exact (σ.toEquiv sort).symm_apply_apply a

@[simp]
theorem one_apply (sort : L.SortType) (a : M.Carrier sort) :
    (1 : Isomorphism M M) sort a = a := rfl

@[simp]
theorem mul_apply (σ τ : Isomorphism M M) (sort : L.SortType) (a : M.Carrier sort) :
    (σ * τ) sort a = σ sort (τ sort a) := rfl

@[simp]
theorem inv_apply_apply (σ : Isomorphism M M) (sort : L.SortType) (a : M.Carrier sort) :
    σ⁻¹ sort (σ sort a) = a :=
  (σ.toEquiv sort).symm_apply_apply a

@[simp]
theorem apply_inv_apply (σ : Isomorphism M M) (sort : L.SortType) (a : M.Carrier sort) :
    σ sort (σ⁻¹ sort a) = a :=
  (σ.toEquiv sort).apply_symm_apply a

/-- The subgroup fixing an arbitrary family of base elements pointwise. -/
def fixingSubgroup (A : ∀ sort, Set (M.Carrier sort)) : Subgroup (Isomorphism M M) where
  carrier := {σ | ∀ sort a, a ∈ A sort → σ sort a = a}
  one_mem' := fun _ _ _ => rfl
  mul_mem' := by
    intro σ τ hσ hτ sort a ha
    rw [mul_apply, hτ sort a ha, hσ sort a ha]
  inv_mem' := by
    intro σ hσ sort a ha
    have h := congrArg (fun b => σ⁻¹ sort b) (hσ sort a ha)
    simpa only [inv_apply_apply] using h.symm

@[simp]
theorem mem_fixingSubgroup_iff (A : ∀ sort, Set (M.Carrier sort)) (σ : Isomorphism M M) :
    σ ∈ fixingSubgroup A ↔ ∀ sort a, a ∈ A sort → σ sort a = a := Iff.rfl

end Isomorphism

namespace CompleteTypeSpace

variable {L : Signature.{u, v, w}} {M : Prestructure.{u, v, w, x} L}
  {n : ℕ} {Γ : Context L n}

@[simp]
theorem pullbackAlong_id (q : OverModel M Γ) :
    pullbackAlong (ElementaryEmbedding.id M) q = q := by
  apply CompleteTypeSpace.ext
  intro φ
  simp only [pullbackAlong_val, CompleteTypeProfile.restrictParameters]
  exact congrArg q.1 φ.reindexParameters_id

/-- Automorphisms act on types by inverse parameter pullback. -/
instance automorphismMulAction : MulAction (Isomorphism M M) (OverModel M Γ) where
  smul := fun σ q => pullbackAlong (ElementaryEmbedding.ofIsomorphism σ⁻¹) q
  one_smul := by
    intro q
    change pullbackAlong (ElementaryEmbedding.ofIsomorphism (1 : Isomorphism M M)⁻¹) q = q
    rw [inv_one]
    have hid : ElementaryEmbedding.ofIsomorphism (1 : Isomorphism M M) =
        ElementaryEmbedding.id M := by
      apply ElementaryEmbedding.ext
      intros
      rfl
    rw [hid, pullbackAlong_id]
  mul_smul := by
    intro σ τ q
    change pullbackAlong (ElementaryEmbedding.ofIsomorphism (σ * τ)⁻¹) q =
      pullbackAlong (ElementaryEmbedding.ofIsomorphism σ⁻¹)
        (pullbackAlong (ElementaryEmbedding.ofIsomorphism τ⁻¹) q)
    rw [pullbackAlong_comp]
    apply congrArg (fun e => pullbackAlong e q)
    apply ElementaryEmbedding.ext
    intro sort a
    change (σ * τ)⁻¹ sort a = τ⁻¹ sort (σ⁻¹ sort a)
    rw [mul_inv_rev, Isomorphism.mul_apply]

theorem automorphism_smul_def (σ : Isomorphism M M) (q : OverModel M Γ) :
    σ • q = pullbackAlong (ElementaryEmbedding.ofIsomorphism σ⁻¹) q := rfl

/-- The action on complete types is continuous for every automorphism. -/
instance automorphismContinuousConstSMul : ContinuousConstSMul (Isomorphism M M) (OverModel M Γ) :=
  ⟨fun σ => continuous_pullbackAlong (ElementaryEmbedding.ofIsomorphism σ⁻¹)⟩

instance fixingSubgroupContinuousConstSMul (A : ∀ sort, Set (M.Carrier sort)) :
    ContinuousConstSMul (Isomorphism.fixingSubgroup A) (OverModel M Γ) :=
  ⟨fun σ => continuous_const_smul σ.val⟩

theorem automorphism_smul_apply (σ : Isomorphism M M) (q : OverModel M Γ)
    (φ : ParameterizedFormula L M.Carrier Γ) :
    (σ • q).1 φ = q.1 (φ.reindexParameters (fun sort a => σ⁻¹ sort a)) := by
  rw [automorphism_smul_def, pullbackAlong_val]
  rfl

/-- The type action extends the actual action on realized tuples. -/
@[simp]
theorem automorphism_smul_realizedType (σ : Isomorphism M M) (a : M.Assignment Γ) :
    σ • realizedType M (fun _ b => b) a =
      realizedType M (fun _ b => b) (σ.toEmbedding.mapAssignment a) := by
  let e := ElementaryEmbedding.ofIsomorphism σ⁻¹
  have ha : e.toEmbedding.mapAssignment (σ.toEmbedding.mapAssignment a) = a := by
    funext i
    exact Isomorphism.inv_apply_apply σ (Γ i) (a i)
  change pullbackAlong e (realizedType M (fun _ b => b) a) = _
  simpa only [ha] using pullbackAlong_realizedType e (σ.toEmbedding.mapAssignment a)

end CompleteTypeSpace

end

end ContinuousLogic
