import ConditionalKernelsNondividing.ClosedTermOperations
import GurarijBanachLattice.Foundations.ClosedBanachSublattice
import NakanoLattices.Signatures.QuantifierFreeTerms

/-! The term-value correspondence on the original lattices and its extension by closure. -/

namespace NakanoLattices

open ContinuousLogic ConditionalKernelsNondividing GurarijBanachLattice Nakano.ContinuousLogic Set
open scoped ENNReal Topology

noncomputable section

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [RealBanachLattice E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [RealBanachLattice F]

private def closureSublattice (D : Set E) (hzero : 0 ∈ D)
    (hadd : ∀ x ∈ D, ∀ y ∈ D, x + y ∈ D)
    (hsmul : ∀ c : ℚ, ∀ x ∈ D, (c : ℝ) • x ∈ D)
    (habs : ∀ x ∈ D, |x| ∈ D) : ClosedBanachSublattice E where
  toClosedSubmodule := {
    toSubmodule := {
      carrier := closure D
      zero_mem' := subset_closure hzero
      add_mem' := by
        intro x y hx hy
        have hc : (x, y) ∈ closure (D ×ˢ D) := by
          rw [closure_prod_eq]
          exact ⟨hx, hy⟩
        exact closure_minimal (t := (fun z : E × E => z.1 + z.2) ⁻¹' closure D)
          (fun z hz => subset_closure (hadd z.1 hz.1 z.2 hz.2))
          (isClosed_closure.preimage continuous_add) hc
      smul_mem' := by
        intro c x hx
        have hrat (q : ℚ) : (q : ℝ) • x ∈ closure D :=
          closure_minimal (t := (fun y : E => (q : ℝ) • y) ⁻¹' closure D)
            (fun y hy => subset_closure (hsmul q y hy))
            (isClosed_closure.preimage (continuous_const.smul continuous_id)) hx
        apply closure_minimal (s := range (fun q : ℚ => (q : ℝ)))
          (t := (fun r : ℝ => r • x) ⁻¹' closure D)
          (by rintro _ ⟨q, rfl⟩; exact hrat q)
          (isClosed_closure.preimage (continuous_id.smul continuous_const))
        exact Rat.denseRange_cast c }
    isClosed' := isClosed_closure }
  latticeAbs_mem' := fun hx =>
    closure_minimal (t := (fun x : E => |x|) ⁻¹' closure D)
      (fun x hx => subset_closure (habs x hx))
      (isClosed_closure.preimage lipschitzWith_latticeAbs.continuous) hx

private def closedRange (J : LatticeLinearIsometry E F) : ClosedBanachSublattice F where
  toClosedSubmodule := ⟨J.toLinearIsometry.toLinearMap.range,
    J.toLinearIsometry.isometry.antilipschitz.isClosed_range
      J.toLinearIsometry.isometry.uniformContinuous⟩
  latticeAbs_mem' := by
    rintro _ ⟨x, rfl⟩
    exact ⟨|x|, J.map_latticeAbs x⟩

private def pairedIsometry (S : ClosedBanachSublattice E) (J : LatticeLinearIsometry S.Space F) :
    LatticeLinearIsometry S.Space (E × F) where
  toLinearIsometry :=
    ⟨S.inclusion.toLinearIsometry.toLinearMap.prod J.toLinearIsometry.toLinearMap,
      fun x => by
        change max ‖x‖ ‖J x‖ = ‖x‖
        rw [J.norm_map, max_self]⟩
  map_latticeAbs' := fun x => Prod.ext rfl (J.map_latticeAbs x)

private def inverseIsometry (J : LatticeLinearIsometry E F) (h : Function.Surjective J) :
    LatticeLinearIsometry F E where
  toLinearIsometry := (LinearIsometryEquiv.ofSurjective J.toLinearIsometry h).symm.toLinearIsometry
  map_latticeAbs' y := by
    let e := LinearIsometryEquiv.ofSurjective J.toLinearIsometry h
    change e.symm |y| = |e.symm y|
    apply e.injective
    rw [e.apply_symm_apply]
    exact ((J.map_latticeAbs (e.symm y)).trans (congrArg abs (e.apply_symm_apply y))).symm

private def comapSublattice (S : ClosedBanachSublattice F) (f : E →L[ℝ] F)
    (habs : ∀ x : E, f |x| = |f x|) : ClosedBanachSublattice E where
  toClosedSubmodule := S.toClosedSubmodule.comap f
  latticeAbs_mem' := by
    intro x hx
    change f |x| ∈ S
    rw [habs]
    exact S.latticeAbs_mem hx

private theorem surjective_of_generated {ι : Type*} (points : ι → F)
    (J : LatticeLinearIsometry E (ClosedBanachSublattice.generated (range points)).Space)
    (h : ∀ i, ∃ x, (J x).1 = points i) : Function.Surjective J := by
  let S := ClosedBanachSublattice.generated (range points)
  let R := closedRange (S.inclusion.comp J)
  have hSR : S ≤ R := ClosedBanachSublattice.generated_minimal R (by
    rintro _ ⟨i, rfl⟩
    exact h i)
  intro y
  obtain ⟨x, hx⟩ := hSR y.2
  exact ⟨x, Subtype.ext hx⟩

section Terms

variable {L : LanguageParameters} {m : ℕ} {Γ : Context (nakanoSignature L) m}
  (ΘE : E → ℝ≥0∞) (ΘF : F → ℝ≥0∞)
  (hboundE : ∀ r (x : ClosedBall E r), (ΘE x.1).toReal ≤ modularBound L r)
  (hboundF : ∀ r (x : ClosedBall F r), (ΘF x.1).toReal ≤ modularBound L r)
  (hdiffE : ∀ r (x y : ClosedBall E r), |(ΘE x.1).toReal - (ΘE y.1).toReal| ≤
    ((modularBound L (r + r) : ℝ) / (r : ℕ)) * ‖x.1 - y.1‖)
  (hdiffF : ∀ r (x y : ClosedBall F r), |(ΘF x.1).toReal - (ΘF y.1).toReal| ≤
    ((modularBound L (r + r) : ℝ) / (r : ℕ)) * ‖x.1 - y.1‖)

local notation "M" => Structure.toPrestructure (modularLatticeStructure L ΘE hboundE hdiffE)
local notation "N" => Structure.toPrestructure (modularLatticeStructure L ΘF hboundF hdiffF)

variable (a : ∀ i : Fin m, ClosedBall E (Γ i)) (b : ∀ i : Fin m, ClosedBall F (Γ i))

private theorem paired_term_mem_sublattice (S : ClosedBanachSublattice (E × F))
    (ha : ∀ i, ((a i).1, (b i).1) ∈ S)
    {r : BallRadius} (t : Term (nakanoSignature L) Γ r) :
    ((t.realize M a).1, (t.realize N b).1) ∈ S := by
  refine Term.rec (motive := fun _ t => ((t.realize M a).1, (t.realize N b).1) ∈ S) ?_ ?_ t
  · intro _ var
    cases var with
    | ofIndex i => exact ha i
  · intro _ _ _ symbol args ih
    cases symbol with
    | zero =>
      change (0 : E × F) ∈ S
      exact S.toClosedSubmodule.zero_mem
    | inclusion => exact ih 0
    | smul c => exact S.toClosedSubmodule.smul_mem (c : ℝ) (ih 0)
    | add => exact S.toClosedSubmodule.add_mem (ih 0) (ih 1)
    | inf => exact ((⟨_, ih 0⟩ : S.Space) ⊓ ⟨_, ih 1⟩).property
    | sup => exact ((⟨_, ih 0⟩ : S.Space) ⊔ ⟨_, ih 1⟩).property
    | abs => exact S.latticeAbs_mem (ih 0)

/-- A modular-preserving lattice isometry on a closed sublattice preserves
the quantifier-free type of any tuple in its domain, in the specified ball sorts. -/
theorem modularLatticeStructure_quantifierFree_eq_of_sublatticeIsometry
    (hunitE : ∀ x, ‖x‖ ≤ 1 ↔ ΘE x ≤ 1) (hunitF : ∀ x, ‖x‖ ≤ 1 ↔ ΘF x ≤ 1)
    (hfiniteE : ∀ x, ΘE x ≠ ∞) (hfiniteF : ∀ x, ΘF x ≠ ∞)
    (S : ClosedBanachSublattice E) (J : LatticeLinearIsometry S.Space F)
    (hmod : ∀ x : S.Space, ΘE x.1 = ΘF (J x))
    (ha : ∀ i, (a i).1 ∈ S) (hJ : ∀ i, J ⟨(a i).1, ha i⟩ = (b i).1) :
    ∀ φ : Formula (nakanoSignature L) Γ, φ.IsQuantifierFree → φ.realize N b = φ.realize M a := by
  letI := S.spaceRealBanachLattice
  let P := pairedIsometry S J
  have hpair (i : Fin m) : ((a i).1, (b i).1) ∈ closedRange P := by
    exact ⟨⟨(a i).1, ha i⟩, Prod.ext rfl (hJ i)⟩
  apply (modularLatticeStructure_quantifierFree_eq_iff_term_modular_eq ΘE ΘF hboundE hboundF
    hdiffE hdiffF hunitE hunitF hfiniteE hfiniteF a b).mpr
  intro r t
  obtain ⟨z, hz⟩ := paired_term_mem_sublattice ΘE ΘF hboundE hboundF hdiffE hdiffF a b
    (closedRange P) hpair t
  have hx : z.1 = (t.realize M a).1 := congrArg Prod.fst hz
  have hy : J z = (t.realize N b).1 := congrArg Prod.snd hz
  rw [← hx, ← hy]
  exact hmod z

local notation "G[" a "]" => ClosedBanachSublattice.generated (range (fun i => Subtype.val (a i)))

private def pairedValue (t : AmbientTermIndex Γ) : E × F :=
  ((t.2.realize M a).1, (t.2.realize N b).1)

local notation "pairedTermValue" => pairedValue ΘE ΘF hboundE hboundF hdiffE hdiffF a b

/-- The graph of the term-value map, closed in the supremum-norm product. -/
private def closedTermGraph : ClosedBanachSublattice (E × F) :=
  closureSublattice (range pairedTermValue)
    ⟨ambientTermZero Γ, rfl⟩
    (by rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩; exact ⟨ambientTermAdd s t, rfl⟩)
    (by rintro c _ ⟨t, rfl⟩; exact ⟨ambientTermRatSmul c t, rfl⟩)
    (by rintro _ ⟨t, rfl⟩; exact ⟨ambientTermAbs t, rfl⟩)

local notation "G" => closedTermGraph ΘE ΘF hboundE hboundF hdiffE hdiffF a b

private theorem term_pair_mem_graph (t : AmbientTermIndex Γ) : pairedTermValue t ∈ G :=
  subset_closure (mem_range_self t)

private theorem closedTermGraph_minimal (S : ClosedBanachSublattice (E × F))
    (h : ∀ i, ((a i).1, (b i).1) ∈ S) : G ≤ S :=
  closure_minimal
    (by
      rintro _ ⟨t, rfl⟩
      exact paired_term_mem_sublattice ΘE ΘF hboundE hboundF hdiffE hdiffF a b S h t.2)
    S.toClosedSubmodule.isClosed

/-- Matching term modulars give the unique surjective, modular-preserving lattice
isometry of the closed generated sublattices. The extension is the closure of
the paired term values in the product of the original lattices. -/
theorem modularLatticeStructure_existsUnique_generatedSublatticeIsometry
    (hunitE : ∀ x, ‖x‖ ≤ 1 ↔ ΘE x ≤ 1) (hunitF : ∀ x, ‖x‖ ≤ 1 ↔ ΘF x ≤ 1)
    (hfiniteE : ∀ x, ΘE x ≠ ∞) (hfiniteF : ∀ x, ΘF x ≠ ∞)
    (hterm : ∀ {r : BallRadius} (t : Term (nakanoSignature L) Γ r),
      ΘE (t.realize M a).1 = ΘF (t.realize N b).1) :
    ∃! J : LatticeLinearIsometry (G[a]).Space (G[b]).Space,
      (∀ i : Fin m,
        (J ⟨(a i).1, ClosedBanachSublattice.subset_generated _ ⟨i, rfl⟩⟩).1 = (b i).1) ∧
      Function.Surjective J ∧ ∀ x : (G[a]).Space, ΘE x.1 = ΘF (J x).1 := by
  let S := G[a]
  let T := G[b]
  letI := (G).spaceRealBanachLattice
  letI := S.spaceRealBanachLattice
  have hmin := closedTermGraph_minimal ΘE ΘF hboundE hboundF hdiffE hdiffF a b
  let lift (t : AmbientTermIndex Γ) : (G).Space :=
    ⟨pairedTermValue t, term_pair_mem_graph ΘE ΘF hboundE hboundF hdiffE hdiffF a b t⟩
  let gen (i : Fin m) : (G).Space := lift ⟨Γ i, .variable (.ofIndex i)⟩
  -- Both equalities on term pairs persist on their closure.
  have hnorm : ∀ z : (G).Space, ‖z.1.1‖ = ‖z.1.2‖ := by
    intro z
    exact closure_minimal (t := {z : E × F | ‖z.1‖ = ‖z.2‖})
      (by
        rintro _ ⟨t, rfl⟩
        exact modularLatticeStructure_norm_eq_of_term_modular_eq ΘE ΘF hboundE hboundF
          hdiffE hdiffF hunitE hunitF a b hterm t.2)
      (isClosed_eq (continuous_norm.comp continuous_fst) (continuous_norm.comp continuous_snd)) z.2
  have hmod : ∀ z : (G).Space, ΘE z.1.1 = ΘF z.1.2 := by
    intro z
    apply (ENNReal.toReal_eq_toReal_iff' (hfiniteE _) (hfiniteF _)).mp
    exact closure_minimal (t := {z : E × F | (ΘE z.1).toReal = (ΘF z.2).toReal})
      (by rintro _ ⟨t, rfl⟩; exact congrArg ENNReal.toReal (hterm t.2))
      (isClosed_eq ((continuous_toReal_modular_of_ball_bounds ΘE hdiffE).comp continuous_fst)
        ((continuous_toReal_modular_of_ball_bounds ΘF hdiffF).comp continuous_snd)) z.2
  have hfst : ∀ z : (G).Space, z.1.1 ∈ S := fun z =>
    hmin (comapSublattice S (ContinuousLinearMap.fst ℝ E F) (fun _ => rfl))
      (fun i => ClosedBanachSublattice.subset_generated _ ⟨i, rfl⟩) z.2
  have hsnd : ∀ z : (G).Space, z.1.2 ∈ T := fun z =>
    hmin (comapSublattice T (ContinuousLinearMap.snd ℝ E F) (fun _ => rfl))
      (fun i => ClosedBanachSublattice.subset_generated _ ⟨i, rfl⟩) z.2
  -- The product uses the maximum norm, so equal coordinate norms make both projections isometric.
  let P : LatticeLinearIsometry (G).Space S.Space :=
    ⟨⟨((LinearMap.fst ℝ E F).comp (G).toClosedSubmodule.toSubmodule.subtype).codRestrict
        S.toClosedSubmodule.toSubmodule hfst,
      fun z => by change ‖z.1.1‖ = ‖z.1‖; rw [Prod.norm_def, hnorm z, max_self]⟩,
      fun _ => rfl⟩
  let Q : LatticeLinearIsometry (G).Space T.Space :=
    ⟨⟨((LinearMap.snd ℝ E F).comp (G).toClosedSubmodule.toSubmodule.subtype).codRestrict
        T.toClosedSubmodule.toSubmodule hsnd,
      fun z => by change ‖z.1.2‖ = ‖z.1‖; rw [Prod.norm_def, hnorm z, max_self]⟩,
      fun _ => rfl⟩
  have hP := surjective_of_generated (fun i => (a i).1) P (fun i => ⟨gen i, rfl⟩)
  have hQ := surjective_of_generated (fun i => (b i).1) Q (fun i => ⟨gen i, rfl⟩)
  let P' := inverseIsometry P hP
  have left_inv (z : (G).Space) : P' (P z) = z :=
    (LinearIsometryEquiv.ofSurjective P.toLinearIsometry hP).symm_apply_apply z
  have right_inv (x : S.Space) : P (P' x) = x :=
    (LinearIsometryEquiv.ofSurjective P.toLinearIsometry hP).apply_symm_apply x
  let J := Q.comp P'
  have htermMap (t : AmbientTermIndex Γ) : J (P (lift t)) = Q (lift t) :=
    congrArg Q (left_inv (lift t))
  refine ⟨J, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i
    exact congrArg Subtype.val (htermMap ⟨Γ i, .variable (.ofIndex i)⟩)
  · exact hQ.comp (LinearIsometryEquiv.ofSurjective P.toLinearIsometry hP).symm.surjective
  · intro x
    have hx := hmod (P' x)
    change ΘE (P (P' x)).1 = ΘF (J x).1 at hx
    rwa [right_inv] at hx
  · intro J' hJ'
    let J'a := T.inclusion.comp J'
    let K := pairedIsometry S J'a
    have hK : G ≤ closedRange K := hmin _ fun i =>
      ⟨⟨(a i).1, ClosedBanachSublattice.subset_generated _ ⟨i, rfl⟩⟩, Prod.ext rfl (hJ'.1 i)⟩
    have heq : J'.toLinearIsometry = J.toLinearIsometry := by
      apply LinearIsometry.ext
      intro x
      obtain ⟨y, hy⟩ := hK (P' x).2
      have hfirst : y = x := by
        have hy₁ : y.1 = (P (P' x)).1 := congrArg Prod.fst hy
        exact Subtype.ext (hy₁.trans (congrArg Subtype.val (right_inv x)))
      subst y
      exact Subtype.ext (congrArg Prod.snd hy)
    clear_value J
    cases J'
    cases J
    congr

/-- Shared real combinations of quantifier-free equivalent tuples have the
same quantifier-free type in any common ball sorts containing the combinations. -/
theorem modularLatticeStructure_quantifierFree_eq_of_real_combinations
    (hunitE : ∀ x, ‖x‖ ≤ 1 ↔ ΘE x ≤ 1) (hunitF : ∀ x, ‖x‖ ≤ 1 ↔ ΘF x ≤ 1)
    (hfiniteE : ∀ x, ΘE x ≠ ∞) (hfiniteF : ∀ x, ΘF x ≠ ∞)
    (hbase : ∀ φ : Formula (nakanoSignature L) Γ, φ.IsQuantifierFree →
      φ.realize N b = φ.realize M a)
    {n : ℕ} {Δ : Context (nakanoSignature L) n}
    (a' : (M).Assignment Δ) (b' : (N).Assignment Δ) (c : Fin n → Fin m → ℝ)
    (ha' : ∀ i, (a' i).1 = ∑ j, c i j • (a j).1)
    (hb' : ∀ i, (b' i).1 = ∑ j, c i j • (b j).1) :
    ∀ φ : Formula (nakanoSignature L) Δ, φ.IsQuantifierFree → φ.realize N b' = φ.realize M a' := by
  let S := G[a]
  let T := G[b]
  have hterm {r : BallRadius} (t : Term (nakanoSignature L) Γ r) :=
    (modularLatticeStructure_quantifierFree_eq_iff_term_modular_eq ΘE ΘF
      hboundE hboundF hdiffE hdiffF hunitE hunitF hfiniteE hfiniteF a b).mp hbase t
  obtain ⟨J, ⟨hJ, _, hmod⟩, _⟩ := modularLatticeStructure_existsUnique_generatedSublatticeIsometry
    ΘE ΘF hboundE hboundF hdiffE hdiffF a b hunitE hunitF hfiniteE hfiniteF hterm
  let x (i : Fin m) : S.Space := ⟨(a i).1, ClosedBanachSublattice.subset_generated _ ⟨i, rfl⟩⟩
  let y (i : Fin n) : S.Space := ∑ j, c i j • x j
  have hy (i : Fin n) : (y i).1 = (a' i).1 := by
    simpa only [y, x, Submodule.coe_sum, Submodule.coe_smul] using (ha' i).symm
  have hmem (i : Fin n) : (a' i).1 ∈ S := hy i ▸ (y i).property
  have hmap (i : Fin n) : T.inclusion.comp J ⟨(a' i).1, hmem i⟩ = (b' i).1 := by
    have he : (⟨(a' i).1, hmem i⟩ : S.Space) = y i := Subtype.ext (hy i).symm
    rw [he]
    change (J.toLinearIsometry (∑ j, c i j • x j)).1 = _
    rw [map_sum]
    simp only [LinearIsometry.map_smul, Submodule.coe_sum, Submodule.coe_smul]
    exact (Finset.sum_congr rfl fun j _ => congrArg (fun z : F => c i j • z) (hJ j)).trans (hb' i).symm
  exact modularLatticeStructure_quantifierFree_eq_of_sublatticeIsometry ΘE ΘF
    hboundE hboundF hdiffE hdiffF a' b' hunitE hunitF hfiniteE hfiniteF S (T.inclusion.comp J)
    hmod hmem hmap

/-- Shared real combinations of the parameter coordinates preserve
quantifier-free agreement while leaving the new object fixed. -/
theorem modularLatticeStructure_quantifierFree_eq_over_real_combinations
    (hunitE : ∀ x, ‖x‖ ≤ 1 ↔ ΘE x ≤ 1) (hunitF : ∀ x, ‖x‖ ≤ 1 ↔ ΘF x ≤ 1)
    (hfiniteE : ∀ x, ΘE x ≠ ∞) (hfiniteF : ∀ x, ΘF x ≠ ∞)
    {k n : ℕ} {ρ : Context (nakanoSignature L) k} {Δ : Context (nakanoSignature L) n}
    {r : BallRadius} (x : ClosedBall E r) (y : ClosedBall F r)
    (f : (M).Assignment ρ) (g : (N).Assignment ρ)
    (hbase : ∀ φ : Formula (nakanoSignature L) (Context.cons r ρ), φ.IsQuantifierFree →
      @Formula.realize (nakanoSignature L) (k + 1) (Context.cons r ρ) N φ
        (Fin.cons y g : (N).Assignment (Context.cons r ρ)) =
      @Formula.realize (nakanoSignature L) (k + 1) (Context.cons r ρ) M φ
        (Fin.cons x f : (M).Assignment (Context.cons r ρ)))
    (a' : (M).Assignment Δ) (b' : (N).Assignment Δ) (c : Fin n → Fin k → ℝ)
    (ha' : ∀ i, (a' i).1 = ∑ j, c i j • (f j).1)
    (hb' : ∀ i, (b' i).1 = ∑ j, c i j • (g j).1) :
    ∀ φ : Formula (nakanoSignature L) (Context.cons r Δ), φ.IsQuantifierFree →
      @Formula.realize (nakanoSignature L) (n + 1) (Context.cons r Δ) N φ
        (Fin.cons y b' : (N).Assignment (Context.cons r Δ)) =
      @Formula.realize (nakanoSignature L) (n + 1) (Context.cons r Δ) M φ
        (Fin.cons x a' : (M).Assignment (Context.cons r Δ)) := by
  let d : Fin (n + 1) → Fin (k + 1) → ℝ :=
    Fin.cons (Fin.cons 1 (fun _ => 0)) (fun i => Fin.cons 0 (c i))
  apply modularLatticeStructure_quantifierFree_eq_of_real_combinations
    (Γ := Context.cons (L := nakanoSignature L) r ρ) (Δ := Context.cons (L := nakanoSignature L) r Δ)
    ΘE ΘF hboundE hboundF hdiffE hdiffF (Fin.cons x f) (Fin.cons y g)
    hunitE hunitF hfiniteE hfiniteF hbase (Fin.cons x a') (Fin.cons y b') d ?_ ?_
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [d, Fin.sum_univ_succ]
    · simpa only [d, Fin.cons_succ, Fin.sum_univ_succ, Fin.cons_zero, zero_smul, zero_add] using ha' j
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [d, Fin.sum_univ_succ]
    · simpa only [d, Fin.cons_succ, Fin.sum_univ_succ, Fin.cons_zero, zero_smul, zero_add] using hb' j

end Terms
end
end NakanoLattices

namespace NakanoLattices.BooleanNakanoData

open ContinuousLogic GurarijBanachLattice Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section

universe u v

/-- Lemma 2.4 on the original Boolean Nakano lattices, with the many-ball
quantifier-free type as hypothesis and the original modular in the conclusion. -/
theorem original_existsUnique_generatedSublatticeIsometry
    {K K' : CompactNakanoRange} (B : BooleanNakanoData.{u} K) (B' : BooleanNakanoData.{v} K')
    {L : LanguageParameters} (hL : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    (hL' : (2 : ℝ≥0∞) ^ K'.upper ≤ L.k₀)
    {m : ℕ} {Γ : Context (nakanoSignature L) m}
    (a : ∀ i : Fin m, ClosedBall B.Space (Γ i)) (b : ∀ i : Fin m, ClosedBall B'.Space (Γ i))
    (h : ∀ φ : Formula (nakanoSignature L) Γ, φ.IsQuantifierFree →
      φ.realize (B'.originalBallStructure L hL').toPrestructure (B'.originalBallAssignment hL' b) =
      φ.realize (B.originalBallStructure L hL).toPrestructure (B.originalBallAssignment hL a)) :
    let S := ClosedBanachSublattice.generated (range fun i => (a i).1)
    let T := ClosedBanachSublattice.generated (range fun i => (b i).1)
    ∃! J : LatticeLinearIsometry S.Space T.Space,
      (∀ i : Fin m,
        (J ⟨(a i).1, ClosedBanachSublattice.subset_generated _ ⟨i, rfl⟩⟩).1 = (b i).1) ∧
      Function.Surjective J ∧
      ∀ x : S.Space, B.modular x.1.1 B.exponent = B'.modular (J x).1.1 B'.exponent := by
  have hterm {r : BallRadius} (t : Term (nakanoSignature L) Γ r) :=
    (B.original_quantifierFree_eq_iff_term_modular_eq hL B' hL' a b).mp h t
  have hJ := modularLatticeStructure_existsUnique_generatedSublatticeIsometry B.cutModular B'.cutModular
    (B.cutModular_toReal_le_modularBound L hL) (B'.cutModular_toReal_le_modularBound L hL')
    (B.abs_cutModular_toReal_sub_le_on_ball L hL) (B'.abs_cutModular_toReal_sub_le_on_ball L hL')
    a b
    (fun x => by rw [B.cutModular_eq]; exact B.norm_le_one_iff_modular_le_one x)
    (fun x => by rw [B'.cutModular_eq]; exact B'.norm_le_one_iff_modular_le_one x)
    (fun x => by rw [B.cutModular_eq]; exact x.2.ne)
    (fun x => by rw [B'.cutModular_eq]; exact x.2.ne)
    (fun t => by simpa only [B.cutModular_eq, B'.cutModular_eq, originalBallTermValue] using hterm t)
  simpa only [B.cutModular_eq, B'.cutModular_eq] using hJ

end
end NakanoLattices.BooleanNakanoData
