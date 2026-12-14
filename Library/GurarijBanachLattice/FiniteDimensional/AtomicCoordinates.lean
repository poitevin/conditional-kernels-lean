import GurarijBanachLattice.Foundations.BanachLattice
import GurarijBanachLattice.Foundations.LatticeDisjoint
import GurarijBanachLattice.Foundations.LatticeEmbedding
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.StdBasis

/-!
# Finite atomic coordinate Banach lattices

A finite-dimensional real Banach lattice has a positive pairwise-disjoint
atomic basis.  This file records the concrete coordinate model used by the
finite-dimensional recovery argument and the canonical synthesis map from
coordinate vectors to a chosen finite family in an ambient real vector
space.
-/

namespace GurarijBanachLattice

noncomputable section

universe u v

namespace LatticeDisjoint

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Lattice E] [RealBanachLattice E]

omit [NormedSpace ℝ E] [RealBanachLattice E] in
private theorem inf_eq_zero_of_nonnegative_of_le {a A b B : E}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (haA : a ≤ A) (hbB : b ≤ B)
    (hAB : A ⊓ B = 0) :
    a ⊓ b = 0 := by
  apply le_antisymm
  · exact (inf_le_inf haA hbB).trans_eq hAB
  · exact le_inf ha hb

private theorem add_eq_sup_of_inf_eq_zero {a b : E} (h : a ⊓ b = 0) :
    a + b = a ⊔ b := by
  have hsum := inf_add_sup a b
  rw [h, zero_add] at hsum
  exact hsum.symm

private theorem abs_sub_eq_add_of_inf_eq_zero {a b : E}
    (h : a ⊓ b = 0) :
    |a - b| = a + b := by
  calc
    |a - b| = b ⊔ a - b ⊓ a :=
      (sup_sub_inf_eq_abs_sub b a).symm
    _ = a ⊔ b - a ⊓ b := by rw [sup_comm, inf_comm]
    _ = a + b := by
      rw [h, sub_zero, ← add_eq_sup_of_inf_eq_zero h]

private theorem posPart_le_latticeAbs (x : E) : x⁺ ≤ |x| := by
  rw [← posPart_add_negPart x]
  exact le_add_of_nonneg_right (negPart_nonneg x)

private theorem negPart_le_latticeAbs (x : E) : x⁻ ≤ |x| := by
  rw [← posPart_add_negPart x]
  exact le_add_of_nonneg_left (posPart_nonneg x)

/-- Lattice absolute value is additive on lattice-disjoint vectors. -/
theorem abs_add {x y : E} (h : LatticeDisjoint x y) :
    |x + y| = |x| + |y| := by
  letI : DistribLattice E := AddCommGroup.toDistribLattice E
  have hxp_xn : x⁺ ⊓ x⁻ = 0 := posPart_inf_negPart_eq_zero x
  have hyp_yn : y⁺ ⊓ y⁻ = 0 := posPart_inf_negPart_eq_zero y
  have hxp_yp : x⁺ ⊓ y⁺ = 0 :=
    inf_eq_zero_of_nonnegative_of_le (posPart_nonneg x) (posPart_nonneg y)
      (posPart_le_latticeAbs x) (posPart_le_latticeAbs y) h
  have hxp_yn : x⁺ ⊓ y⁻ = 0 :=
    inf_eq_zero_of_nonnegative_of_le (posPart_nonneg x) (negPart_nonneg y)
      (posPart_le_latticeAbs x) (negPart_le_latticeAbs y) h
  have hxn_yp : x⁻ ⊓ y⁺ = 0 :=
    inf_eq_zero_of_nonnegative_of_le (negPart_nonneg x) (posPart_nonneg y)
      (negPart_le_latticeAbs x) (posPart_le_latticeAbs y) h
  have hxn_yn : x⁻ ⊓ y⁻ = 0 :=
    inf_eq_zero_of_nonnegative_of_le (negPart_nonneg x) (negPart_nonneg y)
      (negPart_le_latticeAbs x) (negPart_le_latticeAbs y) h
  have hP : x⁺ + y⁺ = x⁺ ⊔ y⁺ :=
    add_eq_sup_of_inf_eq_zero hxp_yp
  have hN : x⁻ + y⁻ = x⁻ ⊔ y⁻ :=
    add_eq_sup_of_inf_eq_zero hxn_yn
  have hPN : (x⁺ + y⁺) ⊓ (x⁻ + y⁻) = 0 := by
    rw [hP, hN, inf_sup_right x⁺ y⁺ (x⁻ ⊔ y⁻),
      inf_sup_left x⁺ x⁻ y⁻, inf_sup_left y⁺ x⁻ y⁻,
      hxp_xn, hxp_yn, inf_comm y⁺ x⁻, hxn_yp, hyp_yn]
    simp
  have hxy : x + y = (x⁺ + y⁺) - (x⁻ + y⁻) := by
    calc
      x + y = (x⁺ - x⁻) + (y⁺ - y⁻) := by
        rw [posPart_sub_negPart x, posPart_sub_negPart y]
      _ = (x⁺ + y⁺) - (x⁻ + y⁻) := by abel
  rw [hxy, abs_sub_eq_add_of_inf_eq_zero hPN,
    ← posPart_add_negPart x, ← posPart_add_negPart y]
  abel

private theorem sum_inf_eq_zero_of_pairwise {ι : Type*}
    (f : ι → E) (hf : ∀ i, 0 ≤ f i)
    (pairwise : Pairwise fun i j => f i ⊓ f j = 0)
    (s : Finset ι) {a : ι} (ha : a ∉ s) :
    (∑ i ∈ s, f i) ⊓ f a = 0 := by
  classical
  letI : DistribLattice E := AddCommGroup.toDistribLattice E
  induction s using Finset.induction_on generalizing a with
  | empty => simp [hf]
  | @insert b s hb induction =>
      have ha_s : a ∉ s := fun ha_s =>
        ha (Finset.mem_insert_of_mem ha_s)
      have hba : b ≠ a := fun hba =>
        ha (hba ▸ Finset.mem_insert_self b s)
      have hsum_b := induction hb
      have hsum_a := induction ha_s
      rw [Finset.sum_insert hb, add_comm,
        add_eq_sup_of_inf_eq_zero hsum_b,
        inf_sup_right (∑ i ∈ s, f i) (f b) (f a),
        hsum_a, pairwise hba, sup_idem]

/-- Lattice absolute value distributes over a finite sum of pairwise
lattice-disjoint vectors. -/
theorem abs_sum_of_pairwise {ι : Type*} (f : ι → E)
    (pairwise : Pairwise fun i j => LatticeDisjoint (f i) (f j))
    (s : Finset ι) :
    |∑ i ∈ s, f i| = ∑ i ∈ s, |f i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha induction =>
      have pairwiseAbs : Pairwise fun i j => |f i| ⊓ |f j| = 0 :=
        fun _ _ hij => pairwise hij
      have hdisjoint : LatticeDisjoint (∑ i ∈ s, f i) (f a) := by
        unfold LatticeDisjoint
        rw [induction]
        exact sum_inf_eq_zero_of_pairwise (fun i => |f i|)
          (fun i => abs_nonneg (f i)) pairwiseAbs s ha
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_comm (f a),
        hdisjoint.abs_add, induction]
      abel

/-- A vector disjoint from every member of a pairwise-disjoint finite family
is disjoint from their sum. -/
theorem sum_right_of_pairwise {ι : Type*} (left : E) (f : ι → E)
    (pairwise : Pairwise fun i j => LatticeDisjoint (f i) (f j))
    (leftDisjoint : ∀ i, LatticeDisjoint left (f i))
    (s : Finset ι) :
    LatticeDisjoint left (∑ i ∈ s, f i) := by
  classical
  letI : DistribLattice E := AddCommGroup.toDistribLattice E
  unfold LatticeDisjoint
  rw [abs_sum_of_pairwise f pairwise s]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha induction =>
      rw [Finset.sum_insert ha]
      have familyDisjoint :
          |f a| ⊓ (∑ i ∈ s, |f i|) = 0 := by
        rw [inf_comm]
        exact sum_inf_eq_zero_of_pairwise (fun i => |f i|)
          (fun i => abs_nonneg (f i)) pairwise s ha
      rw [add_eq_sup_of_inf_eq_zero familyDisjoint,
        inf_sup_left, leftDisjoint a, induction, sup_idem]

/-- The left-handed form of disjointness from a finite pairwise-disjoint
sum. -/
theorem sum_left_of_pairwise {ι : Type*} (f : ι → E) (right : E)
    (pairwise : Pairwise fun i j => LatticeDisjoint (f i) (f j))
    (rightDisjoint : ∀ i, LatticeDisjoint (f i) right)
    (s : Finset ι) :
    LatticeDisjoint (∑ i ∈ s, f i) right :=
  (sum_right_of_pairwise right f pairwise
    (fun i => (rightDisjoint i).symm) s).symm

/-- A finite sum of nonnegative pairwise lattice-disjoint vectors is below
every common upper bound of its summands. -/
theorem sum_le_of_pairwise {ι : Type*} (f : ι → E)
    (nonnegative : ∀ i, 0 ≤ f i)
    (pairwise : Pairwise fun i j => LatticeDisjoint (f i) (f j))
    (s : Finset ι) {bound : E} (boundNonnegative : 0 ≤ bound)
    (term_le : ∀ i ∈ s, f i ≤ bound) :
    ∑ i ∈ s, f i ≤ bound := by
  classical
  have pairwiseInf : Pairwise fun i j => f i ⊓ f j = 0 := by
    intro i j different
    simpa only [LatticeDisjoint, abs_of_nonneg (nonnegative i),
      abs_of_nonneg (nonnegative j)] using pairwise different
  induction s using Finset.induction_on with
  | empty => simpa using boundNonnegative
  | @insert a s notMem induction =>
      have sumInf : (∑ i ∈ s, f i) ⊓ f a = 0 :=
        sum_inf_eq_zero_of_pairwise f nonnegative pairwiseInf s notMem
      rw [Finset.sum_insert notMem, add_comm,
        add_eq_sup_of_inf_eq_zero sumInf]
      exact sup_le
        (induction fun i iMem => term_le i (Finset.mem_insert_of_mem iMem))
        (term_le a (Finset.mem_insert_self a s))

end LatticeDisjoint

/-- The standard finite atomic Banach lattice indexed by `ι`, equipped
with the supremum norm and pointwise lattice operations. -/
abbrev AtomicCoordinateLattice (ι : Type u) := ι → ℝ

namespace AtomicCoordinateLattice

variable {ι : Type u} [Fintype ι]

/-- The `i`-th positive coordinate atom. -/
def atom [DecidableEq ι] (i : ι) : AtomicCoordinateLattice ι :=
  Pi.single i 1

omit [Fintype ι] in
@[simp]
theorem atom_apply [DecidableEq ι] (i j : ι) :
    atom i j = if j = i then 1 else 0 := by
  simp [atom, Pi.single_apply]

omit [Fintype ι] in
/-- Every standard coordinate atom is positive. -/
theorem atom_nonnegative [DecidableEq ι] (i : ι) :
    0 ≤ atom i := by
  intro j
  simp only [atom_apply]
  split <;> positivity

/-- A standard coordinate atom has norm one. -/
@[simp]
theorem norm_atom [DecidableEq ι] (i : ι) :
    ‖atom i‖ = 1 := by
  simpa only [atom, norm_one] using
    (Pi.norm_single (G := fun _ : ι => ℝ) (i := i) (1 : ℝ))

omit [Fintype ι] in
/-- Distinct standard coordinate atoms are lattice-disjoint. -/
theorem disjoint_atom [DecidableEq ι] {i j : ι} (different : i ≠ j) :
    LatticeDisjoint (atom i) (atom j) := by
  unfold LatticeDisjoint
  funext coordinate
  simp only [Pi.inf_apply, Pi.zero_apply, Pi.abs_apply, atom_apply]
  by_cases first : coordinate = i
  · subst coordinate
    simp [different]
  · simp [first]

omit [Fintype ι] in
/-- The standard atoms are pairwise lattice-disjoint. -/
theorem pairwise_disjoint_atom [DecidableEq ι] :
    Pairwise fun i j : ι => LatticeDisjoint (atom i) (atom j) :=
  fun _ _ => disjoint_atom

/-- The ordinary function-space basis, named as the atomic basis of the
coordinate lattice. -/
def atomBasis : Module.Basis ι ℝ (AtomicCoordinateLattice ι) :=
  Pi.basisFun ℝ ι

@[simp]
theorem atomBasis_apply [DecidableEq ι] (i : ι) :
    atomBasis i = atom i := by
  rw [atomBasis, Pi.basisFun_apply]
  rfl

/-- Every coordinate vector is the finite linear combination of its atomic
coordinates. -/
theorem sum_smul_atom [DecidableEq ι]
    (coordinates : AtomicCoordinateLattice ι) :
    ∑ i, coordinates i • atom i = coordinates := by
  funext coordinate
  simp [atom_apply]

/-- Finite atomic coordinate lattices are finite-dimensional real vector
spaces. -/
instance instFiniteDimensional :
    FiniteDimensional ℝ (AtomicCoordinateLattice ι) :=
  (atomBasis (ι := ι)).finiteDimensional_of_finite

section Reindex

variable {κ : Type v} [Fintype κ]

/-- Relabelling a finite atom type gives a canonical lattice-linear
isometry of the corresponding coordinate Banach lattices. -/
def reindex (equivalence : ι ≃ κ) :
    LatticeLinearIsometry
      (AtomicCoordinateLattice ι) (AtomicCoordinateLattice κ) where
  toLinearIsometry :=
    { toLinearMap :=
        { toFun := fun coordinates j => coordinates (equivalence.symm j)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      norm_map' :=
        (IsometryEquiv.piCongrLeft'
          (Y := fun _ : ι => ℝ) equivalence).isometry.norm_map_of_map_zero rfl }
  map_latticeAbs' := fun _ => rfl

@[simp]
theorem reindex_apply (equivalence : ι ≃ κ)
    (coordinates : AtomicCoordinateLattice ι) (j : κ) :
    reindex equivalence coordinates j = coordinates (equivalence.symm j) :=
  rfl

/-- Relabelling sends each standard atom to the atom with the corresponding
new label. -/
@[simp]
theorem reindex_atom [DecidableEq ι] [DecidableEq κ]
    (equivalence : ι ≃ κ) (i : ι) :
    reindex equivalence (atom i) = atom (equivalence i) := by
  funext j
  simp only [reindex_apply, atom_apply]
  simp only [equivalence.symm_apply_eq]

end Reindex

section Synthesis

variable {E : Type v} [AddCommMonoid E] [Module ℝ E]

/-- The canonical linear map sending the standard coordinate atom `i` to a
prescribed vector `vectors i`. -/
def synthesis (vectors : ι → E) : AtomicCoordinateLattice ι →ₗ[ℝ] E where
  toFun coordinates := ∑ i, coordinates i • vectors i
  map_add' := by
    intro left right
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' := by
    intro scalar coordinates
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
      RingHom.id_apply]

@[simp]
theorem synthesis_apply (vectors : ι → E)
    (coordinates : AtomicCoordinateLattice ι) :
    synthesis vectors coordinates = ∑ i, coordinates i • vectors i :=
  rfl

@[simp]
theorem synthesis_atom [DecidableEq ι] (vectors : ι → E) (i : ι) :
    synthesis vectors (atom i) = vectors i := by
  simp [synthesis_apply, atom_apply]

/-- Synthesizing the standard coordinate atoms is the identity map. -/
theorem synthesis_standard_atoms [DecidableEq ι] :
    synthesis (fun i : ι => atom i) = LinearMap.id := by
  apply LinearMap.ext
  intro coordinates
  simpa only [synthesis_apply, LinearMap.id_apply] using
    sum_smul_atom coordinates

end Synthesis

section NormedSynthesis

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A direct finite-dimensional operator bound for the synthesis map. -/
theorem norm_synthesis_le (vectors : ι → E)
    (coordinates : AtomicCoordinateLattice ι) :
    ‖synthesis vectors coordinates‖ ≤
      (∑ i, ‖vectors i‖) * ‖coordinates‖ := by
  calc
    ‖synthesis vectors coordinates‖ ≤
        ∑ i, ‖coordinates i • vectors i‖ :=
      norm_sum_le Finset.univ (fun i => coordinates i • vectors i)
    _ = ∑ i, |coordinates i| * ‖vectors i‖ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ i, ‖coordinates‖ * ‖vectors i‖ := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_right
        (by simpa only [Real.norm_eq_abs] using
          (norm_le_pi_norm coordinates i)) (norm_nonneg _)
    _ = (∑ i, ‖vectors i‖) * ‖coordinates‖ := by
      rw [← Finset.mul_sum]
      exact mul_comm _ _

/-- The bounded synthesis operator associated to a finite vector family. -/
def synthesisContinuousLinearMap (vectors : ι → E) :
    AtomicCoordinateLattice ι →L[ℝ] E :=
  LinearMap.mkContinuous (synthesis vectors) (∑ i, ‖vectors i‖)
    (norm_synthesis_le vectors)

@[simp]
theorem synthesisContinuousLinearMap_apply (vectors : ι → E)
    (coordinates : AtomicCoordinateLattice ι) :
    synthesisContinuousLinearMap vectors coordinates =
      ∑ i, coordinates i • vectors i :=
  rfl

/-- The operator norm of synthesis is bounded by the sum of the norms of
the prescribed images of the atoms. -/
theorem norm_synthesisContinuousLinearMap_le (vectors : ι → E) :
    ‖synthesisContinuousLinearMap vectors‖ ≤ ∑ i, ‖vectors i‖ := by
  apply ContinuousLinearMap.opNorm_le_bound
  · exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  · exact norm_synthesis_le vectors

end NormedSynthesis

section LatticeSynthesis

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Lattice E] [RealBanachLattice E]

/-- Synthesis from nonnegative pairwise-disjoint images preserves lattice
absolute value. -/
theorem synthesis_latticeAbs (vectors : ι → E)
    (nonnegative : ∀ i, 0 ≤ vectors i)
    (pairwise : Pairwise fun i j => LatticeDisjoint (vectors i) (vectors j))
    (coordinates : AtomicCoordinateLattice ι) :
    synthesis vectors |coordinates| = |synthesis vectors coordinates| := by
  classical
  change (∑ i, |coordinates| i • vectors i) =
    |∑ i, coordinates i • vectors i|
  rw [LatticeDisjoint.abs_sum_of_pairwise
      (fun i => coordinates i • vectors i)
      (fun _ _ hij => LatticeDisjoint.smul
        (nonnegative _) (nonnegative _) (pairwise hij) _ _) Finset.univ]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.abs_apply,
    LatticeDisjoint.abs_smul_of_nonnegative
      (coordinates i) (nonnegative i)]

/-- The lattice-linear synthesis map associated to a nonnegative
pairwise-disjoint vector family. -/
def synthesisLatticeLinearMap (vectors : ι → E)
    (nonnegative : ∀ i, 0 ≤ vectors i)
    (pairwise : Pairwise fun i j => LatticeDisjoint (vectors i) (vectors j)) :
    LatticeLinearMap (AtomicCoordinateLattice ι) E where
  toLinearMap := synthesis vectors
  map_latticeAbs' := synthesis_latticeAbs vectors nonnegative pairwise

@[simp]
theorem synthesisLatticeLinearMap_apply (vectors : ι → E)
    (nonnegative : ∀ i, 0 ≤ vectors i)
    (pairwise : Pairwise fun i j => LatticeDisjoint (vectors i) (vectors j))
    (coordinates : AtomicCoordinateLattice ι) :
    synthesisLatticeLinearMap vectors nonnegative pairwise coordinates =
      synthesis vectors coordinates :=
  rfl

/-- Synthesis by nonzero nonnegative pairwise-disjoint vectors has trivial
kernel. -/
theorem synthesis_eq_zero_iff (vectors : ι → E)
    (nonnegative : ∀ i, 0 ≤ vectors i)
    (nonzero : ∀ i, vectors i ≠ 0)
    (pairwise : Pairwise fun i j => LatticeDisjoint (vectors i) (vectors j))
    (coordinates : AtomicCoordinateLattice ι) :
    synthesis vectors coordinates = 0 ↔ coordinates = 0 := by
  classical
  constructor
  · intro hsynthesis
    have hsynthesisAbs : synthesis vectors |coordinates| = 0 := by
      rw [synthesis_latticeAbs vectors nonnegative pairwise,
        hsynthesis, abs_zero]
    funext i
    have hterm_le :
        |coordinates i| • vectors i ≤ synthesis vectors |coordinates| := by
      rw [synthesis_apply]
      simpa only [Pi.abs_apply] using
        (Finset.single_le_sum
          (s := Finset.univ)
          (fun j _ =>
            smul_nonneg (abs_nonneg (coordinates j)) (nonnegative j))
          (Finset.mem_univ i))
    have hterm_zero : |coordinates i| • vectors i = 0 := by
      apply le_antisymm
      · exact hterm_le.trans_eq hsynthesisAbs
      · exact smul_nonneg (abs_nonneg (coordinates i)) (nonnegative i)
    have hcoordinateAbs : |coordinates i| = 0 :=
      (smul_eq_zero.mp hterm_zero).resolve_right (nonzero i)
    exact abs_eq_zero.mp hcoordinateAbs
  · rintro rfl
    exact LinearMap.map_zero _

/-- Synthesis by nonzero nonnegative pairwise-disjoint vectors is
injective. -/
theorem synthesis_injective (vectors : ι → E)
    (nonnegative : ∀ i, 0 ≤ vectors i)
    (nonzero : ∀ i, vectors i ≠ 0)
    (pairwise : Pairwise fun i j => LatticeDisjoint (vectors i) (vectors j)) :
    Function.Injective (synthesis vectors) := by
  intro left right hequal
  apply sub_eq_zero.mp
  apply (synthesis_eq_zero_iff vectors nonnegative nonzero pairwise
    (left - right)).mp
  rw [LinearMap.map_sub, hequal, sub_self]

end LatticeSynthesis

end AtomicCoordinateLattice

end
end GurarijBanachLattice
