import NakanoFoundations.EssentialRange
import NakanoLattices.MeasureAlgebras.ProductIntegral
import NakanoLattices.Signatures.BooleanNakanoBalls
import NakanoLattices.Signatures.BooleanExponentLawSupport

/-! The disjoint sum of original Boolean Nakano lattices and its coordinate inclusions. -/

namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing GurarijBanachLattice MeasureTheory Set
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

universe u v

variable {ι : Type u} {C : ι → Type v} [∀ i, CompleteBooleanAlgebra (C i)]

variable (μ : ∀ i, BooleanSigmaMeasureData (C i) (fun f : ℕ → C i => ⨆ n, f n))
  (p : ∀ i, BooleanNakanoExponent (fun f : ℕ → C i => ⨆ n, f n) (fun _ => isLUB_iSup))

local notation "joins" => (fun f : ℕ → _ => ⨆ n, f n)
local notation "joinLUB" => (fun _ => isLUB_iSup)
local notation "pSup" => booleanProductSup (fun _ => fun f : ℕ → _ => ⨆ n, f n)
local notation "pLUB" => isLUB_booleanProductSup (fun _ _ => isLUB_iSup)

local notation "mass" => booleanProductMeasure μ
local notation "X" => fun i => BooleanNakanoSpace (μ i) (p i)
local notation "S" => fun i => IntrinsicRationalScalar (C i) ⊥ ⊤

private theorem exists_nonzero_summand {b : ∀ i, C i} (hb : b ≠ ⊥) :
    ∃ i, b i ≠ ⊥ := by
  by_contra! h
  exact hb (funext h)

private theorem update_bot_le [DecidableEq ι] {b : ∀ i, C i} {i : ι} {c : C i}
    (hc : c ≤ b i) : Function.update (⊥ : ∀ i, C i) i c ≤ b := by
  intro j
  by_cases hji : j = i
  · subst j
    rw [Function.update_self]
    exact hc
  · rw [Function.update_of_ne hji]
    exact bot_le

/-- Atomlessness passes to the original Boolean disjoint sum. -/
theorem disjointSum_atomless
    (hsplit : ∀ i (b : C i), b ≠ ⊥ → ∃ c, ⊥ < c ∧ c < b)
    (b : ∀ i, C i) (hb : b ≠ ⊥) : ∃ c, ⊥ < c ∧ c < b := by
  classical
  obtain ⟨i, hi⟩ := exists_nonzero_summand hb
  obtain ⟨c, hc₀, hcb⟩ := hsplit i (b i) hi
  refine ⟨Function.update (⊥ : ∀ i, C i) i c, bot_lt_iff_ne_bot.mpr ?_,
    lt_of_le_of_ne (update_bot_le hcb.le) ?_⟩
  · intro h
    exact hc₀.ne' (by simpa only [Function.update_self] using congrFun h i)
  · intro h
    exact hcb.ne (by simpa only [Function.update_self] using congrFun h i)

/-- Semifiniteness passes to the original Boolean disjoint sum. -/
theorem disjointSum_semifinite
    (hsemi : ∀ i (b : C i), b ≠ ⊥ → ∃ c, c ≤ b ∧ c ≠ ⊥ ∧ (μ i).mass c < ∞)
    (b : ∀ i, C i) (hb : b ≠ ⊥) : ∃ c, c ≤ b ∧ c ≠ ⊥ ∧ (mass).mass c < ∞ := by
  classical
  obtain ⟨i, hi⟩ := exists_nonzero_summand hb
  obtain ⟨c, hcb, hc₀, hcm⟩ := hsemi i (b i) hi
  refine ⟨Function.update (⊥ : ∀ i, C i) i c, update_bot_le hcb, ?_, ?_⟩
  · intro h
    exact hc₀ (by simpa only [Function.update_self] using congrFun h i)
  · change (∑' j, (μ j).mass (Function.update (⊥ : ∀ i, C i) i c j)) < ∞
    rw [tsum_eq_single i]
    · rwa [Function.update_self]
    · intro j hji
      rw [Function.update_of_ne hji]
      exact ((μ j).mass_eq_zero_iff ⊥).mpr rfl

private theorem productExponent_value_coordinate (i : ι) {A : Set ℝ}
    (hA : MeasurableSet A) :
    (booleanScalarEvaluation pSup pLUB (booleanProductScalar (fun j => (p j).scalar))).value A hA i =
      (booleanScalarEvaluation joins joinLUB (p i).scalar).value A hA := by
  rw [booleanProductScalar_value (fun _ _ => isLUB_iSup) _ i hA, booleanProductScalarCoordinate_product]

variable {r s : ℝ} (hr : 1 ≤ r) (hrs : r ≤ s)
  (hfull : ∀ i, (booleanScalarEvaluation joins joinLUB (p i).scalar).value
    (Icc r s) measurableSet_Icc = ⊤)

/-- The product exponent has the shared bounds of the summands. -/
def disjointSumExponent : BooleanNakanoExponent (C := ∀ i, C i) pSup pLUB where
  scalar := booleanProductScalar (fun i => (p i).scalar)
  lower := r
  upper := s
  one_le_lower := hr
  lower_le_upper := hrs
  full := by
    funext i
    exact (productExponent_value_coordinate p i measurableSet_Icc).trans (hfull i)

local notation "q" => disjointSumExponent p hr hrs hfull
local notation "Y" => BooleanNakanoSpace mass q

/-- A Borel exponent event on the sum is the family of the summand events. -/
theorem disjointSumExponent_value_coordinate (i : ι) {A : Set ℝ} (hA : MeasurableSet A) :
    (booleanScalarEvaluation pSup pLUB (q).scalar).value A hA i =
      (booleanScalarEvaluation joins joinLUB (p i).scalar).value A hA :=
  productExponent_value_coordinate p i hA

/-- A Boolean-full Borel exponent condition on the summands is full on the sum. -/
theorem disjointSumExponent_value_top {A : Set ℝ} (hA : MeasurableSet A)
    (hAfull : ∀ i, (booleanScalarEvaluation joins joinLUB (p i).scalar).value A hA = ⊤) :
    (booleanScalarEvaluation pSup pLUB (q).scalar).value A hA = ⊤ := by
  funext i
  rw [disjointSumExponent_value_coordinate]
  exact hAfull i

/-- A nonempty sum has the same exact range when every summand has that range. -/
theorem disjointSumExponent_essentialRange [Nonempty ι] (K : Set ℝ)
    (hrange : ∀ i, K ⊆ sigmaBooleanEssentialRange
      (booleanScalarEvaluation joins joinLUB (p i).scalar) K) :
    sigmaBooleanEssentialRange (booleanScalarEvaluation pSup pLUB (q).scalar) K = K := by
  refine Subset.antisymm (fun _ h => h.1) ?_
  intro x hx
  let i : ι := Classical.choice (inferInstance : Nonempty ι)
  refine ⟨hx, fun ε hε hzero => (hrange i hx).2 ε hε ?_⟩
  rw [← disjointSumExponent_value_coordinate p hr hrs hfull i, hzero]
  rfl

section Inclusion

variable [DecidableEq ι]

private def disjointSumScalars (i : ι) (x : X i) : ∀ j, S j :=
  Function.update (fun j => (0 : X j).scalar) i x.scalar

private theorem disjointSumScalar_modular (i : ι) (x : X i) :
    booleanNakanoModular pSup pLUB mass (booleanProductScalar (disjointSumScalars μ p i x))
      (q).scalar = cutModular x := by
  rw [booleanProductNakanoModular_eq_tsum (fun _ _ => isLUB_iSup) μ]
  simp only [disjointSumExponent, booleanProductScalarCoordinate_product]
  rw [tsum_eq_single i]
  · rw [disjointSumScalars, Function.update_self]
  · intro j hj
    rw [disjointSumScalars, Function.update_of_ne hj, scalar_zero, booleanNakanoModular_zero]

/-- Extend a vector by zero on every other summand of the original Boolean product. -/
def disjointSumVector (i : ι) (x : X i) : Y :=
  ⟨booleanProductScalar (disjointSumScalars μ p i x),
    (disjointSumScalar_modular μ p hr hrs hfull i x).trans_lt x.finite_modular⟩

local notation "J" => disjointSumVector μ p hr hrs hfull

theorem disjointSumVector_modular (i : ι) (x : X i) : cutModular (J i x) = cutModular x :=
  disjointSumScalar_modular μ p hr hrs hfull i x

@[simp] theorem disjointSumVector_coordinate_self (i : ι) (x : X i) :
    booleanProductScalarCoordinate (J i x).scalar i = x.scalar := by
  change booleanProductScalarCoordinate (booleanProductScalar (disjointSumScalars μ p i x)) i = x.scalar
  rw [booleanProductScalarCoordinate_product, disjointSumScalars, Function.update_self]

theorem disjointSumVector_coordinate_of_ne {i j : ι} (hji : j ≠ i) (x : X i) :
    booleanProductScalarCoordinate (J i x).scalar j = (0 : X j).scalar := by
  change booleanProductScalarCoordinate (booleanProductScalar (disjointSumScalars μ p i x)) j =
    (0 : X j).scalar
  rw [booleanProductScalarCoordinate_product, disjointSumScalars, Function.update_of_ne hji]

omit [DecidableEq ι] in
private theorem disjointSumVector_ext {x y : Y}
    (h : ∀ i, booleanProductScalarCoordinate x.scalar i = booleanProductScalarCoordinate y.scalar i) :
    x = y := by
  apply ext
  apply IntrinsicRationalScalar.ext
  intro a
  funext i
  exact congrArg (fun f => f.cut a) (h i)

theorem disjointSumVector_add (i : ι) (x y : X i) : J i (x + y) = J i x + J i y := by
  apply disjointSumVector_ext
  intro j
  rw [scalar_add (J i x), booleanProductScalarCoordinate_add (fun _ _ => isLUB_iSup)]
  by_cases hji : j = i
  · subst j
    simp only [disjointSumVector_coordinate_self, scalar_add]
  · simp only [disjointSumVector_coordinate_of_ne _ _ _ _ _ hji]
    rw [← scalar_add, add_zero]

theorem disjointSumVector_smul (i : ι) (t : ℝ) (x : X i) : J i (t • x) = t • J i x := by
  apply disjointSumVector_ext
  intro j
  rw [scalar_smul t (J i x), booleanProductScalarCoordinate_smul (fun _ _ => isLUB_iSup)]
  by_cases hji : j = i
  · subst j
    simp only [disjointSumVector_coordinate_self, scalar_smul]
  · simp only [disjointSumVector_coordinate_of_ne _ _ _ _ _ hji]
    rw [← scalar_smul, smul_zero]

theorem disjointSumVector_abs (i : ι) (x : X i) : J i |x| = |J i x| := by
  apply disjointSumVector_ext
  intro j
  rw [scalar_abs (J i x), booleanProductScalarCoordinate_abs (fun _ _ => isLUB_iSup)]
  by_cases hji : j = i
  · subst j
    simp only [disjointSumVector_coordinate_self, scalar_abs]
  · simp only [disjointSumVector_coordinate_of_ne _ _ _ _ _ hji]
    rw [← scalar_abs, abs_zero]

theorem disjointSumVector_modular_smul (i : ι) (t : ℝ) (x : X i) :
    cutModular (t • J i x) = cutModular (t • x) := by
  rw [← disjointSumVector_smul, disjointSumVector_modular]

private theorem disjointSumVector_norm (i : ι) (x : X i) : ‖J i x‖ = ‖x‖ := by
  rw [norm_eq_gauge, norm_eq_gauge]
  unfold booleanNakanoLuxemburgGauge
  congr 1
  ext t
  change (0 < t ∧ cutModular (t⁻¹ • J i x) ≤ 1) ↔ (0 < t ∧ cutModular (t⁻¹ • x) ≤ 1)
  rw [disjointSumVector_modular_smul]

/-- The coordinate inclusion is a linear lattice isometry. -/
def disjointSumEmbedding (i : ι) : LatticeLinearIsometry (X i) Y where
  toLinearIsometry :=
    { toFun := J i
      map_add' := disjointSumVector_add μ p hr hrs hfull i
      map_smul' := disjointSumVector_smul μ p hr hrs hfull i
      norm_map' := disjointSumVector_norm μ p hr hrs hfull i }
  map_latticeAbs' := disjointSumVector_abs μ p hr hrs hfull i

private theorem disjointSumVector_support_coordinate (i j : ι) (x : X i) :
    booleanScalarSupport pSup pLUB (J i x).scalar j =
      booleanScalarSupport joins joinLUB (booleanProductScalarCoordinate (J i x).scalar j) := by
  rw [booleanScalarSupport_eq_abs_cut_zero, booleanScalarSupport_eq_abs_cut_zero]
  exact congrArg (fun f => f.cut 0) (booleanProductScalarCoordinate_abs (fun _ _ => isLUB_iSup) (J i x).scalar j)

/-- Different coordinate inclusions have disjoint images. -/
theorem disjointSumVector_disjoint {i j : ι} (hij : i ≠ j) (x : X i) (y : X j) :
    LatticeDisjoint (J i x) (J j y) := by
  have hzero (k : ι) : booleanScalarSupport joins joinLUB (0 : X k).scalar = ⊥ := by
    rw [booleanScalarSupport_eq_abs_cut_zero, ← scalar_abs, abs_zero, scalar_zero,
      booleanScalarConst_cut]
    simp
  apply (latticeDisjoint_iff_booleanScalarSupport_inf_eq_bot pSup pLUB
    (fun z : Y => z.scalar) (fun _ _ h => scalar_le_iff.mpr h)
    (fun _ _ h => ext h) scalar_zero scalar_abs scalar_inf _ _).mpr
  funext k
  change booleanScalarSupport pSup pLUB (J i x).scalar k ⊓
    booleanScalarSupport pSup pLUB (J j y).scalar k = (⊥ : C k)
  rw [disjointSumVector_support_coordinate, disjointSumVector_support_coordinate]
  by_cases hki : k = i
  · subst k
    rw [disjointSumVector_coordinate_of_ne μ p hr hrs hfull hij, hzero, inf_bot_eq]
  · rw [disjointSumVector_coordinate_of_ne μ p hr hrs hfull hki, hzero, bot_inf_eq]

end Inclusion
end
end NakanoLattices.BooleanNakanoSpace
