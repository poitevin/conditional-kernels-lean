import ConditionalKernelsNondividing.TermRealizers
import NakanoLattices.Signatures.ExponentLaws
import NakanoLattices.Signatures.BooleanModularRigidity
import NakanoLattices.Signatures.QuantifierFreeTerms
import GurarijBanachLattice.FiniteDimensional.AtomicCoordinates
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Isomorphisms

/-! Chapter 4's comparison of finite positive disjoint families. -/

namespace NakanoLattices

open ContinuousLogic ConditionalKernelsNondividing GurarijBanachLattice
  MeasureTheory Nakano.ContinuousLogic Set
open scoped ENNReal

attribute [local instance] ClosedBanachSublattice.spaceRealBanachLattice

noncomputable section

set_option autoImplicit false

section Lattice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [RealBanachLattice E]
  {ι : Type*} (u : ι → E) (hpos : ∀ i, 0 ≤ u i)
  (hdis : Pairwise fun i j => LatticeDisjoint (u i) (u j))

include hpos hdis in
private theorem disjoint_smul_family (c : ι → ℝ) :
    Pairwise fun i j => LatticeDisjoint (c i • u i) (c j • u j) :=
  fun i j hij => LatticeDisjoint.smul (hpos i) (hpos j) (hdis hij) _ _

variable [Fintype ι]

/-- The coefficient map for a finite positive disjoint family preserves the lattice operations. -/
def disjointFamilyCombination : LatticeLinearMap (ι → ℝ) E where
  toLinearMap := Fintype.linearCombination ℝ u
  map_latticeAbs' c := by
    change (∑ i, |c i| • u i) = |∑ i, c i • u i|
    rw [LatticeDisjoint.abs_sum_of_pairwise _ (disjoint_smul_family u hpos hdis c)]
    exact Finset.sum_congr rfl fun i _ => (LatticeDisjoint.abs_smul_of_nonnegative _ (hpos i)).symm

@[simp]
theorem disjointFamilyCombination_apply (c : ι → ℝ) :
    disjointFamilyCombination u hpos hdis c = ∑ i, c i • u i := rfl


/-- The finite linear span of a positive disjoint family, with its inherited lattice. -/
def disjointFamilySpan : ClosedBanachSublattice E where
  toClosedSubmodule := ⟨(Fintype.linearCombination ℝ u).range, Submodule.closed_of_finiteDimensional _⟩
  latticeAbs_mem' := by
    rintro x ⟨c, rfl⟩
    refine ⟨|c|, ?_⟩
    exact (disjointFamilyCombination u hpos hdis).map_latticeAbs c

theorem disjointFamilySpan_eq_span :
    (disjointFamilySpan u hpos hdis).toClosedSubmodule.toSubmodule =
      Submodule.span ℝ (range u) :=
  Fintype.range_linearCombination ℝ u

/-- A real combination, regarded as a vector in the finite lattice span. -/
def disjointFamilySpanCombination (c : ι → ℝ) : (disjointFamilySpan u hpos hdis).Space :=
  ⟨∑ i, c i • u i, ⟨c, rfl⟩⟩

end Lattice

section OriginalModular

variable {C : Type*} [BooleanAlgebra C]
  (cSup : (ℕ → C) → C) (hcSup : ∀ a, IsLUB (range a) (cSup a))
  (m : BooleanSigmaMeasureData C cSup)

local notation "S" => IntrinsicRationalScalar C ⊥ ⊤

/-- The exponent-law scaling formula holds for every real coefficient. -/
theorem booleanNakanoModular_smul_eq_lintegral_abs (f p : S) {K : Set ℝ}
    (hK : MeasurableSet K) (hK₁ : K ⊆ Ici 1)
    (hfull : (booleanScalarEvaluation cSup hcSup p).value K hK = ⊤) (c : ℝ) :
    booleanNakanoModular cSup hcSup m (booleanScalarSmul cSup hcSup c f) p =
      ∫⁻ q, ENNReal.ofReal (|c| ^ (q : ℝ)) ∂booleanExponentDistribution cSup hcSup m f p K := by
  by_cases hc : c = 0
  · subst c
    have hzero : booleanScalarSmul cSup hcSup 0 f = booleanScalarConst cSup hcSup 0 := by
      let β := booleanScalarEvaluation cSup hcSup f
      have hf : (coordinateScalar β hcSup id measurable_id).toRational = f :=
        IntrinsicRationalScalar.ext (booleanScalarEvaluation_cut cSup hcSup f)
      rw [← hf, booleanScalarSmul_coordinate, booleanScalarConst_coordinate cSup hcSup β]
      simp only [zero_mul]
    rw [hzero, booleanNakanoModular_zero]
    have hpow (q : K) : (0 : ℝ) ^ (q : ℝ) = 0 :=
      Real.zero_rpow (zero_lt_one.trans_le (hK₁ q.property)).ne'
    simp [hpow]
  · rw [← booleanExponentDistribution_univ cSup hcSup m _ p hK hK₁ hfull,
      booleanExponentDistribution_smul cSup hcSup m f p hK hK₁ hc,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [RealBanachLattice E]

private theorem booleanNakanoModular_sum_of_disjoint {ι : Type*}
    (value : E → S) (p : S)
    (hzero : value 0 = booleanScalarConst cSup hcSup 0)
    (hadd : ∀ x y, value (x + y) = booleanScalarAdd cSup hcSup (value x) (value y))
    (hsupport : ∀ ⦃x y⦄, LatticeDisjoint x y →
      booleanScalarSupport cSup hcSup (value x) ⊓ booleanScalarSupport cSup hcSup (value y) = ⊥)
    (w : ι → E)
    (hd : Pairwise fun i j => LatticeDisjoint (w i) (w j)) (s : Finset ι) :
    booleanNakanoModular cSup hcSup m (value (∑ i ∈ s, w i)) p =
      ∑ i ∈ s, booleanNakanoModular cSup hcSup m (value (w i)) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hzero, booleanNakanoModular_zero]
  | @insert i s hi ih =>
    have hdisjoint : LatticeDisjoint (w i) (∑ j ∈ s, w j) := by
      let w' : s → E := fun j => w j.1
      have hd' : Pairwise fun j k => LatticeDisjoint (w' j) (w' k) :=
        fun j k hjk => hd (fun h => hjk (Subtype.ext h))
      simpa only [w', Finset.sum_coe_sort] using
        LatticeDisjoint.sum_right_of_pairwise (w i) w' hd'
          (fun j => hd (fun h => hi (h ▸ j.property))) Finset.univ
    rw [Finset.sum_insert hi, Finset.sum_insert hi, hadd,
      booleanNakanoModular_add_of_support_inf_eq_bot cSup hcSup m _ _ p (hsupport hdisjoint), ih]

/-- The modular of a combination of disjoint vectors is the sum of the
scale integrals of their individual exponent laws on the original algebra. -/
theorem booleanNakanoModular_sum_smul_eq_sum_lintegral {ι : Type*} [Fintype ι]
    (value : E → S) (p : S)
    (hzero : value 0 = booleanScalarConst cSup hcSup 0)
    (hadd : ∀ x y, value (x + y) = booleanScalarAdd cSup hcSup (value x) (value y))
    (hsupport : ∀ ⦃x y⦄, LatticeDisjoint x y →
      booleanScalarSupport cSup hcSup (value x) ⊓ booleanScalarSupport cSup hcSup (value y) = ⊥)
    (hsmul : ∀ c x, value (c • x) = booleanScalarSmul cSup hcSup c (value x))
    {K : Set ℝ} (hK : MeasurableSet K) (hK₁ : K ⊆ Ici 1)
    (hfull : (booleanScalarEvaluation cSup hcSup p).value K hK = ⊤)
    (u : ι → E) (hpos : ∀ i, 0 ≤ u i)
    (hdis : Pairwise fun i j => LatticeDisjoint (u i) (u j)) (c : ι → ℝ) :
    booleanNakanoModular cSup hcSup m (value (∑ i, c i • u i)) p =
      ∑ i, ∫⁻ q, ENNReal.ofReal (|c i| ^ (q : ℝ))
        ∂booleanExponentDistribution cSup hcSup m (value (u i)) p K := by
  rw [booleanNakanoModular_sum_of_disjoint cSup hcSup m value p hzero hadd hsupport _
    (disjoint_smul_family u hpos hdis c)]
  apply Finset.sum_congr rfl
  intro i _
  rw [hsmul, booleanNakanoModular_smul_eq_lintegral_abs cSup hcSup m _ _ hK hK₁ hfull]

end OriginalModular

section NormComparison

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : Type*} [Fintype ι] (f : ι → E) (g : ι → F) (Θ : E → ℝ≥0∞) (Ψ : F → ℝ≥0∞)

/-- Equality of finite combination modulars determines the norms by the
dyadic description of the two Luxemburg unit balls. -/
theorem norm_sum_smul_eq_of_modular_eq
    (hunit : ∀ x, ‖x‖ ≤ 1 ↔ Θ x ≤ 1) (hunit' : ∀ y, ‖y‖ ≤ 1 ↔ Ψ y ≤ 1)
    (hmod : ∀ c : ι → ℝ, Θ (∑ i, c i • f i) = Ψ (∑ i, c i • g i)) (c : ι → ℝ) :
    ‖∑ i, c i • f i‖ = ‖∑ i, c i • g i‖ := by
  have hs : ENNReal.ofReal '' {t : ℝ | IsPositiveDyadic t ∧ Θ (t • ∑ i, c i • f i) ≤ 1} =
      ENNReal.ofReal '' {t : ℝ | IsPositiveDyadic t ∧ Ψ (t • ∑ i, c i • g i) ≤ 1} := by
    apply congrArg (fun T : Set ℝ => ENNReal.ofReal '' T)
    ext t
    simp only [mem_setOf_eq, Finset.smul_sum, ← mul_smul]
    rw [hmod]
  have hn := congrArg (fun T : Set ℝ≥0∞ => ((sSup T)⁻¹).toReal) hs
  dsimp only at hn
  rw [sSup_positiveDyadic_sublevels Θ hunit, sSup_positiveDyadic_sublevels Ψ hunit',
    inv_inv, inv_inv, ENNReal.toReal_ofReal (norm_nonneg _),
    ENNReal.toReal_ofReal (norm_nonneg _)] at hn
  exact hn

end NormComparison

section SpanComparison

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [RealBanachLattice E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [RealBanachLattice F]
  {ι : Type*} [Fintype ι] (f : ι → E) (g : ι → F)
  (hfpos : ∀ i, 0 ≤ f i) (hgpos : ∀ i, 0 ≤ g i)
  (hf : Pairwise fun i j => LatticeDisjoint (f i) (f j))
  (hg : Pairwise fun i j => LatticeDisjoint (g i) (g j))
  (Θ : E → ℝ≥0∞) (Ψ : F → ℝ≥0∞)

set_option maxHeartbeats 800000 in
/-- The correspondence on the generators extends to a surjective
modular-preserving lattice isometry of their finite linear spans. -/
theorem exists_disjointFamilySpan_isometry_of_modular_eq
    (hmod : ∀ c : ι → ℝ, Θ (∑ i, c i • f i) = Ψ (∑ i, c i • g i))
    (hnorm : ∀ c : ι → ℝ, ‖∑ i, c i • f i‖ = ‖∑ i, c i • g i‖) :
    ∃ J : LatticeLinearIsometry (disjointFamilySpan f hfpos hf).Space
        (disjointFamilySpan g hgpos hg).Space,
      Function.Surjective J ∧
      (∀ c, J (disjointFamilySpanCombination f hfpos hf c) =
        disjointFamilySpanCombination g hgpos hg c) ∧
      ∀ x, Ψ (J x).1 = Θ x.1 := by
  let F := Fintype.linearCombination ℝ f
  let G := Fintype.linearCombination ℝ g
  have hnorm' (c : ι → ℝ) : ‖F c‖ = ‖G c‖ := hnorm c
  have hker : F.ker = G.ker := by
    ext c
    have hF : F c = 0 ↔ ‖F c‖ = 0 := norm_eq_zero.symm
    have hG : G c = 0 ↔ ‖G c‖ = 0 := norm_eq_zero.symm
    rw [LinearMap.mem_ker, LinearMap.mem_ker, hF, hG, hnorm']
  let J := F.quotKerEquivRange.symm.trans ((F.ker.quotEquivOfEq G.ker hker).trans G.quotKerEquivRange)
  have hJ (c : ι → ℝ) (hc : F c ∈ F.range) : (J ⟨F c, hc⟩).1 = G c := by
    simp [J]
  have hJnorm (x : F.range) : ‖J x‖ = ‖x‖ := by
    obtain ⟨x, ⟨c, rfl⟩⟩ := x
    change ‖(J ⟨F c, _⟩).1‖ = ‖F c‖
    rw [hJ, hnorm']
  let I : LatticeLinearIsometry (disjointFamilySpan f hfpos hf).Space
      (disjointFamilySpan g hgpos hg).Space :=
    { toLinearIsometry := ⟨J.toLinearMap, hJnorm⟩
      map_latticeAbs' := by
        rintro ⟨x, ⟨c, rfl⟩⟩
        apply Subtype.ext
        have hF : F |c| = |F c| := (disjointFamilyCombination f hfpos hf).map_latticeAbs c
        have hG : G |c| = |G c| := (disjointFamilyCombination g hgpos hg).map_latticeAbs c
        have hFmem : |F c| ∈ F.range := ⟨|c|, hF⟩
        have hFabs : (⟨|F c|, hFmem⟩ : F.range) = ⟨F |c|, ⟨|c|, rfl⟩⟩ :=
          Subtype.ext hF.symm
        change (J ⟨|F c|, hFmem⟩).1 = |(J ⟨F c, _⟩).1|
        rw [hFabs, hJ, hJ, hG] }
  refine ⟨I, J.surjective, ?_, ?_⟩
  · intro c
    exact Subtype.ext (hJ c _)
  · rintro ⟨x, ⟨c, rfl⟩⟩
    change Ψ (J ⟨F c, _⟩).1 = Θ (F c)
    rw [hJ]
    exact (hmod c).symm

end SpanComparison

section ManyBallComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [RealBanachLattice E]
  {ι : Type*} [Fintype ι] {L : LanguageParameters} {n : ℕ} {Γ : Context (nakanoSignature L) n}
  (Θ : E → ℝ≥0∞)
  (hbound : ∀ r (x : ClosedBall E r), (Θ x.1).toReal ≤ modularBound L r)
  (hdiff : ∀ r (x y : ClosedBall E r), |(Θ x.1).toReal - (Θ y.1).toReal| ≤
    ((modularBound L (r + r) : ℝ) / (r : ℕ)) * ‖x.1 - y.1‖)

set_option quotPrecheck false
local notation "M" => (modularLatticeStructure L Θ hbound hdiff).toPrestructure

/-- A term in corresponding real combinations has the same coefficient
in each lattice, computed by evaluating that term on the coefficients. -/
theorem modularLatticeStructure_term_disjointFamilyCombination
    (a : (M).Assignment Γ) (J : LatticeLinearMap (ι → ℝ) E)
    (c : Fin n → ι → ℝ) (ha : ∀ i, (a i).1 = J (c i))
    {r : BallRadius} (t : Term (nakanoSignature L) Γ r) :
    (t.realize M a).1 = J (fun j => termRealizer t (fun i => c i j)) := by
  refine Term.rec (motive := fun _ s =>
    (s.realize M a).1 = J (fun j => termRealizer s (fun i => c i j))) ?_ ?_ t
  · intro _ var
    cases var with
    | ofIndex i => exact ha i
  · intro _ _ _ symbol args ih
    cases symbol with
    | zero =>
      change 0 = J 0
      exact J.map_zero.symm
    | inclusion => exact ih 0
    | smul q =>
      change (q : ℝ) • ((args 0).realize M a).1 =
        J ((q : ℝ) • (fun j => termRealizer (args 0) (fun i => c i j)))
      rw [ih 0, J.map_smul]
    | add =>
      change ((args 0).realize M a).1 + ((args 1).realize M a).1 = J (_ + _)
      rw [J.map_add, ih 0, ih 1]
    | inf =>
      change ((args 0).realize M a).1 ⊓ ((args 1).realize M a).1 = J (_ ⊓ _)
      rw [J.map_inf, ih 0, ih 1]
    | sup =>
      change ((args 0).realize M a).1 ⊔ ((args 1).realize M a).1 = J (_ ⊔ _)
      rw [J.map_sup, ih 0, ih 1]
    | abs =>
      change |((args 0).realize M a).1| = J |(fun j => termRealizer (args 0) (fun i => c i j))|
      rw [ih 0, J.map_latticeAbs]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [RealBanachLattice F]
  (Ψ : F → ℝ≥0∞)
  (hbound' : ∀ r (x : ClosedBall F r), (Ψ x.1).toReal ≤ modularBound L r)
  (hdiff' : ∀ r (x y : ClosedBall F r), |(Ψ x.1).toReal - (Ψ y.1).toReal| ≤
    ((modularBound L (r + r) : ℝ) / (r : ℕ)) * ‖x.1 - y.1‖)

local notation "N" => (modularLatticeStructure L Ψ hbound' hdiff').toPrestructure

/-- Equality of combination modulars gives equality of quantifier-free
types on the same sorts of two modular lattices. -/
theorem modularLatticeStructure_quantifierFree_eq_of_disjointFamilies
    (hunit : ∀ x, ‖x‖ ≤ 1 ↔ Θ x ≤ 1) (hunit' : ∀ y, ‖y‖ ≤ 1 ↔ Ψ y ≤ 1)
    (hfinite : ∀ x, Θ x ≠ ∞) (hfinite' : ∀ y, Ψ y ≠ ∞)
    (f : ι → E) (g : ι → F) (hfpos : ∀ i, 0 ≤ f i) (hgpos : ∀ i, 0 ≤ g i)
    (hf : Pairwise fun i j => LatticeDisjoint (f i) (f j))
    (hg : Pairwise fun i j => LatticeDisjoint (g i) (g j))
    (hmod : ∀ c : ι → ℝ, Θ (∑ i, c i • f i) = Ψ (∑ i, c i • g i))
    (a : (M).Assignment Γ) (b : (N).Assignment Γ) (c : Fin n → ι → ℝ)
    (ha : ∀ i, (a i).1 = ∑ j, c i j • f j) (hb : ∀ i, (b i).1 = ∑ j, c i j • g j) :
    ∀ φ : Formula (nakanoSignature L) Γ, φ.IsQuantifierFree →
      φ.realize N b = φ.realize M a := by
  apply (modularLatticeStructure_quantifierFree_eq_iff_term_modular_eq Θ Ψ hbound hbound'
    hdiff hdiff' hunit hunit' hfinite hfinite' a b).mpr
  intro r t
  rw [modularLatticeStructure_term_disjointFamilyCombination Θ hbound hdiff a
      (disjointFamilyCombination f hfpos hf) c ha,
    modularLatticeStructure_term_disjointFamilyCombination Ψ hbound' hdiff' b
      (disjointFamilyCombination g hgpos hg) c hb]
  simpa only [disjointFamilyCombination_apply] using hmod (fun j => termRealizer t (fun i => c i j))

end ManyBallComparison

namespace BooleanNakanoData

universe u v

variable {K : CompactNakanoRange} (B : BooleanNakanoData.{u} K)
  {ι : Type*} [Fintype ι]

/-- The disjoint modular sum on the original Nakano balls' underlying lattice. -/
theorem modular_sum_smul_eq_sum_lintegral (f : ι → B.Space) (hfpos : ∀ i, 0 ≤ f i)
    (hf : Pairwise fun i j => LatticeDisjoint (f i) (f j)) (c : ι → ℝ) :
    B.modular (∑ i, c i • f i : B.Space).1 B.exponent =
      ∑ i, ∫⁻ q, ENNReal.ofReal (|c i| ^ (q : ℝ)) ∂B.vectorExponentDistribution (f i) := by
  rw [← B.cutModular_eq]
  exact booleanNakanoModular_sum_smul_eq_sum_lintegral (E := B.Space) B.countableSup B.isLUB_countableSup
    B.measure Subtype.val B.exponent B.val_zero_eq_boolean B.val_add_eq_boolean
    (fun {_ _} h => by
      simpa only [B.booleanScalarSupport_eq_vectorSupport] using
        (B.latticeDisjoint_iff_support_inf_eq_bot _ _).mp h)
    B.val_smul_eq_boolean K.compact.isClosed.measurableSet K.one_le B.exponent_value_top f hfpos hf c

variable (D : BooleanNakanoData.{v} K)
  (f : ι → B.Space) (g : ι → D.Space) (hfpos : ∀ i, 0 ≤ f i) (hgpos : ∀ i, 0 ≤ g i)
  (hf : Pairwise fun i j => LatticeDisjoint (f i) (f j))
  (hg : Pairwise fun i j => LatticeDisjoint (g i) (g j))
  (hlaw : ∀ i, B.vectorExponentDistribution (f i) = D.vectorExponentDistribution (g i))

include hfpos hgpos hf hg hlaw in
/-- Matching exponent distributions give matching modulars at all real coefficients. -/
theorem modular_sum_smul_eq_of_matching_laws (c : ι → ℝ) :
    B.modular (∑ i, c i • f i : B.Space).1 B.exponent =
      D.modular (∑ i, c i • g i : D.Space).1 D.exponent := by
  rw [B.modular_sum_smul_eq_sum_lintegral f hfpos hf, D.modular_sum_smul_eq_sum_lintegral g hgpos hg]
  simp_rw [hlaw]

include hfpos hgpos hf hg hlaw in
/-- Corresponding real combinations have the same Luxemburg norm. -/
theorem norm_sum_smul_eq_of_matching_laws (c : ι → ℝ) :
    ‖∑ i, c i • f i‖ = ‖∑ i, c i • g i‖ :=
  norm_sum_smul_eq_of_modular_eq f g (fun x => B.modular x.1 B.exponent)
    (fun x => D.modular x.1 D.exponent) B.norm_le_one_iff_modular_le_one
    D.norm_le_one_iff_modular_le_one
    (B.modular_sum_smul_eq_of_matching_laws D f g hfpos hgpos hf hg hlaw) c

include hfpos hgpos hf hg hlaw in
/-- The correspondence on the generators extends to a surjective
modular-preserving lattice isometry of their finite linear spans. -/
theorem exists_disjointFamilySpan_isometry :
    ∃ J : LatticeLinearIsometry (disjointFamilySpan f hfpos hf).Space
        (disjointFamilySpan g hgpos hg).Space,
      Function.Surjective J ∧
      (∀ c, J (disjointFamilySpanCombination f hfpos hf c) =
        disjointFamilySpanCombination g hgpos hg c) ∧
      ∀ x, D.modular (J x).1.1 D.exponent = B.modular x.1.1 B.exponent :=
  exists_disjointFamilySpan_isometry_of_modular_eq f g hfpos hgpos hf hg
    (fun x => B.modular x.1 B.exponent) (fun x => D.modular x.1 D.exponent)
    (B.modular_sum_smul_eq_of_matching_laws D f g hfpos hgpos hf hg hlaw)
    (B.norm_sum_smul_eq_of_matching_laws D f g hfpos hgpos hf hg hlaw)

section Terms

variable {L : LanguageParameters} (hL : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
  {n : ℕ} {Γ : Context (nakanoSignature L) n}

set_option quotPrecheck false
local notation "M" => (B.originalBallStructure L hL).toPrestructure

include hfpos hgpos hf hg hlaw in
/-- Corresponding combinations of the disjoint families have the same
quantifier-free type in any common choice of the original ball sorts. -/
theorem original_quantifierFree_eq_of_disjointFamilies
    (a : ∀ i : Fin n, ClosedBall B.Space (Γ i)) (b : ∀ i : Fin n, ClosedBall D.Space (Γ i))
    (c : Fin n → ι → ℝ)
    (ha : ∀ i, (a i).1 = ∑ j, c i j • f j) (hb : ∀ i, (b i).1 = ∑ j, c i j • g j) :
    ∀ φ : Formula (nakanoSignature L) Γ, φ.IsQuantifierFree →
      φ.realize (D.originalBallStructure L hL).toPrestructure (D.originalBallAssignment hL b) =
      φ.realize M (B.originalBallAssignment hL a) :=
  modularLatticeStructure_quantifierFree_eq_of_disjointFamilies B.cutModular
    (B.cutModular_toReal_le_modularBound L hL) (B.abs_cutModular_toReal_sub_le_on_ball L hL)
    D.cutModular (D.cutModular_toReal_le_modularBound L hL) (D.abs_cutModular_toReal_sub_le_on_ball L hL)
    (fun x => by rw [B.cutModular_eq]; exact B.norm_le_one_iff_modular_le_one x)
    (fun y => by rw [D.cutModular_eq]; exact D.norm_le_one_iff_modular_le_one y)
    (fun x => by rw [B.cutModular_eq]; exact x.2.ne)
    (fun y => by rw [D.cutModular_eq]; exact y.2.ne)
    f g hfpos hgpos hf hg
    (fun d => by
      rw [B.cutModular_eq, D.cutModular_eq]
      exact B.modular_sum_smul_eq_of_matching_laws D f g hfpos hgpos hf hg hlaw d)
    (B.originalBallAssignment hL a) (D.originalBallAssignment hL b) c ha hb

end Terms

end BooleanNakanoData

end

end NakanoLattices
