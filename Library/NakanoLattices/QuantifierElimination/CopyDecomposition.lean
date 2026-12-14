import NakanoLattices.MeasureAlgebras.BooleanAtomlessSplitting
import NakanoLattices.MeasureAlgebras.BooleanEventDistribution
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! The finite exponent-cell tests in Chapter 4's decomposition-copying proof. -/

namespace NakanoLattices

open MeasureTheory Set
open scoped ENNReal

noncomputable section

section Cells

variable {C Z : Type*} [BooleanAlgebra C] [MeasurableSpace Z]
  {cSup : (ℕ → C) → C} (hcSup : ∀ f, IsLUB (range f) (cSup f))
  (β : SigmaBooleanEvaluation Z C cSup)

include hcSup in
private theorem value_finset_iUnion {ι : Type*} (u : Finset ι)
    (s : ι → Set Z) (hs : ∀ j, MeasurableSet (s j)) :
    β.value (⋃ j ∈ u, s j) (MeasurableSet.biUnion u.finite_toSet.countable fun j _ => hs j) =
      u.sup fun j => β.value (s j) (hs j) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using β.map_empty
  | @insert j u hj ih =>
    simpa only [Finset.set_biUnion_insert, Finset.sup_insert] using
      (β.map_union hcSup (s j) (⋃ k ∈ u, s k) (hs j)
        (MeasurableSet.biUnion u.finite_toSet.countable fun k _ => hs k)).trans
        (congrArg (β.value (s j) (hs j) ⊔ ·) ih)

variable (μ : BooleanSigmaMeasureData C cSup)

include hcSup in
/-- A finite partition of the exponent space gives one Boolean decomposition
matching the masses of every source law on every cell. -/
theorem exists_partition_matching_borel_cell_masses
    (hfin : μ.mass ⊤ < ∞)
    (hsplit : ∀ a : C, a ≠ ⊥ → ∃ b, ⊥ < b ∧ b < a)
    {ι : Type*} [Fintype ι] (s : ι → Set Z) (hs : ∀ j, MeasurableSet (s j))
    (hdis : Pairwise fun j k => Disjoint (s j) (s k)) (hcover : (⋃ j, s j) = univ)
    {n : ℕ} (law : Fin n → Measure Z) (hlaw : Measure.sum law = coordinateDistribution β hcSup μ) :
    ∃ a : Fin n → C, Pairwise (fun i j => Disjoint (a i) (a j)) ∧
      Finset.univ.sup a = ⊤ ∧ ∀ i j, μ.mass (a i ⊓ β.value (s j) (hs j)) = law i (s j) := by
  let cell (j : ι) := β.value (s j) (hs j)
  have hd : Pairwise fun j k => Disjoint (cell j) (cell k) := by
    intro j k hjk
    apply disjoint_iff.mpr
    change β.value (s j) (hs j) ⊓ β.value (s k) (hs k) = ⊥
    rw [← β.map_inter hcSup _ _ (hs j) (hs k)]
    exact (by
      have h := Set.disjoint_iff_inter_eq_empty.mp (hdis hjk)
      simpa only [h] using β.map_empty)
  have hjoin : Finset.univ.sup cell = ⊤ := by
    have h := value_finset_iUnion hcSup β Finset.univ s hs
    simpa [hcover, cell, β.map_univ] using h.symm
  have hmass (j : ι) : (∑ i, law i (s j)) = μ.mass (cell j) := by
    rw [← Measure.finset_sum_apply, ← Measure.sum_fintype, hlaw,
      coordinateDistribution_apply β hcSup μ (hs j)]
  obtain ⟨a, ha, haj, hm⟩ := exists_partition_matching_cell_masses cSup hcSup μ
    hsplit cell hd (fun j => (booleanMeasureMass_mono cSup hcSup μ le_top).trans_lt hfin)
    (fun j i => law i (s j)) hmass
  exact ⟨a, ha, haj.trans hjoin, hm⟩

end Cells

section Estimates

variable {Z : Type*} [MeasurableSpace Z] {ι : Type*} [Fintype ι]
  (s : ι → Set Z) (hs : ∀ j, MeasurableSet (s j))
  (hdis : Pairwise fun j k => Disjoint (s j) (s k)) (hcover : (⋃ j, s j) = univ)

include hs hdis hcover in
/-- Matching cell masses controls the discrepancy between the integrals of
any test with oscillation bounded by δ around a chosen constant on each cell. -/
theorem abs_integral_sub_le_of_cell_masses_eq
    (μ ν : Measure Z) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hmass : ∀ j, μ (s j) = ν (s j))
    (g : Z → ℝ) (hgμ : Integrable g μ) (hgν : Integrable g ν)
    (center : ι → ℝ) {δ : ℝ} (hδ : ∀ j x, x ∈ s j → |g x - center j| ≤ δ) :
    |(∫ x, g x ∂μ) - ∫ x, g x ∂ν| ≤ 2 * δ * μ.real univ := by
  have hlocal (η : Measure Z) [IsFiniteMeasure η] (hg : Integrable g η) (j : ι) :
      |(∫ x in s j, g x ∂η) - η.real (s j) * center j| ≤ δ * η.real (s j) := by
    rw [← smul_eq_mul, ← setIntegral_const, ← integral_sub hg.restrict (integrable_const _),
      ← Real.norm_eq_abs]
    exact norm_setIntegral_le_of_norm_le_const (measure_lt_top η _) fun x hx =>
      (Real.norm_eq_abs _).trans_le (hδ j x hx)
  have hcell (j : ι) :
      |(∫ x in s j, g x ∂μ) - ∫ x in s j, g x ∂ν| ≤ 2 * δ * μ.real (s j) := by
    have heq : μ.real (s j) = ν.real (s j) := congrArg ENNReal.toReal (hmass j)
    calc
      _ ≤ |(∫ x in s j, g x ∂μ) - μ.real (s j) * center j| +
          |μ.real (s j) * center j - ∫ x in s j, g x ∂ν| := abs_sub_le _ _ _
      _ ≤ δ * μ.real (s j) + δ * μ.real (s j) := by
        apply add_le_add (hlocal μ hgμ j)
        rw [abs_sub_comm, heq]
        exact hlocal ν hgν j
      _ = _ := by ring
  have hsum (η : Measure Z) (hg : Integrable g η) :
      (∫ x, g x ∂η) = ∑ j, ∫ x in s j, g x ∂η := by
    rw [← setIntegral_univ, ← hcover]
    exact integral_iUnion_fintype hs hdis (fun _ => hg.integrableOn)
  rw [hsum μ hgμ, hsum ν hgν, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j, |(∫ x in s j, g x ∂μ) - ∫ x in s j, g x ∂ν| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, 2 * δ * μ.real (s j) := Finset.sum_le_sum fun j _ => hcell j
    _ = _ := by rw [← Finset.mul_sum, ← measureReal_iUnion_fintype hdis hs, hcover]

end Estimates


section ContinuousTests

variable {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]

/-- Disjointify one finite cover that controls every continuous test. -/
private theorem exists_partition_of_small_oscillation {k : ℕ} (g : Fin k → Z → ℝ)
    (hg : ∀ j, Continuous (g j)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (s : Fin m → Set Z) (center : Fin m → Z),
      (∀ j, MeasurableSet (s j)) ∧ Pairwise (fun j l => Disjoint (s j) (s l)) ∧
      (⋃ j, s j) = univ ∧ ∀ k j x, x ∈ s j → |g k x - g k (center j)| ≤ δ := by
  classical
  let G (x : Z) (j : Fin k) := g j x
  have hG : Continuous G := continuous_pi hg
  obtain ⟨r, hr, hosc⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hG) δ hδ
  obtain ⟨centers, _, hfinite, hcover⟩ := (isCompact_univ (X := Z)).finite_cover_balls hr
  letI := hfinite.fintype
  let e := Fintype.equivFin centers
  let center (j : Fin (Fintype.card centers)) : Z := (e.symm j : centers)
  let ball (j : Fin (Fintype.card centers)) := Metric.ball (center j) r
  let cell := disjointed ball
  have hcell (j : Fin (Fintype.card centers)) : MeasurableSet (cell j) := by
    change MeasurableSet (disjointed ball j)
    rw [disjointed_eq_inter_compl]
    exact measurableSet_ball.inter (MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => measurableSet_ball.compl)
  refine ⟨_, cell, center, hcell, disjoint_disjointed ball, ?_, ?_⟩
  · rw [iUnion_disjointed]
    apply eq_univ_of_forall
    intro x
    obtain ⟨y, hy⟩ := mem_iUnion.mp (hcover (mem_univ x))
    obtain ⟨hyc, hyr⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨e ⟨y, hyc⟩, by simpa [ball, center] using hyr⟩
  · intro k j x hx
    have hb : dist x (center j) < r := disjointed_subset ball j hx
    rw [← Real.dist_eq]
    exact ((dist_le_pi_dist (G x) (G (center j)) k).trans_lt (hosc hb)).le

variable {C : Type*} [BooleanAlgebra C]
  {cSup : (ℕ → C) → C} (hcSup : ∀ f, IsLUB (range f) (cSup f))
  (β : SigmaBooleanEvaluation Z C cSup) (μ : BooleanSigmaMeasureData C cSup)

/-- One decomposition of the original atomless algebra matches the total
mass of each law and approximates every chosen continuous test with the
cell-oscillation bound used for Chapter 4's modular moments. -/
theorem exists_partition_approximating_continuous_tests
    (hfin : μ.mass ⊤ < ∞)
    (hsplit : ∀ a : C, a ≠ ⊥ → ∃ b, ⊥ < b ∧ b < a)
    {n : ℕ} (law : Fin n → Measure Z) [∀ i, IsFiniteMeasure (law i)]
    (hlaw : Measure.sum law = coordinateDistribution β hcSup μ)
    {k : ℕ} (test : Fin k → Z → ℝ) (htest : ∀ j, Continuous (test j))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : Fin n → C, Pairwise (fun i j => Disjoint (a i) (a j)) ∧
      Finset.univ.sup a = ⊤ ∧ (∀ i, μ.mass (a i) = law i univ) ∧
      ∀ i j, |(∫ x, test j x ∂law i) -
        ∫ x, test j x ∂sigmaCoordinateEventDistribution hcSup β μ (a i)| ≤
        2 * δ * (law i).real univ := by
  obtain ⟨m, s, center, hs, hd, hcover, hosc⟩ :=
    exists_partition_of_small_oscillation test htest hδ
  obtain ⟨a, ha, haj, hm⟩ := exists_partition_matching_borel_cell_masses
    hcSup β μ hfin hsplit s hs hd hcover law hlaw
  let target (i : Fin n) := sigmaCoordinateEventDistribution hcSup β μ (a i)
  have hmatch (i : Fin n) (j : Fin m) : law i (s j) = target i (s j) := by
    change law i (s j) = sigmaCoordinateEventDistribution hcSup β μ (a i) (s j)
    rw [sigmaCoordinateEventDistribution_apply hcSup β μ (a i) (hs j), hm i j]
  refine ⟨a, ha, haj, ?_, ?_⟩
  · intro i
    rw [← sigmaCoordinateEventDistribution_univ hcSup β μ (a i), ← hcover,
      measure_iUnion hd hs, measure_iUnion hd hs]
    exact tsum_congr fun j => (hmatch i j).symm
  · intro i j
    letI : IsFiniteMeasure (target i) :=
      isFiniteMeasure_sigmaCoordinateEventDistribution hcSup β μ hfin.ne (a i)
    have hint (η : Measure Z) [IsFiniteMeasure η] : Integrable (test j) η :=
      integrableOn_univ.mp ((htest j).continuousOn.integrableOn_compact isCompact_univ)
    exact abs_integral_sub_le_of_cell_masses_eq s hs hd hcover (law i) (target i)
      (hmatch i) (test j) (hint (law i)) (hint (target i))
      (fun l => test j (center l)) (hosc j)

end ContinuousTests


/-- The decomposition satisfies any finite list of dyadic moment tests to
the given tolerance, with the scale-one mass equation exact for every piece. -/
theorem exists_partition_approximating_dyadic_moments
    {C : Type*} [BooleanAlgebra C] {K : Set ℝ} (hK : IsCompact K)
    {cSup : (ℕ → C) → C} (hcSup : ∀ f, IsLUB (range f) (cSup f))
    (β : SigmaBooleanEvaluation K C cSup) (μ : BooleanSigmaMeasureData C cSup)
    (hfin : μ.mass ⊤ < ∞)
    (hsplit : ∀ a : C, a ≠ ⊥ → ∃ b, ⊥ < b ∧ b < a)
    {n : ℕ} (law : Fin n → Measure K) [∀ i, IsFiniteMeasure (law i)]
    (hlaw : Measure.sum law = coordinateDistribution β hcSup μ)
    {k : ℕ} (scale : Fin k → ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Fin n → C, Pairwise (fun i j => Disjoint (a i) (a j)) ∧
      Finset.univ.sup a = ⊤ ∧ (∀ i, μ.mass (a i) = law i univ) ∧
      ∀ i j, |(∫ q : K, ((2 : ℝ) ^ scale j) ^ (q : ℝ) ∂law i) -
        ∫ q : K, ((2 : ℝ) ^ scale j) ^ (q : ℝ)
          ∂sigmaCoordinateEventDistribution hcSup β μ (a i)| < ε := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let M := (μ.mass ⊤).toReal
  let δ := ε / (2 * (M + 1))
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hδ : 0 < δ := div_pos hε (by positivity)
  let test (j : Fin k) (q : K) := ((2 : ℝ) ^ scale j) ^ (q : ℝ)
  have htest (j : Fin k) : Continuous (test j) :=
    (Real.continuous_const_rpow (by positivity : (2 : ℝ) ^ scale j ≠ 0)).comp continuous_subtype_val
  obtain ⟨a, ha, haj, hmass, htestClose⟩ :=
    exists_partition_approximating_continuous_tests hcSup β μ hfin hsplit law hlaw test htest hδ
  have htotal : (∑' i, law i univ) = μ.mass ⊤ := by
    rw [← Measure.sum_apply law MeasurableSet.univ, hlaw,
      coordinateDistribution_apply β hcSup μ MeasurableSet.univ, β.map_univ]
  refine ⟨a, ha, haj, hmass, fun i j => (htestClose i j).trans_lt ?_⟩
  have hi : (law i).real univ ≤ M := ENNReal.toReal_mono hfin.ne ((ENNReal.le_tsum i).trans_eq htotal)
  calc
    2 * δ * (law i).real univ ≤ 2 * δ * M := mul_le_mul_of_nonneg_left hi (by positivity)
    _ < 2 * δ * (M + 1) := mul_lt_mul_of_pos_left (lt_add_one M) (by positivity)
    _ = ε := by
      dsimp [δ]
      field_simp

end

end NakanoLattices
