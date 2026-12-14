import Mathlib.Order.SuccPred.IntervalSucc
import NakanoLattices.MeasureAlgebras.BooleanDensityCuts
import NakanoLattices.MeasureAlgebras.BooleanWeightedEvents

/-! The bounded density recovers the numerator measure on every original event. -/

namespace NakanoLattices

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joinSeq" => fun a : ℕ → C => ⨆ i, a i
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "MData" => BooleanSigmaMeasureData C joinSeq
local notation "S" => IntrinsicRationalScalar C ⊥ ⊤

/-- The positive part of a scalar on an event, extended by zero on its complement. -/
abbrev booleanPositivePartOn (a : C) (f : S) : S :=
  booleanScalarPositivePartOn a f

/-- For a nonnegative coordinate, restriction to a Borel event is ordinary
multiplication by its indicator. -/
theorem booleanPositivePartOn_coordinate {Z : Type*} [MeasurableSpace Z]
    (β : SigmaBooleanEvaluation Z C joinSeq) {s : Set Z} (hs : MeasurableSet s)
    (f : Z → ℝ) (hf : Measurable f) (hpos : ∀ x, 0 ≤ f x) :
    booleanPositivePartOn (β.value s hs) (coordinateScalar β joinLUB f hf).toRational =
      (coordinateScalar β joinLUB (s.indicator f) (hf.indicator hs)).toRational :=
  booleanScalarPositivePartOn_coordinate joinSeq joinLUB β hs f hf hpos

theorem booleanPositivePartOn_realCut (a : C) (f : S) {t : ℝ} (ht : 0 ≤ t) :
    (booleanScalarReal joinSeq joinLUB (booleanPositivePartOn a f)).cut t =
      a ⊓ (booleanScalarReal joinSeq joinLUB f).cut t :=
  booleanScalarPositivePartOn_realCut joinSeq joinLUB a f ht

private theorem realCut_eq_value (f : S) (t : ℝ) :
    (booleanScalarEvaluation joinSeq joinLUB f).value (Ioi t) measurableSet_Ioi =
      (booleanScalarReal joinSeq joinLUB f).cut t := rfl

private theorem integral_eq_coordinateDistribution (ν : MData) (f : S) :
    booleanPositiveIntegral joinSeq joinLUB ν f =
      ∫⁻ x, ENNReal.ofReal x ∂coordinateDistribution (booleanScalarEvaluation joinSeq joinLUB f) joinLUB ν := by
  let β := booleanScalarEvaluation joinSeq joinLUB f
  have he : (coordinateScalar β joinLUB id measurable_id).toRational = f :=
    IntrinsicRationalScalar.ext fun q => booleanScalarEvaluation_cut joinSeq joinLUB f q
  conv_lhs => rw [← he]
  exact booleanPositiveIntegral_coordinate joinSeq joinLUB ν β id measurable_id

private theorem coordinate_integral_eq_of_cell_bounds (ρ η : Measure ℝ) (hρ : ρ (Ioi 0) ≠ ∞)
    (h : ∀ {l v : ℝ}, 0 ≤ l → l ≤ v →
      ENNReal.ofReal l * ρ (Ioc l v) ≤ η (Ioc l v) ∧
      η (Ioc l v) ≤ ENNReal.ofReal v * ρ (Ioc l v)) :
    (∫⁻ x, ENNReal.ofReal x ∂ρ) = η (Ioi 0) := by
  have hpos : (∫⁻ x, ENNReal.ofReal x ∂ρ) = ∫⁻ x in Ioi 0, ENNReal.ofReal x ∂ρ := by
    rw [← lintegral_indicator measurableSet_Ioi]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hx)]
  rw [hpos]
  have happrox (δ : ℝ) (hδ : 0 < δ) :
      (∫⁻ x in Ioi 0, ENNReal.ofReal x ∂ρ) ≤ η (Ioi 0) + ENNReal.ofReal δ * ρ (Ioi 0) ∧
      η (Ioi 0) ≤ (∫⁻ x in Ioi 0, ENNReal.ofReal x ∂ρ) + ENNReal.ofReal δ * ρ (Ioi 0) := by
    let t (n : ℕ) := δ * (n : ℝ)
    let E (n : ℕ) := Ioc (t n) (t (n + 1))
    have ht : Monotone t := fun _ _ hn => mul_le_mul_of_nonneg_left (by exact_mod_cast hn) hδ.le
    have hE : (⋃ n, E n) = Ioi 0 := by
      have hunbounded : ¬BddAbove (range t) := by
        rintro ⟨a, ha⟩
        obtain ⟨n, hn⟩ := exists_nat_gt (a / δ)
        exact ((div_lt_iff₀ hδ).mp hn).not_ge (by simpa [t, mul_comm] using ha (mem_range_self n))
      simpa [E, t, Nat.succ_eq_add_one] using
        iUnion_Ioc_map_succ_eq_Ioi (f := t) (fun n => ht (bot_le : (⊥ : ℕ) ≤ n)) hunbounded
    have hEm : ∀ n, MeasurableSet (E n) := fun _ => measurableSet_Ioc
    have hEd : Pairwise fun i j => Disjoint (E i) (E j) := ht.pairwise_disjoint_on_Ioc_succ
    have hsumρ : ∑' n, ρ (E n) = ρ (Ioi 0) := by rw [← hE, measure_iUnion hEd hEm]
    have hsumη : ∑' n, η (E n) = η (Ioi 0) := by rw [← hE, measure_iUnion hEd hEm]
    have hsumI : ∑' n, (∫⁻ x in E n, ENNReal.ofReal x ∂ρ) =
        ∫⁻ x in Ioi 0, ENNReal.ofReal x ∂ρ := by rw [← hE, lintegral_iUnion hEm hEd]
    have hcell (n : ℕ) :
        (∫⁻ x in E n, ENNReal.ofReal x ∂ρ) ≤ η (E n) + ENNReal.ofReal δ * ρ (E n) ∧
        η (E n) ≤ (∫⁻ x in E n, ENNReal.ofReal x ∂ρ) + ENNReal.ofReal δ * ρ (E n) := by
      have htn : 0 ≤ t n := mul_nonneg hδ.le (Nat.cast_nonneg n)
      have hη : ENNReal.ofReal (t n) * ρ (E n) ≤ η (E n) ∧
          η (E n) ≤ ENNReal.ofReal (t (n + 1)) * ρ (E n) := h htn (ht (Nat.le_succ n))
      have hIlo : ENNReal.ofReal (t n) * ρ (E n) ≤ ∫⁻ x in E n, ENNReal.ofReal x ∂ρ := by
        rw [← Measure.restrict_apply_univ, ← lintegral_const]
        exact lintegral_mono_ae ((ae_restrict_mem (hEm n)).mono fun x hx =>
          ENNReal.ofReal_le_ofReal hx.1.le)
      have hIhi : (∫⁻ x in E n, ENNReal.ofReal x ∂ρ) ≤ ENNReal.ofReal (t (n + 1)) * ρ (E n) := by
        rw [← Measure.restrict_apply_univ, ← lintegral_const]
        exact lintegral_mono_ae ((ae_restrict_mem (hEm n)).mono fun x hx =>
          ENNReal.ofReal_le_ofReal hx.2)
      have step : t (n + 1) = t n + δ := by simp [t, Nat.cast_add, mul_add]
      rw [step, ENNReal.ofReal_add htn hδ.le, add_mul] at hIhi hη
      exact ⟨hIhi.trans (add_le_add_left hη.1 _), hη.2.trans (add_le_add_left hIlo _)⟩
    constructor
    · simpa only [ENNReal.tsum_add, ENNReal.tsum_mul_left, hsumρ, hsumη, hsumI] using
        (ENNReal.tsum_le_tsum fun n => (hcell n).1)
    · simpa only [ENNReal.tsum_add, ENNReal.tsum_mul_left, hsumρ, hsumη, hsumI] using
        (ENNReal.tsum_le_tsum fun n => (hcell n).2)
  have hsmall (ε : ℝ≥0) (hε : 0 < ε) :
      ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ * ρ (Ioi 0) ≤ ε := by
    let M := (ρ (Ioi 0)).toReal
    have hM : 0 ≤ M := ENNReal.toReal_nonneg
    let δ : ℝ := (ε : ℝ) / (M + 1)
    have hδ : 0 < δ := div_pos (by exact_mod_cast hε) (by positivity)
    refine ⟨δ, hδ, ?_⟩
    have hle : δ * M ≤ (ε : ℝ) := by
      have he : δ * (M + 1) = (ε : ℝ) := div_mul_cancel₀ _ (by positivity)
      linarith [mul_add δ M 1]
    change δ * (ρ (Ioi 0)).toReal ≤ (ε : ℝ) at hle
    simpa only [ENNReal.ofReal_mul hδ.le, ENNReal.ofReal_toReal hρ, ENNReal.ofReal_coe_nnreal] using
      ENNReal.ofReal_le_ofReal hle
  apply le_antisymm <;> apply ENNReal.le_of_forall_pos_le_add
  · intro ε hε _
    obtain ⟨δ, hδ, he⟩ := hsmall ε hε
    exact (happrox δ hδ).1.trans (add_le_add_right he _)
  · intro ε hε _
    obtain ⟨δ, hδ, he⟩ := hsmall ε hε
    exact (happrox δ hδ).2.trans (add_le_add_right he _)

private theorem lintegral_cut_interval (t : ℝ) (c : ℝ≥0∞) :
    (∫⁻ x in Ioi (0 : ℝ), (Ioc 0 t).indicator (fun _ => c) x) = ENNReal.ofReal t * c := by
  rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self,
    lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, mul_comm]

private theorem booleanPositivePartOn_integral_ge (ν : MData) (f : S) {a : C} {q : ℝ}
    (ha : a ≤ (booleanScalarReal joinSeq joinLUB f).cut q) :
    ENNReal.ofReal q * ν.mass a ≤ booleanPositiveIntegral joinSeq joinLUB ν (booleanPositivePartOn a f) := by
  rw [← lintegral_cut_interval]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change (Ioc 0 q).indicator (fun _ => ν.mass a) t ≤
    ν.mass ((booleanScalarReal joinSeq joinLUB (booleanPositivePartOn a f)).cut t)
  rw [booleanPositivePartOn_realCut a f (show 0 < t from ht).le]
  by_cases hq : t ∈ Ioc 0 q
  · rw [indicator_of_mem hq, inf_eq_left.mpr (ha.trans ((booleanScalarReal joinSeq joinLUB f).antitone_cut hq.2))]
  · simp [indicator_of_notMem hq]

private theorem booleanPositivePartOn_integral_le (ν : MData) (f : S) {a : C} {q : ℝ}
    (ha : a ≤ ((booleanScalarReal joinSeq joinLUB f).cut q)ᶜ) :
    booleanPositiveIntegral joinSeq joinLUB ν (booleanPositivePartOn a f) ≤ ENNReal.ofReal q * ν.mass a := by
  rw [← lintegral_cut_interval]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change ν.mass ((booleanScalarReal joinSeq joinLUB (booleanPositivePartOn a f)).cut t) ≤
    (Ioc 0 q).indicator (fun _ => ν.mass a) t
  rw [booleanPositivePartOn_realCut a f (show 0 < t from ht).le]
  by_cases hq : t ≤ q
  · rw [indicator_of_mem (show t ∈ Ioc 0 q from ⟨ht, hq⟩)]
    exact booleanMeasureMass_mono joinSeq joinLUB ν inf_le_left
  · rw [indicator_of_notMem (fun h : t ∈ Ioc 0 q => hq h.2)]
    have hd := le_compl_iff_disjoint_right.mp ha
    have hd' := hd.mono_right ((booleanScalarReal joinSeq joinLUB f).antitone_cut (le_of_not_ge hq))
    rw [hd'.eq_bot, (ν.mass_eq_zero_iff ⊥).mpr rfl]

private theorem scalar_le_of_equal_integrals_on (ν : MData) (hν : ν.mass ⊤ ≠ ∞) {f g : S}
    (hg : ∀ q : ℚ, q < 0 → g.cut q = ⊤)
    (h : ∀ a, booleanPositiveIntegral joinSeq joinLUB ν (booleanPositivePartOn a f) =
      booleanPositiveIntegral joinSeq joinLUB ν (booleanPositivePartOn a g)) :
    f ≤ g := by
  intro q
  by_cases hq : q < 0
  · rw [hg q hq]
    exact le_top
  apply (f.rounded q).2
  rintro _ ⟨v, rfl⟩
  let a := f.cut v.1 ⊓ (g.cut q)ᶜ
  have hf' : a ≤ (booleanScalarReal joinSeq joinLUB f).cut (v.1 : ℝ) := by
    rw [booleanScalarReal_rat]
    exact inf_le_left
  have hg' : a ≤ ((booleanScalarReal joinSeq joinLUB g).cut (q : ℝ))ᶜ := by
    rw [booleanScalarReal_rat]
    exact inf_le_right
  have hle := (booleanPositivePartOn_integral_ge ν f hf').trans
    ((h a).le.trans (booleanPositivePartOn_integral_le ν g hg'))
  have hq' : 0 ≤ (q : ℝ) := by exact_mod_cast not_lt.mp hq
  have hv' : (q : ℝ) < (v.1 : ℝ) := by exact_mod_cast v.2
  have hm := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (booleanMass_ne_top ν hν a)) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hq',
    ENNReal.toReal_ofReal (hq'.trans hv'.le)] at hm
  have haz : a = ⊥ := (booleanMass_toReal_eq_zero_iff ν hν a).mp <| by
    by_contra hn
    exact (mul_lt_mul_of_pos_right hv' (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hn))).not_ge hm
  have hd : f.cut v.1 ≤ ((g.cut q)ᶜ)ᶜ :=
    le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr haz)
  simpa only [compl_compl] using hd

/-- Nonnegative scalars on a finite Boolean measure algebra are determined by
their integrals on the original events. -/
theorem booleanPositivePartOn_unique (ν : MData) (hν : ν.mass ⊤ ≠ ∞) {f g : S}
    (hf : ∀ q : ℚ, q < 0 → f.cut q = ⊤) (hg : ∀ q : ℚ, q < 0 → g.cut q = ⊤)
    (h : ∀ a, booleanPositiveIntegral joinSeq joinLUB ν (booleanPositivePartOn a f) =
      booleanPositiveIntegral joinSeq joinLUB ν (booleanPositivePartOn a g)) :
    f = g :=
  le_antisymm (scalar_le_of_equal_integrals_on ν hν hg h)
    (scalar_le_of_equal_integrals_on ν hν hf (fun a => (h a).symm))

variable (μ ν : BooleanSigmaMeasureData C (fun a => ⨆ i : ℕ, a i))
  (hμ : μ.mass ⊤ ≠ ∞) (hν : ν.mass ⊤ ≠ ∞) {r s : ℝ}
  (hlo : ∀ a, r * (ν.mass a).toReal ≤ (μ.mass a).toReal)
  (hhi : ∀ a, (μ.mass a).toReal ≤ s * (ν.mass a).toReal)

/-- The density constructed from the Boolean cuts integrates to the numerator
mass on each event. The integral proof uses the one-dimensional Borel law of
the scalar on that event and arbitrarily fine intervals of its values. -/
theorem booleanDensity_integral (a : C) :
    booleanPositiveIntegral joinSeq joinLUB ν
      (booleanPositivePartOn a (booleanDensity μ ν hμ hν hlo hhi)) = μ.mass a := by
  let f := booleanPositivePartOn a (booleanDensity μ ν hμ hν hlo hhi)
  let β := booleanScalarEvaluation joinSeq joinLUB f
  let ρ := coordinateDistribution β joinLUB ν
  let η := coordinateDistribution β joinLUB μ
  have hcut {t : ℝ} (ht : 0 ≤ t) : β.value (Ioi t) measurableSet_Ioi =
      a ⊓ booleanDensityCut μ ν hμ hν t := by
    rw [show β.value (Ioi t) measurableSet_Ioi = (booleanScalarReal joinSeq joinLUB f).cut t
          from realCut_eq_value f t, booleanPositivePartOn_realCut _ _ ht,
      booleanDensity_realCut μ ν hμ hν hlo hhi]
  have h0 : β.value (Ioi 0) measurableSet_Ioi = a := by
    have hzero := booleanDensityCut_upper μ ν hμ hν 0
      (a := (booleanDensityCut μ ν hμ hν 0)ᶜ) le_rfl
    rw [zero_mul] at hzero
    have he := (booleanMass_toReal_eq_zero_iff μ hμ _).mp (le_antisymm hzero ENNReal.toReal_nonneg)
    rw [hcut le_rfl, show booleanDensityCut μ ν hμ hν 0 = ⊤ by simpa using congrArg compl he,
      inf_top_eq]
  have hρ : ρ (Ioi 0) = ν.mass a :=
    (coordinateDistribution_apply β joinLUB ν measurableSet_Ioi).trans (congrArg ν.mass h0)
  have hη : η (Ioi 0) = μ.mass a :=
    (coordinateDistribution_apply β joinLUB μ measurableSet_Ioi).trans (congrArg μ.mass h0)
  rw [integral_eq_coordinateDistribution, ← hη]
  refine coordinate_integral_eq_of_cell_bounds ρ η (hρ ▸ booleanMass_ne_top ν hν a) ?_
  intro l v hl hv
  let A := β.value (Ioc l v) measurableSet_Ioc
  have hA : A = (a ⊓ booleanDensityCut μ ν hμ hν l) ⊓
      (a ⊓ booleanDensityCut μ ν hμ hν v)ᶜ := by
    have hset : Ioc l v = Ioi l ∩ (Ioi v)ᶜ := by ext; simp
    calc
      A = β.value (Ioi l ∩ (Ioi v)ᶜ) (measurableSet_Ioi.inter measurableSet_Ioi.compl) := by
        unfold A
        congr 1
      _ = _ := by
        rw [β.map_inter joinLUB (Ioi l) (Ioi v)ᶜ measurableSet_Ioi measurableSet_Ioi.compl,
          β.map_compl (Ioi v) measurableSet_Ioi, hcut hl, hcut (hl.trans hv)]
  have hleft : A ≤ booleanDensityCut μ ν hμ hν l :=
    hA.le.trans (inf_le_left.trans inf_le_right)
  have hright : A ≤ (booleanDensityCut μ ν hμ hν v)ᶜ := by
    have hb : A ≤ a := hA.le.trans (inf_le_left.trans inf_le_left)
    have hc : A ≤ (a ⊓ booleanDensityCut μ ν hμ hν v)ᶜ := hA.le.trans inf_le_right
    apply le_compl_iff_disjoint_right.mpr
    have hd := le_compl_iff_disjoint_right.mp hc
    rw [disjoint_iff, ← inf_assoc, inf_eq_left.mpr hb] at hd
    exact disjoint_iff.mpr hd
  have hlo' := booleanDensityCut_lower μ ν hμ hν l hleft
  have hhi' := booleanDensityCut_upper μ ν hμ hν v hright
  change ENNReal.ofReal l * coordinateDistribution β joinLUB ν (Ioc l v) ≤
      coordinateDistribution β joinLUB μ (Ioc l v) ∧
    coordinateDistribution β joinLUB μ (Ioc l v) ≤
      ENNReal.ofReal v * coordinateDistribution β joinLUB ν (Ioc l v)
  simp only [coordinateDistribution_apply β joinLUB _ measurableSet_Ioc]
  constructor
  · simpa only [ENNReal.ofReal_mul hl, ENNReal.ofReal_toReal (booleanMass_ne_top ν hν A),
      ENNReal.ofReal_toReal (booleanMass_ne_top μ hμ A)] using ENNReal.ofReal_le_ofReal hlo'
  · simpa only [ENNReal.ofReal_mul (hl.trans hv), ENNReal.ofReal_toReal (booleanMass_ne_top ν hν A),
      ENNReal.ofReal_toReal (booleanMass_ne_top μ hμ A)] using ENNReal.ofReal_le_ofReal hhi'

/-- The enclosing interval has Boolean value one for the density. -/
theorem booleanDensity_value_Icc :
    (booleanScalarEvaluation joinSeq joinLUB (booleanDensity μ ν hμ hν hlo hhi)).value
      (Icc r s) measurableSet_Icc = ⊤ := by
  let f := booleanDensity μ ν hμ hν hlo hhi
  let β := booleanScalarEvaluation joinSeq joinLUB f
  obtain ⟨q, hq⟩ := exists_rat_lt r
  letI : Nonempty {v : ℚ // (v : ℝ) < r} := ⟨⟨q, hq⟩⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat {v : ℚ // (v : ℝ) < r}
  let E (n : ℕ) := (Ioi ((enum n).1 : ℝ))ᶜ
  have hE : Iio r = ⋃ n, E n := by
    ext x
    constructor
    · intro hx
      obtain ⟨v, hxv, hvr⟩ := exists_rat_btwn (show x < r from hx)
      obtain ⟨n, hn⟩ := henum ⟨v, hvr⟩
      exact mem_iUnion.mpr ⟨n, by simpa only [E, hn, mem_compl_iff, mem_Ioi, not_lt] using hxv.le⟩
    · intro hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact (show x ≤ ((enum n).1 : ℝ) from le_of_not_gt hn).trans_lt (enum n).2
  have hEm (n : ℕ) : MeasurableSet (E n) := measurableSet_Ioi.compl
  have hlow : β.value (Iio r) measurableSet_Iio = ⊥ := by
    calc
      _ = β.value (⋃ n, E n) (MeasurableSet.iUnion hEm) := by congr 1
      _ = _ := by
        rw [β.map_iUnion E hEm]
        apply le_antisymm (iSup_le fun n => ?_) bot_le
        change β.value (Ioi ((enum n).1 : ℝ))ᶜ measurableSet_Ioi.compl ≤ ⊥
        rw [β.map_compl _ measurableSet_Ioi, realCut_eq_value,
          booleanDensity_realCut μ ν hμ hν hlo hhi,
          booleanDensityCut_eq_top μ ν hμ hν hlo (enum n).2, compl_top]
  have hhigh : β.value (Ioi s) measurableSet_Ioi = ⊥ := by
    change (booleanScalarEvaluation joinSeq joinLUB f).value _ _ = _
    rw [realCut_eq_value, booleanDensity_realCut μ ν hμ hν hlo hhi,
      booleanDensityCut_eq_bot μ ν hμ hν hhi le_rfl]
  have he : Icc r s = (Iio r)ᶜ ∩ (Ioi s)ᶜ := by ext; simp
  calc
    _ = β.value ((Iio r)ᶜ ∩ (Ioi s)ᶜ) (measurableSet_Iio.compl.inter measurableSet_Ioi.compl) := by
      change β.value (Icc r s) _ = _
      congr 1
    _ = _ := by
      rw [β.map_inter joinLUB (Iio r)ᶜ (Ioi s)ᶜ measurableSet_Iio.compl measurableSet_Ioi.compl,
        β.map_compl _ measurableSet_Iio, β.map_compl _ measurableSet_Ioi, hlow, hhigh, compl_bot, inf_idem]

end
end NakanoLattices
